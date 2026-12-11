//! End-to-end level exchanges and full-key spill regressions

use eyre::{Result, bail};
use std::sync::{Barrier, Mutex};
use warpspec_store::cset::Geo;
use warpspec_store::distributed::{self, Batch, Boundary, Features, Job, LevelDelta, Safety, Transport};
use warpspec_store::executor::Threads;
use warpspec_store::fp::Fp128;
use warpspec_store::partition::{Buckets, Partitioner};
use warpspec_store::spill::{
    self, Config, Counts, Engine, Expanded, Faults, Frontier, KeyCache, Misses, Overflowed, SeedChecks, Shape,
    SpillTotals, Store, VisitedStore,
};

struct Network {
    inbox: Vec<Mutex<Vec<Batch<Fp128>>>>,
    deltas: Mutex<Vec<LevelDelta>>,
    sync: Barrier,
}

struct Endpoint<'a> {
    net: &'a Network,
    rank: u32,
    pause: bool,
}

impl Transport<Fp128> for Endpoint<'_> {
    type SendBuf = Batch<Fp128>;
    type RecvBuf = Batch<Fp128>;
    type Completion = ();

    fn shard_id(&self) -> u32 {
        self.rank
    }
    fn shards(&self) -> u32 {
        self.net.inbox.len() as u32
    }
    fn pack(&mut self, b: Self::SendBuf) -> Result<Self::SendBuf> {
        Ok(b)
    }
    fn unpack(b: Self::RecvBuf) -> Result<Self::RecvBuf> {
        Ok(b)
    }
    fn scatter(&mut self, dst: u32, b: Self::SendBuf) -> Result<()> {
        self.net.inbox[dst as usize].lock().unwrap().push(b);
        Ok(())
    }
    fn poll_recv(&mut self, receive: &mut dyn FnMut(Self::RecvBuf) -> Result<()>) -> Result<()> {
        let batches = std::mem::take(&mut *self.net.inbox[self.rank as usize].lock().unwrap());
        for b in batches {
            receive(b)?;
        }
        Ok(())
    }
    fn finish_exchange(&mut self, receive: &mut dyn FnMut(Self::RecvBuf) -> Result<()>) -> Result<()> {
        self.net.sync.wait();
        self.poll_recv(receive)
    }
    fn barrier(&mut self, d: LevelDelta) -> Result<LevelDelta> {
        self.net.deltas.lock().unwrap()[self.rank as usize] = d;
        self.net.sync.wait();
        let result = self.net.deltas.lock().unwrap().iter().copied().fold(LevelDelta::default(), LevelDelta::merge);
        self.net.sync.wait();
        Ok(result)
    }
    fn checkpoint_requested(&self) -> bool {
        self.pause
    }
    fn abort(&mut self) {}
}

fn config() -> Config {
    Config { dir: std::env::temp_dir().join("warpspec-adapter-tests"), ram: 0 }
}

fn check(err: u64, inv: u32) -> Result<()> {
    if err != 0 {
        bail!("bits {err}, invariant {inv}")
    }
    Ok(())
}

fn model() -> Shape<'static> {
    Shape {
        w: 1,
        init: &[0, 1, 2, 3],
        init_generated: 4,
        check: &check,
        table_full: 8,
        init_faults: Faults::default(),
        orbits: false,
        seed_checks: SeedChecks::Check,
    }
}

// each seed and its successor deliberately have the same low word
fn key(n: u64) -> Fp128 {
    Fp128 { lo: ((n % 4) << 62) | 1, hi: n + 1 }
}

struct Graph {
    hot: KeyCache<Fp128>,
    faults: bool,
    bad_state: Option<u64>,
}

impl Graph {
    fn new(faults: bool) -> Self {
        Self { hot: KeyCache::new(16).unwrap(), faults, bad_state: None }
    }
}

impl Engine<Fp128> for Graph {
    fn chunk(&self) -> usize {
        1
    }
    fn geo(&self) -> Geo {
        self.hot.geometry
    }
    fn end_level(&mut self) -> Result<()> {
        Ok(())
    }
    fn insert(&mut self, _: &[u64], keys: &[Fp128]) -> Result<u64> {
        self.hot.insert(keys)
    }
    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<Fp128>) -> Result<()>) -> Result<()> {
        self.hot.flush(piece, f)
    }
    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        if self.bad_state.is_some_and(|state| words.contains(&state)) {
            return Ok(Faults { err: 1, inv: 1 });
        }
        Ok(Faults::default())
    }
    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses<Fp128>) -> Result<Expanded> {
        let mut c = Counts::default();
        for &n in words {
            if !seed && self.faults {
                match n {
                    0 => c.expand.add(Faults { err: 1, inv: 3 }),
                    1 => c.expand.add(Faults { err: 16, inv: 0 }),
                    2 => c.expand.add(Faults { err: 4, inv: 0 }),
                    _ => {
                        return Ok(Expanded::Overflow(Overflowed {
                            before: Faults { err: 1, inv: 2 },
                            after: Faults { err: 1, inv: 1 },
                        }));
                    }
                }
            }
            let successors = [n ^ 4, (n ^ 4) ^ 1];
            let states = if seed { std::slice::from_ref(&n) } else { &successors };
            for &next in states {
                c.gen_in += 1;
                if !seed {
                    c.gen_all += 1;
                }
                if !self.hot.has(key(next)) {
                    out.fps.push(key(next));
                    out.words.push(next);
                }
            }
        }
        Ok(Expanded::Done(c))
    }
}

fn parallel(shards: usize, small_level: u64, faults: bool) -> Vec<Result<SpillTotals, String>> {
    let net = Network {
        inbox: (0..shards).map(|_| Mutex::default()).collect(),
        deltas: Mutex::new(vec![LevelDelta::default(); shards]),
        sync: Barrier::new(shards),
    };
    let partition = Buckets::weighted(&vec![1; shards], 2).unwrap();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..shards)
            .map(|i| {
                let (net, partition) = (&net, &partition);
                scope.spawn(move || {
                    let mut endpoint = Endpoint { net, rank: i as u32, pause: i + 1 == shards };
                    let shape = model();
                    let job = Job {
                        model: Safety::new(&shape, Features::default()).unwrap(),
                        partition,
                        executor: &Threads(2),
                        small_level,
                    };
                    let mut store = Store::for_keys(&config()).unwrap();
                    // a single participant requests a checkpoint after seeding
                    let boundary: Boundary<Frontier> =
                        distributed::search(&job, &mut Graph::new(faults), &mut store, &mut endpoint, None).unwrap();
                    assert_eq!(boundary.width, 4);
                    assert_eq!(
                        boundary.totals,
                        SpillTotals { init: 4, distinct: 4, gen_in: 4, gen_all: 4, ..Default::default() }
                    );
                    endpoint.pause = false;
                    let result =
                        distributed::search(&job, &mut Graph::new(faults), &mut store, &mut endpoint, Some(boundary));
                    result.map(|s| s.totals).map_err(|e| e.to_string())
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    })
}

#[test]
fn local_spill_matches_one_and_four_owners() -> Result<()> {
    let totals = SpillTotals { init: 4, gen_all: 20, gen_in: 20, distinct: 8, depth: 2, widest: 4 };
    let (local, report, _) = spill::search(&mut Graph::new(false), &model(), &config(), 2, false, None)?;
    assert_eq!(local, totals);
    assert!(report["file_chunks"].as_u64().unwrap() > 0);
    for (n, limit) in [(1, 0), (4, 0), (4, distributed::SMALL_LEVEL)] {
        assert_eq!(parallel(n, limit, false), vec![Ok(local); n]);
    }
    let local = spill::search(&mut Graph::new(true), &model(), &config(), 2, false, None).unwrap_err().to_string();
    assert_eq!(local, "bits 29, invariant 2");
    for n in [1, 4] {
        assert_eq!(parallel(n, 0, true), vec![Err(local.clone()); n]);
    }
    Ok(())
}

fn lost_spill_directory(init: &[u64]) -> Result<String> {
    let net = Network {
        inbox: vec![Mutex::default()],
        deltas: Mutex::new(vec![LevelDelta::default()]),
        sync: Barrier::new(1),
    };
    let mut endpoint = Endpoint { net: &net, rank: 0, pause: true };
    let partition = Buckets::weighted(&[1], 0)?;
    let shape = Shape { init, init_generated: 2, check: &|bits, inv| check(bits & !16, inv), ..model() };
    let job = Job {
        model: Safety::new(&shape, Features::default())?,
        partition: &partition,
        executor: &Threads(1),
        small_level: 0,
    };
    let dir = std::env::temp_dir().join(format!("warpspec-failed-write-{}-{}", std::process::id(), init[0]));
    std::fs::create_dir(&dir)?;
    let mut store = Store::for_keys(&Config { dir: dir.clone(), ram: 1 << 16 })?;
    let mut engine = Graph::new(true);
    engine.bad_state = Some(6);
    let boundary: Boundary<Frontier> = distributed::search(&job, &mut engine, &mut store, &mut endpoint, None)?;
    assert_eq!(boundary.width, 2);
    // the next write must open a local file in a directory that no longer exists
    std::fs::remove_dir(std::fs::read_dir(&dir)?.next().unwrap()?.path())?;
    std::fs::remove_dir(&dir)?;
    store.set_budget(0);
    endpoint.pause = false;
    let err = distributed::search(&job, &mut engine, &mut store, &mut endpoint, Some(boundary)).err().unwrap();
    Ok(err.to_string())
}

#[test]
fn a_write_error_before_a_stopping_fault_aborts_the_exchange() -> Result<()> {
    // the first parent reports a disabled check, the second a stopping failure
    let err = lost_spill_directory(&[1, 0])?;
    assert!(err.contains("warpspec-failed-write-"), "{err}");
    Ok(())
}

#[test]
fn a_stopping_fault_does_not_hide_a_later_candidate_failure() -> Result<()> {
    // parent 0 fails invariant 3, then parent 2 reaches state 6 which fails invariant 1
    assert_eq!(lost_spill_directory(&[0, 2])?, "bits 5, invariant 1");
    Ok(())
}

#[test]
fn overflow_and_blind_writes_preserve_prior_failures() {
    let late = LevelDelta { late_faults: 1, late_inv: 1, overflow_bits: 8, ..Default::default() };
    let blind = LevelDelta { blind: 1, checkpoint_requested: 1, overflow_bits: 2, ..Default::default() };
    let early = LevelDelta { faults: 1, inv: 3, ..Default::default() };
    assert_eq!(late.merge(blind).check(&model()).unwrap_err().to_string(), "bits 11, invariant 1");
    let merged = early.merge(late).merge(blind);
    assert_eq!(merged, blind.merge(early.merge(late)));
    assert_eq!(merged.check(&model()).unwrap_err().to_string(), "bits 11, invariant 3");
    assert_eq!(merged.checkpoint_requested, 1);
    assert!(
        LevelDelta { blind: 1, ..Default::default() }.check(&model()).unwrap_err().to_string().contains("write failed")
    );
}

#[test]
fn safety_models_exclude_local_state_and_equivalence_classes() {
    for features in [
        Features { intern: true, ..Features::default() },
        Features { runtime: true, ..Features::default() },
        Features { liveness: true, ..Features::default() },
        Features { view: true, ..Features::default() },
        Features { symmetry: true, ..Features::default() },
    ] {
        assert!(Safety::new(&model(), features).err().unwrap().to_string().contains("packed safety BFS"));
    }
}

#[test]
fn disk_runs_keep_both_words_through_fences_and_merges() -> Result<()> {
    let mut store = Store::<Fp128>::for_keys(&config())?;
    let keys: Vec<_> = (1..5000).map(|hi| Fp128 { lo: 1, hi }).collect();
    store.insert_batch(keys.iter().step_by(2).copied().collect())?;
    store.insert_batch(keys.iter().skip(1).step_by(2).copied().collect())?;
    assert_eq!(store.filter_batch(&keys, &Threads(3))?, vec![true; keys.len()]);
    assert_eq!(store.filter_batch(&[Fp128 { lo: 1, hi: 5000 }], &Threads(1))?, [false]);
    assert_eq!(store.report()["run_keys_file"], 4999);
    let weighted = Buckets::weighted(&[1, 3], 2)?;
    assert_eq!((0..4).map(|n| weighted.owner(key(n))).collect::<Vec<_>>(), [0, 1, 1, 1]);
    Ok(())
}
