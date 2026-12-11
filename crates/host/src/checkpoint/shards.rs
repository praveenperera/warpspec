//! Sharded safety checkpoints. Only the coordinator publishes a generation
//! and only one coordinator writes a namespace at a time

use super::blob::BlobStore;
use super::{Entry, Out, Sum, as_bytes_mut, canonical, fnv};
use color_eyre::eyre::{Result, ensure, eyre};
use serde_json::{Value, json};
use std::io::Read;
use std::sync::Arc;
use warpspec_store::distributed::Boundary;
use warpspec_store::executor::Executor;
use warpspec_store::fp::FpKey;
use warpspec_store::partition::{Partitioner, ShardId};
use warpspec_store::spill::{Checkpoints, FrontierStore, Put, Resume, Save, SpillTotals, VisitedStore};

const INDEX: &str = "shards.json";

/// Identifies the packed model, including its configuration and fingerprint policy
pub struct Snapshot<K: FpKey> {
    store: Arc<dyn BlobStore>,
    identity: String,
    width: usize,
    fingerprint: fn(&[u64]) -> K,
}

struct SegmentWriter {
    visited: Out,
    frontier: Out,
    width: usize,
    key_words: usize,
}

impl Save for SegmentWriter {
    fn sorted(&mut self, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
        ensure!(self.key_words == 1, "expected wide visited keys");
        f(&mut self.visited)
    }
    fn wide(&mut self, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
        ensure!(self.key_words == 2, "expected narrow visited keys");
        f(&mut self.visited)
    }
    fn frontier(&mut self, w: usize, f: &mut dyn FnMut(&mut dyn Put) -> Result<()>) -> Result<()> {
        ensure!(self.width == w, "frontier width mismatch");
        f(&mut self.frontier)
    }
}

struct Manifest {
    generation: u64,
    totals: SpillTotals,
    parts: Vec<(Entry, Entry)>,
}

impl<K: FpKey> Snapshot<K> {
    /// Binds a storage namespace to a model and its key function
    pub fn new(
        store: Arc<dyn BlobStore>,
        identity: String,
        width: usize,
        fingerprint: fn(&[u64]) -> K,
    ) -> Result<Self> {
        ensure!(!identity.is_empty() && (1..=512).contains(&width), "invalid checkpoint model");
        Ok(Self { store, identity, width, fingerprint })
    }

    fn manifest(&self) -> Result<Option<Manifest>> {
        let Some(reader) = self.store.get(INDEX)? else { return Ok(None) };
        let mut m: Value = serde_json::from_reader(reader)?;
        let checksum = m.as_object_mut().and_then(|o| o.remove("checksum")).and_then(|v| v.as_u64());
        ensure!(checksum == Some(fnv(canonical(&m).as_bytes())), "corrupt shard manifest");
        ensure!(
            m["format"] == "warpspec-shards-1"
                && m["identity"] == self.identity
                && m["width"] == self.width
                && m["bits"] == K::BITS
                && m["order"] == cfg!(target_endian = "little"),
            "incompatible shard checkpoint"
        );
        let parse = || -> Option<Manifest> {
            let t = &m["totals"];
            let totals = SpillTotals {
                init: t["init"].as_u64()?,
                gen_all: t["gen_all"].as_u64()?,
                gen_in: t["gen_in"].as_u64()?,
                distinct: t["distinct"].as_u64()?,
                depth: t["depth"].as_u64()?,
                widest: t["widest"].as_u64()?,
            };
            let parts = m["parts"]
                .as_array()?
                .iter()
                .map(|p| Some((Entry::parse(&p[0])?, Entry::parse(&p[1])?)))
                .collect::<Option<Vec<_>>>()?;
            Some(Manifest { generation: m["generation"].as_u64()?, totals, parts })
        };
        let parsed = parse().ok_or_else(|| eyre!("malformed shard manifest"))?;
        ensure!(!parsed.parts.is_empty(), "missing checkpoint parts");
        for (i, (keys, frontier)) in parsed.parts.iter().enumerate() {
            ensure!(
                keys.name == format!("visited-{i}.bin")
                    && frontier.name == format!("frontier-{i}.bin")
                    && keys.words.is_multiple_of(K::WORDS as u64)
                    && frontier.words.is_multiple_of(self.width as u64),
                "invalid checkpoint part {i}"
            );
        }
        Ok(Some(parsed))
    }

    /// Streams each rank's immutable boundary concurrently, then publishes and prunes
    pub fn save<V: VisitedStore<K> + Sync, F: FrontierStore<V> + Sync>(
        &self,
        totals: SpillTotals,
        parts: &[(&V, &F)],
        exec: &impl Executor,
    ) -> Result<()> {
        let upload = self.prepare(u32::try_from(parts.len())?)?;
        let receipts = exec
            .par_chunks(parts.iter().copied().enumerate().collect(), |(i, (v, f))| upload.write_part(i as u32, v, f))
            .into_iter()
            .collect::<Result<Vec<_>>>()?;
        upload.commit(totals, receipts)
    }

    /// Opens the same unpublished generation on each rank before writing starts
    pub fn prepare(&self, shards: u32) -> Result<Upload<'_, K>> {
        ensure!(shards > 0, "cannot checkpoint zero shards");
        let old = self.manifest()?.map(|m| m.generation);
        let generation = old.unwrap_or(0).checked_add(1).ok_or_else(|| eyre!("checkpoint generation overflow"))?;
        Ok(Upload { snapshot: self, old, generation, shards })
    }

    /// Opens one target rank, independently of the number of parts saved
    pub fn recover<P: Partitioner<K> + 'static>(&self, partition: P, rank: ShardId) -> Result<Recovery<K, P>> {
        ensure!(rank < partition.shards(), "invalid recovery rank");
        Ok(Recovery {
            store: self.store.clone(),
            manifest: self.manifest()?.ok_or_else(|| eyre!("missing shard manifest"))?,
            width: self.width,
            fingerprint: self.fingerprint,
            partition,
            rank,
        })
    }
}

/// A generation with one writer per shard and a single publishing coordinator
pub struct Upload<'a, K: FpKey> {
    snapshot: &'a Snapshot<K>,
    old: Option<u64>,
    generation: u64,
    shards: u32,
}

impl<K: FpKey> Upload<'_, K> {
    /// Streams one shard and returns its small receipt for the coordinator
    pub fn write_part<V: VisitedStore<K>, F: FrontierStore<V>>(
        &self,
        i: ShardId,
        visited: &V,
        frontier: &F,
    ) -> Result<Vec<u8>> {
        ensure!(i < self.shards, "invalid checkpoint shard");
        let generation = self.generation;
        let open = |name: String| -> Result<Out> {
            let mut out = Out::open(&*self.snapshot.store, format!("parts-{generation}/{name}"))?;
            out.name = name;
            Ok(out)
        };
        let mut writer = SegmentWriter {
            visited: open(format!("visited-{i}.bin"))?,
            frontier: open(format!("frontier-{i}.bin"))?,
            width: self.snapshot.width,
            key_words: K::WORDS,
        };
        visited.save(&mut writer)?;
        frontier.save(&mut writer)?;
        let keys = writer.visited.finish()?;
        let states = writer.frontier.finish()?;
        ensure!(
            states.words
                == frontier
                    .states()
                    .checked_mul(self.snapshot.width as u64)
                    .ok_or_else(|| eyre!("frontier length overflow"))?
                && keys.words.is_multiple_of(K::WORDS as u64),
            "partial checkpoint segment"
        );

        Ok(serde_json::to_vec(&json!([
            generation,
            self.shards,
            i,
            self.snapshot.identity,
            K::BITS,
            self.snapshot.width,
            keys.to_json(),
            states.to_json()
        ]))?)
    }

    /// Publishes only after receiving one completed upload per rank in rank order
    pub fn commit(self, totals: SpillTotals, receipts: Vec<Vec<u8>>) -> Result<()> {
        let Self { snapshot, old, generation, shards } = self;
        ensure!(receipts.len() == shards as usize, "incomplete checkpoint");
        let mut entries = Vec::new();
        let mut count = 0u64;
        for (i, bytes) in receipts.into_iter().enumerate() {
            let v: Value = serde_json::from_slice(&bytes)?;
            ensure!(
                v[0] == generation
                    && v[1] == shards
                    && v[2] == i
                    && v[3] == snapshot.identity
                    && v[4] == K::BITS
                    && v[5] == snapshot.width,
                "mismatched checkpoint receipt"
            );
            let keys = Entry::parse(&v[6]).ok_or_else(|| eyre!("invalid visited receipt"))?;
            let states = Entry::parse(&v[7]).ok_or_else(|| eyre!("invalid frontier receipt"))?;
            ensure!(
                keys.name == format!("visited-{i}.bin")
                    && states.name == format!("frontier-{i}.bin")
                    && keys.words.is_multiple_of(K::WORDS as u64)
                    && states.words.is_multiple_of(snapshot.width as u64),
                "invalid checkpoint receipt"
            );
            count =
                count.checked_add(keys.words / K::WORDS as u64).ok_or_else(|| eyre!("checkpoint length overflow"))?;
            entries.push(json!([keys.to_json(), states.to_json()]));
        }
        // unmerged runs may contain copies of the same visited key
        ensure!(count >= totals.distinct, "incomplete visited checkpoint");
        let mut m = json!({"format":"warpspec-shards-1","identity":snapshot.identity,"width":snapshot.width,"bits":K::BITS,"order":cfg!(target_endian="little"),"generation":generation,"parts":entries,
        "totals":{"init":totals.init,"gen_all":totals.gen_all,"gen_in":totals.gen_in,"distinct":totals.distinct,"depth":totals.depth,"widest":totals.widest}});
        m["checksum"] = json!(fnv(canonical(&m).as_bytes()));
        snapshot.store.commit_manifest(INDEX, &serde_json::to_vec(&m)?)?;
        if let Some(old) = old {
            // the manifest is already durable, stale files cannot undo that commit
            if let Err(e) = snapshot.store.delete_prefix(&format!("parts-{old}")) {
                eprintln!("could not prune checkpoint parts-{old}: {e:#}");
            }
        }
        Ok(())
    }
}

/// A streaming resume source for distributed storage or a local spill search
pub struct Recovery<K: FpKey, P> {
    store: Arc<dyn BlobStore>,
    manifest: Manifest,
    width: usize,
    fingerprint: fn(&[u64]) -> K,
    partition: P,
    rank: ShardId,
}

impl<K: FpKey, P: Partitioner<K>> Recovery<K, P> {
    /// Restores the local portion of a boundary into an empty visited store
    pub fn restore<V: VisitedStore<K>, F: FrontierStore<V>>(
        &self,
        store: &mut V,
        chunk: usize,
        exec: &impl Executor,
    ) -> Result<Boundary<F>> {
        ensure!(chunk > 0, "empty frontier chunk");
        store.restore(self, 1 << 16, exec)?;
        let mut frontier = F::empty(self.width, chunk);
        self.read_frontier(self.width, &mut |words| frontier.push(store, words))?;
        frontier.seal(store)?;
        Ok(Boundary { totals: self.totals(), width: self.width()?, frontier })
    }

    /// Transfers a single-owner recovery to the local spill search
    pub fn local(self) -> Result<impl Checkpoints>
    where
        P: 'static,
    {
        ensure!(self.partition.shards() == 1, "local recovery requires a single owner");
        Ok(LocalResume(Some(Box::new(self))))
    }

    /// Global next level size, counted once across source parts
    pub fn width(&self) -> Result<u64> {
        self.manifest.parts.iter().try_fold(0u64, |n, (_, f)| {
            n.checked_add(f.words / self.width as u64).ok_or_else(|| eyre!("frontier count overflow"))
        })
    }

    fn read(&self, e: &Entry, w: usize, key: fn(&[u64]) -> K, f: &mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let mut input = self.store.open(&format!("parts-{}/{}", self.manifest.generation, e.name))?;
        let mut left = e.words;
        let mut sum = Sum::new();
        let mut buf = vec![0u64; (1 << 16) / w * w];
        while left > 0 {
            let n = left.min(buf.len() as u64) as usize;
            input.read_exact(as_bytes_mut(&mut buf[..n]))?;
            sum.add(&buf[..n]);
            let mut end = 0;
            for i in (0..n).step_by(w) {
                let owner = self.partition.owner(key(&buf[i..i + w]));
                ensure!(owner < self.partition.shards(), "invalid recovery owner");
                if owner == self.rank {
                    buf.copy_within(i..i + w, end);
                    end += w;
                }
            }
            if end != 0 {
                f(&buf[..end])?;
            }
            left -= n as u64;
        }
        ensure!(sum.0 == e.sum && input.read(&mut [0])? == 0, "corrupt checkpoint part {}", e.name);
        Ok(())
    }
}

impl<K: FpKey, P: Partitioner<K>> Resume for Recovery<K, P> {
    fn key_words(&self) -> usize {
        K::WORDS
    }
    fn totals(&self) -> SpillTotals {
        self.manifest.totals
    }
    fn segments(&self) -> Vec<Option<u64>> {
        vec![None; self.manifest.parts.len()]
    }
    fn read_keys(&self, i: usize, _threads: usize, f: &mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()> {
        self.read(&self.manifest.parts[i].0, K::WORDS, K::get, f)
    }
    fn read_frontier(&self, w: usize, f: &mut dyn FnMut(&[u64]) -> Result<()>) -> Result<()> {
        ensure!(self.width == w, "frontier state width mismatch");
        for (_, frontier) in &self.manifest.parts {
            self.read(frontier, w, self.fingerprint, f)?;
        }
        Ok(())
    }
}

struct LocalResume(Option<Box<dyn Resume>>);

impl Checkpoints for LocalResume {
    fn take_resume(&mut self) -> Option<Box<dyn Resume>> {
        self.0.take()
    }
    fn boundary(&mut self, _: &SpillTotals, _: &mut dyn FnMut(&mut dyn Save) -> Result<()>) -> Result<bool> {
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checkpoint::blob::Local;
    use std::fs;
    use warpspec_store::cset::Geo;
    use warpspec_store::executor::Threads;
    use warpspec_store::partition::Buckets;
    use warpspec_store::spill::{
        self, Config, Counts, Engine, Expanded, Faults, Frontier, Misses, SeedChecks, Shape, Store,
    };

    fn fp(s: &[u64]) -> u64 {
        s[0].wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    struct Cycle;
    impl Engine for Cycle {
        fn chunk(&self) -> usize {
            1
        }
        fn geo(&self) -> Geo {
            Geo::new(16)
        }
        fn end_level(&mut self) -> Result<()> {
            Ok(())
        }
        fn insert(&mut self, _: &[u64], _: &[u64]) -> Result<u64> {
            unreachable!("all keys are already visited")
        }
        fn flush_hot(&mut self, _: u64, _: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
            Ok(())
        }
        fn expand(&mut self, states: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
            assert!(!seed);
            let next = states[0] % 4 + 1;
            out.fps.push(fp(&[next]));
            out.words.push(next);
            Ok(Expanded::Done(Counts { gen_all: 1, gen_in: 1, ..Default::default() }))
        }
    }

    #[test]
    fn overlapping_runs_keep_one_visited_set() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("warpspec-overlap-{}", std::process::id()));
        let cfg = Config { dir: dir.clone(), ram: 0 };
        let exec = Threads(1);
        let snapshot = Snapshot::new(Arc::new(Local(dir.clone())), "overlap".into(), 1, fp)?;
        let mut visited = Store::new(&cfg, 1)?;
        visited.add_run(vec![1, 2, 3])?;
        visited.add_run(vec![2])?;
        let frontier = Frontier::new(1, 1);
        let totals = SpillTotals { distinct: 3, init: 3, gen_all: 3, gen_in: 3, ..Default::default() };
        snapshot.save(totals, &[(&visited, &frontier)], &exec)?;
        assert_eq!(snapshot.manifest()?.unwrap().parts[0].0.words, 4);
        // a missing stale directory does not invalidate a new commit
        fs::remove_dir_all(dir.join("parts-1"))?;
        snapshot.save(totals, &[(&visited, &frontier)], &exec)?;
        let source = snapshot.recover(Buckets::weighted(&[1], 0)?, 0)?;
        let mut restored = Store::new(&cfg, 1)?;
        let boundary: Boundary<Frontier> = source.restore(&mut restored, 1, &exec)?;
        assert_eq!(boundary.totals.distinct, 3);
        assert_eq!(restored.filter_batch(&[1, 2, 3, 4], &exec)?, [true, true, true, false]);
        drop((visited, restored));
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn repartition_and_prune() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("warpspec-shards-{}", std::process::id()));
        let cfg = Config { dir: dir.clone(), ram: 0 };
        let exec = Threads(3);
        let snapshot = Snapshot::new(Arc::new(Local(dir.clone())), "cycle".into(), 1, fp)?;
        assert!(snapshot.manifest()?.is_none());
        let mut parts = Vec::new();
        for i in 1..=4 {
            let mut visited = Store::new(&cfg, 1)?;
            visited.add_run(vec![fp(&[i])])?;
            let mut frontier = Frontier::new(1, 1);
            FrontierStore::push(&mut frontier, &mut visited, &[i])?;
            FrontierStore::seal(&mut frontier, &mut visited)?;
            parts.push((visited, frontier));
        }
        let totals = SpillTotals { distinct: 4, init: 4, gen_all: 4, gen_in: 4, ..Default::default() };
        let refs: Vec<_> = parts.iter().map(|(v, f)| (v, f)).collect();
        snapshot.save(totals, &refs, &exec)?;
        assert!(dir.join("parts-1/visited-2.bin").exists());
        let upload = snapshot.prepare(4)?;
        let partial = upload.write_part(0, refs[0].0, refs[0].1)?;
        assert_eq!(upload.commit(totals, vec![partial]).unwrap_err().to_string(), "incomplete checkpoint");
        assert_eq!(snapshot.manifest()?.unwrap().generation, 1);
        snapshot.save(totals, &refs, &exec)?;
        assert!(!dir.join("parts-1").exists());
        for m in [3, 1] {
            let mut all = Vec::new();
            for rank in 0..m {
                let source = snapshot.recover(Buckets::weighted(&vec![1; m as usize], 3)?, rank)?;
                assert_eq!(source.totals(), totals);
                assert_eq!(source.width()?, 4);
                let mut visited = Store::new(&cfg, 1)?;
                let mut boundary: Boundary<Frontier> = source.restore(&mut visited, 1, &exec)?;
                assert_eq!(boundary.width, 4);
                while let Some(c) = boundary.frontier.take_chunk(&mut visited)? {
                    for s in <Frontier as FrontierStore<Store>>::decode(c)? {
                        let k = fp(&[s]);
                        assert_eq!(source.partition.owner(k), rank);
                        assert_eq!(visited.filter_batch(&[k], &exec)?, [true]);
                        all.push(s);
                    }
                }
            }
            all.sort_unstable();
            assert_eq!(all, [1, 2, 3, 4]);
        }
        let mut local = snapshot.recover(Buckets::weighted(&[1], 0)?, 0)?.local()?;
        let shape = Shape {
            w: 1,
            init: &[],
            init_generated: 0,
            check: &|_, _| Ok(()),
            table_full: 8,
            orbits: false,
            init_faults: Faults::default(),
            seed_checks: SeedChecks::Checked,
        };
        let (done, _, paused) = spill::search(&mut Cycle, &shape, &cfg, 2, false, Some(&mut local))?;
        assert!(!paused);
        assert_eq!(done, SpillTotals { init: 4, distinct: 4, gen_all: 8, gen_in: 8, depth: 1, widest: 4 });
        fs::write(dir.join("parts-2/visited-1.bin"), [0; 8])?;
        let input = snapshot.recover(Buckets::weighted(&[1], 0)?, 0)?;
        assert!(input.read_keys(1, 1, &mut |_| Ok(())).unwrap_err().to_string().contains("corrupt"));
        drop(parts);
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
