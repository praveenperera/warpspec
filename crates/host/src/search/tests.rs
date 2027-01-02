//! A search answers the same whatever its workers, its table and the sizes of its spans

use std::collections::{HashSet, VecDeque};
use std::num::NonZeroUsize;
use std::path::PathBuf;

use warpspec_abi::wire::claim::{BfsExit, Encoding, ExecutionId, Request, Search, SearchExit, StartupId};

use super::{Discoveries, InitEvidence, Properties, Sizes, run_sized};
use crate::generated::{BuildOutcome, GenSink, Models, OrderedWalk, Registry, Spec, WithModel};
use crate::{BucketCount, Memory, ResolvedStorage, Storage, StorageTable as Table};

/// Models of over a hundred thousand states, which a debug build takes too long over
const LARGE: &[&str] = &["ewd998", "german", "kvs_", "lm_", "pc_", "live_ewd998", "live_aba"];

const THREADS: [usize; 3] = [1, 2, 8];

/// One row a span, a claims table of two slots, and spans of the usual size where every row
/// goes through the workers
const HOSTILE: [Sizes; 3] = [
    Sizes { claims: 1 << 10, successors: 1, small: 0 },
    Sizes { claims: 2, successors: 1 << 10, small: 0 },
    Sizes { claims: 1 << 12, successors: 1 << 11, small: 0 },
];

fn small() -> impl Iterator<Item = &'static str> {
    Models::NAMES.iter().copied().filter(|name| !LARGE.iter().any(|large| name.starts_with(large)))
}

/// The answer to a request, with what the search discovered and in what order
#[derive(Debug, PartialEq)]
struct Answer {
    exit: Result<SearchExit, String>,
    states: Vec<Vec<u64>>,
}

struct Ask<'a> {
    search: Search,
    deadlock: bool,
    storage: &'a ResolvedStorage,
    sizes: Option<Sizes>,
}

impl WithModel for Ask<'_> {
    type Out = Answer;

    fn run<P: Spec>(self) -> Answer {
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: P::meta().name.to_owned().try_into().unwrap(),
            words: (P::words() as u64).try_into().unwrap(),
            deadlock: self.deadlock,
            liveness: P::meta().live.checks_temporal(),
            seen_states: true,
            search: self.search,
        };
        let mut seen = Discoveries::<P>::new(self.storage).unwrap();
        let exit = run_sized(&mut seen, &request, self.storage, Properties::Checked, InitEvidence::Strict, self.sizes).map_err(|e| e.to_string());
        // an internal stop carries no answer, so intermediate frontier states before the stop are not compared
        let states = if matches!(exit, Ok(SearchExit::Stopped(_))) { Vec::new() } else { seen.into_words().unwrap() };
        Answer { exit, states }
    }
}

fn ask(name: &str, search: Search, deadlock: bool, storage: &ResolvedStorage, sizes: Option<Sizes>) -> Answer {
    Models::with(name, Ask { search, deadlock, storage, sizes }).unwrap()
}

#[test]
fn compiled_claims_distinguish_unmeasured_walks_from_serial_bfs() {
    use std::num::{NonZeroU32, NonZeroU64};

    use crate::generated::{ClaimSearch, trace_diehard::Params};
    use warpspec_abi::wire::claim::{Dispatch, WalkEnd, WalkRequest};

    let _runtime = crate::rt::test_support::runtime_alone();
    let storage = Storage::default().resolve().unwrap();
    let run = |search| {
        let model = Params::meta().name;
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: model.to_owned().try_into().unwrap(),
            words: (Params::words() as u64).try_into().unwrap(),
            deadlock: false,
            liveness: false,
            seen_states: false,
            search,
        };
        ClaimSearch { model, request: &request, storage: &storage }.run::<Params>().unwrap()
    };
    let walk = run(Search::Simulate(WalkRequest {
        seed: 1,
        depth: NonZeroU64::MIN,
        workers: NonZeroU32::MIN,
        requested: NonZeroU64::MIN,
        selected_walk: None,
        actions: 6,
        refuse_draws: false,
        keep_behaviors: false,
    }));
    let SearchExit::Simulate(result) = walk.claim().outcome() else { panic!("{:?}", walk.claim().outcome()) };
    assert_eq!(result.end, WalkEnd::Completed);
    assert_eq!(result.stats.completed_walks, 1);
    assert_eq!(walk.claim().dispatch(), None);

    let bfs = run(Search::Bfs);
    assert!(matches!(bfs.claim().outcome(), SearchExit::Bfs(_)));
    assert_eq!(bfs.claim().dispatch(), Some(Dispatch::Serial));
}

/// Every table a search keeps, by name. The one that spills goes to `dir` from its first state
fn tables(dir: &std::path::Path) -> Vec<(&'static str, Storage)> {
    let compact = |n: u64| Table::Compact(BucketCount::try_from(n).unwrap());
    let spill = |ram| Memory::Spill { dir: PathBuf::from(dir), ram: Some(ram) };
    let one = |table, memory| Storage { table, memory, ..Default::default() };
    vec![
        ("automatic", one(Table::Automatic, Memory::Automatic)),
        ("exact", one(Table::Exact, Memory::Automatic)),
        ("wide", one(Table::Wide, Memory::Automatic)),
        ("compact", one(compact(1 << 14), Memory::Automatic)),
        ("spilled", one(Table::Exact, spill(0))),
        ("wide and spilled", one(Table::Wide, spill(0))),
        ("spilled as it fills", one(compact(16), spill(4096))),
    ]
}

/// The index, the states and the lineage log each make a directory where the run's files go, when
/// they outgrow their shares and not before
#[test]
fn each_store_makes_its_files_where_the_run_s_go() {
    use super::frontier::Discovered;
    use super::lineage::Lineage;
    use super::visited::{Numbering, Visited};
    use crate::generated::trace_hanoi::Params;

    let _runtime = crate::rt::test_support::runtime_alone();
    let root = std::env::temp_dir().join(format!("warpspec-store-files-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let ram = 256 << 10;
    let cache = root.join("cache");
    let cases = [
        (Memory::AutoRam(ram), cache.join("v1/spill")),
        (Memory::Spill { dir: root.join("user"), ram: Some(ram) }, root.join("user")),
    ];
    for (memory, dir) in cases {
        let storage = Storage { table: Table::Exact, memory, cache: Some(cache.clone()), ..Default::default() }.resolve().unwrap();
        let made = || std::fs::read_dir(&dir).map_or(0, |found| found.count());

        let mut index = Visited::new::<Params>(&storage, Numbering::KeysAlone).unwrap();
        let mut states = Discovered::<Params>::new(storage.state_spill().as_ref()).unwrap();
        let mut log = Lineage::new(storage.lineage_spill().as_ref()).unwrap();
        for id in 0..8 {
            index.admit::<Params>(id, &[id]).unwrap();
            states.push(&Params::load(&[id])).unwrap();
            log.push_root(id, id as u32).unwrap();
        }
        assert_eq!(made(), 0, "{}: nothing outgrew its share", dir.display());

        for id in 8..6000 {
            index.admit::<Params>(id, &[id]).unwrap();
        }
        index.move_to_files().unwrap();
        assert_eq!(made(), 1, "{}: the index", dir.display());
        for id in 8..40_000 {
            states.push(&Params::load(&[id])).unwrap();
        }
        assert_eq!(made(), 2, "{}: the states", dir.display());
        for parent in 0..400_000 {
            log.push(parent, 0).unwrap();
        }
        assert_eq!(made(), 3, "{}: the log", dir.display());

        drop((index, states, log));
        assert_eq!(made(), 0, "{}: left behind", dir.display());
    }
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn every_model_answers_the_same_on_any_workers_table_and_span() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let dir = std::env::temp_dir().join(format!("warpspec-search-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut finished, mut failed, mut refused) = (0, 0, 0);
    for name in small() {
        for deadlock in [false, true] {
            let want = ask(name, Search::Bfs, deadlock, &Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap(), None);
            match &want.exit {
                Ok(SearchExit::Bfs(BfsExit::Finished { .. })) => finished += 1,
                Ok(SearchExit::Stopped(_)) => refused += 1,
                Ok(_) => failed += 1,
                Err(e) => panic!("{name}: {e}"),
            }
            for (table, storage) in tables(&dir) {
                // a debug build takes too long to walk a larger graph under every combination
                let small = want.states.len() <= 1_000;
                for &threads in if small { &THREADS[..] } else { &THREADS[2..] } {
                    let storage = Storage { workers: NonZeroUsize::new(threads), ..storage.clone() }.resolve().unwrap();
                    for sizes in HOSTILE[if small { 0 } else { 2 }..].iter().copied().map(Some).chain([None]) {
                        let got = ask(name, Search::Bfs, deadlock, &storage, sizes);
                        assert!(got == want, "{name}, deadlock {deadlock}, {table}, {threads} workers, {sizes:?}: {:?} is not {:?}", got.exit, want.exit);
                    }
                }
            }
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
    // neither kind of answer may drop out of the test unseen
    assert!(finished > 10 && failed > 20, "{finished} finished, {failed} failed, {refused} refused");
}

/// What expanding a state made, in the order it was made
struct Made<St> {
    kept: Vec<St>,
    /// Codes of the pruned successors whose checks fail
    pruned: Vec<u32>,
    generated: u64,
}

impl<St> Made<St> {
    fn none() -> Self {
        Self { kept: Vec::new(), pruned: Vec::new(), generated: 0 }
    }
}

impl<St: Copy> GenSink<St> for Made<St> {
    fn generated(&mut self) {
        self.generated += 1;
    }

    fn emit(&mut self, s: &St) {
        self.kept.push(*s);
    }

    fn overflow(&mut self) {}

    fn pruned(&mut self, code: u32) {
        self.pruned.push(code);
    }
}

/// Compares a model's search with its ordered walk over some of its states, giving how many
/// successors were made again at once, or None for a model with no ordered walk
struct SameOrder;

impl WithModel for SameOrder {
    type Out = Option<u64>;

    fn run<P: Spec>(self) -> Option<u64> {
        const LIMIT: usize = 500;
        let name = P::meta().name;
        let mut queue: VecDeque<P::St> = P::init().iter().take(LIMIT).copied().collect();
        let words = |s: &P::St| s.as_ref().to_vec();
        let mut visited: HashSet<Vec<u64>> = queue.iter().map(words).collect();
        let mut repeats = 0;
        while let Some(s) = queue.pop_front() {
            let mut searched = Made::none();
            P::successors(&s, false, &mut searched);
            let mut walked = Made::none();
            let mut failed = false;
            let end = P::ordered_builds(&s, &mut |b| {
                let copies = b.copies as usize;
                repeats += u64::from(b.copies) - 1;
                walked.generated += u64::from(b.copies);
                match b.outcome {
                    BuildOutcome::Kept => walked.kept.extend(std::iter::repeat_n(*b.state, copies)),
                    BuildOutcome::Intermediate | BuildOutcome::Pruned { code: 0 } => {}
                    BuildOutcome::Pruned { code } => walked.pruned.extend(std::iter::repeat_n(code, copies)),
                    BuildOutcome::Failed { .. } | BuildOutcome::Fork => failed = true,
                }
                false
            });
            let made = match end {
                OrderedWalk::Walked(made) => made,
                OrderedWalk::Missing => return None,
                OrderedWalk::Malformed => panic!("{name}: a malformed walk"),
            };
            let [in_walk, in_search] = [&walked, &searched].map(|made| made.kept.iter().map(words).collect::<Vec<_>>());
            assert_eq!(in_walk, in_search, "{name}: kept successors of {:x?}", s.as_ref());
            assert_eq!(walked.pruned, searched.pruned, "{name}: failed checks of pruned successors");
            if !failed {
                // a model with no walk of its own counts a plain pruned successor and names none
                assert!(walked.generated <= made.into(), "{name}: built");
                assert_eq!(u64::from(made), searched.generated, "{name}: generated");
            }
            for t in searched.kept {
                if visited.len() < LIMIT && visited.insert(words(&t)) {
                    queue.push_back(t);
                }
            }
        }
        Some(repeats)
    }
}

/// The parallel search counts a discovery's place by the successors the search makes and
/// confirms it by the ordered walk's, so both must make them in one order
#[test]
fn a_search_and_the_ordered_walk_make_successors_in_one_order() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let repeats: Vec<u64> = Models::NAMES.iter().filter_map(|name| Models::with(name, SameOrder).unwrap()).collect();
    assert!(repeats.len() > 40, "{} models have an ordered walk", repeats.len());
    assert!(repeats.iter().any(|&n| n > 0), "no model makes a successor twice at once");
}
