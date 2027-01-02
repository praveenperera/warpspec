//! A session over a model table frees the model however it ends, and what `Spec::init` handed
//! out stays readable for as long as its reader holds it

use std::num::NonZeroUsize;
use std::sync::{Arc, Weak};

use warpspec_abi::wire::claim::{BfsExit, Search, SearchExit};

use super::*;
use crate::compiled::{CompiledCode, DynamicSpec};
use crate::generated::ClaimSearch;

type DieHard = generated::trace_diehard::Params;
type Driver = DynamicSpec<1>;

/// TLC's distinct states, generated states and depth for DieHard without invariants
const DIEHARD: (u64, u64, u64) = (16, 97, 8);

/// Reads the initial states a session handed out, whenever it is called
type Kept = Box<dyn Fn() -> Vec<Vec<u64>>>;

fn words<St: AsRef<[u64]>>(states: &[St]) -> Vec<Vec<u64>> {
    states.iter().map(|s| s.as_ref().to_vec()).collect()
}

/// The initial states of the installed model, which every read finds at one address
fn keep() -> Kept {
    let (first, again) = (Driver::init(), Driver::init());
    assert!(std::ptr::eq(first.as_ptr(), again.as_ptr()), "one list for each width");
    Box::new(move || words(&first))
}

/// Runs `run` in a session over `table`, and says whether the session freed the model
fn session<F: WithModel<Out: generated::Answer>>(table: *const ModelVTable, run: F) -> (std::thread::Result<Result<F::Out>>, bool) {
    let mut held: Option<Weak<dyn CompiledCode>> = None;
    let open = || {
        let model = opened(table)?;
        held = Some(Arc::downgrade(&model.code));
        Ok(model)
    };
    let out = catch_unwind(AssertUnwindSafe(|| run_alone(open, Properties::Checked, run)));
    (out, held.is_none_or(|code| code.strong_count() == 0))
}

fn storage() -> crate::Storage {
    crate::Storage { workers: Some(NonZeroUsize::MIN), ..Default::default() }
}

/// Searches, then hands out the initial states beside the counts
struct Searched<'a>(ClaimSearch<'a>);

impl WithModel for Searched<'_> {
    type Out = Result<((u64, u64, u64), Kept)>;

    fn run<P: Spec>(self) -> Self::Out {
        let kept = keep();
        let exit = self.0.run::<P>()?;
        let SearchExit::Bfs(BfsExit::Finished { totals, .. }) = exit.claim().outcome() else { panic!("{:?}", exit.claim().outcome()) };
        Ok(((totals.distinct, totals.generated, totals.diameter), kept))
    }
}

/// Searches, holding the initial states in `0` meanwhile
struct Interrupted<'a>(&'a mut Option<Kept>, ClaimSearch<'a>);

impl WithModel for Interrupted<'_> {
    type Out = Result<crate::HostExit>;

    fn run<P: Spec>(self) -> Self::Out {
        *self.0 = Some(keep());
        self.1.run::<P>()
    }
}

struct Unreached;

impl WithModel for Unreached {
    type Out = Result<()>;

    fn run<P: Spec>(self) -> Self::Out {
        panic!("a refused table was searched")
    }
}

#[test]
fn a_session_searches_a_table_and_frees_it() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let request = crate::search::test_support::request::<DieHard>(Search::Bfs);
    let storage = storage();
    let table = edited::<DieHard>(|v, _| v.invariants_hold = Some(holds));
    let (out, freed) = session(table, Searched(ClaimSearch { model: DieHard::meta().name, request: &request, storage: &storage }));
    let (counts, kept) = out.expect("no panic").and_then(|r| r).expect("a claim");
    assert_eq!(counts, DIEHARD);
    assert!(freed, "the model outlived its session");
    assert_eq!(kept(), words(&DieHard::init()));
}

#[test]
fn a_session_that_panics_frees_its_table() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let request = crate::search::test_support::request::<DieHard>(Search::Bfs);
    let storage = storage();
    let table = edited::<DieHard>(|v, _| {
        v.traced_ordered = None;
        v.successors = Some(failing_successors);
    });
    let mut kept = None;
    let (out, freed) = session(table, Interrupted(&mut kept, ClaimSearch { model: DieHard::meta().name, request: &request, storage: &storage }));
    assert!(out.is_err(), "a failed successors callback must stop the runner");
    assert!(freed, "the model outlived its session");
    assert_eq!(kept.expect("the search started")(), words(&DieHard::init()));
}

#[test]
fn a_refused_table_is_never_searched() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let unknown = edited::<DieHard>(|v, _| v.abi_version = ABI_VERSION + 1);
    // Init pruned a state, and the table does not say that it checks pruned states
    let unchecked = edited::<DieHard>(|v, m| {
        v.pruned = std::ptr::null();
        m.init_generated = 2;
    });
    for table in [unknown, unchecked] {
        let (out, freed) = session(table, Unreached);
        let stop = out.expect("no search").expect_err("a refusal").downcast::<HostStop>().expect("a typed refusal");
        assert_eq!(stop.reason, StopReason::Unsupported);
        assert!(freed, "the model outlived its session");
    }
}
