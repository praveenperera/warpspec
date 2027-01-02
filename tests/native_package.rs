//! A real spec compiled for the CPU, searched in-process by the host's drivers over the
//! Cranelift JIT's code, whose claim the reference machine then verifies
//!
//! Each run goes startup → `pipeline::compile` (`CompileTarget::Cpu`) → the JIT runner →
//! `ReadyRun::bind_packed_claim` → `ReadyRun::accept_claim`. The expected verdicts, counts and
//! traces are TLC's. The host's claim search takes each build's evidence from the model's ordered
//! trace walk, and the claim's states are packed in the package's layout, which the reference
//! machine reads back through it. A package or request the runner was not admitted for is refused
//! with a typed reason before any code runs

#[path = "support/pipeline.rs"]
mod pipeline;
#[path = "support/settled.rs"]
mod settled;
// the tests reach only some of the runners' items
#[allow(dead_code)]
#[path = "../src/runner.rs"]
mod runner;

use std::fs;
use std::num::NonZeroU64;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use color_eyre::eyre::eyre;
use pipeline::Fixture;
use runner::jit::{JitError, JitRun, Refusal};
use runner::native::{Admitted, NativeError};
use settled::{Settled, p_kept, p_pruned, ring_passes};
use warpspec_abi::MAX_WORDS;
use warpspec_abi::wire::claim::{self, Request, Search, SearchExit, WalkRequest};
use warpspec_gen::pipeline::{
    self as compiler, CompileRequest, CompileTarget, CompiledPackage, EffectGrant, ProbePlatform,
};
use warpspec_host::Registers;
use warpspec_host::compiled::{
    CompiledCode, Entry, FingerprintFn, InitOrder, ModelArena, ModelFacts, PrunedFacts,
    SuccessorChunk, ValueWriter, WidthRefusal,
};
use warpspec_host::generated::{
    BuildOutcome, InitStop, NextOverflow, OrderedBuild, OrderedWalk, OverflowAction,
};
use warpspec_interp::{
    CompiledRegisters, CompiledSeenStates, Limits, RunConfig, StartupOutcome, Stop, Verdict,
    startup,
};

const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));

/// A three-state ring: TLC generates 4 states, 3 distinct, to depth 3 under `Inv`, fails
/// `Moved` on the initial `x = 0`, and fails `P`'s `[](x < 2)` at `x = 2`, kept or, under
/// `CONSTRAINT Keep` or `ACTION_CONSTRAINT Step`, pruned
const CUT: &str = "---- MODULE Cut ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 3
Moved == x > 0
P == [](x < 2)
Keep == x < 2
Step == x' < 2
====
";

/// Four initial states, of which TLC fails `Small` at the third, `y = 2`
const PICK: &str = "---- MODULE Pick ----
EXTENDS Naturals
VARIABLE y
Init == y \\in 0..3
Next == y' = y
Small == y < 2
====
";

/// Two variables over a three-step chain: TLC generates 4 states, 4 distinct, to depth 4 and
/// fails `Inv` at the fourth
const TWO: &str = "---- MODULE Two ----
EXTENDS Integers
VARIABLES x, b
Init == x = -1 /\\ b = FALSE
Next == x < 3 /\\ x' = x + 1 /\\ b' = ~b
Inv == x < 2
====
";

/// Why a search through the JIT runner gave no verified answer
#[derive(Debug, PartialEq)]
enum Unsettled {
    /// The runner refused the request before any model code ran
    Refused(Refusal),
    /// The host's search stopped with a typed reason, giving no part of an answer
    Stopped(claim::Stop),
}

fn write(
    dir: &tempfile::TempDir,
    name: &str,
    tla: &str,
    cfg: &str,
) -> (std::path::PathBuf, std::path::PathBuf) {
    let spec = dir.path().join(format!("{name}.tla"));
    let config = spec.with_extension("cfg");
    fs::write(&spec, tla).unwrap();
    fs::write(&config, cfg).unwrap();
    (spec, config)
}

/// Run startup, compile for the CPU, search with the JIT runner and settle the claim
fn settle(name: &str, tla: &str, cfg: &str) -> Result<Settled, Unsettled> {
    let dir = tempfile::tempdir().unwrap();
    let (spec, config) = write(&dir, name, tla, cfg);
    startup(
        &spec,
        &config,
        RunConfig::recorded(Default::default(), Limits::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("{name}: expected a search")
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap.compiler_input(CPU).unwrap();
            let package = compiler::compile(&input, Default::default()).unwrap();
            let bound = ready.bind_input(&input).unwrap();

            let request = ready.packed_request(&bound, &package)?;
            let exit = match JitRun::new(&package, &request)
                .and_then(|run| run.search_with(&Default::default()))
            {
                Ok(exit) => exit,
                Err(JitError::Refused(refusal)) => return Ok(Err(Unsettled::Refused(refusal))),
                Err(e) => panic!("{name}: {e}"),
            };
            let (claim, registers, _seen) = exit.into_parts();
            if let SearchExit::Stopped(stop) = claim.outcome() {
                assert_eq!(registers, Registers::Unavailable {});
                return Ok(Err(Unsettled::Stopped(stop.reason.clone())));
            }
            assert_eq!(registers, Registers::Unchanged {});
            let exit = ready.bind_packed_claim(
                &bound,
                &package,
                claim,
                CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
            )?;
            let (searched, verified) = ready.accept_claim(exit)?;
            let report = searched.finish(verified)?.report;
            Ok(Ok(Settled::of(&report)))
        },
    )
    .unwrap_or_else(|e: Stop| panic!("{name}: {e:?}"))
}

fn package(name: &str, tla: &str, cfg: &str, request: CompileRequest) -> CompiledPackage {
    Fixture::load(name, tla, cfg)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .compile(request, Default::default())
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn request(model: &str, words: u64) -> Request {
    Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: model.to_owned().try_into().unwrap(),
        words: NonZeroU64::new(words).unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    }
}

/// TLC exits 12 on the two-variable chain with `Inv` violated at `x = 2`: 4 generated, 4
/// distinct, trace x = -1, 0, 1, 2
fn two_violated() -> Settled {
    Settled {
        verdict: Verdict::Violated {
            invariant: "Inv".into(),
        },
        counts: (4, 4, 4),
        trace: Some(vec![-1, 0, 1, 2]),
    }
}

/// TLC exits 12 with `Moved` violated by the initial state `x = 0`
fn moved() -> Settled {
    Settled {
        verdict: Verdict::Violated {
            invariant: "Moved".into(),
        },
        counts: (1, 1, 0),
        trace: Some(vec![0]),
    }
}

/// TLC exits 12 with `Small` violated by the initial state `y = 2`, the third it computes
fn small() -> Settled {
    Settled {
        verdict: Verdict::Violated {
            invariant: "Small".into(),
        },
        counts: (3, 3, 0),
        trace: Some(vec![2]),
    }
}

#[test]
fn an_initial_violation_settles_with_tlc_trace() {
    assert_eq!(
        settle("Cut", CUT, "INIT Init\nNEXT Next\nINVARIANT Moved\n"),
        Ok(moved())
    );
    assert_eq!(
        settle("Pick", PICK, "INIT Init\nNEXT Next\nINVARIANT Small\n"),
        Ok(small())
    );
}

/// TLC passes `Inv` (4 generated, 3 distinct, depth 3), fails `P` at the kept `x = 2` (3, 3,
/// trace 0, 1, 2) and at the pruned `x = 2` (3, 2, trace 0, 1, 2); the host's search takes each
/// build from the ordered walk, and the reference machine verifies the claim whole
#[test]
fn expanded_states_settle_through_the_ordered_walk() {
    for (extra, expected) in [
        ("INVARIANT Inv", ring_passes()),
        ("PROPERTY P", p_kept()),
        ("PROPERTY P\nCONSTRAINT Keep", p_pruned()),
        ("PROPERTY P\nACTION_CONSTRAINT Step", p_pruned()),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\n{extra}\n");
        assert_eq!(settle("Cut", CUT, &cfg), Ok(expected), "{extra}");
    }
}

/// Two variables packed in one word settle through the package's layout, which the claim's
/// states are read back through
#[test]
fn packed_states_settle_through_the_layout() {
    let two = package("Two", TWO, "INIT Init\nNEXT Next\nINVARIANT Inv\n", CPU);
    assert_eq!(two.lir().unwrap().meta.words, 1);
    assert_eq!(
        settle("Two", TWO, "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
        Ok(two_violated())
    );
}

/// One process runs one installed model at a time; each run sees only its own model and a
/// clean checker runtime, whatever the run before it settled, refused or stopped
#[test]
fn sequential_runs_are_isolated() {
    for _ in 0..2 {
        assert_eq!(
            settle("Cut", CUT, "INIT Init\nNEXT Next\nINVARIANT Moved\n"),
            Ok(moved())
        );
        assert_eq!(
            settle("Two", TWO, "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
            Ok(two_violated())
        );
        assert_eq!(
            settle(
                "Cut",
                CUT,
                "INIT Init\nNEXT Next\nPROPERTY P\nCONSTRAINT Keep\n"
            ),
            Ok(p_pruned())
        );
        assert_eq!(
            settle("Pick", PICK, "INIT Init\nNEXT Next\nINVARIANT Small\n"),
            Ok(small())
        );
    }
}

#[test]
fn a_request_for_another_width_is_refused() {
    let two = package("Two", TWO, "INIT Init\nNEXT Next\nINVARIANT Inv\n", CPU);
    let words = two.lir().unwrap().meta.words;
    match JitRun::new(&two, &request("Two", words + 1)) {
        Err(JitError::Refused(Refusal::Words { request, model })) => {
            assert_eq!((request, model as u64), (words + 1, words));
        }
        other => panic!("expected a width refusal, got {:?}", other.err()),
    }
}

#[test]
fn probes_and_other_targets_are_refused() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let probe = package("Cut", CUT, cfg, CompileRequest::probe(ProbePlatform::Cpu));
    assert!(matches!(
        JitRun::new(&probe, &request("Cut", 1)),
        Err(JitError::Probe)
    ));
    let gpu = package("Cut", CUT, cfg, CompileRequest::verdict(CompileTarget::Gpu));
    assert!(matches!(
        JitRun::new(&gpu, &request("Cut", 1)),
        Err(JitError::Target(CompileTarget::Gpu))
    ));
}

#[test]
fn mismatched_request_checks_and_search_modes_are_refused_before_compile() {
    let cut = package("Cut", CUT, "INIT Init\nNEXT Next\nINVARIANT Inv\n", CPU);
    let base = request("Cut", 1);

    let mut deadlock = base.clone();
    deadlock.deadlock = !deadlock.deadlock;
    assert!(matches!(
        JitRun::new(&cut, &deadlock),
        Err(JitError::Refused(Refusal::Request("deadlock checking")))
    ));

    let mut live = base.clone();
    live.liveness = true;
    assert!(matches!(
        JitRun::new(&cut, &live),
        Err(JitError::Refused(Refusal::Request("liveness checking")))
    ));

    let mut dfid_small = base.clone();
    dfid_small.search = Search::Dfid {
        bound: NonZeroU64::new(1).unwrap(),
        max_set_size: NonZeroU64::new(1_000_000).unwrap(),
    };
    assert!(matches!(
        JitRun::new(&cut, &dfid_small),
        Err(JitError::Refused(Refusal::Request("depth-limited search")))
    ));

    for bad_walk in [
        Search::Simulate(WalkRequest {
            seed: 1,
            depth: std::num::NonZeroU64::MIN,
            workers: std::num::NonZeroU32::MIN,
            requested: NonZeroU64::new(2).unwrap(),
            selected_walk: Some(2),
            actions: 1,
        }),
        Search::Generate(WalkRequest {
            seed: 1,
            depth: std::num::NonZeroU64::MIN,
            workers: std::num::NonZeroU32::MIN,
            requested: NonZeroU64::new(2).unwrap(),
            selected_walk: Some(5),
            actions: 1,
        }),
    ] {
        let mut walk = base.clone();
        walk.search = bad_walk;
        assert!(matches!(
            JitRun::new(&cut, &walk),
            Err(JitError::Refused(Refusal::Request("walk selection")))
        ));
    }
}

/// A model of one state, `x = 0`, that steps to itself, whose search reaches its code only
/// through what each test gives it
struct Fake {
    fingerprint: FingerprintFn,
    expanded: AtomicBool,
}

impl Fake {
    fn new(fingerprint: FingerprintFn) -> Arc<Self> {
        Arc::new(Self {
            fingerprint,
            expanded: AtomicBool::new(false),
        })
    }

    fn facts() -> ModelFacts {
        ModelFacts {
            name: "Fake".into(),
            words: 1,
            check_deadlock: true,
            symmetry: false,
            view: false,
            init: vec![0],
            init_generated: 1,
            init_order: InitOrder::Placed(Vec::new()),
            init_stop: None,
            unkeyed_init: Vec::new(),
            var_names: vec!["x".into()],
            slot_names: vec!["Next".into()],
            actions: Some(vec![0]),
            traces_copies: true,
            invariant_names: Vec::new(),
            inv_one_code: false,
            dense_key_bits: 0,
            pruned: PrunedFacts::NotNeeded,
            runtime: None,
            liveness: None,
        }
    }
}

// SAFETY: the entry functions read nothing through their pointers
unsafe impl CompiledCode for Fake {
    fn entry(&self) -> Entry {
        Entry {
            invariants_hold: always_hold,
            invariant_failed: None,
            fingerprint: self.fingerprint,
            fingerprint_hi: None,
            liveness: None,
        }
    }

    fn successors(&self, s: &[u64], deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
        self.expanded.store(true, Ordering::SeqCst);
        deliver(SuccessorChunk::Kept(s));
    }

    fn traced_successors(
        &self,
        s: &[u64],
        visit: &mut dyn FnMut(u32, &[u64]),
    ) -> color_eyre::Result<()> {
        visit(0, s);
        Ok(())
    }

    fn ordered_builds(
        &self,
        s: &[u64],
        visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool,
    ) -> OrderedWalk {
        visit(OrderedBuild {
            slot: 0,
            copies: 1,
            cursor: &[],
            outcome: BuildOutcome::Kept,
            state: s,
        });
        OrderedWalk::Walked(1)
    }

    fn traced_pruned(
        &self,
        _: &[u64],
        _: &mut dyn FnMut(u32, u32, &[u64]),
    ) -> color_eyre::Result<()> {
        Ok(())
    }

    fn first_failure(&self, _: &[u64], _: bool) -> color_eyre::Result<OverflowAction> {
        unreachable!("every build is kept")
    }

    fn first_next_failure(&self, _: &[u64]) -> color_eyre::Result<NextOverflow> {
        Ok(NextOverflow::None)
    }

    fn decode_var(&self, s: &[u64], _: usize, out: &mut ValueWriter) -> color_eyre::Result<()> {
        out.int(s[0] as i64);
        Ok(())
    }

    fn decode_pruned_var(
        &self,
        _: &[u64],
        _: u32,
        _: &[u64],
        _: usize,
        _: &mut ValueWriter,
    ) -> color_eyre::Result<()> {
        Err(eyre!("nothing is pruned"))
    }

    fn decode_init_pruned_var(
        &self,
        _: usize,
        _: usize,
        _: &mut ValueWriter,
    ) -> color_eyre::Result<()> {
        Err(eyre!("nothing is pruned"))
    }

    fn decode_failed_var(
        &self,
        _: &[u64],
        _: usize,
        _: &mut ValueWriter,
    ) -> color_eyre::Result<()> {
        Err(eyre!("no build fails"))
    }

    fn arena(&self) -> Option<&dyn ModelArena> {
        None
    }

    fn start_runtime(&self) {}
}

unsafe extern "C" fn always_hold(_: *const u64) -> u32 {
    0
}

unsafe extern "C" fn one_fingerprint(_: *const u64) -> u64 {
    1
}

/// 0, which marks an empty slot of the visited set and so stops the host with a panic
unsafe extern "C" fn zero_fingerprint(_: *const u64) -> u64 {
    0
}

fn admit(facts: ModelFacts, code: Arc<Fake>, request: &Request) -> Result<Admitted, Refusal> {
    Admitted::new(Arc::new(facts), code, false, request)
}

#[test]
fn admitted_refuses_wrong_width_and_model_name() {
    for bad_words in [0, MAX_WORDS + 1] {
        let facts = ModelFacts {
            words: bad_words,
            ..Fake::facts()
        };
        assert_eq!(
            admit(facts, Fake::new(one_fingerprint), &request("Fake", 1)).err(),
            Some(Refusal::Width(WidthRefusal { words: bad_words }))
        );
    }
    assert_eq!(
        admit(
            Fake::facts(),
            Fake::new(one_fingerprint),
            &request("Other", 1)
        )
        .err(),
        Some(Refusal::Model {
            request: "Other".into(),
            model: "Fake".into(),
        })
    );
}

#[test]
fn claim_alone_refuses_contradictory_facts_before_the_code_runs() {
    let stop = |change: fn(&mut ModelFacts)| {
        let code = Fake::new(one_fingerprint);
        let mut facts = Fake::facts();
        change(&mut facts);
        let why = host_error(
            admit(facts, Arc::clone(&code), &request("Fake", 1))
                .unwrap()
                .search(),
        );
        assert!(!code.expanded.load(Ordering::SeqCst), "{why}");
        why
    };
    assert_eq!(
        stop(|f| f.actions = Some(Vec::new())),
        "0 TLC actions for 1 slots"
    );
    assert_eq!(
        stop(|f| f.init_order = InitOrder::Placed(vec![0, 1])),
        "2 places in Init's order for 1 initial states"
    );
    assert_eq!(
        stop(|f| f.init_stop = Some(InitStop::View)),
        "an error evaluating the VIEW of an initial state, for a model without a VIEW"
    );
    assert_eq!(
        stop(|f| f.pruned = PrunedFacts::Checked {
            init_codes: vec![0]
        }),
        "a failure of a pruned initial state has an unknown code"
    );
}

#[test]
fn claim_alone_runs_the_model_and_cleans_up_after_a_panic() {
    let code = Fake::new(one_fingerprint);
    let exit = admit(Fake::facts(), Arc::clone(&code), &request("Fake", 1))
        .unwrap()
        .search()
        .unwrap();
    assert!(code.expanded.load(Ordering::SeqCst));
    assert!(
        matches!(exit.claim().outcome(), SearchExit::Bfs(_)),
        "{:?}",
        exit.claim().outcome()
    );

    // a host panic is caught and leaves the session lock usable by a real run
    let panicking = admit(
        Fake::facts(),
        Fake::new(zero_fingerprint),
        &request("Fake", 1),
    )
    .unwrap();
    assert_eq!(
        host_error(panicking.search()),
        "the model stopped the host: compiled model Fake: fingerprint returned 0, which marks an empty slot"
    );
    assert_eq!(
        settle("Cut", CUT, "INIT Init\nNEXT Next\nINVARIANT Moved\n"),
        Ok(moved())
    );
}

/// The full text of the host's error, failing on anything but a host stop
fn host_error<T: std::fmt::Debug>(result: Result<T, NativeError>) -> String {
    match result {
        Err(NativeError::Host(e)) => format!("{e:#}"),
        other => panic!("expected a host error: {other:?}"),
    }
}
