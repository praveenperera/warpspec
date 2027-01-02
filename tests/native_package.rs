//! A real spec compiled for the CPU, searched in-process by the Cranelift JIT through the host's
//! model ABI, whose claim the reference machine then verifies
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

use std::ffi::c_void;
use std::fs;
use std::num::NonZeroU64;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};

use pipeline::Fixture;
use runner::jit::{JitError, JitRun, Refusal};
use runner::native::{Admitted, Checks, NativeError};
use settled::{Settled, p_kept, p_pruned, ring_passes};
use warpspec_abi::wire::claim::{self, Request, Search, SearchExit, WalkRequest};
use warpspec_gen::pipeline::{
    self as compiler, CompileRequest, CompileTarget, CompiledPackage, EffectGrant, ProbePlatform,
};
use warpspec_host::Registers;
use warpspec_host::generated::ModelCode;
use warpspec_host::model_abi::{
    ABI_VERSION, EmitState, EmitSuccessor, EmitTraced, Extras, MAX_WORDS, ModelAbiMeta,
    ModelVTable, StrRef, U32Slice, ValueVisitor, WidthRefusal,
};
use warpspec_host::rt;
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
                Default::default(),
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

/// A model checking `words`-word states named `name`, with deadlock checking and no liveness
fn checks(name: &str, words: usize) -> Checks<'_> {
    Checks {
        name,
        words,
        deadlock: true,
        liveness: false,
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
            refuse_draws: false,
            keep_behaviors: false,
        }),
        Search::Generate(WalkRequest {
            seed: 1,
            depth: std::num::NonZeroU64::MIN,
            workers: std::num::NonZeroU32::MIN,
            requested: NonZeroU64::new(2).unwrap(),
            selected_walk: Some(5),
            actions: 1,
            refuse_draws: false,
            keep_behaviors: false,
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

/// Dummy ABI callbacks for testing `Admitted` admission and `claim_alone` cleanup paths
struct FakeVTable {
    vt: ModelVTable,
    _meta: Rc<ModelAbiMeta>,
    _vars: Rc<[StrRef]>,
}

impl FakeVTable {
    fn new(
        words: usize,
        init: unsafe extern "C" fn(*mut c_void, EmitState, *mut c_void) -> u32,
        successors: unsafe extern "C" fn(
            *mut c_void,
            *const u64,
            EmitSuccessor,
            *mut c_void,
        ) -> u32,
        ctx: *mut c_void,
    ) -> Self {
        static NAME: &[u8] = b"Fake";
        static VAR: &[u8] = b"x";
        let empty_str = StrRef {
            ptr: std::ptr::null(),
            len: 0,
        };
        let empty_u32s = U32Slice {
            ptr: std::ptr::null(),
            len: 0,
        };
        let vars: Rc<[StrRef]> = Rc::from([StrRef {
            ptr: VAR.as_ptr(),
            len: VAR.len(),
        }]);
        let meta = Rc::new(ModelAbiMeta {
            name: StrRef {
                ptr: NAME.as_ptr(),
                len: NAME.len(),
            },
            words,
            init_generated: 1,
            check_deadlock: true,
            has_symmetry: false,
            has_view: false,
            var_names: Rc::as_ptr(&vars).cast::<StrRef>(),
            n_vars: vars.len(),
            slot_names: std::ptr::null(),
            n_slots: 0,
            invariant_names: std::ptr::null(),
            n_invariants: 0,
            liveness: std::ptr::null(),
        });
        let meta_ptr = Rc::as_ptr(&meta);
        let vt = ModelVTable {
            abi_version: ABI_VERSION,
            meta: meta_ptr,
            ctx,
            init: Some(init),
            successors: Some(successors),
            traced_successors: Some(noop_traced),
            invariants_hold: Some(always_hold),
            decode_var: Some(noop_decode),
            fingerprint: None,
            canonicalize: None,
            live_state: None,
            live_step: None,
            overflow_slot: None,
            runtime: std::ptr::null(),
            pruned: std::ptr::null(),
            invariant_failed: None,
            intern: std::ptr::null(),
            overflow_fault: None,
            action_fault: None,
            init_error: empty_str,
            successors_batch: None,
            overflow_site: None,
            live_tableau: None,
            init_at: empty_u32s,
            live_solutions: std::ptr::null(),
            decode_overflow_var: None,
            overflow_next: None,
            init_constraint_error: empty_str,
            live_safety_sinks: empty_u32s,
            fingerprint_hi: None,
            tlc_action_ids: empty_u32s,
            traced_ordered: None,
        };
        Self {
            vt,
            _meta: meta,
            _vars: vars,
        }
    }
}

unsafe extern "C" fn always_hold(_ctx: *mut c_void, _s: *const u64) -> u32 {
    0
}

unsafe extern "C" fn noop_traced(
    _ctx: *mut c_void,
    _s: *const u64,
    _emit: EmitTraced,
    _user: *mut c_void,
) -> u32 {
    0
}

unsafe extern "C" fn noop_decode(
    _ctx: *mut c_void,
    _s: *const u64,
    _var: usize,
    _v: *const ValueVisitor,
    _user: *mut c_void,
) -> u32 {
    0
}

unsafe extern "C" fn noop_succ(
    _ctx: *mut c_void,
    _s: *const u64,
    _emit: EmitSuccessor,
    _user: *mut c_void,
) -> u32 {
    0
}

unsafe extern "C" fn mark_called_init(
    ctx: *mut c_void,
    _emit: EmitState,
    _user: *mut c_void,
) -> u32 {
    // SAFETY: `ctx` points to an `AtomicBool` in the test
    unsafe { &*ctx.cast::<AtomicBool>() }.store(true, Ordering::SeqCst);
    0
}

unsafe extern "C" fn dirty_error_init(
    _ctx: *mut c_void,
    _emit: EmitState,
    _user: *mut c_void,
) -> u32 {
    rt::reg_set(true, 1, 0, 7, 42);
    1
}

unsafe extern "C" fn dirty_emit_init(_ctx: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
    rt::reg_set(true, 1, 0, 9, 99);
    let state = [0u64];
    // SAFETY: `emit` is the host's init callback for 1-word states
    unsafe { emit(user, state.as_ptr()) };
    0
}

unsafe extern "C" fn zero_fingerprint(_ctx: *mut c_void, _s: *const u64) -> u64 {
    // 0 is reserved by the model ABI and triggers a host-side `model_abi::fault` panic
    0
}

#[test]
fn admitted_refuses_wrong_width_and_model_name() {
    let fake = FakeVTable::new(1, mark_called_init, noop_succ, std::ptr::null_mut());
    for bad_words in [0, MAX_WORDS + 1] {
        let res = unsafe {
            Admitted::new(
                &fake.vt,
                checks("Fake", bad_words),
                ModelCode::Library(0),
                Extras::default(),
                &request("Fake", 1),
            )
        };
        assert_eq!(
            res.err(),
            Some(Refusal::Width(WidthRefusal { words: bad_words }))
        );
    }
    let wrong_model = unsafe {
        Admitted::new(
            &fake.vt,
            checks("Fake", 1),
            ModelCode::Library(0),
            Extras::default(),
            &request("Other", 1),
        )
    };
    assert_eq!(
        wrong_model.err(),
        Some(Refusal::Model {
            request: "Other".into(),
            model: "Fake".into(),
        })
    );
}

#[test]
fn claim_alone_checks_width_before_callbacks_and_cleans_up_after_errors_and_panics() {
    // 1. A table whose metadata disagrees with the admitted width is refused before `init` runs
    let init_called = AtomicBool::new(false);
    let wrong_width = FakeVTable::new(
        2,
        mark_called_init,
        noop_succ,
        std::ptr::from_ref(&init_called).cast_mut().cast(),
    );
    let admitted = unsafe {
        Admitted::new(
            &wrong_width.vt,
            checks("Fake", 1),
            ModelCode::Library(0),
            Extras::default(),
            &request("Fake", 1),
        )
    }
    .unwrap();
    assert_eq!(
        host_error(admitted.search()),
        "the table's states are 2 words, not the 1 its run was admitted for"
    );
    assert!(
        !init_called.load(Ordering::SeqCst),
        "init ran despite mismatched table width"
    );

    // 2. An init error after mutating registers still resets the runtime via `Installed::drop`
    let failing = FakeVTable::new(1, dirty_error_init, noop_succ, std::ptr::null_mut());
    let admitted = unsafe {
        Admitted::new(
            &failing.vt,
            checks("Fake", 1),
            ModelCode::Library(0),
            Extras::default(),
            &request("Fake", 1),
        )
    }
    .unwrap();
    assert_eq!(host_error(admitted.search()), "init failed with status 1");
    assert!(rt::snapshot().is_empty());

    // 3. A host panic inside `claim_alone` is caught, resets the runtime, and leaves the
    //    session lock usable by a subsequent real JIT run
    let mut panicking = FakeVTable::new(1, dirty_emit_init, noop_succ, std::ptr::null_mut());
    panicking.vt.fingerprint = Some(zero_fingerprint);
    let admitted = unsafe {
        Admitted::new(
            &panicking.vt,
            checks("Fake", 1),
            ModelCode::Library(0),
            Extras::default(),
            &request("Fake", 1),
        )
    }
    .unwrap();
    assert_eq!(
        host_error(admitted.search()),
        "the model stopped the host: model library Fake: fingerprint returned 0, which the model ABI reserves"
    );
    assert!(rt::snapshot().is_empty());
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
