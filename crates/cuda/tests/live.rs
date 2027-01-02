//! The CUDA liveness pass on the checked-in liveness models in model/gen, its PTX run on
//! warpspec-ptx's host simulator with no GPU: the host driver (`warpspec_cuda::live::run`)
//! against the CPU pass's verdicts (host/src/liveness.rs), as metal/tests/live.rs checks the
//! Metal pass, with the safety search's counts from `warpspec_lir::interp`. On a machine with
//! an NVIDIA GPU, the same models also run on device 0

#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};

use std::cell::RefCell;
use std::collections::HashSet;

use warpspec_cuda::live::{self, Arg, Device, LiveError, Options, Verdict};
use warpspec_cuda::search::Totals;
use warpspec_cuda::{Model, ModelMeta};
use warpspec_lir::Dialect;
use warpspec_lir::admission::Admitted;
use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::Int;
use warpspec_lir::meta::{AtomError, AtomPhase, InitCutoff, InitItem, Liveness};
use warpspec_ptx::Target;
use warpspec_ptx::host::{Machine, Program};

/// A buffer of the simulator's memory
#[derive(Clone, Copy)]
struct Buf {
    a: u64,
    words: u64,
}

/// The simulated GPU: threads one after another over memory that checks every access
struct Sim<'p>(RefCell<Machine<'p>>);

// SAFETY: every buffer is simulator memory of the words asked for, which the simulator checks
// each access against, and the kernels are the liveness module the program was written as
unsafe impl Device for Sim<'_> {
    type Buf = Buf;

    fn name(&self) -> String {
        "simulator".into()
    }

    fn free_bytes(&self) -> Result<u64, LiveError> {
        Ok(1 << 34)
    }

    fn alloc(&self, words: u64) -> Result<Buf, LiveError> {
        // fresh simulator memory is zeroed, which the driver must not count on
        let a = self.0.borrow_mut().buffer(words);
        self.0
            .borrow_mut()
            .write_words(a, &vec![0xa5a5_a5a5_a5a5_a5a5; words as usize]);
        Ok(Buf { a, words })
    }

    fn zero(&self, b: &mut Buf) -> Result<(), LiveError> {
        self.0.borrow_mut().zero(b.a, b.words);
        Ok(())
    }

    fn upload(&self, b: &mut Buf, at: u64, data: &[u64]) -> Result<(), LiveError> {
        assert!(at + data.len() as u64 <= b.words, "an upload past a buffer");
        self.0.borrow_mut().write_words(b.a + 8 * at, data);
        Ok(())
    }

    fn download(&self, b: &Buf, at: u64, n: u64) -> Result<Vec<u64>, LiveError> {
        assert!(at + n <= b.words, "a download past a buffer");
        Ok(self.0.borrow().words(b.a + 8 * at, n))
    }

    unsafe fn launch(&self, name: &str, args: &[Arg<'_, Buf>], n: u64) -> Result<(), LiveError> {
        let params: Vec<u64> = args
            .iter()
            .map(|a| match a {
                Arg::U64(v) => *v,
                Arg::Buf(b) => b.a,
            })
            .collect();
        self.0
            .borrow_mut()
            .launch(name, &params, n)
            .map_err(|e| LiveError::Failed(format!("{name}: {e:?}")))
    }
}

use warpspec_lir::ir::Module;
use warpspec_lir::{GpuModule, VerdictReady};

fn verdict(name: &str) -> warpspec_lir::VerifiedModule {
    macro_rules! input {
        (ptx $spec:literal) => {
            input!("../../ptx/fixtures/", $spec, $spec)
        };
        ($spec:literal) => {
            input!($spec, $spec)
        };
        ($spec:literal, $cfg:literal) => {
            input!("../../../specs/regress/", $spec, $cfg)
        };
        ($dir:literal, $spec:literal, $cfg:literal) => {
            pipeline::Fixture::load(
                $spec,
                include_str!(concat!($dir, $spec, ".tla")),
                include_str!(concat!($dir, $cfg, ".cfg")),
            )
        };
    }
    let fixture = match name {
        "live_stayslow" => input!("LiveCounter", "LiveCounterStaysLow"),
        "live_loop" => input!("LiveLoop"),
        "live_anglestutter" => input!("LiveReview", "LiveReviewAngleStutter"),
        "live_weak" => input!("LiveStrong", "LiveWeak"),
        "live_unfair" => input!("LiveCounter", "LiveCounterUnfair"),
        "live_eachdone" => input!("LiveTerm", "LiveTermEachDone"),
        "live_strong" => input!("LiveStrong"),
        "live_idle" => input!("LiveIdle"),
        "live_counter" => input!("LiveCounter"),
        "live_counter_action" => input!("LiveCounter", "LiveCounterAction"),
        "live_counter_init" => input!("LiveCounter", "LiveCounterInit"),
        "live_term" => input!("LiveTerm"),
        "live_review_enabled" => input!("LiveReview", "LiveReviewEnabled"),
        "live_review_mixed" => input!("LiveReview", "LiveReviewMixed"),
        "live_action_order" => input!("LiveActionOrder"),
        "live_pure_order" => input!("LivePureOrder"),
        "live_init_order" => input!("LiveInitOrder"),
        "live_init_replay" => input!("LiveInitReplay"),
        "live_strong_only" => input!("LiveStrong", "LiveStrongOnly"),
        "init_prop_then_inv" => input!(ptx "InitPropThenInv"),
        "init_prop_later_error" => input!(ptx "InitPropLaterError"),
        "init_prop_order" => input!(ptx "InitPropOrder"),
        "live_square_order" => input!("LiveSquareOrder"),
        "live_source_atom" => input!("LiveSourceAtom"),
        "prop_order" => input!(ptx "PropOrder"),
        "unseen_atom_error" => input!(ptx "UnseenAtomError"),
        "kept_prop_error" => input!(ptx "KeptPropError"),
        "prop_counts" => input!(ptx "PropCounts"),
        "prop_pruned" => input!(ptx "PropPruned"),
        "init_order_live" => input!(ptx "InitOrderLive"),
        "init_inv_error" => input!(ptx "InitInvError"),
        "temporal_before_safety" => input!(ptx "TemporalBeforeSafety"),
        "gpu_hidden_atom" => input!(ptx "GpuHiddenAtom"),
        _ => panic!("unknown liveness model: {name}"),
    }
    .unwrap_or_else(|e| panic!("{name}: {e}"));
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let package = fixture
        .compile(request, Default::default())
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    package.lir().expect("verdict module").clone()
}

/// A checked-in fixture as the CUDA backend takes it
fn source(name: &str) -> GpuModule<VerdictReady> {
    GpuModule::try_from(verdict(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn lowered(name: &str, src: &GpuModule<VerdictReady>) -> Model {
    let runnable = warpspec_lir::lower_module(src.clone().into_verified(), name, Dialect::Cuda)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .into_runnable();
    assert!(
        matches!(runnable.meta().liveness, Some(Liveness::Lowered(_))),
        "{name}: {:?}",
        runnable.meta().liveness
    );
    Model::from_runnable(&runnable).unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn state(s: &[u64]) -> Value {
    Value::Array(
        s.iter()
            .map(|&w| Value::Int(Int::U64, i128::from(w)))
            .collect(),
    )
}

/// The successors `successors` emits, and whether computing one failed, as a division by zero
/// in an action does
#[derive(Default)]
struct Rec {
    generated: u64,
    emitted: Vec<Vec<u64>>,
    overflowed: bool,
}

impl interp::Sink for Rec {
    fn generated(&mut self) {
        self.generated += 1;
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }

    fn emit(&mut self, s: Value) {
        let Value::Array(ws) = s else {
            panic!("a state: {s:?}")
        };
        self.emitted.push(
            ws.iter()
                .map(|w| w.bits().expect("a word") as u64)
                .collect(),
        );
    }

    fn pruned(&mut self, _: u32) {
        unreachable!("the liveness fixtures check no pruned state")
    }
}

/// The safety search's counts, as the interpreter runs the model: TLC's totals, and the
/// steps Next generated past Init. It stops after a level where computing a successor failed,
/// as the safety search stops on the spec
fn safety(meta: &ModelMeta, src: &Module) -> (Totals, u64) {
    let it = Interp::new(src).expect("an interpreter");
    let w = meta.words;
    let mut seen = HashSet::new();
    let mut level: Vec<Vec<u64>> = meta
        .init
        .chunks(w)
        .filter(|s| seen.insert(s.to_vec()))
        .map(<[u64]>::to_vec)
        .collect();
    let mut tot = Totals {
        init: level.len() as u64,
        gen_all: meta.init_generated,
        gen_in: meta.init_states() as u64,
        ..Totals::default()
    };
    let mut edges = 0;
    while !level.is_empty() {
        tot.depth += 1;
        tot.widest = tot.widest.max(level.len() as u64);
        let mut next = Vec::new();
        let mut stopped = false;
        for s in &level {
            let mut rec = Rec::default();
            it.call("successors", &mut [state(s)], Some(&mut rec))
                .expect("successors");
            stopped |= rec.overflowed;
            tot.gen_all += rec.generated;
            tot.gen_in += rec.emitted.len() as u64;
            edges += rec.emitted.len() as u64;
            for t in rec.emitted {
                if seen.insert(t.clone()) {
                    next.push(t);
                }
            }
        }
        level = if stopped { Vec::new() } else { next };
    }
    tot.distinct = seen.len() as u64;
    (tot, edges)
}

/// The safety search, then the liveness pass sized by it on `dev`, checking deadlock as
/// requested
fn check_on_with<D: Device>(
    dev: &D,
    name: &str,
    model: &Model,
    src: &Module,
    deadlock: bool,
) -> live::Outcome {
    let (pre, edges) = safety(model.meta(), src);
    let opts = Options {
        states: pre.distinct,
        edges,
        deadlock,
        device: 0,
    };
    let out = live::run(dev, Admitted::check(model.meta()).unwrap(), &opts)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    eprintln!("{name}: {:?} {:?}", out.totals, out.verdict);
    // a run that reached the checks recorded what the safety search counted
    if matches!(out.verdict, Verdict::Holds | Verdict::Temporal { .. }) {
        assert_eq!(out.totals, pre, "{name}");
        assert_eq!(out.steps, edges, "{name}");
    }
    out
}

/// `name`'s liveness pass on the simulator
fn check(name: &str) -> live::Outcome {
    check_with(name, None)
}

/// `name`'s liveness pass on the simulator, checking deadlock as `deadlock` says, or as the
/// cfg says when it is None
fn check_with(name: &str, deadlock: Option<bool>) -> live::Outcome {
    let src = source(name);
    let model = lowered(name, &src);
    let m = src.clone();
    let prog = Program::live(&m, Target::new(89).expect("sm_89"))
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    let sim = Sim(RefCell::new(prog.machine()));
    let deadlock = deadlock.unwrap_or(model.meta().check_deadlock);
    check_on_with(&sim, name, &model, &src, deadlock)
}

/// The property a temporal verdict names, and its lasso's lengths
fn violated(out: &live::Outcome) -> (&str, u64, u64) {
    match &out.verdict {
        Verdict::Temporal {
            property, lasso, ..
        } => (property.as_str(), lasso.stem_steps(), lasso.cycle_steps()),
        v => panic!("not a liveness violation: {v:?}"),
    }
}

#[test]
fn live_models_fail_their_properties_as_on_the_cpu() {
    for (name, property) in [
        ("live_stayslow", "StaysLow"),
        ("live_loop", "BackHome"),
        ("live_anglestutter", "RepeatedAngle"),
        ("live_weak", "EventuallyHit"),
        ("live_unfair", "ReachesN"),
        ("live_eachdone", "EachDone"),
    ] {
        let out = check(name);
        let (p, _, cycle) = violated(&out);
        assert_eq!(p, property, "{name}");
        assert!(cycle >= 1, "{name}");
    }
}

/// Behaviors of an unfair counter stop anywhere and stutter forever: the only cycles are
/// stuttering steps, a cycle of one state
#[test]
fn a_stuttering_cycle_is_one_state() {
    let out = check("live_unfair");
    assert_eq!(violated(&out).2, 1);
}

/// Toggle flips x forever, disabling Hit every other step: weak fairness of Hit lets that
/// two-state cycle starve it, strong fairness does not
#[test]
fn strong_fairness_prunes_the_cycle_weak_fairness_keeps() {
    let weak = check("live_weak");
    let (property, _, cycle) = violated(&weak);
    assert_eq!((property, cycle), ("EventuallyHit", 2));
    let strong = check("live_strong");
    assert_eq!(strong.verdict, Verdict::Holds);
    assert_eq!(strong.totals.distinct, weak.totals.distinct);
}

/// Deadlock is the run's flag, not the cfg's constant compiled in: LiveTermEachDone's cfg
/// turns it off and its pass finds the liveness failure, which stutters in a terminal state,
/// and the same kernels with the flag on stop at that state first
#[test]
fn deadlock_is_a_run_time_flag() {
    assert!(
        !lowered("live_eachdone", &source("live_eachdone"))
            .meta()
            .check_deadlock
    );
    assert_eq!(
        violated(&check_with("live_idle", Some(false))).0,
        "ReachesTwo"
    );
    match check_with("live_eachdone", Some(true)).verdict {
        Verdict::Stopped(stop) => assert_ne!(stop.err & warpspec_cuda::search::ERR_DEADLOCK, 0),
        v => panic!("not a deadlock: {v:?}"),
    }
}

/// Every other checked-in liveness model reaches the verdict and counts the CPU pass gives it
/// (host/src/fair.rs `passes_agree_on_fixtures`), or, where TLC's verdict or counts depend on
/// the order a one-worker search meets the failures in, which the GPU keeps no order for,
/// hands the model to the CPU with the counts of the level where it stopped
#[test]
fn the_other_live_models_reach_the_cpu_verdicts() {
    let unordered = |why: &str| Verdict::Unordered(why.into());
    for (name, want, distinct, generated) in [
        ("live_counter", Verdict::Holds, 4, 5),
        // TLC counts the states only up to the first step that violates OnlyInc
        (
            "live_counter_action",
            unordered(
                "at depth 4 a step violates OnlyInc, and TLC counts the states only up to the first that does",
            ),
            4,
            5,
        ),
        (
            "live_counter_init",
            Verdict::InitialViolated {
                property: "line 22, col 15 to line 22, col 19 of module LiveCounter".into(),
                at: InitItem::Kept(0),
            },
            1,
            1,
        ),
        ("live_term", Verdict::Holds, 7, 10),
        ("live_review_enabled", Verdict::Holds, 2, 3),
        (
            "live_review_mixed",
            unordered(
                "at depth 1 a step violates NoStep, and TLC counts the states only up to the first that does",
            ),
            2,
            3,
        ),
        (
            "live_action_order",
            unordered("at depth 1 one step violates First and another violates Second"),
            3,
            3,
        ),
        // a step violates Prop and another divides by zero, which TLC meets first
        (
            "live_pure_order",
            unordered("at depth 1 one step violates Prop and another stops the search"),
            2,
            2,
        ),
        // x = 0 fails the PROPERTY's initial predicate NotZero before x = 1 fails the
        // invariant NotOne, which the seed's lowest invariant code alone would name, and TLC
        // stops there with one state generated
        (
            "live_init_order",
            Verdict::InitialViolated {
                property: "NotZero".into(),
                at: InitItem::Kept(0),
            },
            1,
            1,
        ),
        // Bad raises on x = 0 as TLC adds it to the liveness graph, then on x = 1 as TLC
        // computes Init again, which the CPU replays in Init's order, so the GPU hands it off
        (
            "live_init_replay",
            Verdict::AtomError(AtomError {
                atom: "Live: state predicate 0".into(),
                phase: AtomPhase::Initial,
            }),
            2,
            2,
        ),
    ] {
        let out = check(name);
        assert_eq!(out.verdict, want, "{name}");
        assert_eq!(
            (out.totals.distinct, out.totals.gen_all),
            (distinct, generated),
            "{name}"
        );
    }
    for (name, property) in [
        ("live_strong_only", "EventuallyHit"),
        ("live_idle", "ReachesTwo"),
    ] {
        assert_eq!(violated(&check(name)).0, property, "{name}");
    }
}

/// TLC checks each initial state's invariants and then its PROPERTY's state predicates before
/// the next state's, so it stops on the first initial state that fails either, in Init's
/// order. InitPropThenInv's `x = 0` fails `Early` and its later `x = 1` fails `Inv`, so TLC
/// reports `Early` (exit 13), not the invariant (exit 12). InitPropLaterError's `x = 0` makes
/// `P` false and its later `x = 1` raises an Assert in `P`, so TLC reports `P` false rather
/// than the error (exit 75)
#[test]
fn initial_properties_fail_in_init_order() {
    let early = live::Verdict::InitialViolated {
        property: "Early".into(),
        at: InitItem::Kept(0),
    };
    assert_eq!(check("init_prop_then_inv").verdict, early);
    let p = live::Verdict::InitialViolated {
        property: "P".into(),
        at: InitItem::Kept(0),
    };
    assert_eq!(check("init_prop_later_error").verdict, p);
    // on one initial state x = 0, earlier P is false and later Q raises Assert: cfg order wins
    assert_eq!(check("init_prop_order").verdict, p);
}

/// The same models on device 0, when this machine has an NVIDIA GPU and driver; the
/// simulator runs them everywhere else
#[test]
fn live_models_on_the_gpu() {
    let probe = warpspec_cuda::driver::Driver::load().and_then(|d| d.device(0));
    let dev = match probe {
        Ok(d) => d,
        Err(e) => {
            eprintln!("skipped: no CUDA device ({e})");
            return;
        }
    };
    let arch = dev.arch();
    drop(dev);
    for (name, want) in [
        ("live_stayslow", Some("StaysLow")),
        ("live_weak", Some("EventuallyHit")),
        ("live_unfair", Some("ReachesN")),
        ("live_eachdone", Some("EachDone")),
        ("live_strong", None),
    ] {
        let src = source(name);
        let model = lowered(name, &src);
        let k = live::compile_direct_live(&model, &arch, None)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let gpu = live::Cuda::open(Admitted::check(&k).unwrap(), 0)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let (pre, edges) = safety(model.meta(), &src);
        let opts = Options {
            states: pre.distinct,
            edges,
            deadlock: model.meta().check_deadlock,
            device: 0,
        };
        let out = gpu.run(&opts).unwrap_or_else(|e| panic!("{name}: {e}"));
        if matches!(out.verdict, Verdict::Holds | Verdict::Temporal { .. }) {
            assert_eq!(out.totals, pre, "{name}");
            assert_eq!(out.steps, edges, "{name}");
        }
        match want {
            Some(p) => assert_eq!(violated(&out).0, p, "{name}"),
            None => assert_eq!(out.verdict, Verdict::Holds, "{name}"),
        }
    }
}

/// The host walks the checks by the metadata's liveness tables and the kernels index by the
/// tables they were written from, so the cache keys the PTX by the metadata's tables and a
/// cached file must carry that key, and metadata whose tables are not the IR's is refused
#[test]
fn cached_liveness_kernels_match_the_metadata_tables() {
    let name = "live_weak";
    let src = source(name);
    let model = lowered(name, &src);
    let dir = tempfile::tempdir().expect("a cache directory");
    let cache = warpspec_cuda::CacheDir::root(dir.path());
    let fresh =
        live::compile_direct_live(&model, "sm_89", Some(&cache)).expect("the liveness kernels");
    assert!(!fresh.cached());
    assert!(
        fresh
            .ptx()
            .starts_with(&format!("// warpspec liveness tables {}\n", fresh.key())),
        "{}",
        &fresh.ptx()[..80]
    );
    let hit = live::compile_direct_live(&model, "sm_89", Some(&cache)).expect("a hit");
    assert!(hit.cached());
    assert_eq!((hit.key(), hit.ptx()), (fresh.key(), fresh.ptx()));

    // warpspec's own PTX under the key without the tables' line is written again
    let stamp_ptx = |key: &str, body: &str| {
        use sha2::{Digest, Sha256};

        let digest = Sha256::new()
            .chain_update(key)
            .chain_update(body.as_bytes())
            .finalize();
        format!(
            "{}{body}\n// warpspec-sha256 {digest:x}\n",
            warpspec_cuda::compile::PTX_CACHE_HEADER
        )
    };
    let file = dir.path().join(format!("{}.ptx", fresh.key()));
    let stamped = std::fs::read_to_string(&file).expect("the entry");
    assert_eq!(stamped, stamp_ptx(fresh.key(), fresh.ptx()));
    let body = fresh.ptx().split_once('\n').expect("the header line").1;
    let untabled = stamp_ptx(fresh.key(), body);
    std::fs::write(&file, &untabled).expect("overwrite the entry");
    let rewritten = live::compile_direct_live(&model, "sm_89", Some(&cache)).expect("a rewrite");
    assert!(!rewritten.cached() && rewritten.cache_written());
    assert_eq!(rewritten.ptx(), fresh.ptx());
    assert_eq!(std::fs::read_to_string(&file).expect("the entry"), stamped);

    // warpspec's own PTX missing its integrity stamp is also rewritten
    let unstamped = format!(
        "{}{}",
        warpspec_cuda::compile::PTX_CACHE_HEADER,
        fresh.ptx()
    );
    std::fs::write(&file, &unstamped).expect("drop integrity stamp");
    let restamped = live::compile_direct_live(&model, "sm_89", Some(&cache)).expect("restamp");
    assert!(!restamped.cached() && restamped.cache_written());
    assert_eq!(restamped.ptx(), fresh.ptx());
    assert_eq!(std::fs::read_to_string(&file).expect("the entry"), stamped);

    // PTX without warpspec's cache header, as another tool may leave, is never read or
    // replaced: the kernels compile in memory and the file stays
    std::fs::write(&file, body).expect("plant foreign PTX");
    let foreign = live::compile_direct_live(&model, "sm_89", Some(&cache)).expect("the kernels");
    assert!(!foreign.cached() && !foreign.cache_written());
    assert_eq!(foreign.ptx(), fresh.ptx());
    assert_eq!(std::fs::read_to_string(&file).expect("the entry"), body);
}

/// The driver reads one argument per parameter a kernel declares, so the counts the CUDA
/// device checks each launch against are the ones the PTX declares
#[test]
fn launch_parameter_counts_are_the_kernels() {
    for name in ["live_weak", "live_eachdone", "live_review_mixed"] {
        let src = source(name);
        let model = lowered(name, &src);
        let k = live::compile_direct_live(&model, "sm_89", None).expect("the kernels");
        let want = live::kernel_params(model.live_meta().expect("tables"));
        assert!(want.len() > 3, "{name}");
        for (kernel, params) in want {
            let decl = format!(".entry {kernel}(");
            let at = k
                .ptx()
                .find(&decl)
                .unwrap_or_else(|| panic!("{name}: no {kernel}"));
            let list = &k.ptx()[at + decl.len()..];
            let list = &list[..list.find(')').expect("the parameter list")];
            assert_eq!(list.matches(".param").count(), params, "{name} {kernel}");
        }
    }
}

/// `live_step` of `name` through the LIR interpreter, on the step `s -> t` Next generated:
/// its code and its atom bits
fn interp_step(name: &str, s: u64, t: u64) -> (Value, Vec<Value>) {
    let m = verdict(name).into_module();
    let warpspec_lir::ir::Liveness::Lowered(l) = &m.live else {
        panic!("{name}: no lowered liveness pass");
    };
    let ew = l.meta().expect("the tables").step_words();
    let mut whole = m.clone();
    whole.funcs.extend(l.funcs.iter().cloned());
    let it = Interp::new(&whole).unwrap_or_else(|e| panic!("{name}: {e}"));
    let mut args = [
        state(&[s]),
        state(&[t]),
        Value::Bool(true),
        state(&vec![0; ew]),
    ];
    let code = it
        .call("live_step", &mut args, None)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    let Value::Array(bits) = args[3].clone() else {
        panic!("{name}: atom bits that are not an array");
    };
    (code, bits)
}

/// LiveSquareOrder's `[A]_y` evaluates A before it compares y, as TLC does, so x = 1's
/// stutter, which leaves y unchanged, divides by zero in A (TLC exits 255): the LIR atoms
/// give the error code on that step and set the atom's bit on x = 0 -> 1, where A is false
/// and y is unchanged, and the PTX recording stops on the atom
#[test]
fn a_square_atom_evaluates_its_action_before_its_subscript() {
    let name = "live_square_order";
    // x in the low five bits, y in the next five
    assert_eq!(interp_step(name, 1, 1).0, Value::Int(Int::U32, 1));
    let (code, bits) = interp_step(name, 0, 1);
    assert_eq!(code, Value::Int(Int::U32, 0));
    assert_eq!(bits, [Value::Int(Int::U64, 1)]);
    let out = check(name);
    assert_eq!(
        out.verdict,
        Verdict::AtomError(AtomError {
            atom: "Square: [A]_v".into(),
            phase: AtomPhase::Search,
        })
    );
}

/// LiveSourceAtom's `[]<>P` atom divides by zero on x = 2, which TLC evaluates only as it
/// expands x = 2 at depth 1, after it has found x = 3: the recording, which evaluates the
/// atom on x = 2 as it finds it, hands the model to the CPU
#[test]
fn an_atom_tlc_evaluates_on_expansion_is_the_cpus_to_order() {
    let out = check("live_source_atom");
    match &out.verdict {
        Verdict::Unordered(why) => assert!(why.contains("only as it expands"), "{why}"),
        v => panic!("not handed to the CPU: {v:?}"),
    }
}

/// The CUDA liveness pass checks initial invariants and initial-state PROPERTY predicates in
/// Init's generation order (`init_at`), matching TLC on PropOrder, UnseenAtomError,
/// KeptPropError, PropCounts, PropPruned, and InitOrderLive (on warpspec-ptx's host simulator)
#[test]
fn init_order_and_initial_properties_match_tlc() {
    let run_fixture = |name: &str| {
        let src = source(name);
        let model = lowered(name, &src);
        let m = src;
        let prog = Program::live(&m, Target::new(89).expect("sm_89"))
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let sim = Sim(RefCell::new(prog.machine()));
        let opts = Options {
            states: model.meta().init_states().max(4) as u64,
            edges: 16,
            deadlock: model.meta().check_deadlock,
            device: 0,
        };
        live::run(&sim, Admitted::check(model.meta()).unwrap(), &opts)
            .unwrap_or_else(|e| panic!("{name}: {e}"))
    };

    // PropOrder: P's false initial predicate beats Q's later erroring initial predicate, and
    // TLC names it by the operator A it unfolds to
    assert_eq!(
        run_fixture("prop_order").verdict,
        Verdict::InitialViolated {
            property: "A".into(),
            at: InitItem::Kept(0),
        }
    );

    // UnseenAtomError: P's erroring temporal atom does not falsely trip Q's true init predicate,
    // and its error on the initial state hands off to the CPU, which checks Init again as TLC
    // does before exiting 255
    assert_eq!(
        run_fixture("unseen_atom_error").verdict,
        Verdict::AtomError(AtomError {
            atom: "P: state predicate 0".into(),
            phase: AtomPhase::Initial,
        })
    );

    // KeptPropError: P's initial predicate divides by zero on the kept x = 1, which stops TLC
    // inside Init (exit 75), so the error carries Init's phase and cutoff counts
    let kept_prop_err = run_fixture("kept_prop_error");
    assert_eq!(
        kept_prop_err.verdict,
        Verdict::AtomError(AtomError {
            atom: "line 6, col 7 to line 6, col 24 of module KeptPropError".into(),
            phase: AtomPhase::Init(InitCutoff {
                generated: 2,
                distinct: 2,
            }),
        })
    );
    assert_eq!(
        (
            kept_prop_err.totals.gen_all,
            kept_prop_err.totals.distinct,
            kept_prop_err.totals.depth,
        ),
        (2, 2, 1)
    );

    // PropCounts: x = 1, Init's second state, is the first P's initial predicate is false on,
    // so CUDA liveness reports TLC's cutoff counts (2 generated, 2 distinct, depth 1)
    let prop_counts = run_fixture("prop_counts");
    assert_eq!(
        prop_counts.verdict,
        Verdict::InitialViolated {
            property: "line 6, col 7 to line 6, col 11 of module PropCounts".into(),
            at: InitItem::Kept(1),
        }
    );
    assert_eq!(
        (
            prop_counts.totals.gen_all,
            prop_counts.totals.distinct,
            prop_counts.totals.depth,
        ),
        (2, 2, 1)
    );

    // PropPruned: CUDA liveness refuses models whose CONSTRAINT prunes states checked against
    // PROPERTIES, routing them to the CPU liveness pass instead
    let err = warpspec_lir::lower_module(verdict("prop_pruned"), "prop_pruned", Dialect::Cuda)
        .expect_err("GPU lowering refuses pruned property checks");
    assert_eq!(err.kind, warpspec_lir::gpu::Kind::PrunedChecks);

    // InitOrderLive: x = 0 fails B (code 2) before x = 1 fails A (code 1), with Init cutoff
    let init_order = run_fixture("init_order_live");
    assert_eq!(
        init_order.verdict,
        Verdict::Stopped(warpspec_cuda::Stop::in_init(
            warpspec_cuda::search::ERR_INVARIANT,
            2,
            InitCutoff {
                generated: 1,
                distinct: 1,
            },
        ))
    );
    assert_eq!(
        (
            init_order.totals.gen_all,
            init_order.totals.distinct,
            init_order.totals.depth,
        ),
        (1, 1, 1)
    );

    // InitInvError: invariant A divides by zero on the 2nd initial state (x = 1); CUDA liveness
    // preserves the Init phase and cutoff (2 generated, 2 distinct, depth 1) so CLI maps to exit 75
    let init_inv_err = run_fixture("init_inv_error");
    match init_inv_err.verdict {
        Verdict::Stopped(stop) => {
            assert_eq!(stop.err, warpspec_cuda::search::ERR_INVARIANT);
            assert_eq!(
                stop.init,
                Some(InitCutoff {
                    generated: 2,
                    distinct: 2,
                })
            );
            assert_eq!(stop.inv & 1, 1);
            assert_ne!(stop.inv & !1, 0, "eval error bit set: {stop:?}");
        }
        other => panic!("expected init invariant eval error stop, got {other:?}"),
    }
    assert_eq!(
        (
            init_inv_err.totals.gen_all,
            init_inv_err.totals.distinct,
            init_inv_err.totals.depth,
        ),
        (2, 2, 1)
    );

    // TemporalBeforeSafety: temporal state atom divides by zero at x = 0 while invariant Inv
    // fails at x = 1; CUDA liveness stops on the earlier temporal atom error rather than Inv and
    // hands it to the CPU, which checks Init again and reports Inv as TLC does (exit 255)
    let temporal_before = run_fixture("temporal_before_safety");
    assert_eq!(
        temporal_before.verdict,
        Verdict::AtomError(AtomError {
            atom: "P: state predicate 0".into(),
            phase: AtomPhase::Initial,
        })
    );

    // GpuHiddenAtom: P == x = 1 (false at x = 0), Q == 1 \div x = 1 (initial predicate error),
    // R == <>(1 \div (x * 2) = 1) (temporal atom error). Because `lv_seed`
    // evaluates temporal atoms (`live_state(s, false)`) separately from initial predicates, the
    // temporal atom error on R is not masked by Q's code and hands off to CPU replay
    // (exit 255 with R's error + P violated at x = 0, 1 generated, 1 distinct)
    let hidden = run_fixture("gpu_hidden_atom");
    assert_eq!(
        hidden.verdict,
        Verdict::AtomError(AtomError {
            atom: "R: state predicate 0".into(),
            phase: AtomPhase::Initial,
        })
    );
}
