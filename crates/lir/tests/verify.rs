//! The verifier is the one way to a module a backend runs: it writes the model's trace walks
//! in, refuses a module that is no well-formed model, and keeps a verdict module from dropping
//! the checks on pruned states; the GPU emitters take only a module it found free of CPU-only
//! calls

#[path = "support/pipeline_fixtures.rs"]
pub mod fixtures;

use fixtures::{module, probe};
use warpspec_lir::CheckCoverage;
use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
use warpspec_lir::gpu::Kind;
use warpspec_lir::ir::{
    Arg, Block, Expr, ExprKind, Func, HostFn, Int, Label, Module, Place, Stmt, Ty,
};
use warpspec_lir::meta::{MissingChecks, ModelMeta};
use warpspec_lir::traced::TraceWalk;
use warpspec_lir::verify::MODULE;
use warpspec_lir::{GpuModule, VerifyError, verify, verify_probe};

#[test]
fn verification_writes_the_trace_walks_and_takes_them_out_again() {
    let m = module("pruned_family");
    let shape = m.shape().expect("a model with slot functions");
    assert!(shape.family && shape.pruned, "{shape:?}");
    // the metadata's cursor is the verified shape's, as the walks report it
    let meta = ModelMeta::new("pruned_family", &m, None);
    assert!(meta.checks.pruned_codes().is_some(), "{:?}", meta.checks);
    assert_eq!(meta.cursor_words as u64, shape.famw);
    for walk in TraceWalk::ALL {
        let f = m.func(walk.name()).expect("the walk");
        assert!(f.sink);
        assert_eq!(f.ret, Ty::Int(Int::U32));
    }
    let raw = m.clone().into_module();
    assert!(TraceWalk::ALL.iter().all(|w| raw.func(w.name()).is_none()));
    // the raw module verifies again to the same module, as a reader of the wire format gets,
    // but no longer claims the startup it was compiled for
    let again = verify(raw).expect("verifies again");
    assert_eq!(again.module(), m.module());
    assert_eq!(again.shape(), m.shape());
    assert!(m.origin().is_some() && again.origin().is_none());
    // a raw module never names a function as the verifier names a walk
    let mut taken = m.into_module();
    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    b.func(TraceWalk::Full.name(), Ty::Int(Int::U32), false, |f| {
        f.body().ret(V::u32(0))
    })
    .unwrap();
    taken.funcs.extend(b.finish().unwrap().funcs);
    assert!(matches!(
        verify(taken),
        Err(VerifyError::Malformed { item, .. }) if item == TraceWalk::Full.name()
    ));
}

#[test]
fn a_verdict_module_keeps_its_pruned_checks() {
    let dropped = probe("trace_pruned");
    assert_eq!(
        dropped.meta.checks,
        CheckCoverage::Incomplete(MissingChecks::Pruned)
    );
    // the probe's walks report no pruned successor, as its lowering has no `pruned`
    assert!(!dropped.shape().expect("slot functions").pruned);
    assert_eq!(
        verify(dropped.into_module()),
        Err(VerifyError::DroppedPrunedChecks)
    );
    let kept = module("trace_pruned");
    assert!(kept.shape().expect("slot functions").pruned);
}

/// A module whose control flow a C-family backend cannot express is refused, as the
/// interpreter refuses to run it: an exit past the innermost labeled block, a `break` out of
/// one or out of a switch arm, and a `return` from inside one
#[test]
fn control_flow_a_c_backend_cannot_express_is_refused() {
    let base = || {
        let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
        b.func("f", Ty::Unit, false, |f| f.body().ret_unit())
            .unwrap();
        b.finish().unwrap()
    };
    let labeled = |label: u32, body: Vec<Stmt>| Stmt::Labeled {
        label: Label(label),
        body: Block { stmts: body },
    };
    let cases = [
        (
            "an exit past the innermost labeled block",
            2,
            vec![labeled(
                0,
                vec![labeled(
                    1,
                    vec![Stmt::Exit {
                        label: Label(0),
                        value: None,
                    }],
                )],
            )],
        ),
        (
            "a break crosses a labeled block",
            1,
            vec![Stmt::Loop {
                body: Block {
                    stmts: vec![labeled(0, vec![Stmt::Break])],
                },
            }],
        ),
        (
            "a return crosses a labeled block",
            1,
            vec![labeled(0, vec![Stmt::Return(None)])],
        ),
    ];
    for (why, labels, stmts) in cases {
        let mut m = base();
        let f = m.funcs.iter_mut().find(|f| f.name == "f").unwrap();
        f.labels = labels;
        f.body.stmts = stmts;
        f.body.stmts.push(Stmt::Return(None));
        match verify_probe(m) {
            Err(VerifyError::Malformed { item, reason }) => {
                assert_eq!(item, "f", "{why}");
                assert_eq!(reason, why);
            }
            other => panic!("{why}: {other:?}"),
        }
    }
    // the exit to its own label is the one way out
    let mut m = base();
    let f = m.funcs.iter_mut().find(|f| f.name == "f").unwrap();
    f.labels = 1;
    f.body.stmts = vec![
        labeled(
            0,
            vec![Stmt::Exit {
                label: Label(0),
                value: None,
            }],
        ),
        Stmt::Return(None),
    ];
    verify_probe(m).expect("an exit to the innermost label");
}

/// A module the GPU runs calls nothing only the CPU provides, outside the functions only the
/// CPU calls
#[test]
fn a_gpu_module_calls_no_cpu_only_function() {
    check_gpu(module("trace_pruned"));
}

fn check_gpu(m: warpspec_lir::VerifiedModule) {
    let gpu = GpuModule::try_from(m).expect("a GPU module");
    assert!(gpu.func(TraceWalk::Full.name()).is_some());
    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    b.func("visit", Ty::Unit, false, |f| {
        let mut b = f.body();
        b.host_stmt(HostFn::VisitInt, vec![V::i64(1)])?;
        b.ret_unit()
    })
    .unwrap();
    let m = verify_probe(b.finish().unwrap()).expect("a well-formed module");
    let err = GpuModule::try_from(m).expect_err("a CPU-only call");
    assert_eq!(err.kind, Kind::CpuOnlyBuiltin);
}

/// Only the walks verification writes report trace events or take a trace sink, so no backend
/// lowers a search function against the trace sink's layout, or a walk against the search's
#[test]
fn trace_events_belong_to_the_verifier_s_walks_alone() {
    check_trace_protocol(module("trace_hanoi"));
}

fn check_trace_protocol(verified: warpspec_lir::VerifiedModule) {
    let walk = verified.func(TraceWalk::Full.name()).unwrap().clone();
    let raw = verified.into_module();
    let refusal = |m: Module| match verify(m) {
        Err(VerifyError::Malformed { item, reason }) => (item, reason),
        other => panic!("{other:?}"),
    };

    // `successors` with a walk's body takes the search's sink but reports trace events
    let mut m = raw.clone();
    let succ = m.funcs.iter_mut().find(|f| f.name == "successors").unwrap();
    assert_eq!((succ.sink, &succ.ret), (walk.sink, &walk.ret));
    *succ = Func {
        name: "successors".into(),
        ..walk.clone()
    };
    assert_eq!(
        refusal(m),
        (
            "successors".to_string(),
            "a trace event outside the trace walks the verifier writes".to_string()
        )
    );

    // a search function hands its sink to a walk
    let mut m = raw.clone();
    let succ = m.funcs.iter_mut().find(|f| f.name == "successors").unwrap();
    let state = succ.params[0].local;
    succ.body.stmts = vec![Stmt::Return(Some(Expr {
        ty: Ty::Int(Int::U32),
        kind: ExprKind::Call {
            func: TraceWalk::Full.name().into(),
            args: vec![Arg::Place(Place::Local(state))],
            sink: true,
        },
    }))];
    let (item, reason) = refusal(m);
    assert_eq!(item, "successors");
    assert_eq!(
        reason,
        format!(
            "a call passing its sink to {}, which takes another protocol's",
            TraceWalk::Full.name()
        )
    );

    // a walk reads an overflow site from a successor's first word, so a model of states
    // without words writes none
    let mut m = raw;
    m.meta.words = 0;
    assert_eq!(
        refusal(m),
        (
            MODULE.to_string(),
            "slot functions over states of no words".to_string()
        )
    );
}

/// A single enabled self-loop exercises the sink protocols independently of source lowering
#[test]
fn slot_protocols_are_checked_on_direct_ir() {
    use warpspec_lir::ir::Pass;

    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    b.set_init(1, vec![0], 1);
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let count = Ty::Int(Int::U32);
    b.func("enabled", state.clone(), false, |f| {
        f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(V::fill(V::u64(1), 1))
    })
    .unwrap();
    b.func("build", count.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let t = f.param("t", state.clone(), Pass::RefMut)?;
        f.param("k", count.clone(), Pass::Value)?;
        let mut body = f.body();
        body.assign(t.place(), s.get())?;
        body.ret(V::u32(
            warpspec_abi::BUILT | (1 << warpspec_abi::COUNT_SHIFT),
        ))
    })
    .unwrap();
    b.func("successors", count, true, |f| {
        let s = f.param("s", state, Pass::Ref)?;
        let mut body = f.body();
        body.sink_generated()?;
        body.sink_emit(s.get())?;
        body.ret(V::u32(1))
    })
    .unwrap();
    let verified = verify(b.finish().unwrap()).unwrap();
    check_gpu(verified.clone());
    check_trace_protocol(verified);
}
