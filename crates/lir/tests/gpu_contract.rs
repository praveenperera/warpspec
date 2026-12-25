//! GPU admission binds the source, its host tables and the purpose of the input

use warpspec_gen::fixtures::width;
use warpspec_lir::{
    Dialect, Lowered, Probe, VerifyError,
    build::{ModuleBuilder, StagedVal},
    gpu::{Blocker, Kind},
    ir::{ArenaFn, Expr, ExprKind, HostFn, Int, Pass, Stmt, Ty},
    lower_module, lower_module_skipping_pruned_checks,
    meta::{ChecksRefusal, Fair, LiveMeta, Liveness, ModelMeta, check_model_checks},
    verify, verify_probe,
};

const TARGETS: [Dialect; 2] = [Dialect::Msl, Dialect::Cuda];

#[test]
fn purpose_survives_emission_even_when_the_code_is_identical() {
    for target in TARGETS {
        let m = width(2);
        let probe: Lowered<Probe> =
            lower_module_skipping_pruned_checks(m.clone().into(), "pair", target).unwrap();
        let run = lower_module(m, "pair", target).unwrap().into_runnable();
        assert_eq!(run.dialect(), target);
        assert_eq!(run.module().shape().unwrap().words, 2);
        assert_eq!(run.meta().tlc_action_ids, [0, 1]);
        assert_eq!(probe.meta().init, [0, 0]);
        assert!(!run.code().is_empty());
        assert_eq!(probe.code(), run.code());
    }
}

#[test]
fn refused_checks_cannot_be_recovered_by_changing_purpose() {
    let mut raw = width(1).into_module();
    raw.meta.dropped_checks = true;
    assert_eq!(verify(raw.clone()).unwrap_err(), VerifyError::DroppedChecks);
    let probe = verify_probe(raw).unwrap();
    for target in TARGETS {
        let err =
            lower_module_skipping_pruned_checks(probe.clone(), "missing", target).unwrap_err();
        assert_eq!(err.kind, Kind::UnsupportedConstruct);
        assert_eq!(
            err.reason,
            Blocker::construct(target.backend(), ChecksRefusal::DroppedChecks.to_string()).reason
        );
        let missing = width(1).without_liveness("missing atoms".into());
        let verdict_err = lower_module(missing.clone(), "live", target).unwrap_err();
        assert_eq!(verdict_err.kind, Kind::Liveness);
        assert_eq!(verdict_err.reason, "missing atoms");
        let probe_err =
            lower_module_skipping_pruned_checks(missing.into(), "live", target).unwrap_err();
        assert_eq!(probe_err.kind, Kind::Liveness);
        assert_eq!(probe_err.reason, "missing atoms");
    }
}

#[test]
fn gpu_calls_cannot_reach_cpu_services() {
    for (ty, value, kind) in [
        (
            Int::I64,
            StagedVal::host(HostFn::Level, vec![]).unwrap(),
            Kind::CpuOnlyBuiltin,
        ),
        (
            Int::U32,
            StagedVal::arena(ArenaFn::Boolean, vec![StagedVal::bool(true)]).unwrap(),
            Kind::InternedHandle,
        ),
    ] {
        let mut builder = ModuleBuilder::new();
        builder
            .func("fmix_hi", Ty::Int(ty), false, |f| f.body().ret(value))
            .unwrap();
        let mut raw = width(1).into_module();
        if kind == Kind::CpuOnlyBuiltin {
            builder
                .func("rt_start", Ty::Int(Int::U64), false, |f| {
                    f.body().ret(StagedVal::u64(0))
                })
                .unwrap();
        }
        raw.funcs.extend(builder.finish().unwrap().funcs);
        let fingerprint = raw
            .funcs
            .iter_mut()
            .find(|f| f.name == "fingerprint")
            .unwrap();
        fingerprint.body.stmts.insert(
            0,
            Stmt::Expr(Expr {
                ty: Ty::Int(ty),
                kind: ExprKind::Call {
                    func: "fmix_hi".into(),
                    args: vec![],
                    sink: false,
                },
            }),
        );
        assert!(
            matches!(verify(raw.clone()), Err(VerifyError::Malformed { item, .. }) if item == "fmix_hi")
        );
        if kind == Kind::CpuOnlyBuiltin {
            raw.meta.runtime = true;
        } else {
            raw.intern = Some(Default::default());
        }
        let m = verify(raw).unwrap();
        for target in TARGETS {
            let err = lower_module(m.clone(), "service", target).unwrap_err();
            assert_eq!(err.kind, kind);
            let probe_err =
                lower_module_skipping_pruned_checks(m.clone().into(), "service", target)
                    .unwrap_err();
            assert_eq!(probe_err.kind, kind);
        }
    }
}

#[path = "../../cranelift/tests/support/ir.rs"]
pub mod fixtures;

#[test]
fn runnable_preserves_lowered_liveness_tables() {
    for target in TARGETS {
        let run = lower_module(fixtures::live_increment(), "increment", target)
            .unwrap()
            .into_runnable();
        assert!(matches!(
            run.meta().liveness,
            Some(warpspec_lir::meta::Liveness::Lowered(_))
        ));
    }
}

#[test]
fn liveness_tables_alone_are_not_a_pass() {
    for hook in ["live_state", "live_step"] {
        let mut raw = fixtures::live_increment().into_module();
        let warpspec_lir::ir::Liveness::Lowered(live) = &mut raw.live else {
            panic!("expected liveness")
        };
        live.funcs.retain(|f| f.name != hook);
        let m = verify(raw).unwrap();
        for target in TARGETS {
            let err = lower_module(m.clone(), "incomplete", target).unwrap_err();
            assert_eq!(err.kind, Kind::Liveness);
            assert_eq!(err.reason, "the liveness pass lacks an atom entry point");
        }
    }
}

#[test]
fn liveness_with_pruned_checks_or_symmetry_is_refused_by_single_admission_check() {
    let mut pruned_live = fixtures::live_increment().into_module();
    let mut extra = ModuleBuilder::new();
    extra.meta_mut().pruned_checks = true;
    extra.meta_mut().pruned_lowered = true;
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), pruned_live.meta.words);
    let cursor = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    extra
        .func("pruned", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state.clone(), Pass::Ref)?;
            let _k = fb.param("k", Ty::Int(Int::U32), Pass::Value)?;
            let _it = fb.param("it", cursor.clone(), Pass::Ref)?;
            fb.body().ret(StagedVal::u32(0))
        })
        .unwrap();
    pruned_live.funcs.extend(extra.finish().unwrap().funcs);
    pruned_live.meta.pruned_checks = true;
    pruned_live.meta.pruned_lowered = true;
    let verified = verify(pruned_live).unwrap();
    for target in TARGETS {
        let err = lower_module(verified.clone(), "pruned_live", target).unwrap_err();
        assert_eq!(err.kind, Kind::PrunedChecks);
        assert_eq!(
            err.reason,
            ChecksRefusal::PrunedLiveness
                .into_blocker(target.backend())
                .reason
        );
        // Probe lowering skips verdict-only pruned-liveness refusal, but verdict admission
        // (`check_model_checks`) must still reject the resulting metadata.
        let probe =
            lower_module_skipping_pruned_checks(verified.clone().into(), "pruned_live", target)
                .unwrap();
        assert_eq!(
            check_model_checks(probe.meta()),
            Err(ChecksRefusal::PrunedLiveness)
        );
    }

    let mut sym_live = fixtures::live_increment().into_module();
    sym_live.meta.symmetry = true;
    let verified = verify(sym_live).unwrap();
    for target in TARGETS {
        let expected = ChecksRefusal::SymmetryLiveness
            .into_blocker(target.backend())
            .reason;
        let err = lower_module(verified.clone(), "sym_live", target).unwrap_err();
        assert_eq!(err.kind, Kind::Liveness);
        assert_eq!(err.reason, expected);
        let probe_err =
            lower_module_skipping_pruned_checks(verified.clone().into(), "sym_live", target)
                .unwrap_err();
        assert_eq!(probe_err.kind, Kind::Liveness);
        assert_eq!(probe_err.reason, expected);
    }
    let mut meta = lower_module(fixtures::live_increment(), "sym_meta", Dialect::Msl)
        .unwrap()
        .meta()
        .clone();
    meta.symmetry = true;
    assert_eq!(
        check_model_checks(&meta),
        Err(ChecksRefusal::SymmetryLiveness)
    );

    let mut view_live = fixtures::live_increment().into_module();
    view_live.meta.view = true;
    let verified = verify(view_live).unwrap();
    for target in TARGETS {
        let expected = ChecksRefusal::ViewLiveness
            .into_blocker(target.backend())
            .reason;
        let err = lower_module(verified.clone(), "view_live", target).unwrap_err();
        assert_eq!(err.kind, Kind::Liveness);
        assert_eq!(err.reason, expected);
        let probe_err =
            lower_module_skipping_pruned_checks(verified.clone().into(), "view_live", target)
                .unwrap_err();
        assert_eq!(probe_err.kind, Kind::Liveness);
        assert_eq!(probe_err.reason, expected);
    }
    meta.symmetry = false;
    meta.view = true;
    assert_eq!(check_model_checks(&meta), Err(ChecksRefusal::ViewLiveness));
}

/// TLC stops its search where a finite behavior violates a PROPERTY, which no pass over the
/// finished graph reports, unless the model has fairness and so only cycles violate it
#[test]
fn a_property_a_finite_behavior_violates_is_refused_without_fairness() {
    let mut meta = lower_module(fixtures::live_increment(), "finite", Dialect::Msl)
        .unwrap()
        .meta()
        .clone();
    let edit = |meta: &mut ModelMeta, edit: &dyn Fn(&mut LiveMeta)| {
        let Some(Liveness::Lowered(live)) = &mut meta.liveness else {
            panic!("a liveness pass");
        };
        edit(live);
    };
    edit(&mut meta, &|live| {
        live.fair.clear();
        live.safety_sinks = vec![u32::MAX];
    });
    assert_eq!(check_model_checks(&meta), Ok(None));
    edit(&mut meta, &|live| live.safety_sinks[0] = 0);
    assert_eq!(
        check_model_checks(&meta),
        Err(ChecksRefusal::SafetyTemporal)
    );
    for target in TARGETS {
        let blocker = ChecksRefusal::SafetyTemporal.into_blocker(target.backend());
        assert_eq!(blocker.kind, Kind::Liveness);
    }
    edit(&mut meta, &|live| {
        live.fair = vec![Fair {
            strong: false,
            enabled: 0,
            step: 0,
        }];
    });
    assert_eq!(check_model_checks(&meta), Ok(None));
}
