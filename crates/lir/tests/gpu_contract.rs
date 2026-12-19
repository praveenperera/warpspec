//! GPU admission binds the source, its host tables and the purpose of the input

use warpspec_gen::fixtures::width;
use warpspec_lir::{
    Dialect, Lowered, Probe, VerifyError,
    build::{ModuleBuilder, StagedVal},
    gpu::Kind,
    ir::{ArenaFn, Expr, ExprKind, HostFn, Int, Pass, Stmt, Ty},
    lower_module, lower_module_skipping_pruned_checks,
    meta::{ChecksRefusal, check_model_checks},
    verify, verify_probe,
};

const TARGETS: [Dialect; 2] = [Dialect::Msl, Dialect::Cuda];

#[test]
fn purpose_survives_emission_even_when_the_code_is_identical() {
    for target in TARGETS {
        let m = width(2);
        let probe: Lowered<Probe> =
            lower_module_skipping_pruned_checks(m.clone().into(), "pair", target).unwrap();
        let run = lower_module(m, "pair", target)
            .unwrap()
            .into_runnable()
            .unwrap();
        assert_eq!(run.dialect(), target);
        assert_eq!(run.module().shape().unwrap().words, 2);
        assert_eq!(run.meta().tlc_action_ids, [0, 1]);
        assert_eq!(probe.meta.init, [0, 0]);
        assert!(!run.code().is_empty());
        assert_eq!(probe.code, run.code());
    }
}

#[test]
fn refused_checks_cannot_be_recovered_by_changing_purpose() {
    let mut raw = width(1).into_module();
    raw.meta.dropped_checks = true;
    assert_eq!(verify(raw.clone()).unwrap_err(), VerifyError::DroppedChecks);
    let probe = verify_probe(raw).unwrap();
    for target in TARGETS {
        assert_eq!(
            lower_module_skipping_pruned_checks(probe.clone(), "missing", target)
                .unwrap_err()
                .kind,
            Kind::UnsupportedConstruct
        );
        let missing = width(1).without_liveness("missing atoms".into());
        assert_eq!(
            lower_module(missing.clone(), "live", target)
                .unwrap_err()
                .kind,
            Kind::Liveness
        );
        assert_eq!(
            lower_module_skipping_pruned_checks(missing.into(), "live", target)
                .unwrap_err()
                .kind,
            Kind::Liveness
        );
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
        let m = verify(raw).unwrap();
        for target in TARGETS {
            assert_eq!(
                lower_module(m.clone(), "service", target).unwrap_err().kind,
                kind
            );
            assert_eq!(
                lower_module_skipping_pruned_checks(m.clone().into(), "service", target)
                    .unwrap_err()
                    .kind,
                kind
            );
        }
    }
}

#[test]
fn substitution_of_source_layout_checks_or_actions_is_refused() {
    for target in TARGETS {
        let original = lower_module(width(2), "pair", target).unwrap();
        let mut changed = original.clone();
        changed.code = lower_module(width(1), "pair", target).unwrap().code;
        assert_eq!(
            changed.into_runnable().unwrap_err().kind,
            Kind::UnsupportedConstruct
        );
        let changes: [fn(&mut warpspec_lir::ModelMeta); 5] = [
            |m| m.words = 1,
            |m| m.invariant_names.clear(),
            |m| m.tlc_action_ids.swap(0, 1),
            |m| m.dropped_checks = true,
            |m| m.init[0] = 1,
        ];
        for alter in changes {
            let mut changed = original.clone();
            alter(&mut changed.meta);
            assert_eq!(
                changed.into_runnable().unwrap_err().kind,
                Kind::UnsupportedConstruct
            );
        }
    }
}

#[path = "../../cranelift/tests/support/ir.rs"]
pub mod fixtures;

#[test]
fn a_required_pass_cannot_disappear_from_the_host_tables() {
    for target in TARGETS {
        let mut low = lower_module(fixtures::live_increment(), "increment", target).unwrap();
        let run = low.clone().into_runnable().unwrap();
        assert!(matches!(
            run.meta().liveness,
            Some(warpspec_lir::meta::Liveness::Lowered(_))
        ));
        low.meta.liveness = None;
        assert_eq!(
            low.into_runnable().unwrap_err().kind,
            Kind::UnsupportedConstruct
        );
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
            assert_eq!(
                lower_module(m.clone(), "incomplete", target)
                    .unwrap_err()
                    .kind,
                Kind::Liveness
            );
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
        assert_eq!(
            lower_module(verified.clone(), "pruned_live", target)
                .unwrap_err()
                .kind,
            Kind::PrunedChecks
        );
        // Probe lowering skips verdict-only pruned-liveness refusal, but verdict admission
        // (`check_model_checks`) must still reject the resulting metadata.
        let probe =
            lower_module_skipping_pruned_checks(verified.clone().into(), "pruned_live", target)
                .unwrap();
        assert_eq!(
            check_model_checks(&probe.meta),
            Err(ChecksRefusal::PrunedLiveness)
        );
    }

    let mut sym_live = fixtures::live_increment().into_module();
    sym_live.meta.symmetry = true;
    let verified = verify(sym_live).unwrap();
    for target in TARGETS {
        assert_eq!(
            lower_module(verified.clone(), "sym_live", target)
                .unwrap_err()
                .kind,
            Kind::Liveness
        );
        assert_eq!(
            lower_module_skipping_pruned_checks(verified.clone().into(), "sym_live", target)
                .unwrap_err()
                .kind,
            Kind::Liveness
        );
    }
    let mut meta = lower_module(fixtures::live_increment(), "sym_meta", Dialect::Msl)
        .unwrap()
        .meta;
    meta.symmetry = true;
    assert_eq!(
        check_model_checks(&meta),
        Err(ChecksRefusal::SymmetryLiveness)
    );
}
