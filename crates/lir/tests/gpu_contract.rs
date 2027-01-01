//! GPU admission binds the source, its host tables and the purpose of the input

use warpspec_gen::fixtures::width;
use warpspec_lir::{CheckCoverage, MissingChecks, PrunedChecks, PrunedCodes};
use warpspec_lir::{
    Dialect, GpuModule, Lowered, Probe, RustOptions, VerifyError,
    build::{BuildError, ModuleBuilder, StagedVal},
    emit, emit_rust_with,
    gpu::{Blocker, IntegerLimit, Kind},
    ir::{ArenaFn, Expr, ExprKind, HostFn, Int, Pass, Stmt, Ty},
    lower_module, lower_module_skipping_pruned_checks,
    meta::{ChecksRefusal, Fair, LiveMeta, Liveness, ModelMeta, check_model_checks},
    opt::{optimize, optimize_reachable},
    verify, verify_probe,
};

const TARGETS: [Dialect; 2] = [Dialect::Msl, Dialect::Cuda];

#[test]
fn dead_pruned_calls_need_no_checks_in_either_gpu_dialect() {
    use StagedVal as V;

    #[derive(Clone, Copy, Debug)]
    enum End {
        If,
        Loop,
        Switch,
        Labeled,
        CpuCall,
        Fallthrough,
    }

    let build = |end| {
        let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
        m.set_init(1, vec![0], 1);
        let state = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        m.func("invariants_hold", Ty::Int(Int::U32), false, |f| {
            f.param("s", state.clone(), Pass::Ref)?;
            f.body().ret(V::u32(0))
        })?;
        // a dead call must not pull a CPU-only helper into either GPU kernel
        m.func("fmix_hi", Ty::Int(Int::U64), false, |f| {
            f.body().host_stmt(HostFn::VisitInt, vec![V::i64(42)])?;
            f.body().ret(V::u64(42))
        })?;
        m.func("fingerprint", Ty::Int(Int::U64), false, |f| {
            let s = f.param("s", state.clone(), Pass::Ref)?;
            let mut b = f.body();
            let index = b.expr_block(Ty::Int(Int::U64), |b, label| {
                b.exit_val(label, V::u64(0))?;
                b.call_stmt("fmix_hi", vec![])
            })?;
            let word = b.let_ref("word", s.place().index(index)?, false)?;
            b.ret(word.get())
        })?;
        m.func("successors", Ty::Int(Int::U32), true, |f| {
            let s = f.param("s", state, Pass::Ref)?;
            let x = s.get().index(V::u64(0))?;
            let mut b = f.body();
            match end {
                End::If => {
                    b.if_else(x.eq(V::u64(0))?, |b| b.ret(V::u32(0)), |b| b.ret(V::u32(1)))?
                }
                End::Loop => b.infinite_loop(|b| b.ret(V::u32(0)))?,
                End::Switch => b.switch(x, |s| {
                    s.arm(&[0], |b| b.ret(V::u32(0)))?;
                    s.default(|b| b.ret(V::u32(1)))
                })?,
                End::Labeled => b.labeled(|b, label| {
                    b.infinite_loop(|b| {
                        b.continue_loop()?;
                        b.exit_unit(label)
                    })
                })?,
                End::CpuCall => {
                    b.call_stmt("fmix_hi", vec![])?;
                    b.ret(V::u32(0))?;
                }
                End::Fallthrough => b.if_then(x.eq(V::u64(0))?, |b| b.ret(V::u32(0)))?,
            }
            b.sink_pruned(V::u32(1))?;
            b.call_stmt("fmix_hi", vec![])?;
            b.host_stmt(HostFn::VisitInt, vec![V::i64(1)])?;
            b.let_val("wide", V::u128(0))?;
            b.ret(V::u32(2))
        })?;
        m.finish()
    };
    assert!(matches!(
        build(End::Fallthrough),
        Err(BuildError::InvalidMeta(_))
    ));
    let cpu = verify(build(End::CpuCall).unwrap()).unwrap();
    assert_eq!(
        GpuModule::try_from(cpu).unwrap_err().kind,
        Kind::CpuOnlyBuiltin
    );
    // the Rust emitter includes the standalone helper even when neither kernel calls it
    let opts = RustOptions {
        visit_module: Some("visit".into()),
        ..RustOptions::default()
    };
    for end in [End::If, End::Loop, End::Switch, End::Labeled] {
        let raw = build(end).unwrap();
        assert_eq!(raw.meta.checks, CheckCoverage::UNPRUNED);
        let m = verify(raw).unwrap();
        let rust = emit_rust_with(&m, &opts).unwrap();
        assert_eq!(rust.features.widest_int, 64);
        let gpu = GpuModule::try_from(m).unwrap();
        let code = TARGETS.map(|d| emit(&gpu, d).unwrap());
        let optimized = optimize(&gpu);
        let body = &optimized.func("successors").unwrap().body;
        assert_eq!(body.stmts.len(), 1, "{end:?}: {body:?}");
        let roots = ["successors", "invariants_hold", "fingerprint"];
        let only_roots = optimize_reachable(&gpu, &roots);
        assert_eq!(only_roots.funcs.len(), roots.len());
        verify(only_roots).expect("no dangling call in a place index or a statement");
        let trimmed = verify(optimized).unwrap();
        assert_eq!(rust, emit_rust_with(&trimmed, &opts).unwrap(), "{end:?}");
        let trimmed = GpuModule::try_from(trimmed).unwrap();
        for (d, before) in TARGETS.into_iter().zip(code) {
            assert_eq!(before, emit(&trimmed, d).unwrap(), "{end:?} {d:?}");
        }
    }
}

#[test]
fn only_reachable_expressions_require_wide_integers() {
    let model = |reachable| {
        let mut raw = width(1).into_module();
        let fingerprint = raw
            .funcs
            .iter_mut()
            .find(|f| f.name == "fingerprint")
            .unwrap();
        let stmts = &mut fingerprint.body.stmts;
        let wide = Stmt::Expr(StagedVal::u128(0).into_expr());
        if reachable {
            stmts.insert(0, wide);
        } else {
            stmts.push(wide);
        }
        GpuModule::try_from(verify(raw).unwrap()).unwrap()
    };
    let dead = model(false);
    let live = model(true);
    for target in TARGETS {
        let lowered = dead
            .clone()
            .lower_for("dead", target, IntegerLimit::Bits64)
            .unwrap();
        assert_eq!(lowered.meta().int_bits, 64);
        let err = live
            .clone()
            .lower_for("live", target, IntegerLimit::Bits64)
            .unwrap_err();
        assert_eq!(
            err.kind,
            Kind::WideInteger {
                bits: 128,
                limit: 64
            }
        );
    }
}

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
    raw.meta.checks = CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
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
    for kind in [Kind::CpuOnlyBuiltin, Kind::InternedHandle] {
        let mut builder = ModuleBuilder::new(CheckCoverage::UNPRUNED);
        let mut raw = width(1).into_module();
        let ty = if kind == Kind::CpuOnlyBuiltin {
            builder
                .func("fmix_hi", Ty::Unit, false, |f| {
                    let mut body = f.body();
                    body.host_stmt(HostFn::VisitInt, vec![StagedVal::i64(1)])?;
                    body.ret_unit()
                })
                .unwrap();
            Ty::Unit
        } else {
            let ty = Ty::Int(Int::U32);
            builder
                .func("fmix_hi", ty.clone(), false, |f| {
                    f.body().ret(StagedVal::arena(
                        ArenaFn::Boolean,
                        vec![StagedVal::bool(true)],
                    )?)
                })
                .unwrap();
            ty
        };
        raw.funcs.extend(builder.finish().unwrap().funcs);
        let fingerprint = raw
            .funcs
            .iter_mut()
            .find(|f| f.name == "fingerprint")
            .unwrap();
        fingerprint.body.stmts.insert(
            0,
            Stmt::Expr(Expr {
                ty,
                kind: ExprKind::Call {
                    func: "fmix_hi".into(),
                    args: vec![],
                    sink: false,
                },
            }),
        );
        if kind == Kind::InternedHandle {
            assert!(
                matches!(verify(raw.clone()), Err(VerifyError::Malformed { item, .. }) if item == "fmix_hi")
            );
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
    pruned_live.meta.checks =
        CheckCoverage::Complete(PrunedChecks::Lowered(PrunedCodes::canonical(Vec::new())));
    let mut extra = ModuleBuilder::new(pruned_live.meta.checks.clone());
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
