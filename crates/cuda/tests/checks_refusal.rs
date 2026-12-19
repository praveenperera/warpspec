//! Device-free refusal checks for incomplete CUDA models (skipped pruned-state checks and
//! probe-dropped checks) across direct PTX compilation and liveness entry points

use serde_json::json;
use warpspec_cuda::live::{self, LiveError, LiveKernels, Options as LiveOptions};
use warpspec_cuda::{
    CompileError, Model, ModelMeta, Program, compile_direct, compile_direct_program,
};
use warpspec_gpu::ChecksRefusal;
use warpspec_lir::build::{ModuleBuilder, StagedVal};
use warpspec_lir::gpu::{Blocker, Kind};
use warpspec_lir::ir::{Int, Pass, Ty};
use warpspec_lir::meta::{Liveness, Pruned};
use warpspec_lir::{GpuModule, VerdictReady};

fn base_meta() -> ModelMeta {
    ModelMeta::parse(json!({
        "name": "M",
        "words": 1,
        "init": [0],
        "init_generated": 1,
        "check_deadlock": false,
        "invariant_names": [],
        "inv_eval_error": 1u32 << 31,
        "inv_overflow": 1u32 << 30,
        "liveness": null,
        "symmetry": false,
    }))
    .expect("metadata")
}

fn minimal_gpu_module(pruned_checks: bool) -> GpuModule<VerdictReady> {
    let mut mb = ModuleBuilder::new();
    mb.set_init(1, vec![0], 1);
    mb.add_u64_const("W", 1).expect("W");
    let st = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(StagedVal::u32(0))
    })
    .expect("successors");
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(StagedVal::u32(0))
    })
    .expect("invariants_hold");
    mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(s.get().index(StagedVal::u64(0))?)
    })
    .expect("fingerprint");
    let mut module = mb.finish().expect("module");
    if pruned_checks {
        module.meta.pruned_checks = true;
        module.meta.pruned_lowered = true;
    }
    let verified = warpspec_lir::verify::verify(module).expect("verified");
    GpuModule::try_from(verified).expect("gpu module")
}

#[test]
fn direct_ptx_compile_preserves_pruned_and_dropped_refusal_kinds() {
    let ir = minimal_gpu_module(false);

    let mut skipped = base_meta();
    skipped.pruned = Pruned::Skipped;
    let skipped_model = Model {
        meta: skipped,
        cu: String::new(),
    };
    for result in [
        compile_direct(&skipped_model, &ir, "sm_89", None),
        compile_direct_program(&skipped_model, &ir, Program::Simulate, "sm_89", None),
    ] {
        let Err(CompileError::Direct(blocker)) = result else {
            panic!("expected direct blocker for skipped pruned checks");
        };
        assert_eq!(blocker.kind, Kind::PrunedChecks);
        assert_eq!(
            blocker.reason,
            Blocker::pruned_checks(warpspec_ptx::BACKEND).reason
        );
    }

    let mut dropped = base_meta();
    dropped.dropped_checks = true;
    let dropped_model = Model {
        meta: dropped,
        cu: String::new(),
    };
    for result in [
        compile_direct(&dropped_model, &ir, "sm_89", None),
        compile_direct_program(&dropped_model, &ir, Program::Simulate, "sm_89", None),
    ] {
        let Err(CompileError::Direct(blocker)) = result else {
            panic!("expected direct blocker for dropped checks");
        };
        assert_eq!(blocker.kind, Kind::UnsupportedConstruct);
        assert_eq!(
            blocker.reason,
            Blocker::construct(
                warpspec_ptx::BACKEND,
                ChecksRefusal::DroppedChecks.to_string(),
            )
            .reason
        );
    }
    let mut missing_live = base_meta();
    missing_live.liveness = Some(Liveness::Unsupported("missing atoms".into()));
    let missing_live_model = Model {
        meta: missing_live,
        cu: String::new(),
    };
    for result in [
        compile_direct(&missing_live_model, &ir, "sm_89", None),
        compile_direct_program(&missing_live_model, &ir, Program::Simulate, "sm_89", None),
    ] {
        let Err(CompileError::Direct(blocker)) = result else {
            panic!("expected direct blocker for missing liveness");
        };
        assert_eq!(blocker.kind, Kind::Liveness);
        assert_eq!(
            blocker.reason,
            ChecksRefusal::MissingLiveness("missing atoms".into()).to_string()
        );
    }
}

#[test]
fn runnable_artifact_requires_cuda_dialect() {
    let cuda_runnable = warpspec_lir::lower_module(
        warpspec_gen::fixtures::width(1),
        "width1",
        warpspec_lir::Dialect::Cuda,
    )
    .expect("CUDA lower")
    .into_runnable();
    let model = Model::from_runnable(&cuda_runnable).expect("CUDA runnable artifact");
    assert_eq!(model.meta.name, "width1");
    assert_eq!(model.cu, cuda_runnable.code());

    let metal_runnable = warpspec_lir::lower_module(
        warpspec_gen::fixtures::width(1),
        "width1",
        warpspec_lir::Dialect::Msl,
    )
    .expect("Metal lower")
    .into_runnable();
    let err = Model::from_runnable(&metal_runnable).expect_err("Metal artifact rejected");
    assert_eq!(
        err,
        warpspec_lir::DialectMismatch {
            expected: warpspec_lir::Dialect::Cuda,
            actual: warpspec_lir::Dialect::Msl,
        }
    );
}

fn minimal_lowered_liveness() -> warpspec_lir::ir::Liveness {
    use warpspec_lir::ir::{Live, Liveness as IrLiveness, Table};
    let st = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let mut atoms = ModuleBuilder::new();
    for name in ["live_state", "live_step"] {
        atoms
            .func(name, Ty::Int(Int::U32), false, |f| {
                let s = f
                    .param("s", st.clone(), Pass::Ref)?
                    .get()
                    .index(StagedVal::u64(0))?;
                let holds = if name == "live_state" {
                    s.eq(StagedVal::u64(0))?
                } else {
                    let t = f
                        .param("t", st.clone(), Pass::Ref)?
                        .get()
                        .index(StagedVal::u64(0))?;
                    t.gt(s)?
                };
                let active = f.param("active", Ty::Bool, Pass::Value)?;
                let out = f.param("out", st.clone(), Pass::RefMut)?;
                let mut b = f.body();
                let bit = active.get().and(holds)?.cast(Int::U64)?;
                b.assign(
                    out.place().index(StagedVal::u64(0))?,
                    out.get().index(StagedVal::u64(0))?.bit_or(bit)?,
                )?;
                b.ret(StagedVal::u32(0))
            })
            .unwrap();
    }
    let mut tables = std::collections::BTreeMap::from([(
        "atom_names".into(),
        Table::List(vec![
            Table::Str("initial zero".into()),
            Table::Str("increase".into()),
        ]),
    )]);
    for name in ["fair", "init", "action", "checks", "solutions"] {
        tables.insert(name.into(), Table::List(vec![]));
    }
    IrLiveness::Lowered(Live {
        state_atoms: 1,
        step_atoms: 1,
        funcs: atoms.finish().unwrap().funcs,
        tables,
    })
}

fn minimal_gpu_module_with(
    liveness: warpspec_lir::ir::Liveness,
    pruned_checks: bool,
    symmetry: bool,
) -> GpuModule<VerdictReady> {
    let mut mb = ModuleBuilder::new();
    mb.set_init(1, vec![0], 1);
    mb.add_u64_const("W", 1).expect("W");
    let st = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(StagedVal::u32(0))
    })
    .expect("successors");
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(StagedVal::u32(0))
    })
    .expect("invariants_hold");
    mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(s.get().index(StagedVal::u64(0))?)
    })
    .expect("fingerprint");
    if pruned_checks {
        let cursor = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        mb.func("pruned", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", st.clone(), Pass::Ref)?;
            let _k = fb.param("k", Ty::Int(Int::U32), Pass::Value)?;
            let _it = fb.param("it", cursor, Pass::Ref)?;
            fb.body().ret(StagedVal::u32(0))
        })
        .expect("pruned");
    }
    mb.set_liveness(liveness);
    mb.meta_mut().pruned_checks = pruned_checks;
    mb.meta_mut().pruned_lowered = pruned_checks;
    mb.meta_mut().symmetry = symmetry;
    let module = mb.finish().expect("module");
    let verified = warpspec_lir::verify::verify(module).expect("verified");
    GpuModule::try_from(verified).expect("gpu module")
}

#[test]
fn ptx_emit_live_uses_single_checks_refusal_owner() {
    let target = warpspec_ptx::Target::parse("sm_89").expect("sm_89");

    let off = minimal_gpu_module_with(warpspec_lir::ir::Liveness::Off, false, false);
    let err = warpspec_ptx::emit_live(&off, target).expect_err("liveness off refused");
    assert_eq!(
        err,
        ChecksRefusal::MissingLiveness("the model has no lowered liveness pass".into())
            .into_blocker(warpspec_ptx::BACKEND)
    );

    let unsupported = minimal_gpu_module_with(
        warpspec_lir::ir::Liveness::Unsupported("missing atoms".into()),
        false,
        false,
    );
    let err =
        warpspec_ptx::emit_live(&unsupported, target).expect_err("unsupported liveness refused");
    assert_eq!(
        err,
        ChecksRefusal::MissingLiveness("missing atoms".into()).into_blocker(warpspec_ptx::BACKEND)
    );

    let sym = minimal_gpu_module_with(minimal_lowered_liveness(), false, true);
    let err = warpspec_ptx::emit_live(&sym, target).expect_err("SYMMETRY liveness refused");
    assert_eq!(
        err,
        ChecksRefusal::SymmetryLiveness.into_blocker(warpspec_ptx::BACKEND)
    );

    let pruned = minimal_gpu_module_with(minimal_lowered_liveness(), true, false);
    let err = warpspec_ptx::emit_live(&pruned, target).expect_err("pruned liveness refused");
    assert_eq!(
        err,
        ChecksRefusal::PrunedLiveness.into_blocker(warpspec_ptx::BACKEND)
    );
}

#[test]
fn direct_live_compile_and_run_preserve_refusal_kinds_without_device() {
    let plain_ir = minimal_gpu_module(false);
    let pruned_ir = minimal_gpu_module(true);

    let mut dropped = base_meta();
    dropped.dropped_checks = true;
    let dropped_model = Model {
        meta: dropped.clone(),
        cu: String::new(),
    };
    let Err(CompileError::Direct(blocker)) =
        live::compile_direct_live(&dropped_model, &plain_ir, "sm_89", None)
    else {
        panic!("expected direct blocker for dropped checks");
    };
    assert_eq!(blocker.kind, Kind::UnsupportedConstruct);
    assert_eq!(
        blocker.reason,
        Blocker::construct(
            warpspec_ptx::BACKEND,
            ChecksRefusal::DroppedChecks.to_string(),
        )
        .reason
    );

    let mut skipped = base_meta();
    skipped.pruned = Pruned::Skipped;
    let skipped_model = Model {
        meta: skipped.clone(),
        cu: String::new(),
    };
    let Err(CompileError::Direct(blocker)) =
        live::compile_direct_live(&skipped_model, &plain_ir, "sm_89", None)
    else {
        panic!("expected direct blocker for skipped pruned checks");
    };
    assert_eq!(blocker.kind, Kind::PrunedChecks);
    assert_eq!(
        blocker.reason,
        Blocker::pruned_checks(warpspec_ptx::BACKEND).reason
    );

    let Err(CompileError::Direct(blocker)) =
        live::compile_direct_live(&skipped_model, &pruned_ir, "sm_89", None)
    else {
        panic!("expected direct blocker for skipped pruned checks in liveness");
    };
    assert_eq!(blocker.kind, Kind::PrunedChecks);
    assert_eq!(
        blocker.reason,
        Blocker::pruned_checks_in_liveness(warpspec_ptx::BACKEND).reason
    );

    let mut missing_live = base_meta();
    missing_live.liveness = Some(Liveness::Unsupported("missing atoms".into()));
    let missing_live_model = Model {
        meta: missing_live.clone(),
        cu: String::new(),
    };
    let Err(CompileError::Direct(blocker)) =
        live::compile_direct_live(&missing_live_model, &plain_ir, "sm_89", None)
    else {
        panic!("expected direct blocker for missing liveness");
    };
    assert_eq!(blocker.kind, Kind::Liveness);
    assert_eq!(
        blocker.reason,
        ChecksRefusal::MissingLiveness("missing atoms".into()).to_string()
    );

    let opts = LiveOptions {
        states: 1,
        edges: 1,
        deadlock: false,
        device: 0,
    };
    for (meta, expected) in [
        (dropped, ChecksRefusal::DroppedChecks.to_string()),
        (skipped, ChecksRefusal::SkippedPruned.to_string()),
        (
            missing_live,
            ChecksRefusal::MissingLiveness("missing atoms".into()).to_string(),
        ),
    ] {
        let kernels = LiveKernels {
            model: Model {
                meta,
                cu: String::new(),
            },
            ptx: String::new(),
            arch: String::new(),
            key: String::new(),
            cached: false,
            cache_written: false,
            compile_s: 0.0,
        };
        let Err(LiveError::Load(why)) = live::run_cuda(&kernels, &opts) else {
            panic!("expected load refusal before device access");
        };
        assert_eq!(why, expected);
    }
}
