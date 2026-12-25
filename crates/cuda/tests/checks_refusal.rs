//! Device-free contract checks for sealed CUDA models and unified PTX liveness refusals

use warpspec_cuda::{Model, Program, StepRule, compile_direct, compile_direct_program};
use warpspec_gpu::ChecksRefusal;
use warpspec_lir::build::{ModuleBuilder, StagedVal};
use warpspec_lir::ir::{Int, Live, Liveness as IrLiveness, Pass, Table, Ty};
use warpspec_lir::{GpuModule, VerdictReady};

fn minimal_lowered_liveness(hooks: &[&str]) -> IrLiveness {
    let st = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let mut atoms = ModuleBuilder::new();
    for &name in hooks {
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
    liveness: IrLiveness,
    pruned_checks: bool,
    symmetry: bool,
    view: bool,
) -> GpuModule<VerdictReady> {
    let mut module = warpspec_gen::fixtures::width(1).into_module();
    if pruned_checks {
        let st = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        let cursor = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        let mut mb = ModuleBuilder::new();
        mb.func("pruned", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", st, Pass::Ref)?;
            let _k = fb.param("k", Ty::Int(Int::U32), Pass::Value)?;
            let _it = fb.param("it", cursor, Pass::Ref)?;
            fb.body().ret(StagedVal::u32(0))
        })
        .expect("pruned");
        mb.meta_mut().pruned_checks = true;
        mb.meta_mut().pruned_lowered = true;
        module.funcs.extend(mb.finish().expect("pruned fn").funcs);
    }
    module.live = liveness;
    module.meta.pruned_checks = pruned_checks;
    module.meta.pruned_lowered = pruned_checks;
    module.meta.symmetry = symmetry;
    module.meta.view = view;
    let verified = warpspec_lir::verify::verify(module).expect("verified");
    GpuModule::try_from(verified).expect("gpu module")
}

#[test]
fn runnable_artifact_requires_cuda_dialect_and_compiles_directly() {
    let cuda_runnable = warpspec_lir::lower_module(
        warpspec_gen::fixtures::width(1),
        "width1",
        warpspec_lir::Dialect::Cuda,
    )
    .expect("CUDA lower")
    .into_runnable();
    let model = Model::from_runnable(&cuda_runnable).expect("CUDA runnable artifact");
    assert_eq!(model.meta().name, "width1");
    assert_eq!(model.try_cu().unwrap(), cuda_runnable.code());
    assert!(compile_direct(&model, "sm_89", None).is_ok());
    assert!(
        compile_direct_program(
            &model,
            Program::Simulate(StepRule::Successor),
            "sm_89",
            None
        )
        .is_ok()
    );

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

    let mut empty_init = warpspec_gen::fixtures::width(1).into_module();
    empty_init.meta.init.clear();
    empty_init.meta.init_generated = 0;
    empty_init.meta.init_at.clear();
    let verified = warpspec_lir::verify(empty_init).expect("verified empty init");
    let empty_cuda =
        warpspec_lir::lower_module(verified, "empty_init", warpspec_lir::Dialect::Cuda)
            .expect("empty-init slot fixture lowers to CUDA")
            .into_runnable();
    let empty_model = Model::from_runnable(&empty_cuda).expect("sealed empty-init CUDA model");
    assert!(empty_model.meta().init.is_empty());
}

#[test]
fn ptx_emit_live_uses_single_checks_refusal_owner() {
    let target = warpspec_ptx::Target::parse("sm_89").expect("sm_89");

    let off = minimal_gpu_module_with(IrLiveness::Off, false, false, false);
    let err = warpspec_ptx::emit_live(&off, target).expect_err("liveness off refused");
    assert_eq!(
        err,
        ChecksRefusal::MissingLiveness("the model has no lowered liveness pass".into())
            .into_blocker(warpspec_ptx::BACKEND)
    );

    let unsupported = minimal_gpu_module_with(
        IrLiveness::Unsupported("missing atoms".into()),
        false,
        false,
        false,
    );
    let err =
        warpspec_ptx::emit_live(&unsupported, target).expect_err("unsupported liveness refused");
    assert_eq!(
        err,
        ChecksRefusal::MissingLiveness("missing atoms".into()).into_blocker(warpspec_ptx::BACKEND)
    );

    for hooks in [&["live_step"][..], &["live_state"][..]] {
        let incomplete =
            minimal_gpu_module_with(minimal_lowered_liveness(hooks), false, false, false);
        let msg = "the liveness pass lacks an atom entry point";
        let ptx_err = warpspec_ptx::emit_live(&incomplete, target)
            .expect_err("missing liveness hook refused by emit_live");
        assert_eq!(
            ptx_err,
            ChecksRefusal::MissingLiveness(msg.into()).into_blocker(warpspec_ptx::BACKEND)
        );
        let lower_err = warpspec_lir::lower_module(
            incomplete.into_verified(),
            "incomplete",
            warpspec_lir::Dialect::Cuda,
        )
        .expect_err("missing liveness hook refused by lower_module");
        assert_eq!(
            lower_err,
            ChecksRefusal::MissingLiveness(msg.into()).into_blocker("CUDA")
        );
    }

    let sym = minimal_gpu_module_with(
        minimal_lowered_liveness(&["live_state", "live_step"]),
        false,
        true,
        false,
    );
    let err = warpspec_ptx::emit_live(&sym, target).expect_err("SYMMETRY liveness refused");
    assert_eq!(
        err,
        ChecksRefusal::SymmetryLiveness.into_blocker(warpspec_ptx::BACKEND)
    );

    let view = minimal_gpu_module_with(
        minimal_lowered_liveness(&["live_state", "live_step"]),
        false,
        false,
        true,
    );
    let err = warpspec_ptx::emit_live(&view, target).expect_err("VIEW liveness refused");
    assert_eq!(
        err,
        ChecksRefusal::MissingLiveness(
            "the GPU liveness pass does not support PROPERTIES under VIEW".into()
        )
        .into_blocker(warpspec_ptx::BACKEND)
    );

    let pruned = minimal_gpu_module_with(
        minimal_lowered_liveness(&["live_state", "live_step"]),
        true,
        false,
        false,
    );
    let err = warpspec_ptx::emit_live(&pruned, target).expect_err("pruned liveness refused");
    assert_eq!(
        err,
        ChecksRefusal::PrunedLiveness.into_blocker(warpspec_ptx::BACKEND)
    );
}

#[test]
fn view_only_direct_ptx_emits_ordered_kernels_and_distinct_cache_key() {
    let plain_mod = minimal_gpu_module_with(IrLiveness::Off, false, false, false);
    let view_mod = minimal_gpu_module_with(IrLiveness::Off, false, false, true);
    let plain_model = Model::from_module(plain_mod, "plain").expect("plain model");
    let view_model = Model::from_module(view_mod, "plain").expect("view model");

    let plain_k = compile_direct(&plain_model, "sm_89", None).expect("plain ptx");
    let view_k = compile_direct(&view_model, "sm_89", None).expect("view ptx");
    assert_ne!(
        plain_k.key(),
        view_k.key(),
        "VIEW and non-VIEW must not share a cache key"
    );

    let plain_ptx = plain_k.ptx().expect("plain ptx text");
    let view_ptx = view_k.ptx().expect("view ptx text");
    assert!(!plain_ptx.contains(".entry ws_expand_sym("));
    assert!(!plain_ptx.contains(".entry ws_sym_commit("));
    assert!(view_ptx.contains(".entry ws_seed("));
    assert!(view_ptx.contains(".entry ws_expand_sym("));
    assert!(view_ptx.contains(".entry ws_sym_commit("));
}
