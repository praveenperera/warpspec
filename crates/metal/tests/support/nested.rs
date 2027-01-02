pub fn nested_blocks(limit: u64) -> warpspec_lir::build::ModuleBuilder {
    use warpspec_lir::build::{ModuleBuilder, StagedArg, StagedVal, TypedVal, abi};
    use warpspec_lir::ir::{Int, Pass, Ty};
    use warpspec_lir::meta::CheckCoverage;

    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0u64], 1);
    mb.set_check_deadlock(false);
    mb.add_abi_model_consts().unwrap();
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);

    mb.func("step_score", Ty::Int(Int::U64), false, |fb| {
        let x = fb.param_typed::<u64>("x", Pass::Value)?;
        let mut b = fb.body();
        let found = b.expr_block(Ty::Int(Int::U64), |eb, lbl| {
            let i = eb.let_typed::<u64>("i", TypedVal::lit(0u64))?;
            eb.infinite_loop(|lb| {
                lb.if_then(i.get().ge(TypedVal::lit(limit)), |tb| {
                    tb.exit_val(lbl, TypedVal::lit(0u64))
                })?;
                lb.if_then(i.get().eq(x.get()), |tb| {
                    tb.exit_val(lbl, i.get() + TypedVal::lit(1u64))
                })?;
                lb.assign_typed(&i, i.get() + TypedVal::lit(1u64))
            })?;
            eb.exit_val(lbl, TypedVal::lit(0u64))
        })?;
        b.ret(found)
    })
    .unwrap();

    mb.func(
        "enabled",
        Ty::Array(Box::new(Ty::Int(Int::U64)), 1),
        false,
        |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let cur = s.get().index(StagedVal::u64(0))?;
            let score =
                TypedVal::<u64>::from_val(b.call("step_score", vec![StagedArg::value(cur)])?)?;
            let bit = score.gt(TypedVal::lit(0u64)).cast::<u64>();
            b.ret(StagedVal::array(Ty::Int(Int::U64), vec![bit.into_val()])?)
        },
    )
    .unwrap();
    mb.func("build", Ty::Int(Int::U32), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let t = fb.param("t", state_ty.clone(), Pass::RefMut)?;
        let _k = fb.param_typed::<u32>("k", Pass::Value)?;
        let mut b = fb.body();
        let cur = s.get().index(StagedVal::u64(0))?;
        let next = b.call("step_score", vec![StagedArg::value(cur)])?;
        b.assign(t.place().index(StagedVal::u64(0))?, next)?;
        let packed = abi::pack_build(
            &mut b,
            TypedVal::lit(warpspec_abi::BUILT),
            TypedVal::lit(1u32),
        )?;
        b.ret(packed)
    })
    .unwrap();
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let cur = s.get().index(StagedVal::u64(0))?;
        let next = b.let_typed::<u64>(
            "next",
            TypedVal::from_val(b.call("step_score", vec![StagedArg::value(cur)])?)?,
        )?;
        b.if_then(next.get().gt(TypedVal::lit(0u64)), |tb| {
            let t = tb.let_val("t", s.get())?;
            tb.assign(t.place().index(StagedVal::u64(0))?, next.get())?;
            tb.sink_generated()?;
            tb.sink_emit(t.get())?;
            tb.ret(TypedVal::lit(1u32))
        })?;
        b.ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let cur = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        b.ret(cur + TypedVal::lit(1u64))
    })
    .unwrap();

    mb
}
