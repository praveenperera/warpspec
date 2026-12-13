use warpspec_lir::{
    build::{BuildResult, ModuleBuilder, StagedArg as A, StagedVal as V},
    ir::{Int, Pass, Ty},
};

pub fn build(m: &mut ModuleBuilder) -> BuildResult<()> {
    let u = Ty::Int(Int::U64);
    m.func("descend", u.clone(), false, |f| {
        let x = f.param("x", u.clone(), Pass::Value)?;
        let n = f.param("n", Ty::Int(Int::U32), Pass::Value)?;
        let mut b = f.body();
        b.if_then(n.get().eq(V::u32(0))?, |b| b.ret(x.get()))?;
        let r = b.call(
            "descend",
            vec![
                A::value(x.get().wrapping_mul(V::u64(3))?),
                A::value(n.get().wrapping_sub(V::u32(1))?),
            ],
        )?;
        b.ret(r.wrapping_add(n.get().cast(Int::U64)?)?)
    })?;
    m.func("seed", u.clone(), false, |f| {
        let mut b = f.body();
        let x = b.let_val("x", V::u64(1))?;
        for shift in [3, 5, 7, 9] {
            let sum = x.get().wrapping_add(x.get().shift_left(V::u32(shift))?)?;
            b.assign_local(&x, sum.bit_xor(x.get().shift_right(V::u32(shift - 1))?)?)?;
        }
        b.ret(x.get())
    })?;
    m.func("outlined", u.clone(), false, |f| {
        let x = f.param("x", u, Pass::Value)?;
        let mut b = f.body();
        let arg = x.get().bit_xor(b.call("seed", vec![])?)?;
        let r = b.call("descend", vec![A::value(arg), A::value(V::u32(3))])?;
        b.ret(r.bit_xor(b.call("seed", vec![])?)?)
    })
}
