use warpspec_lir::{
    build::{BuildResult, ModuleBuilder, StagedVal as V},
    ir::{Int, Pass, Ty},
};

pub fn build(m: &mut ModuleBuilder) -> BuildResult<()> {
    const N: u64 = 65537;
    m.func("spill", Ty::Int(Int::U64), false, |f| {
        let x = f.param("x", Ty::Int(Int::U64), Pass::Value)?;
        let mut b = f.body();
        let a = b.let_val("a", V::fill(V::fill(x.get().cast(Int::U8)?, N), 2))?;
        let hi = x.get().shift_right(V::u32(8))?.cast(Int::U8)?;
        b.assign(a.place().index(V::u64(0))?, V::fill(hi, N))?;
        let byte = |row, col| {
            a.get()
                .index(V::u64(row))?
                .index(V::u64(col))?
                .cast(Int::U64)
        };
        b.ret(byte(1, 0)?.bit_or(byte(0, N - 1)?.shift_left(V::u32(8))?)?)
    })
}
