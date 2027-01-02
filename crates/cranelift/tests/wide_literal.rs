//! A local that starts as a large literal is stored a part at a time, with the values the
//! literal gives and in no more time for each scalar than a small one takes

#[path = "support/ir.rs"]
pub mod ir;

use std::time::Duration;

use warpspec_cranelift::{CompiledModel, StateBuf};
use warpspec_lir::{
    build::StagedVal as V,
    ir::{Int, Pass, Ty},
};

/// One successor: the sum over `rows` rows of the literal `<<s + k, <<s * k, k>>>>`, read back
/// from a copy of the local that holds it
fn summed(rows: u64) -> warpspec_lir::VerifiedModule {
    let mut b = ir::base();
    b.func("successors", Ty::Int(Int::U32), true, |f| {
        let s = f.param("s", Ty::Array(Box::new(Ty::Int(Int::U64)), 1), Pass::Ref)?;
        let mut b = f.body();
        let x = s.get().index(V::u64(0))?;
        let word = || Ty::Int(Int::U64);
        let row = Ty::Tuple(vec![word(), Ty::Array(Box::new(word()), 2)]);
        let parts = (0..rows)
            .map(|k| {
                let pair = vec![x.clone().wrapping_mul(V::u64(k))?, V::u64(k)];
                Ok(V::tuple(vec![
                    x.clone().wrapping_add(V::u64(k))?,
                    V::array(word(), pair)?,
                ]))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let table = b.let_val("table", V::array(row, parts)?)?;
        let copy = b.let_val("copy", table.get())?;
        let mut sum = V::u64(0);
        for k in 0..rows {
            let row = copy.get().index(V::u64(k))?;
            let pair = row.clone().field(1)?;
            let next = (sum.wrapping_add(row.field(0)?)?)
                .wrapping_add(pair.clone().index(V::u64(0))?)?
                .wrapping_add(pair.index(V::u64(1))?)?;
            sum = b.let_val("sum", next)?.get();
        }
        b.sink_generated()?;
        b.sink_emit(V::fill(sum, 1))?;
        b.ret(V::u32(1))
    })
    .unwrap();
    warpspec_lir::verify(b.finish().unwrap()).expect("a well-formed module")
}

#[test]
fn a_literal_local_holds_every_part() {
    for rows in [1, 2, 64, 500] {
        let model = CompiledModel::compile(&summed(rows)).unwrap_or_else(|e| panic!("{e}"));
        for s in [0u64, 1, 7] {
            let mut buf = StateBuf::new(1);
            assert_eq!(model.successors(&[s], &mut buf), 1);
            let want: u64 = (0..rows).map(|k| (s + k) + s * k + k).sum();
            assert_eq!(buf.states().next(), Some(&[want][..]), "{rows} rows at {s}");
        }
    }
}

/// The Cranelift verifier of a debug build takes longer than the code it checks
#[cfg(not(debug_assertions))]
#[test]
fn a_literal_local_compiles_in_linear_time() {
    let least = |rows| {
        (0..3)
            .map(|_| {
                CompiledModel::compile(&summed(rows))
                    .unwrap()
                    .compile_time()
            })
            .min()
            .unwrap()
    };
    let (small, large): (Duration, Duration) = (least(500), least(4_000));
    assert!(large < 24 * small, "{small:?} for 500, {large:?} for 4,000");
}
