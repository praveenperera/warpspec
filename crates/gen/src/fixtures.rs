//! Synthetic LIR models for backend tests
use warpspec_lir::CheckCoverage;
use warpspec_lir::{VerifiedModule, verify};

/// Construct a model with a runtime word index for each enabled slot
pub fn width(w: u64) -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V, TypedVal},
        ir::{Int, Pass, Ty},
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let u = Ty::Int(Int::U64);
    let state = Ty::Array(Box::new(u.clone()), w);
    let k = Ty::Int(Int::U32);
    m.set_init(w, vec![0; w as usize], 1)
        .set_invariants(vec!["Small".into()], true);
    m.meta_mut().tlc_action_ids = (0..u32::try_from(w).unwrap()).collect();
    m.add_abi_model_consts().unwrap();
    for (name, n) in [("W", w), ("SLOTS", w), ("MASK_WORDS", 1)] {
        m.add_u64_const(name, n).unwrap();
    }
    m.func("enabled", Ty::Array(Box::new(u.clone()), 1), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let mut b = f.body();
        let bits = b.let_val("bits", V::u64(0))?;
        b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(w), |b, i| {
            let v = s
                .get()
                .index(i.clone().into_val())?
                .lt(V::u64(2))?
                .cast(Int::U64)?
                .shift_left(i.into_val())?;
            b.assign(bits.place(), bits.get().bit_or(v)?)
        })?;
        b.ret(V::fill(bits.get(), 1))
    })
    .unwrap();
    m.func("build", k.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let t = f.param("t", state.clone(), Pass::RefMut)?;
        let i = f.param("k", k.clone(), Pass::Value)?.get().cast(Int::U64)?;
        let mut b = f.body();
        b.assign(
            t.place().index(i.clone())?,
            s.get().index(i)?.wrapping_add(V::u64(1))?,
        )?;
        b.ret(V::u32(
            (1 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::BUILT,
        ))
    })
    .unwrap();
    m.func("successors", k.clone(), true, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let mut b = f.body();
        let n = b.let_val("n", V::u32(0))?;
        b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(w), |b, i| {
            let i = i.into_val();
            let x = s.get().index(i.clone())?;
            b.if_then(x.clone().lt(V::u64(2))?, |b| {
                let t = b.let_val("t", s.get())?;
                b.assign(t.place().index(i)?, x.wrapping_add(V::u64(1))?)?;
                b.sink_generated()?;
                b.sink_emit(t.get())?;
                b.assign(n.place(), n.get().wrapping_add(V::u32(1))?)
            })
        })?;
        b.ret(n.get())
    })
    .unwrap();
    m.func("invariants_hold", k, false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(
            s.get()
                .index(V::u64(w - 1))?
                .ge(V::u64(3))?
                .cast(Int::U32)?,
        )
    })
    .unwrap();
    m.func("fingerprint", u, false, |f| {
        let s = f.param("s", state, Pass::Ref)?;
        let mut b = f.body();
        let h = b.let_val("h", V::u64(0xcbf2_9ce4_8422_2325))?;
        b.for_range("i", TypedVal::lit(0u64), TypedVal::lit(w), |b, i| {
            b.assign(
                h.place(),
                h.get()
                    .bit_xor(s.get().index(i.into_val())?)?
                    .wrapping_mul(V::u64(0x0100_0000_01b3))?,
            )
        })?;
        b.ret(h.get().bit_or(V::u64(1))?)
    })
    .unwrap();
    verify(m.finish().unwrap()).unwrap()
}
