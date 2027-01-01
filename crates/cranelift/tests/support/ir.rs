//! One-word entry points for tests of the native calling convention

use warpspec_lir::CheckCoverage;
use warpspec_lir::{
    build::{ModuleBuilder, StagedVal as V},
    ir::{Int, Pass, Ty},
};

/// Common model functions for tests that supply their own successor code
pub fn base() -> ModuleBuilder {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.set_init(1, vec![0], 1);
    m.func("fingerprint", Ty::Int(Int::U64), false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        f.body()
            .ret(s.get().index(V::u64(0))?.wrapping_add(V::u64(1))?)
    })
    .unwrap();
    m.func("invariants_hold", Ty::Int(Int::U32), false, |f| {
        f.param("s", state(), Pass::Ref)?;
        f.body().ret(V::u32(0))
    })
    .unwrap();
    m
}

fn state() -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), 1)
}

/// A single increment, with both search and trace entry points
pub fn increment() -> ModuleBuilder {
    let mut m = slot();
    m.func("build", Ty::Int(Int::U32), false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let t = f.param("t", state(), Pass::RefMut)?;
        f.param("k", Ty::Int(Int::U32), Pass::Value)?;
        let mut b = f.body();
        b.assign(
            t.place(),
            V::fill(s.get().index(V::u64(0))?.wrapping_add(V::u64(1))?, 1),
        )?;
        b.ret(V::u32(
            (1 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::BUILT,
        ))
    })
    .unwrap();
    m
}

/// One enabled slot for tests that supply the build and fault functions
pub fn slot() -> ModuleBuilder {
    let mut m = base();
    m.add_abi_model_consts().unwrap();
    for name in ["W", "SLOTS", "MASK_WORDS"] {
        m.add_u64_const(name, 1).unwrap();
    }
    m.meta_mut().tlc_action_ids = vec![0];
    m.func("enabled", state(), false, |f| {
        f.param("s", state(), Pass::Ref)?;
        f.body().ret(V::fill(V::u64(1), 1))
    })
    .unwrap();
    m.func("successors", Ty::Int(Int::U32), true, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let mut b = f.body();
        b.sink_generated()?;
        b.sink_emit(V::fill(
            s.get().index(V::u64(0))?.wrapping_add(V::u64(1))?,
            1,
        ))?;
        b.ret(V::u32(1))
    })
    .unwrap();
    m
}

/// Exercise the two atom entry points independently of source-level temporal lowering
pub fn live_increment() -> warpspec_lir::VerifiedModule {
    use warpspec_lir::ir::{Live, Liveness, Table};
    let mut atoms = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    for name in ["live_state", "live_step"] {
        atoms
            .func(name, Ty::Int(Int::U32), false, |f| {
                let s = f.param("s", state(), Pass::Ref)?.get().index(V::u64(0))?;
                let holds = if name == "live_state" {
                    s.eq(V::u64(0))?
                } else {
                    let t = f.param("t", state(), Pass::Ref)?.get().index(V::u64(0))?;
                    t.gt(s)?
                };
                let active = f.param("active", Ty::Bool, Pass::Value)?;
                let out = f.param("out", state(), Pass::RefMut)?;
                let mut b = f.body();
                let bit = active.get().and(holds)?.cast(Int::U64)?;
                b.assign(
                    out.place().index(V::u64(0))?,
                    out.get().index(V::u64(0))?.bit_or(bit)?,
                )?;
                b.ret(V::u32(0))
            })
            .unwrap();
    }
    let mut m = increment();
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
    m.set_liveness(Liveness::Lowered(Live {
        state_atoms: 1,
        step_atoms: 1,
        funcs: atoms.finish().unwrap().funcs,
        tables,
    }));
    warpspec_lir::verify(m.finish().unwrap()).unwrap()
}
