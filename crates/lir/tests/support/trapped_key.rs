//! A model of two states whose second has no key: 0 steps to 1, and fingerprinting 1 divides by
//! zero. Init's key is [`COLLIDING_KEY`], a mix of state 1's words, so a kernel that looked up
//! any such stand-in for the missing key would take state 1 for a repeat and pass

use warpspec_lir::CheckCoverage;
use warpspec_lir::build::{BuildResult, ModuleBuilder, StagedVal as V, TypedVal, abi};
use warpspec_lir::ir::{Int, Module, Pass, Ty};

/// `h ^ h >> 32` for `h = (0x9e3779b97f4a7c15 ^ 1) * 0xff51afd7ed558ccd`
pub const COLLIDING_KEY: u64 = 0x2f21_048d_4e05_4889;

const U32: Ty = Ty::Int(Int::U32);
const U64: Ty = Ty::Int(Int::U64);

fn state() -> Ty {
    Ty::Array(Box::new(U64), 1)
}

fn hooks() -> BuildResult<ModuleBuilder> {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.set_init(1, vec![0], 1);
    m.set_check_deadlock(false);
    m.add_abi_model_consts()?;
    for name in ["W", "SLOTS", "MASK_WORDS"] {
        m.add_u64_const(name, 1)?;
    }
    m.meta_mut().tlc_action_ids = vec![0];
    m.func("enabled", state(), false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let steps = s.get().index(V::u64(0))?.eq(V::u64(0))?.cast(Int::U64)?;
        f.body().ret(V::fill(steps, 1))
    })?;
    m.func("build", U32, false, |f| {
        f.param("s", state(), Pass::Ref)?;
        let t = f.param("t", state(), Pass::RefMut)?;
        f.param("k", U32, Pass::Value)?;
        let mut b = f.body();
        b.assign(t.place().index(V::u64(0))?, V::u64(1))?;
        let built = abi::pack_build(
            &mut b,
            TypedVal::lit(warpspec_abi::BUILT),
            TypedVal::lit(1u32),
        )?;
        b.ret(built)
    })?;
    m.func("successors", U32, true, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let mut b = f.body();
        b.if_then(s.get().index(V::u64(0))?.eq(V::u64(0))?, |b| {
            b.sink_generated()?;
            b.sink_emit(V::fill(V::u64(1), 1))?;
            b.ret(V::u32(1))
        })?;
        b.ret(V::u32(0))
    })?;
    m.func("invariants_hold", U32, false, |f| {
        f.param("s", state(), Pass::Ref)?;
        f.body().ret(V::u32(0))
    })?;
    m.func("fingerprint", U64, false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let divisor = V::u64(1).wrapping_sub(s.get().index(V::u64(0))?)?;
        f.body().ret(V::u64(COLLIDING_KEY).div_trunc(divisor)?)
    })?;
    Ok(m)
}

/// The model, with two liveness atoms when `live`
pub fn module(live: bool) -> Module {
    let mut m = hooks().expect("the trapping model builds");
    if live {
        m.set_liveness(atoms().expect("the atoms build"));
    }
    m.finish().expect("the trapping model finishes")
}

fn atoms() -> BuildResult<warpspec_lir::ir::Liveness> {
    use warpspec_lir::ir::{Live, Liveness, Table};
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    for (name, other) in [("live_state", None), ("live_step", Some("t"))] {
        m.func(name, U32, false, |f| {
            f.param("s", state(), Pass::Ref)?;
            if let Some(other) = other {
                f.param(other, state(), Pass::Ref)?;
            }
            f.param("active", Ty::Bool, Pass::Value)?;
            f.param("out", state(), Pass::RefMut)?;
            f.body().ret(V::u32(0))
        })?;
    }
    let mut tables = std::collections::BTreeMap::from([(
        "atom_names".into(),
        Table::List(vec![Table::Str("state".into()), Table::Str("step".into())]),
    )]);
    for name in ["fair", "init", "action", "checks", "solutions"] {
        tables.insert(name.into(), Table::List(vec![]));
    }
    Ok(Liveness::Lowered(Live {
        state_atoms: 1,
        step_atoms: 1,
        funcs: m.finish()?.funcs,
        tables,
    }))
}
