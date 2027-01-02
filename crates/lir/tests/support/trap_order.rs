//! A model whose states each end one way, a trap in their key or their invariants among them, and
//! whose level holds any two of those ends in either order. Which of the two a search reports is
//! the host's to decide from the trace kernels' records, so every backend's kernels have to keep
//! both

use warpspec_abi::INV_OVERFLOW;
use warpspec_lir::CheckCoverage;
use warpspec_lir::build::{BuildResult, ModuleBuilder, StagedLocal, StagedVal as V, TypedVal, abi};
use warpspec_lir::ir::{Int, Module, Pass, Ty};

const U32: Ty = Ty::Int(Int::U32);
const U64: Ty = Ty::Int(Int::U64);

/// What evaluating a state comes to. Invariant 1 is checked before invariant 2
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    Passes,
    /// Invariant 1 is false
    Violates,
    /// The fingerprint traps
    NoKey,
    /// The fingerprint traps, and invariant 1 is false
    NoKeyAndViolates,
    /// Invariant 1 traps, and invariant 2 is false
    TrapsThenViolates,
    /// Invariant 1 is false, and invariant 2 traps
    ViolatesThenTraps,
}

impl End {
    pub fn state(self) -> u64 {
        self as u64 + 1
    }

    pub fn keyed(self) -> bool {
        !matches!(self, Self::NoKey | Self::NoKeyAndViolates)
    }

    /// The code the kernels give a state the host reads back: a violation only where nothing
    /// trapped first
    pub fn code(self) -> u32 {
        match self {
            Self::Passes => 0,
            Self::Violates | Self::ViolatesThenTraps => 1,
            Self::NoKey | Self::NoKeyAndViolates | Self::TrapsThenViolates => INV_OVERFLOW,
        }
    }

    /// The bits and the least invariant code a level holding both states reports
    pub fn level(pair: [Self; 2]) -> (u64, u32) {
        let bit = |found: bool, bit: u64| if found { bit } else { 0 };
        let codes = || pair.into_iter().filter(|e| e.keyed()).map(Self::code);
        let code = codes().filter(|&c| c != 0).min().unwrap_or(0);
        let missing = pair.into_iter().any(|e| !e.keyed());
        (
            bit(missing, warpspec_abi::ERR_ENCODING)
                | bit(code != 0, warpspec_abi::kernel::ERR_INVARIANT),
            code,
        )
    }

    /// The one of `pair` that ends the search, which is what TLC reports: the first that does not
    /// pass
    pub fn first([a, b]: [Self; 2]) -> Self {
        if a == Self::Passes { b } else { a }
    }
}

/// Levels to search: each kind of trap on either side of a violation, and beside a state that passes
pub const LEVELS: [[End; 2]; 12] = {
    use End::{NoKey, NoKeyAndViolates, Passes, TrapsThenViolates, Violates, ViolatesThenTraps};
    [
        [NoKey, Violates],
        [Violates, NoKey],
        [NoKeyAndViolates, Violates],
        [Violates, NoKeyAndViolates],
        [TrapsThenViolates, Violates],
        [Violates, TrapsThenViolates],
        [ViolatesThenTraps, NoKey],
        [NoKey, ViolatesThenTraps],
        [Passes, NoKey],
        [Passes, NoKeyAndViolates],
        [Passes, TrapsThenViolates],
        [Passes, ViolatesThenTraps],
    ]
};

/// The state that steps to `pair`, in that order
pub fn parent([a, b]: [End; 2]) -> u64 {
    PARENTS + 10 * a.state() + b.state()
}

const PARENTS: u64 = 100;

/// A state whose step traps, so no successor of it is known
pub const NO_STEP: u64 = PARENTS - 1;

fn state() -> Ty {
    Ty::Array(Box::new(U64), 1)
}

/// `1 / (s[0] - at)`, which traps in the state `at` alone and is never `u64::MAX - 1`
fn traps_in(s: &StagedLocal, at: u64) -> BuildResult<V> {
    let x = s.get().index(V::u64(0))?;
    V::u64(1).div_trunc(x.wrapping_sub(V::u64(at))?)
}

fn is(s: &StagedLocal, end: End) -> BuildResult<V> {
    s.get().index(V::u64(0))?.eq(V::u64(end.state()))
}

/// The state `parent` steps to by `slot`
fn successor(s: &StagedLocal, slot: V) -> BuildResult<V> {
    let pair = s.get().index(V::u64(0))?.wrapping_sub(V::u64(PARENTS))?;
    let next = V::select(
        slot.eq(V::u32(0))?,
        pair.clone().div_trunc(V::u64(10))?,
        pair.rem_trunc(V::u64(10))?,
    )?;
    next.wrapping_add(traps_in(s, NO_STEP)?.wrapping_mul(V::u64(0))?)
}

fn model(init: u64) -> BuildResult<ModuleBuilder> {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.set_init(1, vec![init], 1);
    m.set_check_deadlock(false);
    m.add_abi_model_consts()?;
    for (name, n) in [("W", 1), ("SLOTS", 2), ("MASK_WORDS", 1)] {
        m.add_u64_const(name, n)?;
    }
    m.meta_mut().tlc_action_ids = vec![0, 0];
    m.meta_mut().invariant_names = vec!["First".into(), "Second".into()];
    m.func("enabled", state(), false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let steps = s.get().index(V::u64(0))?.ge(V::u64(NO_STEP))?;
        let slots = V::select(steps, V::u64(0b11), V::u64(0))?;
        f.body().ret(V::fill(slots, 1))
    })?;
    m.func("build", U32, false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let t = f.param("t", state(), Pass::RefMut)?;
        let k = f.param("k", U32, Pass::Value)?;
        let mut b = f.body();
        let next = successor(&s, k.get())?;
        b.assign(t.place().index(V::u64(0))?, next)?;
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
        b.if_then(s.get().index(V::u64(0))?.ge(V::u64(NO_STEP))?, |b| {
            for slot in 0..2 {
                b.sink_generated()?;
                b.sink_emit(V::fill(successor(&s, V::u32(slot))?, 1))?;
            }
            b.ret(V::u32(2))
        })?;
        b.ret(V::u32(0))
    })?;
    m.func("invariants_hold", U32, false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let mut b = f.body();
        let first = traps_in(&s, End::TrapsThenViolates.state())?
            .eq(V::u64(u64::MAX - 1))?
            .or(is(&s, End::Violates)?)?
            .or(is(&s, End::NoKeyAndViolates)?)?
            .or(is(&s, End::ViolatesThenTraps)?)?;
        b.if_then(first, |b| b.ret(V::u32(1)))?;
        let second = traps_in(&s, End::ViolatesThenTraps.state())?
            .eq(V::u64(u64::MAX - 1))?
            .or(is(&s, End::TrapsThenViolates)?)?;
        b.if_then(second, |b| b.ret(V::u32(2)))?;
        b.ret(V::u32(0))
    })?;
    m.func("fingerprint", U64, false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let mix = traps_in(&s, End::NoKey.state())?
            .wrapping_mul(traps_in(&s, End::NoKeyAndViolates.state())?)?
            .wrapping_mul(V::u64(0))?;
        let key = s
            .get()
            .index(V::u64(0))?
            .wrapping_mul(V::u64(0x9e37_79b9_7f4a_7c15))?;
        f.body().ret(key.wrapping_add(mix)?)
    })?;
    Ok(m)
}

/// The model with the one initial state `init`
pub fn module(init: u64) -> Module {
    model(init)
        .and_then(ModuleBuilder::finish)
        .expect("the model builds")
}
