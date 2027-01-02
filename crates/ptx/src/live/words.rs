//! Structured branches, relaxed u32 words and atom bits, as the liveness kernels use them

use warpspec_abi::kernel::cuda::Slot;

use crate::isa::{Atom, Body, Class, Cmp, Inst, It, Mt, Op2, PLogic, Reg, Space, Src};
use crate::kernels::entry_addr;

/// Runs `f` where `p` holds
pub(super) fn when(b: &mut Body, p: Reg, f: impl FnOnce(&mut Body)) {
    let skip = b.label();
    b.branch(p, false, skip);
    f(b);
    b.place(skip);
}

/// Runs `f` where `p` does not hold
pub(super) fn unless(b: &mut Body, p: Reg, f: impl FnOnce(&mut Body)) {
    let skip = b.label();
    b.branch(p, true, skip);
    f(b);
    b.place(skip);
}

/// Runs `f` where `p` holds, or always when there is no `p`
pub(super) fn when_opt(b: &mut Body, p: Option<Reg>, f: impl FnOnce(&mut Body)) {
    match p {
        Some(p) => when(b, p, f),
        None => f(b),
    }
}

/// Runs `yes` where `p` holds and `no` where it does not
pub(super) fn if_else(
    b: &mut Body,
    p: Reg,
    yes: impl FnOnce(&mut Body),
    no: impl FnOnce(&mut Body),
) {
    let (other, done) = (b.label(), b.label());
    b.branch(p, false, other);
    yes(b);
    b.goto(done);
    b.place(other);
    no(b);
    b.place(done);
}

/// A relaxed read of the u32 at `a + off`
pub(super) fn ld32(b: &mut Body, a: Reg, off: u64) -> Reg {
    let d = b.reg(Class::B32);
    b.push(Inst::LdRelaxed {
        d,
        a,
        off: off as i64,
    });
    d
}

/// A relaxed write of the u32 `v` at `a + off`
pub(super) fn st32(b: &mut Body, a: Reg, off: u64, v: impl Into<Src>) {
    b.push(Inst::StRelaxed {
        mt: Mt::U32,
        a,
        off: off as i64,
        v: v.into(),
    });
}

/// A plain write of the u32 `v`, nothing else reading it while the kernel runs
pub(super) fn st32_plain(b: &mut Body, a: Reg, v: impl Into<Src>) {
    b.push(Inst::St {
        sp: Space::Global,
        mt: Mt::U32,
        a,
        off: 0,
        v: v.into(),
    });
}

/// An atomic `op` of `v` on the word at `a + off`, as wide as `class`; gives the old value
pub(super) fn atom(
    b: &mut Body,
    op: Atom,
    class: Class,
    a: Reg,
    off: u64,
    v: impl Into<Src>,
) -> Reg {
    let d = b.reg(class);
    b.push(Inst::Atom {
        op,
        d,
        a,
        off: off as i64,
        b: v.into(),
        c: None,
    });
    d
}

/// Sets the u32 at `a + off` to `new` when it holds `old`; gives the value it held
pub(super) fn cas32(
    b: &mut Body,
    a: Reg,
    off: u64,
    old: impl Into<Src>,
    new: impl Into<Src>,
) -> Reg {
    let d = b.reg(Class::B32);
    b.push(Inst::Atom {
        op: Atom::Cas,
        d,
        a,
        off: off as i64,
        b: old.into(),
        c: Some(new.into()),
    });
    d
}

pub(super) fn eq32(b: &mut Body, a: impl Into<Src>, v: impl Into<Src>) -> Reg {
    b.setp(Cmp::Eq, It::U32, a, v)
}

pub(super) fn ne32(b: &mut Body, a: impl Into<Src>, v: impl Into<Src>) -> Reg {
    b.setp(Cmp::Ne, It::U32, a, v)
}

pub(super) fn and(b: &mut Body, x: Reg, y: Reg) -> Reg {
    b.plogic(PLogic::And, x, y)
}

pub(super) fn or(b: &mut Body, x: Reg, y: Reg) -> Reg {
    b.plogic(PLogic::Or, x, y)
}

/// Whether bit `atom` of the atom bits `words` is set
pub(super) fn bit(b: &mut Body, words: &[Reg], atom: u32) -> Reg {
    let w = words[(atom / 64) as usize];
    let x = b.op2(Op2::And, It::U64, w, 1u64 << (atom % 64));
    b.setp(Cmp::Ne, It::U64, x, 0)
}

/// Whether every literal of `lits` of one kind (step literals when `step`, else state
/// literals) holds over the atom bits `words`; None when there is none, which always holds
pub(super) fn lits_ok(b: &mut Body, words: &[Reg], lits: &[u32], step: bool) -> Option<Reg> {
    let mut all: Option<Reg> = None;
    for &l in lits.iter().filter(|&&l| (l & 2 != 0) == step) {
        let set = bit(b, words, l >> 2);
        let ok = if l & 1 != 0 { set } else { b.pnot(set) };
        all = Some(match all {
            Some(a) => and(b, a, ok),
            None => ok,
        });
    }
    all
}

/// The `words` u64s of entry `i` of `base`, read through the read-only cache
pub(super) fn words_at(b: &mut Body, base: Reg, i: Reg, words: u64) -> Vec<Reg> {
    let i = if i.class == Class::B32 {
        b.cvt(It::U64, It::U32, i)
    } else {
        i
    };
    let a = entry_addr(b, base, i, words);
    (0..words)
        .map(|j| b.ld(Space::GlobalNc, Mt::U64, a, 8 * j as i64))
        .collect()
}

/// The address of u32 entry `i` (a u32 or u64) of `base`
pub(super) fn at32(b: &mut Body, base: Reg, i: Reg) -> Reg {
    let i = if i.class == Class::B32 {
        b.cvt(It::U64, It::U32, i)
    } else {
        i
    };
    let off = b.op2(Op2::Mul, It::U64, i, 4u64);
    b.op2(Op2::Add, It::U64, base, off)
}

/// Whether flag bit `bit` of the flags at `f` is set
pub(super) fn flag(b: &mut Body, f: Reg, bit: u32) -> Reg {
    let w = ld32(b, f, u64::from(bit / 32) * 4);
    let x = b.op2(Op2::And, It::U32, w, 1u64 << (bit % 32));
    ne32(b, x, 0)
}

/// Sets flag bit `bit` of the flags at `f`
pub(super) fn set_flag(b: &mut Body, f: Reg, bit: u32) {
    let off = u64::from(bit / 32) * 4;
    let m = 1u64 << (bit % 32);
    // most cells of a large component would set the same bit; a read first spares the atomic
    let w = ld32(b, f, off);
    let x = b.op2(Op2::And, It::U32, w, m);
    let clear = eq32(b, x, 0);
    when(b, clear, |b| {
        atom(b, Atom::Or, Class::B32, f, off, m);
    });
}

/// Folds the u64 `v` into the (min, max) pair of control words at `at`
pub(super) fn min_max(b: &mut Body, ctl: Reg, at: Slot, v: Reg) {
    atom(b, Atom::Min, Class::B64, ctl, at.offset(), v);
    atom(b, Atom::Max, Class::B64, ctl, at.after(1).offset(), v);
}
