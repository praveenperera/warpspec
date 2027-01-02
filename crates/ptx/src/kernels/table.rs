//! The exact visited set: the open-addressing table of fingerprints, the dense bitmap of
//! one-word states, and `ws_rehash`

use warpspec_abi::kernel;

use crate::isa::{Atom, Body, Class, Cmp, Function, Inst, It, Mt, Op2, Reg, Space, Src};
use crate::kernels::frame::{
    entry, entry_addr, flush, kernel_params, next_index, skip_idle_warp, stride_loop, update,
};
use crate::kernels::key::Key;
use crate::kernels::{ERR_TABLE_FULL, Kernels};

/// A probe sequence this long means the table is effectively full
pub(crate) const MAX_PROBE: u64 = kernel::MAX_PROBE as u64;

/// Probes the table at `table` of `cap` slots for `key` as bfs.cuh's ws_insert, going to
/// `present` when it holds `key`, `added` when this call put it there and `full` when the
/// probe window is, or, given the launch's error bits `err_word`, once another thread found
/// the table full
#[allow(clippy::too_many_arguments)]
pub(super) fn insert(
    b: &mut Body,
    table: Reg,
    cap: Reg,
    key: Key,
    err_word: Option<Reg>,
    present: u32,
    added: u32,
    full: u32,
) {
    let fp = key.reg();
    let i = slot_of(b, fp, cap);
    let i = b.copy(i);
    // past every slot of a small table the window holds nothing more
    let window = b.op2(Op2::Min, It::U64, cap, MAX_PROBE);
    let probes = b.imm(Class::B64, 0);
    let (top, next_slot) = (b.label(), b.label());
    b.place(top);
    let out = b.setp(Cmp::Ge, It::U64, probes, window);
    b.branch(out, true, full);
    if let Some(e) = err_word {
        poll_full(b, probes, e, full);
    }
    let at = entry_addr(b, table, i, 1);
    let cur = b.reg(Class::B64);
    b.push(Inst::LdRelaxed {
        d: cur,
        a: at,
        off: 0,
    });
    let same = b.setp(Cmp::Eq, It::U64, cur, fp);
    b.branch(same, true, present);
    let taken = b.setp(Cmp::Ne, It::U64, cur, 0);
    b.branch(taken, true, next_slot);
    let seen = b.reg(Class::B64);
    b.push(Inst::Atom {
        op: Atom::Cas,
        d: seen,
        a: at,
        off: 0,
        b: Src::Imm(0),
        c: Some(Src::Reg(fp)),
    });
    let won = b.setp(Cmp::Eq, It::U64, seen, 0);
    b.branch(won, true, added);
    let same = b.setp(Cmp::Eq, It::U64, seen, fp);
    b.branch(same, true, present);
    b.place(next_slot);
    update(b, Op2::Add, It::U64, i, 1);
    let wrap = b.setp(Cmp::Eq, It::U64, i, cap);
    b.push(Inst::Selp {
        t: It::U64,
        d: i,
        a: Src::Imm(0),
        b: Src::Reg(i),
        p: wrap,
    });
    update(b, Op2::Add, It::U64, probes, 1);
    b.goto(top);
}

/// Sets the bit of the one-word state `key` in the dense bitmap `bits` of `words` words, as
/// bfs.cuh's ws_dense_insert: goes to `present` when it was set already, `added` when this call
/// set it and `full` when the key lies past the bitmap. Every key, 0 included, is a state
pub(super) fn dense_insert(
    b: &mut Body,
    bits: Reg,
    words: Reg,
    key: Reg,
    present: u32,
    added: u32,
    full: u32,
) {
    let w = b.op2(Op2::Shr, It::U64, key, 6);
    let past = b.setp(Cmp::Ge, It::U64, w, words);
    b.branch(past, true, full);
    let at = entry_addr(b, bits, w, 1);
    let bit = b.op2(Op2::And, It::U64, key, 63);
    let bit = b.cvt(It::U32, It::U64, bit);
    let one = b.imm(Class::B64, 1);
    let mask = b.op2(Op2::Shl, It::U64, one, bit);
    let old = b.reg(Class::B64);
    b.push(Inst::Atom {
        op: Atom::Or,
        d: old,
        a: at,
        off: 0,
        b: Src::Reg(mask),
        c: None,
    });
    let had = b.op2(Op2::And, It::U64, old, mask);
    let seen = b.setp(Cmp::Ne, It::U64, had, 0);
    b.branch(seen, true, present);
    b.goto(added);
}

/// Read-only probe of `table` (`cap` slots) for `key`, branching to `present` if found or
/// `absent` if an empty slot is reached or the probe window expires. Must only run while no
/// thread writes to `table`.
pub(super) fn contains(b: &mut Body, table: Reg, cap: Reg, key: Key, present: u32, absent: u32) {
    let fp = key.reg();
    let i = slot_of(b, fp, cap);
    let window = b.op2(Op2::Min, It::U64, cap, MAX_PROBE);
    let probes = b.imm(Class::B64, 0);
    let top = b.label();
    b.place(top);
    let out = b.setp(Cmp::Ge, It::U64, probes, window);
    b.branch(out, true, absent);
    let at = entry_addr(b, table, i, 1);
    let cur = b.ld(Space::GlobalNc, Mt::U64, at, 0);
    let same = b.setp(Cmp::Eq, It::U64, cur, fp);
    b.branch(same, true, present);
    let empty = b.setp(Cmp::Eq, It::U64, cur, 0);
    b.branch(empty, true, absent);
    update(b, Op2::Add, It::U64, i, 1);
    let wrap = b.setp(Cmp::Eq, It::U64, i, cap);
    b.push(Inst::Selp {
        t: It::U64,
        d: i,
        a: Src::Imm(0),
        b: Src::Reg(i),
        p: wrap,
    });
    update(b, Op2::Add, It::U64, probes, 1);
    b.goto(top);
}

/// Goes to `full` once the error bits at `err_word` say the table is full, reading them as
/// `POLL_MASK` spaces them: near full every probe walks most of the window, so a thread stops with the
/// rest, and short probes never reach the load
pub(crate) fn poll_full(b: &mut Body, probes: Reg, err_word: Reg, full: u32) {
    let probe = b.label();
    let t = if probes.class == Class::B32 {
        It::U32
    } else {
        It::U64
    };
    let k = b.op2(Op2::And, t, probes, u64::from(kernel::POLL_MASK));
    let due = b.setp(Cmp::Eq, t, k, u64::from(kernel::POLL_MASK));
    b.branch(due, false, probe);
    let e = b.reg(Class::B64);
    b.push(Inst::LdRelaxed {
        d: e,
        a: err_word,
        off: 0,
    });
    let f = b.op2(Op2::And, It::U64, e, ERR_TABLE_FULL);
    let stopped = b.setp(Cmp::Ne, It::U64, f, 0);
    b.branch(stopped, true, full);
    b.place(probe);
}

/// Publishes a full table in the error bits at `err_word` at once, rather than at the
/// flush, so every other warp stops probing
pub(crate) fn publish_full(b: &mut Body, err_word: Reg) {
    let d = b.reg(Class::B64);
    b.push(Inst::Atom {
        op: Atom::Or,
        d,
        a: err_word,
        off: 0,
        b: Src::Imm(ERR_TABLE_FULL),
        c: None,
    });
}

/// `((fp >> 32) * n) >> 32`, the start slot of `fp` among `n`, n <= 2^32
pub(crate) fn slot_of(b: &mut Body, fp: Reg, n: impl Into<Src>) -> Reg {
    let hi = b.op2(Op2::Shr, It::U64, fp, 32);
    let p = b.op2(Op2::Mul, It::U64, hi, n);
    b.op2(Op2::Shr, It::U64, p, 32)
}

impl Kernels<'_, '_> {
    /// `ws_rehash(old, old_cap, table, cap, stats)`: inserts every fingerprint of the table
    /// `old` into `table`, grid-stride, counting in stats [moved, already there, 0, error
    /// bits]; a key `table` has no room for sets [`ERR_TABLE_FULL`]
    pub(super) fn rehash(&self) -> Function {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(old), Raw(old_cap), Global(table), Raw(cap), Global(stats),
        );
        let moved = b.imm(Class::B64, 0);
        let dup = b.imm(Class::B64, 0);
        let zero = b.imm(Class::B64, 0);
        let err = b.imm(Class::B64, 0);
        let skip = b.label();
        skip_idle_warp(&mut b, old_cap, skip);
        let (i, top, done) = stride_loop(&mut b, old_cap);
        let (next, present, added, full) = (b.label(), b.label(), b.label(), b.label());
        let key = Key::read_slot(&mut b, old, i, next);
        insert(&mut b, table, cap, key, None, present, added, full);
        b.place(present);
        update(&mut b, Op2::Add, It::U64, dup, 1);
        b.goto(next);
        b.place(added);
        update(&mut b, Op2::Add, It::U64, moved, 1);
        b.goto(next);
        b.place(full);
        update(&mut b, Op2::Or, It::U64, err, ERR_TABLE_FULL);
        b.place(next);
        next_index(&mut b, i, top);
        b.place(done);
        flush(&mut b, stats, [moved, dup, zero, err]);
        b.place(skip);
        b.push(Inst::Ret);
        entry("ws_rehash", &names, b)
    }
}
