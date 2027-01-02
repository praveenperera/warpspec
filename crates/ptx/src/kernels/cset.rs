//! The compact visited set of store/src/cset.rs: its layout, `ws_cset_has` and `ws_cset_add`,
//! and the kernels over it, `ws_filter` and `ws_vinsert`

use warpspec_abi::kernel::{self, CSET_MAX_D, CSET_MIX_1, CSET_MIX_2, CSET_PER_WORD, CSET_WIDE_NB};

use crate::isa::{
    Atom, Body, Class, Cmp, Function, Inst, It, Mt, Op1, Op2, PLogic, Reg, Space, Src,
};
use crate::kernels::frame::{
    entry, entry_addr, flush, func, kernel_params, load_state, mov, ret_with, set_to, store_state,
    tid, update,
};
use crate::kernels::key::Key;
use crate::kernels::table::slot_of;
use crate::kernels::{ERR_ENCODING, ERR_FRONTIER_FULL, ERR_SET_FULL, Kernels};

const CSET_HAS_FN: &str = "ws_cset_has";

const CSET_ADD_FN: &str = "ws_cset_add";

const CSET_WORDS: u64 = kernel::CSET_WORDS as u64;

const CSET_COUNT_SHIFT: u64 = kernel::CSET_COUNT_SHIFT as u64;

const CSET_WIDE_BITS: u64 = kernel::CSET_WIDE_BITS as u64;

const CSET_ENTRY_BITS: u64 = kernel::CSET_ENTRY_BITS as u64;

/// Where a bucket's last word is, which holds its count
const CSET_LAST: i64 = 8 * (kernel::CSET_WORDS as i64 - 1);

/// `bits` low bits set, all 64 for 64 or more
pub(super) fn mask(b: &mut Body, bits: Reg) -> Reg {
    let one = b.imm(Class::B64, 1);
    let sh = b.op2(Op2::Shl, It::U64, one, bits);
    let m = b.op2(Op2::Sub, It::U64, sh, 1);
    let all = b.setp(Cmp::Ge, It::U32, bits, 64);
    b.selp(It::U64, u64::MAX, m, all)
}

/// The compact set's geometry for `nb` buckets, as cset::Geo::new: (rbits, wbits, per)
fn geo(b: &mut Body, nb: Reg) -> (Reg, Reg, Reg) {
    let lz = b.op1(Op1::Clz, It::U64, nb);
    let k = b.op2(Op2::Sub, It::U32, 63, lz);
    let narrow = b.op2(Op2::Sub, It::U32, 64, k);
    let wide = b.setp(Cmp::Ge, It::U64, nb, CSET_WIDE_NB);
    let rbits = b.selp(It::U32, CSET_WIDE_BITS - 4, narrow, wide);
    let wbits = b.op2(Op2::Add, It::U32, rbits, 4);
    let per = b.op2(Op2::Div, It::U32, CSET_ENTRY_BITS, wbits);
    (rbits, wbits, per)
}

fn cset_mix(b: &mut Body, x: Reg) -> Reg {
    let s = b.op2(Op2::Shr, It::U64, x, 33);
    let x = b.op2(Op2::Xor, It::U64, x, s);
    let x = b.op2(Op2::Mul, It::U64, x, CSET_MIX_1);
    let s = b.op2(Op2::Shr, It::U64, x, 33);
    let x = b.op2(Op2::Xor, It::U64, x, s);
    let x = b.op2(Op2::Mul, It::U64, x, CSET_MIX_2);
    let s = b.op2(Op2::Shr, It::U64, x, 33);
    b.op2(Op2::Xor, It::U64, x, s)
}

/// `h + d`, wrapped past `nb`
fn cset_step(b: &mut Body, nb: Reg, h: Reg, d: impl Into<Src>) -> Reg {
    let j = b.op2(Op2::Add, It::U64, h, d);
    let over = b.setp(Cmp::Ge, It::U64, j, nb);
    let less = b.op2(Op2::Sub, It::U64, j, nb);
    b.selp(It::U64, less, j, over)
}

/// The remainder, home bucket and alternative bucket of `key`
fn cset_homes(b: &mut Body, nb: Reg, rbits: Reg, key: Key) -> (Reg, Reg, Reg) {
    let fp = key.reg();
    let m = mask(b, rbits);
    let rem = b.op2(Op2::And, It::U64, fp, m);
    let h1 = slot_of(b, fp, nb);
    let mix = cset_mix(b, rem);
    let nb1 = b.op2(Op2::Sub, It::U64, nb, 1);
    let off = slot_of(b, mix, nb1);
    let off = b.op2(Op2::Add, It::U64, off, 1);
    let h2 = cset_step(b, nb, h1, off);
    (rem, h1, h2)
}

/// `(rem << 4) | (c << 3) | d`
fn cset_entry(b: &mut Body, rem: Reg, c: impl Into<Src>, d: impl Into<Src>) -> Reg {
    let r = b.op2(Op2::Shl, It::U64, rem, 4);
    let c = b.op2(Op2::Shl, It::U64, c, 3);
    let x = b.op2(Op2::Or, It::U64, r, c);
    b.op2(Op2::Or, It::U64, x, d)
}

/// Whether the compact set holds `key`, a predicate; no insert may run concurrently
pub(super) fn cset_has(b: &mut Body, set: Reg, nb: Reg, key: Key) -> Reg {
    let has = b
        .call(CSET_HAS_FN, Some(Class::B32), vec![set, nb, key.reg()])
        .expect("a return register");
    b.setp(Cmp::Ne, It::U32, has, 0)
}

/// Adds `key`, which the compact set lacks and no concurrent insert adds: a predicate, false
/// when the set is full along the key's chains
fn cset_add(b: &mut Body, set: Reg, nb: Reg, key: Key) -> Reg {
    let ok = b
        .call(CSET_ADD_FN, Some(Class::B32), vec![set, nb, key.reg()])
        .expect("a return register");
    b.setp(Cmp::Ne, It::U32, ok, 0)
}

impl Kernels<'_, '_> {
    /// `ws_filter`: appends each candidate the compact set lacks to `next`, and records in
    /// `stats` one whose key trapped
    pub(super) fn filter(&self) -> Function {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(cand), Raw(n), Global(next), Global(next_len), Raw(next_cap),
            Global(set), Raw(nb), Global(stats),
        );
        let zero = b.imm(Class::B64, 0);
        let zero2 = b.imm(Class::B64, 0);
        let added = b.imm(Class::B64, 0);
        let err = b.imm(Class::B64, 0);
        let t = tid(&mut b);
        let (done, missing) = (b.label(), b.label());
        let out = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(out, true, done);
        let a = entry_addr(&mut b, cand, t, self.w);
        let s = load_state(&mut b, a, self.w);
        let key = Key::of(&mut b, &s, missing);
        let seen = cset_has(&mut b, set, nb, key);
        b.branch(seen, true, done);
        set_to(&mut b, added, 1);
        let k = b.reg(Class::B64);
        b.push(Inst::Atom {
            op: Atom::Add,
            d: k,
            a: next_len,
            off: 0,
            b: Src::Imm(1),
            c: None,
        });
        let over = b.label();
        let fits = b.setp(Cmp::Lt, It::U64, k, next_cap);
        b.branch(fits, false, over);
        let at = entry_addr(&mut b, next, k, self.w);
        store_state(&mut b, at, &s);
        b.goto(done);
        b.place(over);
        set_to(&mut b, err, ERR_FRONTIER_FULL);
        b.goto(done);
        b.place(missing);
        set_to(&mut b, err, ERR_ENCODING);
        b.place(done);
        flush(&mut b, stats, [zero, zero2, added, err]);
        b.push(Inst::Ret);
        entry("ws_filter", &names, b)
    }

    /// `ws_vinsert`: adds every state of `cur`, each new and distinct, to the compact set
    pub(super) fn vinsert(&self) -> Function {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(cur), Raw(n), Global(set), Raw(nb), Global(stats),
        );
        let lost = b.imm(Class::B64, 0);
        let zero = b.imm(Class::B64, 0);
        let zero2 = b.imm(Class::B64, 0);
        let err = b.imm(Class::B64, 0);
        let t = tid(&mut b);
        let (done, missing) = (b.label(), b.label());
        let out = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(out, true, done);
        let a = entry_addr(&mut b, cur, t, self.w);
        let s = load_state(&mut b, a, self.w);
        let key = Key::of(&mut b, &s, missing);
        let added = cset_add(&mut b, set, nb, key);
        b.branch(added, true, done);
        set_to(&mut b, lost, 1);
        set_to(&mut b, err, ERR_SET_FULL);
        b.goto(done);
        b.place(missing);
        set_to(&mut b, err, ERR_ENCODING);
        b.place(done);
        flush(&mut b, stats, [lost, zero, zero2, err]);
        b.push(Inst::Ret);
        entry("ws_vinsert", &names, b)
    }

    /// `ws_cset_has(set, nb, fp)`: whether the compact set holds `fp`, 1 or 0; no insert may
    /// run concurrently
    pub(super) fn cset_has_fn(&self) -> Function {
        let (mut f, p, r) = func(
            CSET_HAS_FN,
            &[Class::B64, Class::B64, Class::B64],
            Some(Class::B32),
        );
        let ret = r.expect("a return register");
        let b = &mut f.body;
        let (set, nb, key) = (p[0], p[1], Key::param(p[2]));
        let (rbits, wbits, per) = geo(b, nb);
        let (rem, h1, h2) = cset_homes(b, nb, rbits, key);
        let m = mask(b, wbits);
        let found = b.label();
        for c in 0..2u64 {
            let h = if c == 0 { h1 } else { h2 };
            let d = b.imm(Class::B64, 0);
            let (top, chain_end) = (b.label(), b.label());
            b.place(top);
            let past = b.setp(Cmp::Gt, It::U64, d, CSET_MAX_D);
            b.branch(past, true, chain_end);
            let j = cset_step(b, nb, h, d);
            let at = entry_addr(b, set, j, CSET_WORDS);
            let words: Vec<Reg> = (0..CSET_WORDS)
                .map(|k| b.ld(Space::Global, Mt::U64, at, 8 * k as i64))
                .collect();
            let n = b.op2(Op2::Shr, It::U64, words[words.len() - 1], CSET_COUNT_SHIFT);
            let n = b.cvt(It::U32, It::U64, n);
            let upto = b.op2(Op2::Min, It::U32, n, per);
            let want = cset_entry(b, rem, c, d);
            scan(b, &words, wbits, upto, want, m, found);
            // nothing of this chain lies past a bucket that is not full
            let short = b.setp(Cmp::Lt, It::U32, n, per);
            b.branch(short, true, chain_end);
            update(b, Op2::Add, It::U64, d, 1);
            b.goto(top);
            b.place(chain_end);
        }
        ret_with(b, ret, 0);
        b.place(found);
        ret_with(b, ret, 1);
        f
    }

    /// `ws_cset_add(set, nb, fp)`: adds `fp`, absent from the set and distinct from every
    /// concurrent insert; 0 when the set is full along its chains, else 1
    pub(super) fn cset_add_fn(&self) -> Function {
        let (mut f, p, r) = func(
            CSET_ADD_FN,
            &[Class::B64, Class::B64, Class::B64],
            Some(Class::B32),
        );
        let ret = r.expect("a return register");
        let b = &mut f.body;
        let (set, nb, key) = (p[0], p[1], Key::param(p[2]));
        let (rbits, wbits, per) = geo(b, nb);
        let (rem, h1, h2) = cset_homes(b, nb, rbits, key);
        let count_of = |b: &mut Body, h: Reg| {
            let at = entry_addr(b, set, h, CSET_WORDS);
            let w7 = b.reg(Class::B64);
            b.push(Inst::LdRelaxed {
                d: w7,
                a: at,
                off: CSET_LAST,
            });
            let n = b.op2(Op2::Shr, It::U64, w7, CSET_COUNT_SHIFT);
            b.cvt(It::U32, It::U64, n)
        };
        let c1 = count_of(b, h1);
        let c2 = count_of(b, h2);
        // the lighter of the two buckets first, which keeps chains short at high load
        let lighter = b.setp(Cmp::Lt, It::U32, c2, c1);
        let first = b.selp(It::U64, 1, 0, lighter);
        let d = b.imm(Class::B64, 0);
        let (top, full) = (b.label(), b.label());
        b.place(top);
        let past = b.setp(Cmp::Gt, It::U64, d, CSET_MAX_D);
        b.branch(past, true, full);
        for kk in 0..2u64 {
            let c = b.op2(Op2::Xor, It::U64, first, kk);
            let is_h1 = b.setp(Cmp::Eq, It::U64, c, 0);
            let h = b.selp(It::U64, h1, h2, is_h1);
            let j = cset_step(b, nb, h, d);
            let bucket = entry_addr(b, set, j, CSET_WORDS);

            // claim the bucket's next free entry, as ws_cset_claim
            let cur = b.reg(Class::B64);
            b.push(Inst::LdRelaxed {
                d: cur,
                a: bucket,
                off: CSET_LAST,
            });
            let (retry, claimed, no_room) = (b.label(), b.label(), b.label());
            b.place(retry);
            let n = b.op2(Op2::Shr, It::U64, cur, CSET_COUNT_SHIFT);
            let n = b.cvt(It::U32, It::U64, n);
            let fullb = b.setp(Cmp::Ge, It::U32, n, per);
            b.branch(fullb, true, no_room);
            let bumped = b.op2(Op2::Add, It::U64, cur, 1u64 << CSET_COUNT_SHIFT);
            let seen = b.reg(Class::B64);
            b.push(Inst::Atom {
                op: Atom::Cas,
                d: seen,
                a: bucket,
                off: CSET_LAST,
                b: Src::Reg(cur),
                c: Some(Src::Reg(bumped)),
            });
            let won = b.setp(Cmp::Eq, It::U64, seen, cur);
            b.branch(won, true, claimed);
            mov(b, cur, seen);
            b.goto(retry);

            // entry n of the bucket: write it in with atomic ors
            b.place(claimed);
            let e = cset_entry(b, rem, c, d);
            let pbits = b.op2(Op2::Mul, It::U32, n, wbits);
            let lo = b.op2(Op2::Shr, It::U32, pbits, 6);
            let sh = b.op2(Op2::And, It::U32, pbits, 63);
            let lo64 = b.cvt(It::U64, It::U32, lo);
            let word = entry_addr(b, bucket, lo64, 1);
            let low = b.op2(Op2::Shl, It::U64, e, sh);
            let x = b.reg(Class::B64);
            b.push(Inst::Atom {
                op: Atom::Or,
                d: x,
                a: word,
                off: 0,
                b: Src::Reg(low),
                c: None,
            });
            let end = b.op2(Op2::Add, It::U32, sh, wbits);
            let fits = b.setp(Cmp::Le, It::U32, end, 64);
            let ok = b.label();
            b.branch(fits, true, ok);
            let back = b.op2(Op2::Sub, It::U32, 64, sh);
            let hi = b.op2(Op2::Shr, It::U64, e, back);
            let zero = b.setp(Cmp::Eq, It::U64, hi, 0);
            b.branch(zero, true, ok);
            let y = b.reg(Class::B64);
            b.push(Inst::Atom {
                op: Atom::Or,
                d: y,
                a: word,
                off: 8,
                b: Src::Reg(hi),
                c: None,
            });
            b.place(ok);
            ret_with(b, ret, 1);
            b.place(no_room);
        }
        update(b, Op2::Add, It::U64, d, 1);
        b.goto(top);
        b.place(full);
        ret_with(b, ret, 0);
        f
    }
}

/// Branches to `found` when `want` is among the first `upto` entries of `wbits` bits in the
/// bucket's `words`, as bfs.cuh's ws_cset_scan; walking the words in a fixed order keeps
/// every word index constant, so the words stay in registers
fn scan(b: &mut Body, words: &[Reg], wbits: Reg, upto: Reg, want: Reg, m: Reg, found: u32) {
    let i = b.imm(Class::B32, 0);
    let p = b.imm(Class::B32, 0);
    let zero = b.imm(Class::B64, 0);
    for k in 0..CSET_WORDS as usize {
        let lo = words[k];
        let hi = if k + 1 < words.len() {
            words[k + 1]
        } else {
            zero
        };
        let end = (k as u64 + 1) * 64;
        for _ in 0..CSET_PER_WORD {
            let skip = b.label();
            let more = b.setp(Cmp::Lt, It::U32, i, upto);
            let here = b.setp(Cmp::Lt, It::U32, p, end);
            let go = b.plogic(PLogic::And, more, here);
            b.branch(go, false, skip);
            let sh = b.op2(Op2::Sub, It::U32, p, k as u64 * 64);
            let v = b.op2(Op2::Shr, It::U64, lo, sh);
            // an entry that runs into the next word, sh > 0 here since an entry is at most
            // 64 bits
            let end_bit = b.op2(Op2::Add, It::U32, sh, wbits);
            let spans = b.setp(Cmp::Gt, It::U32, end_bit, 64);
            let back = b.op2(Op2::Sub, It::U32, 64, sh);
            let top = b.op2(Op2::Shl, It::U64, hi, back);
            let joined = b.op2(Op2::Or, It::U64, v, top);
            let v = b.selp(It::U64, joined, v, spans);
            let v = b.op2(Op2::And, It::U64, v, m);
            let hit = b.setp(Cmp::Eq, It::U64, v, want);
            b.branch(hit, true, found);
            update(b, Op2::Add, It::U32, i, 1);
            update(b, Op2::Add, It::U32, p, wbits);
            b.place(skip);
        }
    }
}
