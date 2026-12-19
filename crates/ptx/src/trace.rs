//! The counterexample kernels of the search's module, bfs.cuh's `ws_tr_*`: what the host
//! needs to rebuild a level's edges after the search found a violation
//!
//! - `ws_tr_eval(cur, n, fp, code)`: each state's fingerprint and `invariants_hold` code
//! - `ws_tr_count(cur, n, kids, generated, over, over_site, npruned)`: per state, its
//!   successors kept (one per copy a build counts), what `successors` returns, the slot of
//!   the first build that overflowed or whose pruned sequence was cut short (`u32::MAX` for
//!   none) with the overflow site it left (`TRUNCATED_SITE` for a cut, `FORK_SITE` for a
//!   count past `MULT_MAX`, `NO_SITE` for none), and the builds whose pruned successor failed
//!   an invariant; each count saturates at `u32::MAX`
//! - `ws_tr_emit(cur, n, first, out, fp, code, slot, pfirst, pcode, pslot, pafter, pit)`: per
//!   state, from index `first[i]` on, each kept successor's words, fingerprint, invariant code
//!   and slot, and from index `pfirst[i]` on each pruned one that failed an invariant: its
//!   code, slot, kept-before count and the cursor its slot built it from, `max(FAM, 1)` words
//!
//! - `ws_tr_ordered(cur, n, first, slot, copy, outcome, code, site, cursor, words, key, inv)`:
//!   per state, from record `first[i]` on, one record per copy of every enabled build in the
//!   order the ordered walk (`traced_ordered`) reports them, as many as `ws_tr_count` counts
//!   generated: its slot, copy, the `TracedBuild` outcome, code and site the walk decided, the
//!   cursor before the build (`max(FAM, 1)` words) and the successor's words, and for a kept
//!   successor its fingerprint and `invariants_hold` code (0 for any other)
//!
//! Every parameter is 8 bytes, a pointer or a u64; `kids`, `generated`, `over`, `npruned`,
//! `code`, `slot`, `pcode`, `pslot`, `pafter`, `copy`, `outcome` and `inv` are u32 arrays, the
//! rest u64. One thread takes one state. The successors come in the order `successors` emits
//! them, with the slot of each: the kernels inline the model's trace walks (which
//! warpspec-lir writes once for every backend) and differ only in the sink their events go to.
//! A pruned successor's invariants are never computed: the walk's `pruned` gives its code

use warpspec_abi::TracedBuild;
use warpspec_lir::traced::TraceWalk;

use crate::isa::{Body, Class, Cmp, Function, Inst, It, Mt, Op2, PLogic, Reg, Space, Src};
use crate::kernels::{
    FINGERPRINT_FN, INVARIANTS_FN, Kernels, entry, entry_addr, load_state, mov, params,
    store_state, tid, update,
};
use crate::lower::{DataSet, PrunedCodes, R, Sink, TraceArgs, Val, translate};

/// The overflow sites the count kernel names beside the generator's own, from `warpspec-abi`:
/// no overflow, and a sequence a pruned successor cut short
pub(crate) const NO_SITE: u64 = warpspec_abi::NO_SITE;
pub(crate) const TRUNCATED_SITE: u64 = warpspec_abi::TRUNCATED_SITE;

fn state_val(s: &[Reg]) -> Val {
    Val::Agg(s.iter().map(|&r| Val::S(r)).collect())
}

/// `acc += add` on u32s, held at `u32::MAX` once the sum passes it
fn saturating_add(b: &mut Body, acc: Reg, add: impl Into<Src>) {
    let sum = b.op2(Op2::Add, It::U32, acc, add);
    let wrapped = b.setp(Cmp::Lt, It::U32, sum, acc);
    b.push(Inst::Selp {
        t: It::U32,
        d: acc,
        a: Src::Imm(u64::from(u32::MAX)),
        b: Src::Reg(sum),
        p: wrapped,
    });
}

/// Stores the u32 `v` at element `i` of the u32 array `base`
fn store_u32(b: &mut Body, base: Reg, i: Reg, v: impl Into<Src>) {
    let off = b.op2(Op2::Mul, It::U64, i, 4);
    let a = b.op2(Op2::Add, It::U64, base, off);
    b.push(Inst::St {
        sp: Space::Global,
        mt: Mt::U32,
        a,
        off: 0,
        v: v.into(),
    });
}

/// `d = k` when `p` holds and neither `d` nor `other` is set yet, the first build to report
/// taking it; whether it took it
fn first_of(b: &mut Body, d: Reg, other: Reg, p: Reg, k: Reg) -> Reg {
    let unset = b.setp(Cmp::Eq, It::U32, d, u64::from(u32::MAX));
    let free = b.setp(Cmp::Eq, It::U32, other, u64::from(u32::MAX));
    let take = b.plogic(PLogic::And, p, unset);
    let take = b.plogic(PLogic::And, take, free);
    b.push(Inst::Selp {
        t: It::U32,
        d,
        a: Src::Reg(k),
        b: Src::Reg(d),
        p: take,
    });
    take
}

/// `ws_tr_count`'s sink: the counts and the first build that stops the search
struct CountSink {
    codes: PrunedCodes,
    kids: Reg,
    over: Reg,
    /// The first pruned sequence cut short; of it and `over`, only the build the walk meets
    /// first is set, as the CPU runner names it
    trunc: Reg,
    /// The overflow site the build at `over` left
    site: Reg,
    npruned: Reg,
}

impl Sink for CountSink {
    fn generated(&self, _: &mut Body) {}
    fn overflow(&self, _: &mut Body) {}
    fn emit(&self, _: &mut Body, _: Vec<Reg>) {}
    fn pruned(&self, _: &mut Body, _: Reg) {}

    fn trace(&self, b: &mut Body, ev: TraceArgs) -> R<Reg> {
        match ev {
            // saturating, so the host refuses a state whose kept copies pass a u32 rather
            // than lay out a wrapped count the emit pass writes past
            TraceArgs::Kept { copies, .. } => saturating_add(b, self.kids, copies),
            TraceArgs::Overflow { slot, site, .. } => {
                let yes = b.imm(Class::Pred, 1);
                let took = first_of(b, self.over, self.trunc, yes, slot);
                b.push(Inst::Selp {
                    t: It::U64,
                    d: self.site,
                    a: Src::Reg(site),
                    b: Src::Reg(self.site),
                    p: took,
                });
            }
            TraceArgs::Pruned { slot, code, .. } => {
                let (truncated, inv) = self.codes.classify(b, code);
                first_of(b, self.trunc, self.over, truncated, slot);
                let add = b.selp(It::U32, 1, 0, inv);
                saturating_add(b, self.npruned, add);
            }
            TraceArgs::Build { .. } => {
                return Err("ws_tr_count walks the full walk, which reports no builds".into());
            }
        }
        Ok(b.imm(Class::Pred, 0))
    }
}

/// `ws_tr_emit`'s sink: each kept successor's record, and each pruned one's that failed an
/// invariant
struct EmitSink {
    codes: PrunedCodes,
    w: u64,
    /// The state's first record, and the next one
    base_at: Reg,
    at: Reg,
    /// The next pruned record
    pat: Reg,
    out: Reg,
    fp: Reg,
    code: Reg,
    slot: Reg,
    pcode: Reg,
    pslot: Reg,
    pafter: Reg,
    pit: Reg,
}

impl Sink for EmitSink {
    fn generated(&self, _: &mut Body) {}
    fn overflow(&self, _: &mut Body) {}
    fn emit(&self, _: &mut Body, _: Vec<Reg>) {}
    fn pruned(&self, _: &mut Body, _: Reg) {}

    fn trace(&self, b: &mut Body, ev: TraceArgs) -> R<Reg> {
        match ev {
            TraceArgs::Kept {
                slot,
                copies,
                state,
            } => {
                let fp = b
                    .call(FINGERPRINT_FN, Some(Class::B64), state.clone())
                    .expect("a return register");
                let code = b
                    .call(INVARIANTS_FN, Some(Class::B32), state.clone())
                    .expect("a return register");
                // one record per copy TLC counts, as `successors` emits each
                let left = b.copy(copies);
                let (top, end) = (b.label(), b.label());
                b.place(top);
                let gone = b.setp(Cmp::Eq, It::U32, left, 0);
                b.branch(gone, true, end);
                update(b, Op2::Sub, It::U32, left, 1);
                let a = entry_addr(b, self.out, self.at, self.w);
                store_state(b, a, &state);
                let a = entry_addr(b, self.fp, self.at, 1);
                store_state(b, a, &[fp]);
                store_u32(b, self.code, self.at, code);
                store_u32(b, self.slot, self.at, slot);
                update(b, Op2::Add, It::U64, self.at, 1);
                b.goto(top);
                b.place(end);
            }
            TraceArgs::Overflow { .. } => {}
            TraceArgs::Pruned { slot, code, cursor } => {
                let skip = b.label();
                let (_, inv) = self.codes.classify(b, code);
                b.branch(inv, false, skip);
                store_u32(b, self.pcode, self.pat, code);
                store_u32(b, self.pslot, self.pat, slot);
                let diff = b.op2(Op2::Sub, It::U64, self.at, self.base_at);
                let after = b.cvt(It::U32, It::U64, diff);
                store_u32(b, self.pafter, self.pat, after);
                let a = entry_addr(b, self.pit, self.pat, cursor.len() as u64);
                store_state(b, a, &cursor);
                update(b, Op2::Add, It::U64, self.pat, 1);
                b.place(skip);
            }
            TraceArgs::Build { .. } => {
                return Err("ws_tr_emit walks the full walk, which reports no builds".into());
            }
        }
        Ok(b.imm(Class::Pred, 0))
    }
}

/// `ws_tr_ordered`'s sink: one record per copy of each build the ordered walk reports
struct OrderedSink {
    /// The next record
    at: Reg,
    slot: Reg,
    copy: Reg,
    outcome: Reg,
    code: Reg,
    site: Reg,
    cursor: Reg,
    words: Reg,
    key: Reg,
    inv: Reg,
}

impl Sink for OrderedSink {
    fn generated(&self, _: &mut Body) {}
    fn overflow(&self, _: &mut Body) {}
    fn emit(&self, _: &mut Body, _: Vec<Reg>) {}
    fn pruned(&self, _: &mut Body, _: Reg) {}

    fn trace(&self, b: &mut Body, ev: TraceArgs) -> R<Reg> {
        let TraceArgs::Build {
            slot,
            copies,
            outcome,
            code,
            site,
            cursor,
            state,
        } = ev
        else {
            return Err(format!("{ev:?}: an event the ordered walk does not report"));
        };
        // only a kept successor is fingerprinted and checked: another's words may be partial
        let (key, inv) = (b.imm(Class::B64, 0), b.imm(Class::B32, 0));
        let other = b.label();
        let kept = b.setp(
            Cmp::Eq,
            It::U32,
            outcome,
            u64::from(TracedBuild::Kept.as_wire()),
        );
        b.branch(kept, false, other);
        let fp = b
            .call(FINGERPRINT_FN, Some(Class::B64), state.clone())
            .expect("a return register");
        mov(b, key, fp);
        let c = b
            .call(INVARIANTS_FN, Some(Class::B32), state.clone())
            .expect("a return register");
        mov(b, inv, c);
        b.place(other);
        // one record per copy TLC counts, as the count pass counts them generated
        let n = b.imm(Class::B32, 0);
        let (top, end) = (b.label(), b.label());
        b.place(top);
        let gone = b.setp(Cmp::Ge, It::U32, n, copies);
        b.branch(gone, true, end);
        store_u32(b, self.slot, self.at, slot);
        store_u32(b, self.copy, self.at, n);
        store_u32(b, self.outcome, self.at, outcome);
        store_u32(b, self.code, self.at, code);
        store_u32(b, self.inv, self.at, inv);
        for (base, words) in [
            (self.site, std::slice::from_ref(&site)),
            (self.key, std::slice::from_ref(&key)),
            (self.cursor, cursor.as_slice()),
            (self.words, state.as_slice()),
        ] {
            let a = entry_addr(b, base, self.at, words.len() as u64);
            store_state(b, a, words);
        }
        update(b, Op2::Add, It::U32, n, 1);
        update(b, Op2::Add, It::U64, self.at, 1);
        b.goto(top);
        b.place(end);
        Ok(b.imm(Class::Pred, 0))
    }
}

impl<'m> Kernels<'_, 'm> {
    /// The state of thread `t` of a kernel over `cur`, going to `done` past `n`
    fn state_of(&self, b: &mut Body, cur: Reg, n: Reg, done: u32) -> (Reg, Vec<Reg>) {
        let t = tid(b);
        let out = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(out, true, done);
        let a = entry_addr(b, cur, t, self.w);
        (t, load_state(b, a, self.w))
    }

    /// The model's trace walk from the state `s`, its events to `sink`: what `successors`
    /// returns
    fn walk(
        &self,
        data: &mut DataSet,
        b: &mut Body,
        which: TraceWalk,
        s: &[Reg],
        sink: &dyn Sink,
    ) -> R<Reg> {
        let f = self.cx.func(which.name())?;
        match translate(self.cx, data, b, f, vec![state_val(s)], Some(sink))? {
            Val::S(n) if n.class == Class::B32 => Ok(n),
            _ => Err("the trace walk returns no u32".into()),
        }
    }

    /// `ws_tr_eval(cur, n, fp, code)`
    pub(crate) fn tr_eval(&self) -> Function {
        const P: [&str; 4] = ["p_cur", "p_n", "p_fp", "p_code"];
        let mut b = Body::default();
        let p = params(&mut b, &P, &[true, false, true, true]);
        let done = b.label();
        let (t, s) = self.state_of(&mut b, p[0], p[1], done);
        let fp = b
            .call(FINGERPRINT_FN, Some(Class::B64), s.clone())
            .expect("a return register");
        let at = entry_addr(&mut b, p[2], t, 1);
        store_state(&mut b, at, &[fp]);
        let c = b
            .call(INVARIANTS_FN, Some(Class::B32), s)
            .expect("a return register");
        store_u32(&mut b, p[3], t, c);
        b.place(done);
        b.push(Inst::Ret);
        entry("ws_tr_eval", &P, b)
    }

    /// `ws_tr_count(cur, n, kids, generated, over, over_site, npruned)`
    pub(crate) fn tr_count(&self, data: &mut DataSet) -> R<Function> {
        const P: [&str; 7] = [
            "p_cur",
            "p_n",
            "p_kids",
            "p_generated",
            "p_over",
            "p_over_site",
            "p_npruned",
        ];
        let mut b = Body::default();
        let p = params(&mut b, &P, &[true, false, true, true, true, true, true]);
        let done = b.label();
        let (t, s) = self.state_of(&mut b, p[0], p[1], done);
        let sink = CountSink {
            codes: self.pruned,
            kids: b.imm(Class::B32, 0),
            over: b.imm(Class::B32, u64::from(u32::MAX)),
            trunc: b.imm(Class::B32, u64::from(u32::MAX)),
            site: b.imm(Class::B64, NO_SITE),
            npruned: b.imm(Class::B32, 0),
        };
        let generated = self.walk(data, &mut b, TraceWalk::Full, &s, &sink)?;
        let CountSink {
            kids,
            over,
            trunc,
            site,
            npruned,
            ..
        } = sink;
        let none = b.setp(Cmp::Eq, It::U32, over, u64::from(u32::MAX));
        // a sequence cut short names TRUNCATED_SITE, as the CPU runner names it
        let cut = b.setp(Cmp::Ne, It::U32, trunc, u64::from(u32::MAX));
        let cut_site = b.selp(It::U64, TRUNCATED_SITE, NO_SITE, cut);
        b.push(Inst::Selp {
            t: It::U64,
            d: site,
            a: Src::Reg(cut_site),
            b: Src::Reg(site),
            p: none,
        });
        b.push(Inst::Selp {
            t: It::U32,
            d: over,
            a: Src::Reg(trunc),
            b: Src::Reg(over),
            p: none,
        });
        for (base, v) in [
            (p[2], kids),
            (p[3], generated),
            (p[4], over),
            (p[6], npruned),
        ] {
            store_u32(&mut b, base, t, v);
        }
        let a = entry_addr(&mut b, p[5], t, 1);
        store_state(&mut b, a, &[site]);
        b.place(done);
        b.push(Inst::Ret);
        Ok(entry("ws_tr_count", &P, b))
    }

    /// `ws_tr_emit(cur, n, first, out, fp, code, slot, pfirst, pcode, pslot, pafter, pit)`
    pub(crate) fn tr_emit(&self, data: &mut DataSet) -> R<Function> {
        const P: [&str; 12] = [
            "p_cur", "p_n", "p_first", "p_out", "p_fp", "p_code", "p_slot", "p_pfirst", "p_pcode",
            "p_pslot", "p_pafter", "p_pit",
        ];
        let mut b = Body::default();
        let mut ptrs = [true; 12];
        ptrs[1] = false;
        let p = params(&mut b, &P, &ptrs);
        let done = b.label();
        let (t, s) = self.state_of(&mut b, p[0], p[1], done);
        let a = entry_addr(&mut b, p[2], t, 1);
        let base_at = b.ld(Space::GlobalNc, Mt::U64, a, 0);
        let base_at = b.copy(base_at);
        let at = b.copy(base_at);
        let a = entry_addr(&mut b, p[7], t, 1);
        let pat = b.ld(Space::GlobalNc, Mt::U64, a, 0);
        let pat = b.copy(pat);
        let sink = EmitSink {
            codes: self.pruned,
            w: self.w,
            base_at,
            at,
            pat,
            out: p[3],
            fp: p[4],
            code: p[5],
            slot: p[6],
            pcode: p[8],
            pslot: p[9],
            pafter: p[10],
            pit: p[11],
        };
        self.walk(data, &mut b, TraceWalk::Full, &s, &sink)?;
        b.place(done);
        b.push(Inst::Ret);
        Ok(entry("ws_tr_emit", &P, b))
    }

    /// `ws_tr_ordered(cur, n, first, slot, copy, outcome, code, site, cursor, words, key, inv)`
    pub(crate) fn tr_ordered(&self, data: &mut DataSet) -> R<Function> {
        const P: [&str; 12] = [
            "p_cur",
            "p_n",
            "p_first",
            "p_slot",
            "p_copy",
            "p_outcome",
            "p_code",
            "p_site",
            "p_cursor",
            "p_words",
            "p_key",
            "p_inv",
        ];
        let mut b = Body::default();
        let mut ptrs = [true; 12];
        ptrs[1] = false;
        let p = params(&mut b, &P, &ptrs);
        let done = b.label();
        let (t, s) = self.state_of(&mut b, p[0], p[1], done);
        let a = entry_addr(&mut b, p[2], t, 1);
        let at = b.ld(Space::GlobalNc, Mt::U64, a, 0);
        let sink = OrderedSink {
            at: b.copy(at),
            slot: p[3],
            copy: p[4],
            outcome: p[5],
            code: p[6],
            site: p[7],
            cursor: p[8],
            words: p[9],
            key: p[10],
            inv: p[11],
        };
        self.walk(data, &mut b, TraceWalk::Ordered, &s, &sink)?;
        b.place(done);
        b.push(Inst::Ret);
        Ok(entry("ws_tr_ordered", &P, b))
    }
}
