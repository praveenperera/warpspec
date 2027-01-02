//! The search under SYMMETRY or VIEW, which keeps the state one worker would reach first:
//! `ws_seed` in Init's order, `ws_expand_sym` and `ws_sym_commit`

use warpspec_abi::SATURATED;
use warpspec_abi::kernel::cuda::{FLAG_CSET, FLAG_DEADLOCK, FLAG_DEFER_INV, ST_ERR};

use crate::isa::{Atom, Body, Class, Cmp, Function, Inst, It, Mt, Op2, Reg, Space, Src};
use crate::kernels::cset::cset_has;
use crate::kernels::frame::{
    Param, entry, entry_addr, kernel_params, load_state, mov, next_index, skip_idle_warp,
    store_state, stride_loop, tid, update,
};
use crate::kernels::key::Key;
use crate::kernels::model::{invariant_code, state_val};
use crate::kernels::table::{contains, insert, publish_full};
use crate::kernels::tally::Failures;
use crate::kernels::{ERR_ENCODING, ERR_FRONTIER_FULL, ERR_TABLE_FULL, Kernels};
use crate::lower::{DataSet, PrunedCodes, R, Sink, Val, translate};

/// Sink for deterministic SYMMETRY/VIEW span expansion (`ws_expand_sym`): probes the read-only
/// visited set (FpTable or CSet) and writes non-visited candidates with `(parent << 32) | ord`
struct SymSink {
    visited: Reg,
    cap_or_nb: Reg,
    use_cset: Reg,
    cand: Reg,
    cand_fp: Reg,
    cand_key: Reg,
    cand_len: Reg,
    cand_cap: Reg,
    parent: Reg,
    ord: Reg,
    gen_all: Reg,
    gen_in: Reg,
    fail: Failures,
    pruned: PrunedCodes,
}

impl Sink for SymSink {
    fn generated(&self, b: &mut Body) {
        update(b, Op2::Add, It::U64, self.gen_all, 1);
    }

    fn overflow(&self, b: &mut Body) {
        self.fail.add(b, ERR_ENCODING);
    }

    fn emit(&self, b: &mut Body, state: Vec<Reg>) {
        let w = state.len() as u64;
        update(b, Op2::Add, It::U64, self.gen_in, 1);
        let key = Key::of(b, &state);
        let done = b.label();
        let emit_cand = b.label();
        let no_probe = b.setp(Cmp::Eq, It::U64, self.cap_or_nb, 0);
        b.branch(no_probe, true, emit_cand);
        let probe_cset = b.label();
        b.branch(self.use_cset, true, probe_cset);
        contains(b, self.visited, self.cap_or_nb, key, done, emit_cand);

        b.place(probe_cset);
        let seen = cset_has(b, self.visited, self.cap_or_nb, key);
        b.branch(seen, true, done);

        b.place(emit_cand);
        let my_ord = b.copy(self.ord);
        let inc = b.op2(Op2::Add, It::U32, self.ord, 1);
        let sat = b.setp(Cmp::Lt, It::U32, self.ord, u64::from(SATURATED));
        b.push(Inst::Selp {
            t: It::U32,
            d: self.ord,
            a: Src::Reg(inc),
            b: Src::Reg(self.ord),
            p: sat,
        });
        let k = b.reg(Class::B64);
        b.push(Inst::Atom {
            op: Atom::Add,
            d: k,
            a: self.cand_len,
            off: 0,
            b: Src::Imm(1),
            c: None,
        });
        let over = b.label();
        let fits = b.setp(Cmp::Lt, It::U64, k, self.cand_cap);
        b.branch(fits, false, over);
        let at = entry_addr(b, self.cand, k, w);
        store_state(b, at, &state);
        key.store(b, self.cand_fp, k);
        let hi = b.op2(Op2::Shl, It::U64, self.parent, 32);
        let lo = b.cvt(It::U64, It::U32, my_ord);
        let rank = b.op2(Op2::Or, It::U64, hi, lo);
        let rank_at = entry_addr(b, self.cand_key, k, 1);
        store_state(b, rank_at, &[rank]);
        b.goto(done);
        b.place(over);
        self.fail.add(b, ERR_FRONTIER_FULL);
        b.place(done);
    }

    fn pruned(&self, b: &mut Body, code: Reg) {
        self.fail.pruned(b, self.pruned, code);
    }
}

impl Kernels<'_, '_> {
    /// `ws_seed` under SYMMETRY or VIEW: inserts the initial states on one thread, in Init's
    /// order, as TLC keeps the first state Init lists for each orbit or view key
    pub(super) fn ordered_seed(&self) -> Function {
        let mut b = Body::default();
        let (cur, n, sink, stats, _, _) = self.level_prologue(&mut b);
        // only thread 0 works, so only its warp, and only for a level that has states
        let skip = b.label();
        let busy = b.op2(Op2::Min, It::U64, n, 1);
        skip_idle_warp(&mut b, busy, skip);
        let t = tid(&mut b);
        let done = b.label();
        let other = b.setp(Cmp::Ne, It::U64, t, 0);
        b.branch(other, true, done);
        let i = b.imm(Class::B64, 0);
        let top = b.label();
        b.place(top);
        let end = b.setp(Cmp::Ge, It::U64, i, n);
        b.branch(end, true, done);
        let a = entry_addr(&mut b, cur, i, self.w);
        self.emit_at(&mut b, &sink, a);
        update(&mut b, Op2::Add, It::U64, i, 1);
        b.goto(top);
        b.place(done);
        Self::level_epilogue(&mut b, &sink, stats, skip);
        entry("ws_seed", &Self::LEVEL.map(Param::name), b)
    }

    /// `ws_expand_sym`: expands `cur[base_in..base_in + n]` in parallel under SYMMETRY or VIEW
    /// against the read-only visited set, tagging non-visited candidates with `(local_parent << 32) | ord`
    pub(super) fn expand_sym(&self, data: &mut DataSet) -> R<Function> {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(cur), Raw(base_in), Raw(n), Global(cand), Global(cand_fp),
            Global(cand_key), Global(cand_len), Raw(cand_cap), Raw(visited),
            Raw(cap_or_nb), Global(stats), Raw(flags),
        );
        let visited_raw = visited;
        let skip = b.label();
        skip_idle_warp(&mut b, n, skip);
        let visited = b.imm(Class::B64, 0);
        let got_vis = b.label();
        let no_vis = b.setp(Cmp::Eq, It::U64, cap_or_nb, 0);
        b.branch(no_vis, true, got_vis);
        let vg = b.reg(Class::B64);
        b.push(Inst::CvtaGlobal {
            d: vg,
            a: visited_raw,
        });
        mov(&mut b, visited, vg);
        b.place(got_vis);

        let dl = b.op2(Op2::And, It::U64, flags, FLAG_DEADLOCK);
        let check = b.setp(Cmp::Ne, It::U64, dl, 0);
        let cs = b.op2(Op2::And, It::U64, flags, FLAG_CSET);
        let use_cset = b.setp(Cmp::Ne, It::U64, cs, 0);
        let sink = SymSink {
            visited,
            cap_or_nb,
            use_cset,
            cand,
            cand_fp,
            cand_key,
            cand_len,
            cand_cap,
            parent: b.imm(Class::B64, 0),
            ord: b.imm(Class::B32, 0),
            gen_all: b.imm(Class::B64, 0),
            gen_in: b.imm(Class::B64, 0),
            fail: Failures::new(&mut b),
            pruned: self.pruned,
        };
        let (i, top, done) = stride_loop(&mut b, n);
        mov(&mut b, sink.parent, i);
        mov(&mut b, sink.ord, 0u64);
        let src_idx = b.op2(Op2::Add, It::U64, base_in, i);
        let a = entry_addr(&mut b, cur, src_idx, self.w);
        let s = load_state(&mut b, a, self.w);
        let f = self.cx.func("successors")?;
        let count = translate(
            self.cx,
            data,
            &mut b,
            f,
            vec![state_val(&s)],
            Some(&sink as &dyn Sink),
        )?;
        let Val::S(count) = count else {
            return Err("successors returns no count".into());
        };
        sink.fail.deadlock(&mut b, count, check);
        next_index(&mut b, i, top);
        b.place(done);
        let zero = b.imm(Class::B64, 0);
        sink.fail
            .flush(&mut b, stats, [sink.gen_all, sink.gen_in, zero]);
        b.place(skip);
        b.push(Inst::Ret);
        Ok(entry("ws_expand_sym", &names, b))
    }

    /// `ws_sym_commit`: commits deduplicated, parent-ordered SYMMETRY/VIEW winners
    /// `winners[0..n_win]` into `table` (when `cap != 0`), checks invariants unless
    /// `FLAG_DEFER_INV`, and stores them directly at `next[base_out + tid]`
    pub(super) fn sym_commit(&self) -> Function {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(cand), Global(cand_fp), Global(winners), Raw(n_win), Global(next),
            Raw(base_out), Raw(next_cap), Raw(table), Raw(cap), Global(stats),
            Raw(flags),
        );
        let table_raw = table;
        let skip = b.label();
        skip_idle_warp(&mut b, n_win, skip);
        let table = b.imm(Class::B64, 0);
        let got_tab = b.label();
        let no_tab = b.setp(Cmp::Eq, It::U64, cap, 0);
        b.branch(no_tab, true, got_tab);
        let tg = b.reg(Class::B64);
        b.push(Inst::CvtaGlobal {
            d: tg,
            a: table_raw,
        });
        mov(&mut b, table, tg);
        b.place(got_tab);

        let err_word = b.op2(Op2::Add, It::U64, stats, ST_ERR.offset());
        let d = b.op2(Op2::And, It::U64, flags, FLAG_DEFER_INV);
        let defer = b.setp(Cmp::Ne, It::U64, d, 0);
        let added = b.imm(Class::B64, 0);
        let fail = Failures::new(&mut b);

        let (i, top, done) = stride_loop(&mut b, n_win);
        let w_off = b.op2(Op2::Mul, It::U64, i, 4);
        let w_at = b.op2(Op2::Add, It::U64, winners, w_off);
        let src32 = b.ld(Space::GlobalNc, Mt::U32, w_at, 0);
        let src = b.cvt(It::U64, It::U32, src32);
        let s_at = entry_addr(&mut b, cand, src, self.w);
        let s = load_state(&mut b, s_at, self.w);

        let after_ins = b.label();
        let cont = b.label();
        let skip_ins = b.setp(Cmp::Eq, It::U64, cap, 0);
        b.branch(skip_ins, true, after_ins);
        let key = Key::read(&mut b, cand_fp, src);
        let (full, won) = (b.label(), b.label());
        insert(&mut b, table, cap, key, Some(err_word), cont, won, full);
        b.place(full);
        publish_full(&mut b, err_word);
        fail.add(&mut b, ERR_TABLE_FULL);
        b.goto(cont);
        b.place(won);
        update(&mut b, Op2::Add, It::U64, added, 1);

        b.place(after_ins);
        let checked = b.label();
        b.branch(defer, true, checked);
        let c = invariant_code(&mut b, &s);
        fail.invariant(&mut b, c);
        b.place(checked);

        let dst = b.op2(Op2::Add, It::U64, base_out, i);
        let over = b.label();
        let fits = b.setp(Cmp::Lt, It::U64, dst, next_cap);
        b.branch(fits, false, over);
        let out_at = entry_addr(&mut b, next, dst, self.w);
        store_state(&mut b, out_at, &s);
        b.goto(cont);
        b.place(over);
        fail.add(&mut b, ERR_FRONTIER_FULL);
        b.place(cont);
        next_index(&mut b, i, top);
        b.place(done);
        let z0 = b.imm(Class::B64, 0);
        let z1 = b.imm(Class::B64, 0);
        fail.flush(&mut b, stats, [z0, z1, added]);
        b.place(skip);
        b.push(Inst::Ret);
        entry("ws_sym_commit", &names, b)
    }
}
