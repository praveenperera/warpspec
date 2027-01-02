//! The batched search's level kernels, `ws_seed`, `ws_expand` and `ws_step`, with the sink
//! that inserts, checks and appends each successor, and `ws_check` and `ws_fingerprints` for a
//! host that keeps the visited set itself

use warpspec_abi::kernel::cuda::{
    FLAG_DEADLOCK, FLAG_DEFER_INV, FLAG_DENSE, ST_ADDED, ST_ERR, ST_GEN_ALL, ST_GEN_IN,
};
use warpspec_abi::kernel::{
    CTL_DEPTH, CTL_N, CTL_SNAP, CTL_STOPPED, CTL_WIDEST, STOP_DONE, STOP_PAUSE,
};

use crate::isa::{Atom, Body, Class, Cmp, Function, Inst, It, Mt, Op2, PLogic, Reg, Space, Src};
use crate::kernels::frame::Param::{Global, Raw};
use crate::kernels::frame::{
    Param, entry, entry_addr, kernel_params, load_state, mov, next_index, skip_idle_warp,
    store_state, stride_loop, tid, update,
};
use crate::kernels::key::Key;
use crate::kernels::model::invariant_code;
use crate::kernels::table::{dense_insert, insert, publish_full};
use crate::kernels::tally::{Failures, Tally};
use crate::kernels::{ERR_ENCODING, ERR_FRONTIER_FULL, ERR_TABLE_FULL, Kernels};
use crate::lower::{DataSet, PrunedCodes, R, Sink};

/// The sink of a seed or expand kernel, bfs.cuh's DevSink: what the emit function takes
/// before the state (table, slots, next frontier, its length and capacity, the launch's error
/// bits and flags), and the counters the kernel flushes
pub(crate) struct BfsSink {
    pub(crate) ctx: Vec<Reg>,
    pub(crate) tally: Tally,
    pub(crate) pruned: PrunedCodes,
}

impl BfsSink {
    /// The sink over the emit function's `ctx`, its counters zero
    pub(super) fn new(b: &mut Body, ctx: Vec<Reg>, pruned: PrunedCodes) -> Self {
        BfsSink {
            ctx,
            tally: Tally::new(b),
            pruned,
        }
    }

    /// Inlines bfs.cuh's `DevSink::emit`: counts the state, skips probing when the table is
    /// already known full, inserts its fingerprint, checks invariants unless deferred, and
    /// appends a new state to the next frontier. Inlining at the single emit site of `ws_seed`
    /// and `ws_expand` avoids a `.func` call boundary and lets ptxas allocate registers across
    /// the emit path jointly with the caller
    fn emit_inline(&self, b: &mut Body, state: Vec<Reg>) {
        let [table, cap, next, next_len, next_cap, err_word, flags] = self.ctx[..] else {
            unreachable!("BfsSink::emit_inline expects the 7 level-sink context registers");
        };
        let w = state.len() as u64;
        update(b, Op2::Add, It::U64, self.tally.gen_in, 1);
        let stopped = self.tally.fail.has(b, ERR_TABLE_FULL);
        let done = b.label();
        b.branch(stopped, true, done);

        let (full, added, missing) = (b.label(), b.label(), b.label());
        if let [word] = state[..] {
            // a one-word state under FLAG_DENSE sets its own bit, as bfs.cuh's ws_dense_insert
            let hashed = b.label();
            let d = b.op2(Op2::And, It::U64, flags, FLAG_DENSE);
            let dense = b.setp(Cmp::Ne, It::U64, d, 0);
            b.branch(dense, false, hashed);
            dense_insert(b, table, cap, word, done, added, full);
            b.place(hashed);
        }
        let key = Key::of(b, &state, missing);

        // insert, as bfs.cuh's ws_insert; a duplicate jumps straight to `done`
        insert(b, table, cap, key, Some(err_word), done, added, full);
        b.place(full);
        publish_full(b, err_word);
        self.tally.fail.add(b, ERR_TABLE_FULL);
        b.goto(done);

        // a new state: count it, check its invariants unless deferred, then append to `next`
        b.place(added);
        update(b, Op2::Add, It::U64, self.tally.added, 1);
        let checked = b.label();
        let d = b.op2(Op2::And, It::U64, flags, FLAG_DEFER_INV);
        let defer = b.setp(Cmp::Ne, It::U64, d, 0);
        b.branch(defer, true, checked);
        let c = invariant_code(b, &state);
        self.tally.fail.invariant(b, c);
        b.place(checked);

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
        let at = entry_addr(b, next, k, w);
        store_state(b, at, &state);
        b.goto(done);
        b.place(over);
        self.tally.fail.add(b, ERR_FRONTIER_FULL);
        b.goto(done);
        b.place(missing);
        self.tally.fail.add(b, ERR_ENCODING);
        b.place(done);
    }

    /// Emits `state` through the emit function `func`, which takes the sink's context before
    /// the state, unless the table is full: that stops the level, which runs again or ends
    /// the search, and near full each probe walks the whole window
    pub(crate) fn emit_through(&self, b: &mut Body, func: &str, state: Vec<Reg>) {
        update(b, Op2::Add, It::U64, self.tally.gen_in, 1);
        let stopped = self.tally.fail.has(b, ERR_TABLE_FULL);
        let done = b.label();
        b.branch(stopped, true, done);
        let mut args = self.ctx.clone();
        args.extend(state);
        let r = b
            .call(func, Some(Class::B64), args)
            .expect("a return register");
        self.emit_result(b, r);
        b.place(done);
    }

    /// Takes a full table another thread found from the error bits at `err_word`, so this
    /// thread's later successors skip their probes; they still run, so a deadlock is never
    /// masked
    fn adopt_full(&self, b: &mut Body, err_word: Reg) {
        let e = b.reg(Class::B64);
        b.push(Inst::LdRelaxed {
            d: e,
            a: err_word,
            off: 0,
        });
        let f = b.op2(Op2::And, It::U64, e, ERR_TABLE_FULL);
        self.tally.fail.add_reg(b, f);
    }

    /// Adds what one emit did, as an emit function's result packs it, to the counters: bit 0 a
    /// new state, bits 8..16 error bits, the high word an invariant code;
    /// [`BfsSink::emit_through`] counts the generated state
    pub(crate) fn emit_result(&self, b: &mut Body, r: Reg) {
        let new = b.op2(Op2::And, It::U64, r, 1);
        update(b, Op2::Add, It::U64, self.tally.added, new);
        let e = b.op2(Op2::Shr, It::U64, r, 8);
        let e = b.op2(Op2::And, It::U64, e, 0xff);
        self.tally.fail.add_reg(b, e);
        let c = b.op2(Op2::Shr, It::U64, r, 32);
        let c = b.cvt(It::U32, It::U64, c);
        self.tally.fail.code(b, c);
    }
}

impl Sink for BfsSink {
    fn generated(&self, b: &mut Body) {
        update(b, Op2::Add, It::U64, self.tally.gen_all, 1);
    }

    fn overflow(&self, b: &mut Body) {
        self.tally.fail.add(b, ERR_ENCODING);
    }

    fn emit(&self, b: &mut Body, state: Vec<Reg>) {
        self.emit_inline(b, state);
    }

    fn pruned(&self, b: &mut Body, code: Reg) {
        self.tally.fail.pruned(b, self.pruned, code);
    }
}

impl Kernels<'_, '_> {
    /// The seed and expand kernels' parameters. `p_ctl` is the control words (`CTL_*`),
    /// or 0 for a level of `p_n` states; `p_flags` holds [`FLAG_DEADLOCK`] and
    /// [`FLAG_DEFER_INV`]
    pub(super) const LEVEL: [Param<'static>; 10] = [
        Global("p_cur"),
        Raw("p_n"),
        Global("p_next"),
        Global("p_next_len"),
        Raw("p_next_cap"),
        Global("p_table"),
        Raw("p_cap"),
        Global("p_stats"),
        Raw("p_ctl"),
        Raw("p_flags"),
    ];

    /// The sink and the level kernels' parameters: (cur, states in the level, sink, stats,
    /// flags, the error bits' word in stats). With control words the level's size is theirs,
    /// and 0 once the search stopped
    pub(super) fn level_prologue(&self, b: &mut Body) -> (Reg, Reg, BfsSink, Reg, Reg, Reg) {
        let [
            cur,
            n,
            next,
            next_len,
            next_cap,
            table,
            cap,
            stats,
            ctl,
            flags,
        ] = Self::LEVEL.map(|p| p.load(b));
        let err_word = b.op2(Op2::Add, It::U64, stats, ST_ERR.offset());
        let sink = BfsSink::new(
            b,
            vec![table, cap, next, next_len, next_cap, err_word, flags],
            self.pruned,
        );
        let count = b.copy(n);
        let given = b.label();
        let none = b.setp(Cmp::Eq, It::U64, ctl, 0);
        b.branch(none, true, given);
        let g = b.reg(Class::B64);
        b.push(Inst::CvtaGlobal { d: g, a: ctl });
        let stopped = b.ld(Space::Global, Mt::U64, g, 8 * CTL_STOPPED as i64);
        let len = b.ld(Space::Global, Mt::U64, g, 8 * CTL_N as i64);
        let halted = b.setp(Cmp::Ne, It::U64, stopped, 0);
        let v = b.selp(It::U64, 0, len, halted);
        mov(b, count, v);
        b.place(given);
        (cur, count, sink, stats, flags, err_word)
    }

    /// Flushes the sink's counters, then `skip`, where an idle warp leaves
    pub(super) fn level_epilogue(b: &mut Body, sink: &BfsSink, stats: Reg, skip: u32) {
        sink.tally.flush(b, stats);
        b.place(skip);
        b.push(Inst::Ret);
    }

    /// Emits the state at `a` into the sink
    pub(super) fn emit_at(&self, b: &mut Body, sink: &BfsSink, a: Reg) {
        let s = load_state(b, a, self.w);
        sink.emit(b, s);
    }

    /// `ws_seed`: inserts the initial states in `cur`, grid-stride, and appends the new ones
    /// to `next`
    pub(super) fn seed(&self) -> Function {
        let mut b = Body::default();
        let (cur, n, sink, stats, _, err_word) = self.level_prologue(&mut b);
        let skip = b.label();
        skip_idle_warp(&mut b, n, skip);
        let (i, top, done) = stride_loop(&mut b, n);
        sink.adopt_full(&mut b, err_word);
        let a = entry_addr(&mut b, cur, i, self.w);
        self.emit_at(&mut b, &sink, a);
        next_index(&mut b, i, top);
        b.place(done);
        Self::level_epilogue(&mut b, &sink, stats, skip);
        entry("ws_seed", &Self::LEVEL.map(Param::name), b)
    }

    /// `ws_expand`: expands every state of `cur` (one BFS level) into `next`, grid-stride,
    /// the model's `successors` inlined; a state with none is a deadlock under
    /// [`FLAG_DEADLOCK`]
    pub(super) fn expand(&self, data: &mut DataSet) -> R<Function> {
        let mut b = Body::default();
        let (cur, n, sink, stats, flags, err_word) = self.level_prologue(&mut b);
        let dl = b.op2(Op2::And, It::U64, flags, FLAG_DEADLOCK);
        let check = b.setp(Cmp::Ne, It::U64, dl, 0);
        let skip = b.label();
        skip_idle_warp(&mut b, n, skip);
        let (i, top, done) = stride_loop(&mut b, n);
        sink.adopt_full(&mut b, err_word);
        let a = entry_addr(&mut b, cur, i, self.w);
        let s = load_state(&mut b, a, self.w);
        let count = self.successors(data, &mut b, &s, &sink)?;
        sink.tally.fail.deadlock(&mut b, count, check);
        next_index(&mut b, i, top);
        b.place(done);
        Self::level_epilogue(&mut b, &sink, stats, skip);
        Ok(entry("ws_expand", &Self::LEVEL.map(Param::name), b))
    }

    /// `ws_step(next_len, stats, ctl, grow_at, front_at)`, on one thread between two levels:
    /// takes the level `next_len` counted as the next one, unless an error or an empty level
    /// stops the search, and pauses before it once the table holds `grow_at` states or the
    /// level `front_at`, for the host to grow them. A stop leaves the control words as the
    /// last level left them, so that the host can grow a table that filled and run the level
    /// again
    pub(super) fn step(&self) -> Function {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(next_len), Global(stats), Global(ctl), Raw(grow_at), Raw(front_at),
        );
        let off = |i: usize| 8 * i as i64;
        let t = tid(&mut b);
        let (done, stop) = (b.label(), b.label());
        let other = b.setp(Cmp::Ne, It::U64, t, 0);
        b.branch(other, true, done);
        let stopped = b.ld(Space::Global, Mt::U64, ctl, off(CTL_STOPPED));
        let halted = b.setp(Cmp::Ne, It::U64, stopped, 0);
        b.branch(halted, true, done);
        let n = b.ld(Space::Global, Mt::U64, next_len, 0);
        let err = b.ld(Space::Global, Mt::U64, stats, ST_ERR.offset() as i64);
        let failed = b.setp(Cmp::Ne, It::U64, err, 0);
        b.branch(failed, true, stop);
        let empty = b.setp(Cmp::Eq, It::U64, n, 0);
        b.branch(empty, true, stop);
        let st = |b: &mut Body, a: Reg, o: i64, v: Src| {
            b.push(Inst::St {
                sp: Space::Global,
                mt: Mt::U64,
                a,
                off: o,
                v,
            })
        };
        st(&mut b, ctl, off(CTL_N), Src::Reg(n));
        let depth = b.ld(Space::Global, Mt::U64, ctl, off(CTL_DEPTH));
        let depth = b.op2(Op2::Add, It::U64, depth, 1);
        st(&mut b, ctl, off(CTL_DEPTH), Src::Reg(depth));
        let widest = b.ld(Space::Global, Mt::U64, ctl, off(CTL_WIDEST));
        let widest = b.op2(Op2::Max, It::U64, widest, n);
        st(&mut b, ctl, off(CTL_WIDEST), Src::Reg(widest));
        for (k, counter) in [ST_GEN_ALL, ST_GEN_IN].into_iter().enumerate() {
            let v = b.ld(Space::Global, Mt::U64, stats, counter.offset() as i64);
            st(&mut b, ctl, off(CTL_SNAP + k), Src::Reg(v));
        }
        st(&mut b, next_len, 0, Src::Imm(0));
        let added = b.ld(Space::Global, Mt::U64, stats, ST_ADDED.offset() as i64);
        let full = b.setp(Cmp::Ge, It::U64, added, grow_at);
        let wide = b.setp(Cmp::Ge, It::U64, n, front_at);
        let pause = b.plogic(PLogic::Or, full, wide);
        b.branch(pause, false, done);
        st(&mut b, ctl, off(CTL_STOPPED), Src::Imm(STOP_PAUSE));
        b.goto(done);
        b.place(stop);
        st(&mut b, ctl, off(CTL_STOPPED), Src::Imm(STOP_DONE));
        b.place(done);
        b.push(Inst::Ret);
        entry("ws_step", &names, b)
    }

    /// `ws_check(states, n, stats)`: checks the invariants of `n` new states, grid-stride,
    /// into stats' error bits and first failed invariant: the compact and spill searches'
    /// check under [`FLAG_DEFER_INV`], once the visited set has dropped the states it
    /// holds
    pub(super) fn check(&self) -> Function {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(states), Raw(n), Global(stats),
        );
        let zero = b.imm(Class::B64, 0);
        let fail = Failures::new(&mut b);
        let skip = b.label();
        skip_idle_warp(&mut b, n, skip);
        let (i, top, done) = stride_loop(&mut b, n);
        let a = entry_addr(&mut b, states, i, self.w);
        let s = load_state(&mut b, a, self.w);
        let c = invariant_code(&mut b, &s);
        fail.invariant(&mut b, c);
        next_index(&mut b, i, top);
        b.place(done);
        let (z1, z2) = (b.copy(zero), b.copy(zero));
        fail.flush(&mut b, stats, [zero, z1, z2]);
        b.place(skip);
        b.push(Inst::Ret);
        entry("ws_check", &names, b)
    }

    /// `ws_fingerprints(states, n, out, stats)`: each state's fingerprint, for a host that keeps
    /// the visited set itself (--spill). A state whose key trapped sets [`ERR_ENCODING`] in
    /// stats' error bits and writes none
    pub(super) fn fingerprints(&self) -> Function {
        let mut b = Body::default();
        kernel_params!(b, names;
            Global(states), Raw(n), Global(out), Global(stats),
        );
        let t = tid(&mut b);
        let (done, missing) = (b.label(), b.label());
        let past = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(past, true, done);
        let a = entry_addr(&mut b, states, t, self.w);
        let s = load_state(&mut b, a, self.w);
        Key::of(&mut b, &s, missing).store(&mut b, out, t);
        b.goto(done);
        b.place(missing);
        let seen = b.reg(Class::B64);
        b.push(Inst::Atom {
            op: Atom::Or,
            d: seen,
            a: stats,
            off: ST_ERR.offset() as i64,
            b: Src::Imm(ERR_ENCODING),
            c: None,
        });
        b.place(done);
        b.push(Inst::Ret);
        entry("ws_fingerprints", &names, b)
    }
}
