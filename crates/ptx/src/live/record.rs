//! The recording: the kernels that search the state graph and store its states, edges and atom
//! bits

use warpspec_abi::INV_OVERFLOW;
use warpspec_abi::kernel::cuda::{FLAG_DEADLOCK, R_ACT_MIN, R_EDGES, R_ERR, R_STATES};
use warpspec_abi::kernel::{ERR_EDGES_FULL, ERR_INIT, ERR_STATES_FULL};
use warpspec_lir::meta::{LIVE_TRAPPED, LiveMeta};

use crate::isa::{Atom, Body, Class, Cmp, Function, Inst, It, Mt, Op2, Reg, Space, Src};
use crate::kernels::{
    BfsSink, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL, Kernels, Key, MAX_PROBE, Tally, entry,
    entry_addr, func, invariant_code, mov, params, poll_full, publish_full, ret_with, slot_of,
    state_val, store_state, tid, update,
};
use crate::live::words::{at32, atom, bit, eq32, if_else, min_max, ne32, st32_plain, unless, when};
use crate::live::{EXPAND, FULL, REC_PARAMS, REC_PTRS, RESOLVE, RESOLVE_PARAMS, SEED};
use crate::lower::{DataSet, ModuleCx, R, Sink, Val, translate_out};

const INSERT_FN: &str = "lv_insert";

/// How an insert ended, in the low bits of what `lv_insert` gives: the key was there, this call
/// added it, or the table has no room for it, and then there is no slot
const INSERT_PRESENT: u64 = 0;
const INSERT_ADDED: u64 = 1;
const INSERT_FULL: u64 = 2;
const INSERT_KIND_BITS: u64 = 2;

const ATOMS_FN: &str = "lv_atoms";

const STEP_FN: &str = "lv_step";

const EMIT_FN: &str = "lv_emit";

/// `lv_insert(table, cap, fp, err_word)`: inserts `fp` into the visited set as bfs.cuh's
/// ws_insert does, the launch's error bits at `err_word`; gives its slot above how it ended,
/// which [`insert`] reads back
pub(super) fn insert_fn() -> Function {
    let (mut f, p, r) = func(INSERT_FN, &[Class::B64; 4], Some(Class::B64));
    let ret = r.expect("a return register");
    let b = &mut f.body;
    let (table, cap, err_word) = (p[0], p[1], p[3]);
    let fp = Key::param(p[2]).reg();
    let i = slot_of(b, fp, cap);
    let i = b.copy(i);
    let probes = b.imm(Class::B32, 0);
    let (top, next_slot, full, present, added) =
        (b.label(), b.label(), b.label(), b.label(), b.label());
    b.place(top);
    let out = b.setp(Cmp::Ge, It::U32, probes, MAX_PROBE);
    b.branch(out, true, full);
    poll_full(b, probes, err_word, full);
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
    update(b, Op2::Add, It::U32, probes, 1);
    b.goto(top);
    b.place(full);
    publish_full(b, err_word);
    ret_with(b, ret, INSERT_FULL);
    b.place(present);
    let v = b.op2(Op2::Shl, It::U64, i, INSERT_KIND_BITS);
    ret_with(b, ret, v);
    b.place(added);
    let v = b.op2(Op2::Shl, It::U64, i, INSERT_KIND_BITS);
    let v = b.op2(Op2::Or, It::U64, v, INSERT_ADDED);
    ret_with(b, ret, v);
    f
}

/// What `lv_insert` gave
struct Inserted {
    /// [`INSERT_PRESENT`], [`INSERT_ADDED`] or [`INSERT_FULL`]
    kind: Reg,
    /// The key's slot, unless the table is full
    slot: Reg,
}

/// Inserts `key` into the visited set through `lv_insert`
fn insert(b: &mut Body, table: Reg, cap: Reg, key: Key, err_word: Reg) -> Inserted {
    let r = b
        .call(
            INSERT_FN,
            Some(Class::B64),
            vec![table, cap, key.reg(), err_word],
        )
        .expect("a return register");
    Inserted {
        kind: b.op2(Op2::And, It::U64, r, (1 << INSERT_KIND_BITS) - 1),
        slot: b.op2(Op2::Shr, It::U64, r, INSERT_KIND_BITS),
    }
}

/// `lv_resolve(ids, dst, lo, n)`: real edges `lo .. lo + n` name their target by its id
/// rather than its slot
pub(super) fn resolve() -> Function {
    let mut b = Body::default();
    let p = params(&mut b, &RESOLVE_PARAMS, &[true, true, false, false]);
    let [ids, dst, lo, n] = [p[0], p[1], p[2], p[3]];
    let t = tid(&mut b);
    let done = b.label();
    let out = b.setp(Cmp::Ge, It::U64, t, n);
    b.branch(out, true, done);
    let e = b.op2(Op2::Add, It::U64, lo, t);
    let a = at32(&mut b, dst, e);
    let slot = b.ld(Space::Global, Mt::U32, a, 0);
    let ia = at32(&mut b, ids, slot);
    let id = b.ld(Space::Global, Mt::U32, ia, 0);
    st32_plain(&mut b, a, id);
    b.place(done);
    b.push(Inst::Ret);
    entry(RESOLVE, &RESOLVE_PARAMS, b)
}

/// The recording kernels of one model
pub(super) struct Rec<'a, 'm> {
    pub(super) k: Kernels<'a, 'm>,
    pub(super) live: &'a LiveMeta,
    /// u64 words of state and of step atom bits
    pub(super) sw: u64,
    pub(super) ew: u64,
}

/// Inlines the atom function `name`, whose last argument takes its `words` words of bits: its
/// error code and the bits. Atoms that trapped give [`LIVE_TRAPPED`], which the host never reads
/// as an atom's error, and no bits
fn atoms(
    cx: &ModuleCx<'_>,
    data: &mut DataSet,
    b: &mut Body,
    name: &str,
    args: Vec<Val>,
    words: u64,
) -> R<(Reg, Vec<Reg>)> {
    let trapped = b.label();
    let (code, outs) = translate_out(cx, data, b, cx.func(name)?, args, None, trapped)?;
    let Val::S(code) = code else {
        return Err(format!("{name} returns no code"));
    };
    let mut regs = vec![(code, u64::from(LIVE_TRAPPED))];
    regs.extend(out_words(outs, words, name)?.into_iter().map(|w| (w, 0)));
    let mut regs = b.on_trap(trapped, &regs, |_| {});
    let bits = regs.split_off(1);
    Ok((regs[0], bits))
}

/// The u64 registers of the one `&mut` parameter a translated atom function left
fn out_words(outs: Vec<Val>, words: u64, what: &str) -> R<Vec<Reg>> {
    let [out] = <[Val; 1]>::try_from(outs).map_err(|_| format!("{what}: one out parameter"))?;
    let mut regs = Vec::new();
    out.leaves(&mut regs);
    if regs.len() as u64 != words || regs.iter().any(|r| r.class != Class::B64) {
        return Err(format!("{what}: not {words} words of atom bits"));
    }
    Ok(regs)
}

impl Rec<'_, '_> {
    /// `lv_atoms(sbits, id, init, words...)`: stores state `id`'s atom bits; gives
    /// live_state's error code
    pub(super) fn atoms_fn(&self, data: &mut DataSet) -> R<Function> {
        let w = self.k.w as usize;
        let mut classes = vec![Class::B64, Class::B64, Class::B32];
        classes.extend(vec![Class::B64; w]);
        let (mut f, p, r) = func(ATOMS_FN, &classes, Some(Class::B32));
        let ret = r.expect("a return register");
        let b = &mut f.body;
        let [sbits, id, init] = [p[0], p[1], p[2]];
        let s = &p[3..];
        let init = ne32(b, init, 0);
        let zero = b.imm(Class::B64, 0);
        let out = Val::Agg(vec![Val::S(zero); self.sw as usize]);
        let cx = self.k.cx;
        let args = vec![state_val(s), Val::S(init), out];
        let (code, words) = atoms(cx, data, b, "live_state", args, self.sw)?;
        let a = entry_addr(b, sbits, id, self.sw);
        store_state(b, a, &words);
        ret_with(b, ret, code);
        Ok(f)
    }

    /// `lv_step(ebits, ctl, e, real, s..., t...)`: stores the step atoms of `s -> t` as edge
    /// `e`, and adds a step atom's error and, for a step Next took, the `[][A]_v` conjunct it
    /// fails to the level's least and greatest in the control words
    pub(super) fn step_fn(&self, data: &mut DataSet) -> R<Function> {
        let w = self.k.w as usize;
        let mut classes = vec![Class::B64, Class::B64, Class::B64, Class::B32];
        classes.extend(vec![Class::B64; 2 * w]);
        let (mut f, p, _) = func(STEP_FN, &classes, None);
        let b = &mut f.body;
        let [ebits, ctl, e, real] = [p[0], p[1], p[2], p[3]];
        let (s, t) = (&p[4..4 + w], &p[4 + w..]);
        let real = ne32(b, real, 0);
        let zero = b.imm(Class::B64, 0);
        let out = Val::Agg(vec![Val::S(zero); self.ew as usize]);
        let cx = self.k.cx;
        let args = vec![state_val(s), state_val(t), Val::S(real), out];
        let (code, bits) = atoms(cx, data, b, "live_step", args, self.ew)?;
        let a = entry_addr(b, ebits, e, self.ew);
        store_state(b, a, &bits);
        let erred = ne32(b, code, 0);
        when(b, erred, |b| {
            let c = b.cvt(It::U64, It::U32, code);
            min_max(b, ctl, R_ACT_MIN.after(2), c);
        });
        if !self.live.action.is_empty() {
            when(b, real, |b| {
                // which `[][A]_v` conjunct a real step fails, as the CPU pass decides it:
                // 2k + 1 for the first in order that is false, 2k + 2 for the first that errs
                let key = b.imm(Class::B64, 0);
                let done = b.label();
                for (i, (_, at)) in self.live.action.iter().enumerate() {
                    let i = i as u64;
                    let errs = eq32(b, code, u64::from(*at) + 1);
                    when(b, errs, |b| {
                        mov(b, key, 2 * i + 2);
                        b.goto(done);
                    });
                    let holds = bit(b, &bits, *at);
                    unless(b, holds, |b| {
                        mov(b, key, 2 * i + 1);
                        b.goto(done);
                    });
                }
                b.place(done);
                let failed = b.setp(Cmp::Ne, It::U64, key, 0);
                when(b, failed, |b| min_max(b, ctl, R_ACT_MIN, key));
            });
        }
        b.push(Inst::Ret);
        Ok(f)
    }

    /// `lv_emit(table, cap, ids, states, sbits, src, dst, ebits, ctl, cap_states, cap_edges,
    /// cur_id, cur..., t...)`: the recording sink's emit, msl/live.metal's `LiveSink::emit`.
    /// Inserts `t`, and when it is new gives it the next id, stores it and its atoms and checks
    /// its invariants; then records the step `cur -> t` as the next real edge. Returns what it
    /// did packed as the search's `ws_emit` does. A `t` whose key trapped is neither stored nor
    /// recorded
    pub(super) fn emit_fn(&self) -> Function {
        let w = self.k.w as usize;
        let (mut f, p, r) = func(EMIT_FN, &vec![Class::B64; 12 + 2 * w], Some(Class::B64));
        let ret = r.expect("a return register");
        let b = &mut f.body;
        let [
            table,
            cap,
            ids,
            states,
            sbits,
            src,
            dst,
            ebits,
            ctl,
            cap_states,
            cap_edges,
            cur_id,
        ] = [
            p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], p[8], p[9], p[10], p[11],
        ];
        let (cur, t) = (&p[12..12 + w], &p[12 + w..]);
        let missing = b.label();
        let key = Key::of(b, t, missing);
        let err_word = b.op2(Op2::Add, It::U64, ctl, R_ERR.offset());
        let Inserted { kind, slot } = insert(b, table, cap, key, err_word);
        let full = b.setp(Cmp::Eq, It::U64, kind, INSERT_FULL);
        when(b, full, |b| ret_with(b, ret, ERR_TABLE_FULL << 8));
        let err = b.imm(Class::B64, 0);
        let code = b.imm(Class::B32, 0);
        let new = b.imm(Class::B64, 0);
        let is_new = b.setp(Cmp::Eq, It::U64, kind, INSERT_ADDED);
        when(b, is_new, |b| {
            let id = atom(b, Atom::Add, Class::B64, ctl, R_STATES.offset(), 1u64);
            let over = b.setp(Cmp::Ge, It::U64, id, cap_states);
            when(b, over, |b| ret_with(b, ret, ERR_STATES_FULL << 8));
            mov(b, new, 1u64);
            let a = entry_addr(b, states, id, self.k.w);
            store_state(b, a, t);
            let ia = at32(b, ids, slot);
            let id32 = b.cvt(It::U32, It::U64, id);
            st32_plain(b, ia, id32);
            let c = invariant_code(b, t);
            mov(b, code, c);
            let failed = ne32(b, c, 0);
            when(b, failed, |b| {
                update(b, Op2::Or, It::U64, err, ERR_INVARIANT)
            });
            let no = b.imm(Class::B32, 0);
            let mut args = vec![sbits, id, no];
            args.extend_from_slice(t);
            let ec = b
                .call(ATOMS_FN, Some(Class::B32), args)
                .expect("a return register");
            let erred = ne32(b, ec, 0);
            when(b, erred, |b| {
                let c = b.cvt(It::U64, It::U32, ec);
                min_max(b, ctl, R_ACT_MIN.after(4), c);
            });
        });
        let pack = |b: &mut Body, err: Reg| {
            let c = b.cvt(It::U64, It::U32, code);
            let hi = b.op2(Op2::Shl, It::U64, c, 32);
            let e = b.op2(Op2::Shl, It::U64, err, 8);
            let v = b.op2(Op2::Or, It::U64, hi, e);
            b.op2(Op2::Or, It::U64, v, new)
        };
        let e = atom(b, Atom::Add, Class::B64, ctl, R_EDGES.offset(), 1u64);
        let over = b.setp(Cmp::Ge, It::U64, e, cap_edges);
        when(b, over, |b| {
            let full = b.op2(Op2::Or, It::U64, err, ERR_EDGES_FULL);
            let v = pack(b, full);
            ret_with(b, ret, v);
        });
        let at = b.op2(Op2::Add, It::U64, cap_states, e);
        let sa = at32(b, src, at);
        let c32 = b.cvt(It::U32, It::U64, cur_id);
        st32_plain(b, sa, c32);
        let da = at32(b, dst, at);
        let s32 = b.cvt(It::U32, It::U64, slot);
        st32_plain(b, da, s32);
        let yes = b.imm(Class::B32, 1);
        let mut args = vec![ebits, ctl, at, yes];
        args.extend_from_slice(cur);
        args.extend_from_slice(t);
        b.call(STEP_FN, None, args);
        let v = pack(b, err);
        ret_with(b, ret, v);
        b.place(missing);
        ret_with(b, ret, ERR_ENCODING << 8);
        f
    }

    fn rec_params(b: &mut Body) -> Vec<Reg> {
        params(b, &REC_PARAMS, &REC_PTRS)
    }

    /// [`SEED`]: thread i adds initial state i, which the host stored at id i in Init's order
    /// with duplicates dropped: its table slot, invariants and atoms. Its state atom error
    /// goes to `init_err[i]`, so the host can name the first in Init's order
    pub(super) fn seed(&self) -> Function {
        let mut b = Body::default();
        let p = Self::rec_params(&mut b);
        let ie = params(&mut b, &["p_init_err"], &[true])[0];
        let [table, cap, ids, states, sbits, ctl, n] = [p[0], p[1], p[2], p[3], p[4], p[8], p[12]];
        let k = Tally::new(&mut b);
        let t = tid(&mut b);
        let (done, missing) = (b.label(), b.label());
        let out = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(out, true, done);
        let a = entry_addr(&mut b, states, t, self.k.w);
        let s: Vec<Reg> = (0..self.k.w)
            .map(|j| b.ld(Space::Global, Mt::U64, a, 8 * j as i64))
            .collect();
        // (temporal atom error, init+temporal atom error, invariant code) per initial state, so
        // the host evaluates temporal atoms before invariants and initial-state properties in
        // Init's order, as TLC does
        let codes = |b: &mut Body, of: [Src; 3]| {
            let twice = b.op2(Op2::Shl, It::U64, t, 1u64);
            let at = b.op2(Op2::Add, It::U64, twice, t);
            let a = at32(b, ie, at);
            for (k, v) in (0..).zip(of) {
                b.push(Inst::St {
                    sp: Space::Global,
                    mt: Mt::U32,
                    a,
                    off: 4 * k,
                    v,
                });
            }
        };
        let key = Key::of(&mut b, &s, missing);
        let err_word = b.op2(Op2::Add, It::U64, ctl, R_ERR.offset());
        let Inserted { kind, slot } = insert(&mut b, table, cap, key, err_word);
        let full = b.setp(Cmp::Eq, It::U64, kind, INSERT_FULL);
        let seen = b.setp(Cmp::Eq, It::U64, kind, INSERT_PRESENT);
        if_else(
            &mut b,
            full,
            |b| k.fail.add(b, ERR_TABLE_FULL),
            |b| {
                if_else(
                    b,
                    seen,
                    |b| k.fail.add(b, ERR_INIT),
                    |b| {
                        let ia = at32(b, ids, slot);
                        let t32 = b.cvt(It::U32, It::U64, t);
                        st32_plain(b, ia, t32);
                        let c = invariant_code(b, &s);
                        k.fail.only_code(b, c);
                        let failed = ne32(b, c, 0);
                        when(b, failed, |b| k.fail.add(b, ERR_INVARIANT));
                        let no = b.imm(Class::B32, 0);
                        let mut temp_args = vec![sbits, t, no];
                        temp_args.extend_from_slice(&s);
                        let temp_ec = b
                            .call(ATOMS_FN, Some(Class::B32), temp_args)
                            .expect("a return register");
                        let yes = b.imm(Class::B32, 1);
                        let mut args = vec![sbits, t, yes];
                        args.extend_from_slice(&s);
                        let ec = b
                            .call(ATOMS_FN, Some(Class::B32), args)
                            .expect("a return register");
                        codes(b, [temp_ec, ec, c].map(Src::Reg));
                    },
                )
            },
        );
        b.goto(done);
        b.place(missing);
        k.fail.add(&mut b, ERR_ENCODING);
        codes(&mut b, [0, 0, INV_OVERFLOW.into()].map(Src::Imm));
        b.place(done);
        k.flush(&mut b, ctl);
        b.push(Inst::Ret);
        let mut names = REC_PARAMS.to_vec();
        names.push("p_init_err");
        entry(SEED, &names, b)
    }

    /// [`EXPAND`]: expands states `lo .. lo + n`, one BFS level: each state's stuttering step,
    /// then its successors through `lv_emit`, the model's `successors` inlined; a state with
    /// none is a deadlock under [`FLAG_DEADLOCK`], as in the safety search's kernels
    pub(super) fn expand(&self, data: &mut DataSet) -> R<Function> {
        let mut b = Body::default();
        let p = Self::rec_params(&mut b);
        let flags = params(&mut b, &["p_flags"], &[false])[0];
        let [states, src, dst, ebits, ctl, lo, n] = [p[3], p[5], p[6], p[7], p[8], p[11], p[12]];
        let k = Tally::new(&mut b);
        let t = tid(&mut b);
        let done = b.label();
        let out = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(out, true, done);
        // a full buffer stops the search, so the rest of the level need not be expanded
        let e3 = b.reg(Class::B64);
        b.push(Inst::LdRelaxed {
            d: e3,
            a: ctl,
            off: R_ERR.offset() as i64,
        });
        let full = b.op2(Op2::And, It::U64, e3, FULL);
        let stop = b.setp(Cmp::Ne, It::U64, full, 0);
        b.branch(stop, true, done);
        let id = b.op2(Op2::Add, It::U64, lo, t);
        let a = entry_addr(&mut b, states, id, self.k.w);
        // other threads store the next level's states into this buffer meanwhile
        let s: Vec<Reg> = (0..self.k.w)
            .map(|j| b.ld(Space::Global, Mt::U64, a, 8 * j as i64))
            .collect();
        let id32 = b.cvt(It::U32, It::U64, id);
        let sa = at32(&mut b, src, id);
        st32_plain(&mut b, sa, id32);
        let da = at32(&mut b, dst, id);
        st32_plain(&mut b, da, id32);
        let no = b.imm(Class::B32, 0);
        let mut args = vec![ebits, ctl, id, no];
        args.extend_from_slice(&s);
        args.extend_from_slice(&s);
        b.call(STEP_FN, None, args);
        let mut ctx = p[..11].to_vec();
        ctx.push(id);
        ctx.extend_from_slice(&s);
        let sink = LiveSink(BfsSink {
            ctx,
            tally: k,
            pruned: self.k.pruned,
        });
        let count = self.k.successors(data, &mut b, &s, &sink)?;
        let dl = b.op2(Op2::And, It::U64, flags, FLAG_DEADLOCK);
        let check = b.setp(Cmp::Ne, It::U64, dl, 0);
        k.fail.deadlock(&mut b, count, check);
        b.place(done);
        k.flush(&mut b, ctl);
        b.push(Inst::Ret);
        let mut names = REC_PARAMS.to_vec();
        names.push("p_flags");
        Ok(entry(EXPAND, &names, b))
    }
}

/// The expand kernel's sink: the search's counters, its successors going to [`EMIT_FN`],
/// which records the edge as well as inserting the state
struct LiveSink(BfsSink);

impl Sink for LiveSink {
    fn generated(&self, b: &mut Body) {
        self.0.generated(b);
    }

    fn overflow(&self, b: &mut Body) {
        self.0.overflow(b);
    }

    fn emit(&self, b: &mut Body, state: Vec<Reg>) {
        self.0.emit_through(b, EMIT_FN, state);
    }

    // the pass refuses a model that checks pruned states, so its lowering makes no such call
    fn pruned(&self, b: &mut Body, code: Reg) {
        self.0.pruned(b, code);
    }
}
