//! The simulation kernels (`--simulate`), cu/sim.cuh's: `ws_sim_start`, `ws_sim_walk`,
//! `ws_sim_replay` and `ws_sim_init`, with the same names, parameters (all 8 bytes, a pointer
//! or a u64), walk records and random choices, so warpspec-cuda's simulator drives either the
//! same way and a seed walks the same behaviors as on the CPU
//!
//! One thread walks one behavior. Behavior `id` draws from SplitMix64 seeded by
//! `seed_mix ^ mix(id + GAMMA)`, Init's state by Lemire's multiply and reject, and each step's
//! successor as a reservoir of one: the j-th kept successor (from 0) replaces the pick with
//! chance 1 / (j + 1), the first with no draw. A walk is five words: rng, generated, steps,
//! `status | err << 32` and `code`. A step checks every kept successor's invariants, and the
//! checks of the pruned ones a model lowered with them makes: a cut-short sequence is an
//! overflow, a failed invariant counts as a kept one's unless a kept one failed a lower code
//! first, so a pruned failure the run reports is the lowest; a PROPERTY conjunct is the
//! liveness pass's. A step whose kept successors are none is a deadlock under the flag,
//! unless an overflow left the expansion unknown or a pruned successor failed
//!
//! A step is a device function, `ws_sim_step`, which the walk and the replay call, and
//! `ws_below` another; `successors` is inlined into the step

use warpspec_lir::ir::Module;

use crate::Target;
use crate::isa::{
    Atom, Body, Class, Cmp, Function, Inst, It, Module as Ptx, Mt, Op2, PLogic, Reg, Space, Src,
    Sreg,
};
use crate::kernels::{
    INVARIANTS_FN, Kernels, entry, entry_addr, entry_points, func_n, load_state, mov, params,
    shfl64, store_state, tid, update,
};
use crate::lower::{DataSet, ModuleCx, PrunedCodes, R, Sink, Val, translate};
use crate::wide;

const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

/// cu/sim.cuh's walk states
const RUNNING: u64 = 0;
const DONE: u64 = 1;
const FAILED: u64 = 2;
const ABANDONED: u64 = 3;

const ERR_INVARIANT: u64 = warpspec_abi::ERR_INVARIANT;
const ERR_ENCODING: u64 = warpspec_abi::ERR_ENCODING;
const ERR_DEADLOCK: u64 = warpspec_abi::ERR_DEADLOCK;

/// Words of a walk record
const WALK_WORDS: u64 = 5;

const BELOW_FN: &str = "ws_below";
const STEP_FN: &str = "ws_sim_step";

/// The simulation's PTX module of `m` for `target`
pub(crate) fn module(m: &Module, target: Target) -> R<Ptx> {
    entry_points(m)?;
    let cx = ModuleCx::new(m)?;
    let w = m.meta.words;
    if w == 0 {
        return Err("a model of no words".into());
    }
    let mut data = DataSet::default();
    let k = Kernels {
        cx: &cx,
        w,
        pruned: PrunedCodes::of(&m.meta),
    };
    let funcs = vec![
        k.state_fn(&mut data, INVARIANTS_FN, "invariants_hold", Class::B32)?,
        below_fn(),
        step_fn(&k, &mut data)?,
        start(w),
        walk(w),
        replay(w),
        init_codes(w),
    ];
    let mut all = wide::helper_funcs(&data.helpers);
    all.extend(funcs);
    Ok(Ptx {
        version: target.ptx_version(),
        sm: target.sm(),
        data: data.data,
        funcs: all,
    })
}

/// SplitMix64's output function, cu/sim.cuh's `ws_mix`
fn mix(b: &mut Body, z: Reg) -> Reg {
    let s = b.op2(Op2::Shr, It::U64, z, 30);
    let z = b.op2(Op2::Xor, It::U64, z, s);
    let z = b.op2(Op2::Mul, It::U64, z, 0xBF58_476D_1CE4_E5B9);
    let s = b.op2(Op2::Shr, It::U64, z, 27);
    let z = b.op2(Op2::Xor, It::U64, z, s);
    let z = b.op2(Op2::Mul, It::U64, z, 0x94D0_49BB_1331_11EB);
    let s = b.op2(Op2::Shr, It::U64, z, 31);
    b.op2(Op2::Xor, It::U64, z, s)
}

/// `ws_rng_next`: steps the generator `r` in place and gives its next output
fn rng_next(b: &mut Body, r: Reg) -> Reg {
    update(b, Op2::Add, It::U64, r, GAMMA);
    mix(b, r)
}

/// `ws_below(rng, n) -> (v, rng)`: a uniform number below `n`, which is not 0, by Lemire's
/// multiply and reject, its threshold `2^64 mod n` computed only when the low half falls
/// below `n`
fn below_fn() -> Function {
    let (mut f, p, rets) = func_n(BELOW_FN, &[Class::B64, Class::B64], &[Class::B64; 2]);
    let b = &mut f.body;
    let (rng, n) = (p[0], p[1]);
    let r = b.copy(rng);
    let x0 = rng_next(b, r);
    let x = b.copy(x0);
    let lo = b.op2(Op2::Mul, It::U64, x, n);
    let lo = b.copy(lo);
    let done = b.label();
    let wide = b.setp(Cmp::Ge, It::U64, lo, n);
    b.branch(wide, true, done);
    let neg = b.op2(Op2::Sub, It::U64, 0u64, n);
    let t = b.op2(Op2::Rem, It::U64, neg, n);
    let top = b.label();
    b.place(top);
    let ok = b.setp(Cmp::Ge, It::U64, lo, t);
    b.branch(ok, true, done);
    let x1 = rng_next(b, r);
    mov(b, x, x1);
    let l1 = b.op2(Op2::Mul, It::U64, x, n);
    mov(b, lo, l1);
    b.goto(top);
    b.place(done);
    let v = b.op2(Op2::MulHi, It::U64, x, n);
    mov(b, rets[0], v);
    mov(b, rets[1], r);
    b.push(Inst::Ret);
    f
}

/// One step's expansion, cu/sim.cuh's WsSimSink: the successor picked, the generator, and
/// what the step found, the kept successors' lowest failed invariant apart from the pruned
/// ones'
struct SimSink {
    pick: Vec<Reg>,
    rng: Reg,
    kept: Reg,
    generated: Reg,
    stop_gen: Reg,
    code: Reg,
    ovf: Reg,
    /// Set while the pruned calls since the failing one are the rest of its branch's copies
    tail: Reg,
    pruned: PrunedCodes,
}

impl SimSink {
    /// Predicate true while no earlier successor in this step has failed an invariant or
    /// overflowed
    fn clear(&self, b: &mut Body) -> Reg {
        let no_code = b.setp(Cmp::Eq, It::U32, self.code, 0);
        let no_ovf = b.pnot(self.ovf);
        b.plogic(PLogic::And, no_code, no_ovf)
    }
}

impl Sink for SimSink {
    fn generated(&self, b: &mut Body) {
        update(b, Op2::Add, It::U32, self.generated, 1);
        mov(b, self.tail, 0);
    }

    fn overflow(&self, b: &mut Body) {
        mov(b, self.tail, 0);
        let clear = self.clear(b);
        let sg = b.selp(It::U32, self.generated, self.stop_gen, clear);
        mov(b, self.stop_gen, sg);
        let ovf = b.plogic(PLogic::Or, self.ovf, clear);
        mov(b, self.ovf, ovf);
    }

    fn emit(&self, b: &mut Body, state: Vec<Reg>) {
        mov(b, self.tail, 0);
        let clear = self.clear(b);
        let c = b
            .call(INVARIANTS_FN, Some(Class::B32), state.clone())
            .expect("a return register");
        let hit = b.setp(Cmp::Ne, It::U32, c, 0);
        let take_inv = b.plogic(PLogic::And, clear, hit);
        let next = b.selp(It::U32, c, self.code, take_inv);
        mov(b, self.code, next);
        let sg = b.selp(It::U32, self.generated, self.stop_gen, take_inv);
        mov(b, self.stop_gen, sg);
        update(b, Op2::Add, It::U32, self.kept, 1);
        let (take, done) = (b.label(), b.label());
        let first = b.setp(Cmp::Eq, It::U32, self.kept, 1);
        b.branch(first, true, take);
        let n = b.cvt(It::U64, It::U32, self.kept);
        let r = b.call_n(BELOW_FN, &[Class::B64; 2], vec![self.rng, n]);
        mov(b, self.rng, r[1]);
        let hit = b.setp(Cmp::Eq, It::U64, r[0], 0);
        b.branch(hit, false, done);
        b.place(take);
        for (&d, &v) in self.pick.iter().zip(&state) {
            mov(b, d, v);
        }
        b.place(done);
    }

    // a branch of `m` copies calls generated() `m` times before its `m` pruned() calls, so each
    // pruned() after the failing one moves the stop back to an earlier copy
    fn pruned(&self, b: &mut Body, code: Reg) {
        let earlier = b.op2(Op2::Sub, It::U32, self.stop_gen, 1);
        let back = b.selp(It::U32, earlier, self.stop_gen, self.tail);
        mov(b, self.stop_gen, back);
        let open = self.clear(b);
        let head = b.pnot(self.tail);
        let clear = b.plogic(PLogic::And, open, head);
        let (truncated, inv) = self.pruned.classify(b, code);
        let take_ovf = b.plogic(PLogic::And, clear, truncated);
        let ovf = b.plogic(PLogic::Or, self.ovf, take_ovf);
        mov(b, self.ovf, ovf);
        let take_inv = b.plogic(PLogic::And, clear, inv);
        let next = b.selp(It::U32, code, self.code, take_inv);
        mov(b, self.code, next);
        let hit = b.plogic(PLogic::Or, take_ovf, take_inv);
        let sg = b.selp(It::U32, self.generated, self.stop_gen, hit);
        mov(b, self.stop_gen, sg);
        let tail = b.plogic(PLogic::Or, self.tail, hit);
        mov(b, self.tail, tail);
    }
}

/// The step's parameters, the state's words then these, and its return values, these then
/// the state's words
const STEP_IN: usize = 4;
const STEP_OUT: usize = 6;

/// `ws_sim_step(s..., rng, generated, steps, deadlock) -> (status, rng, generated, steps,
/// err, code, s...)`: one step of a walk from `s`, cu/sim.cuh's `ws_sim_step`; the state
/// moves on only while the walk runs
fn step_fn(k: &Kernels, data: &mut DataSet) -> R<Function> {
    let w = k.w as usize;
    let classes = vec![Class::B64; w + STEP_IN];
    let rets = vec![Class::B64; w + STEP_OUT];
    let (mut f, p, r) = func_n(STEP_FN, &classes, &rets);
    let b = &mut f.body;
    let s = &p[..w];
    let [rng, generated, steps, deadlock] = [p[w], p[w + 1], p[w + 2], p[w + 3]];
    let sink = SimSink {
        pick: s.iter().map(|&x| b.copy(x)).collect(),
        rng: b.copy(rng),
        kept: b.imm(Class::B32, 0),
        generated: b.imm(Class::B32, 0),
        stop_gen: b.imm(Class::B32, 0),
        code: b.imm(Class::B32, 0),
        ovf: b.imm(Class::Pred, 0),
        tail: b.imm(Class::Pred, 0),
        pruned: k.pruned,
    };
    let state = Val::Agg(s.iter().map(|&x| Val::S(x)).collect());
    let succ = k.cx.func("successors")?;
    let n = match translate(k.cx, data, b, succ, vec![state], Some(&sink as &dyn Sink))? {
        Val::S(n) => n,
        _ => return Err("successors returns no count".into()),
    };
    let code = sink.code;
    let inv_failed = b.setp(Cmp::Ne, It::U32, code, 0);
    let any_fail = b.plogic(PLogic::Or, sink.ovf, inv_failed);
    let step_gen = b.selp(It::U32, sink.stop_gen, sink.generated, any_fail);
    let gen64 = b.cvt(It::U64, It::U32, step_gen);
    let generated = b.op2(Op2::Add, It::U64, generated, gen64);

    let err = b.selp(It::U64, ERR_ENCODING, 0, sink.ovf);
    let e = b.selp(It::U64, ERR_INVARIANT, 0, inv_failed);
    update(b, Op2::Or, It::U64, err, e);
    // a successor that failed to evaluate leaves the expansion unknown, so no successor kept
    // is no deadlock then; TLC's simulator reports one where the CONSTRAINT prunes them all,
    // and checks every successor first, so a pruned one that failed is the failure instead
    let none = b.setp(Cmp::Eq, It::U32, n, 0);
    let none_kept = b.setp(Cmp::Eq, It::U32, sink.kept, 0);
    let stuck = b.plogic(PLogic::Or, none, none_kept);
    let known = b.pnot(sink.ovf);
    let stuck = b.plogic(PLogic::And, stuck, known);
    let not_bad = b.pnot(inv_failed);
    let stuck = b.plogic(PLogic::And, stuck, not_bad);
    let check = b.setp(Cmp::Ne, It::U64, deadlock, 0);
    let dead = b.plogic(PLogic::And, stuck, check);
    let e = b.selp(It::U64, ERR_DEADLOCK, 0, dead);
    update(b, Op2::Or, It::U64, err, e);

    let failed = b.setp(Cmp::Ne, It::U64, err, 0);
    let ended = b.selp(It::U64, DONE, RUNNING, none_kept);
    let status = b.selp(It::U64, FAILED, ended, failed);
    let moved = b.setp(Cmp::Eq, It::U64, status, RUNNING);
    let step = b.selp(It::U64, 1, 0, moved);
    let steps = b.op2(Op2::Add, It::U64, steps, step);
    let code64 = b.cvt(It::U64, It::U32, code);
    let head = [status, sink.rng, generated, steps, err, code64];
    for (&d, &v) in r.iter().zip(&head) {
        mov(b, d, v);
    }
    for (j, &x) in s.iter().enumerate() {
        let v = b.selp(It::U64, sink.pick[j], x, moved);
        mov(b, r[STEP_OUT + j], v);
    }
    b.push(Inst::Ret);
    Ok(f)
}

/// A walk's words in registers that change as it steps
struct Walk {
    rng: Reg,
    generated: Reg,
    steps: Reg,
    status: Reg,
    err: Reg,
    code: Reg,
}

impl Walk {
    /// Stores the walk's five words at `a`
    fn store(&self, b: &mut Body, a: Reg) {
        let hi = b.op2(Op2::Shl, It::U64, self.err, 32);
        let w3 = b.op2(Op2::Or, It::U64, self.status, hi);
        store_state(b, a, &[self.rng, self.generated, self.steps, w3, self.code]);
    }

    /// One step from the state `s`, cu/sim.cuh's ws_sim_step, which moves `s` on
    fn step(&self, b: &mut Body, s: &[Reg], deadlock: Reg) {
        let mut args = s.to_vec();
        args.extend([self.rng, self.generated, self.steps, deadlock]);
        let rets = vec![Class::B64; s.len() + STEP_OUT];
        let r = b.call_n(STEP_FN, &rets, args);
        for (&d, &v) in [
            self.status,
            self.rng,
            self.generated,
            self.steps,
            self.err,
            self.code,
        ]
        .iter()
        .zip(&r)
        {
            mov(b, d, v);
        }
        for (&d, &v) in s.iter().zip(&r[STEP_OUT..]) {
            mov(b, d, v);
        }
    }
}

/// `ws_sim_begin`: behavior `id`'s walk and its initial state, drawn from Init's `n_init`
fn begin(b: &mut Body, w: u64, init: Reg, n_init: Reg, seed_mix: Reg, id: Reg) -> (Walk, Vec<Reg>) {
    let z = b.op2(Op2::Add, It::U64, id, GAMMA);
    let z = mix(b, z);
    let rng = b.op2(Op2::Xor, It::U64, seed_mix, z);
    let r = b.call_n(BELOW_FN, &[Class::B64; 2], vec![rng, n_init]);
    let a = entry_addr(b, init, r[0], w);
    let s = load_state(b, a, w);
    let walk = Walk {
        rng: b.copy(r[1]),
        generated: b.imm(Class::B64, 0),
        steps: b.imm(Class::B64, 0),
        status: b.imm(Class::B64, RUNNING),
        err: b.imm(Class::B64, 0),
        code: b.imm(Class::B64, 0),
    };
    (walk, s.iter().map(|&x| b.copy(x)).collect())
}

/// `ws_sim_start(init, n_init, seed_mix, base, n, cur, walks)`: starts the chunk's `n`
/// behaviors, from behavior `base` on, at their initial states
fn start(w: u64) -> Function {
    const P: [&str; 7] = [
        "p_init",
        "p_n_init",
        "p_seed_mix",
        "p_base",
        "p_n",
        "p_cur",
        "p_walks",
    ];
    let mut b = Body::default();
    let p = params(&mut b, &P, &[true, false, false, false, false, true, true]);
    let t = tid(&mut b);
    let done = b.label();
    let out = b.setp(Cmp::Ge, It::U64, t, p[4]);
    b.branch(out, true, done);
    let id = b.op2(Op2::Add, It::U64, p[3], t);
    let (walk, s) = begin(&mut b, w, p[0], p[1], p[2], id);
    let a = entry_addr(&mut b, p[6], t, WALK_WORDS);
    walk.store(&mut b, a);
    let a = entry_addr(&mut b, p[5], t, w);
    store_state(&mut b, a, &s);
    b.place(done);
    b.push(Inst::Ret);
    entry("ws_sim_start", &P, b)
}

/// `ws_sim_walk(cur, walks, n, depth, seg, deadlock, stop, alive, slot)`: up to `seg` more
/// steps of each running behavior of the chunk, counting those still running after it into
/// `alive[slot]`; a failing walk lowers `stop` to its index and the walks above it give up.
/// Every lane of a warp reaches the count
fn walk(w: u64) -> Function {
    const P: [&str; 9] = [
        "p_cur",
        "p_walks",
        "p_n",
        "p_depth",
        "p_seg",
        "p_deadlock",
        "p_stop",
        "p_alive",
        "p_slot",
    ];
    let mut b = Body::default();
    let p = params(
        &mut b,
        &P,
        &[true, true, false, false, false, false, true, true, false],
    );
    let [cur, walks, n, depth, seg, deadlock, stop, alive, slot] =
        [p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], p[8]];
    let t = tid(&mut b);
    let live = b.imm(Class::B64, 0);
    let count = b.label();
    let out = b.setp(Cmp::Ge, It::U64, t, n);
    b.branch(out, true, count);
    let wa = entry_addr(&mut b, walks, t, WALK_WORDS);
    let words: Vec<Reg> = (0..WALK_WORDS)
        .map(|j| b.ld(Space::Global, Mt::U64, wa, 8 * j as i64))
        .collect();
    let status = b.op2(Op2::And, It::U64, words[3], 0xffff_ffffu64);
    let running = b.setp(Cmp::Eq, It::U64, status, RUNNING);
    b.branch(running, false, count);
    let walk = Walk {
        rng: b.copy(words[0]),
        generated: b.copy(words[1]),
        steps: b.copy(words[2]),
        status: b.copy(status),
        err: b.op2(Op2::Shr, It::U64, words[3], 32),
        code: b.op2(Op2::And, It::U64, words[4], 0xffff_ffffu64),
    };
    let sa = entry_addr(&mut b, cur, t, w);
    let s: Vec<Reg> = (0..w)
        .map(|j| b.ld(Space::Global, Mt::U64, sa, 8 * j as i64))
        .collect();
    let i = b.imm(Class::B64, 0);
    let (top, next, end) = (b.label(), b.label(), b.label());
    b.place(top);
    let spent = b.setp(Cmp::Ge, It::U64, i, seg);
    b.branch(spent, true, end);
    let moving = b.setp(Cmp::Eq, It::U64, walk.status, RUNNING);
    b.branch(moving, false, end);
    let (deep, stepping) = (b.label(), b.label());
    let at_depth = b.setp(Cmp::Ge, It::U64, walk.steps, depth);
    b.branch(at_depth, true, deep);
    let low = b.reg(Class::B64);
    b.push(Inst::LdRelaxed {
        d: low,
        a: stop,
        off: 0,
    });
    let below = b.setp(Cmp::Lt, It::U64, low, t);
    b.branch(below, false, stepping);
    mov(&mut b, walk.status, ABANDONED);
    b.goto(next);
    b.place(deep);
    mov(&mut b, walk.status, DONE);
    b.goto(next);
    b.place(stepping);
    walk.step(&mut b, &s, deadlock);
    let failed = b.setp(Cmp::Eq, It::U64, walk.status, FAILED);
    b.branch(failed, false, next);
    let old = b.reg(Class::B64);
    b.push(Inst::Atom {
        op: Atom::Min,
        d: old,
        a: stop,
        off: 0,
        b: Src::Reg(t),
        c: None,
    });
    b.place(next);
    update(&mut b, Op2::Add, It::U64, i, 1);
    b.goto(top);
    b.place(end);
    let moving = b.setp(Cmp::Eq, It::U64, walk.status, RUNNING);
    let deep = b.setp(Cmp::Ge, It::U64, walk.steps, depth);
    let finish = b.plogic(PLogic::And, moving, deep);
    let st = b.selp(It::U64, DONE, walk.status, finish);
    mov(&mut b, walk.status, st);
    store_state(&mut b, sa, &s);
    walk.store(&mut b, wa);
    let moving = b.setp(Cmp::Eq, It::U64, walk.status, RUNNING);
    let v = b.selp(It::U64, 1, 0, moving);
    mov(&mut b, live, v);

    b.place(count);
    for o in [16, 8, 4, 2, 1] {
        let x = shfl64(&mut b, live, o);
        update(&mut b, Op2::Add, It::U64, live, x);
    }
    let x = b.reg(Class::B32);
    b.push(Inst::Sreg {
        d: x,
        s: Sreg::TidX,
    });
    let lane = b.op2(Op2::And, It::U32, x, 31);
    let lane0 = b.setp(Cmp::Eq, It::U32, lane, 0);
    let some = b.setp(Cmp::Ne, It::U64, live, 0);
    let add = b.plogic(PLogic::And, lane0, some);
    let done = b.label();
    b.branch(add, false, done);
    let a = entry_addr(&mut b, alive, slot, 1);
    let old = b.reg(Class::B64);
    b.push(Inst::Atom {
        op: Atom::Add,
        d: old,
        a,
        off: 0,
        b: Src::Reg(live),
        c: None,
    });
    b.place(done);
    b.push(Inst::Ret);
    entry("ws_sim_walk", &P, b)
}

/// `ws_sim_replay(init, n_init, seed_mix, id, depth, deadlock, path, out)`: walks behavior
/// `id` alone, on one thread, for at most `depth` steps, writing each state it reaches to
/// `path` and how it ended to `out`
fn replay(w: u64) -> Function {
    const P: [&str; 8] = [
        "p_init",
        "p_n_init",
        "p_seed_mix",
        "p_id",
        "p_depth",
        "p_deadlock",
        "p_path",
        "p_out",
    ];
    let mut b = Body::default();
    let p = params(
        &mut b,
        &P,
        &[true, false, false, false, false, false, true, true],
    );
    let [init, n_init, seed_mix, id, depth, deadlock, path, out] =
        [p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]];
    let t = tid(&mut b);
    let done = b.label();
    let other = b.setp(Cmp::Ne, It::U64, t, 0);
    b.branch(other, true, done);
    let (walk, s) = begin(&mut b, w, init, n_init, seed_mix, id);
    store_state(&mut b, path, &s);
    let (top, end) = (b.label(), b.label());
    b.place(top);
    let moving = b.setp(Cmp::Eq, It::U64, walk.status, RUNNING);
    b.branch(moving, false, end);
    let deep = b.setp(Cmp::Ge, It::U64, walk.steps, depth);
    b.branch(deep, true, end);
    walk.step(&mut b, &s, deadlock);
    let moving = b.setp(Cmp::Eq, It::U64, walk.status, RUNNING);
    b.branch(moving, false, top);
    let a = entry_addr(&mut b, path, walk.steps, w);
    store_state(&mut b, a, &s);
    b.goto(top);
    b.place(end);
    let moving = b.setp(Cmp::Eq, It::U64, walk.status, RUNNING);
    let st = b.selp(It::U64, DONE, walk.status, moving);
    mov(&mut b, walk.status, st);
    walk.store(&mut b, out);
    b.place(done);
    b.push(Inst::Ret);
    entry("ws_sim_replay", &P, b)
}

/// `ws_sim_init(init, n_init, codes)`: the invariant code of each of Init's states, which TLC
/// checks before it walks from any
fn init_codes(w: u64) -> Function {
    const P: [&str; 3] = ["p_init", "p_n_init", "p_codes"];
    let mut b = Body::default();
    let p = params(&mut b, &P, &[true, false, true]);
    let t = tid(&mut b);
    let done = b.label();
    let out = b.setp(Cmp::Ge, It::U64, t, p[1]);
    b.branch(out, true, done);
    let a = entry_addr(&mut b, p[0], t, w);
    let s = load_state(&mut b, a, w);
    let c = b
        .call(INVARIANTS_FN, Some(Class::B32), s)
        .expect("a return register");
    let c = b.cvt(It::U64, It::U32, c);
    let a = entry_addr(&mut b, p[2], t, 1);
    store_state(&mut b, a, &[c]);
    b.place(done);
    b.push(Inst::Ret);
    entry("ws_sim_init", &P, b)
}
