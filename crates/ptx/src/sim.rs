//! The simulation kernels (`--simulate`, `--generate`), cu/sim.cuh's: `ws_sim_start`,
//! `ws_sim_walk`, `ws_sim_replay` and `ws_sim_init`, with the same names, parameters (all 8
//! bytes, a pointer or a u64), walk records and random choices, so warpspec-cuda's simulator
//! drives either the same way and a seed walks the same behaviors as on the CPU
//!
//! One thread walks one behavior. Behavior `id` draws from two SplitMix64 streams of the run's
//! seed, as `warpspec_abi::walk::Rng` starts them. A walk is six words: rng, retries,
//! generated, steps, `status | err << 32` and `code`. A step judges the builds the model's
//! ordered walk reports by the [`StepRule`] the module is emitted for: under `--simulate` the
//! earliest action of a shuffled order that keeps a successor or fails a check settles it
//! ([`ActionSink`]), and under `--generate` single draws from every successor do
//! ([`SuccessorSink`]). Only what the rule tries is checked and counted. A build no kernel can
//! judge, one that raised or overflowed, sets the encoding error, which the host resolves from
//! the state's full record, and a step that keeps nothing is a deadlock under the flag
//!
//! A step is a device function, `ws_sim_step`, which the walk and the replay call, and
//! `ws_below` another; the ordered walk is inlined into the step

use warpspec_abi::TracedBuild;
use warpspec_abi::walk::{GAMMA, MAX_DEVICE_RETRIES, RETRY_SEED, StepRule};
use warpspec_lir::ir::Module;
use warpspec_lir::traced::TraceWalk;

use crate::Target;
use crate::isa::{
    Atom, Body, Class, Cmp, Function, Inst, It, Module as Ptx, Mt, Op2, PLogic, Reg, Space, Src,
    Sreg, Sym,
};
use crate::kernels::{
    INVARIANTS_FN, Kernels, entry, entry_addr, entry_points, func_n, load_state, mov, params,
    shfl64, store_state, tid, update,
};
use crate::lower::{DataSet, ModuleCx, PrunedCodes, R, Sink, TraceArgs, Val, translate};

/// cu/sim.cuh's walk states
const RUNNING: u64 = 0;
const DONE: u64 = 1;
const FAILED: u64 = 2;
const ABANDONED: u64 = 3;

const ERR_INVARIANT: u64 = warpspec_abi::ERR_INVARIANT;
const ERR_ENCODING: u64 = warpspec_abi::ERR_ENCODING;
const ERR_DEADLOCK: u64 = warpspec_abi::ERR_DEADLOCK;

/// Words of a walk record
const WALK_WORDS: u64 = 6;

const BELOW_FN: &str = "ws_below";
const STEP_FN: &str = "ws_sim_step";

/// The simulation's PTX module of `m` for `target`, whose steps choose by `rule`, which the
/// caller has checked against the model's slots
pub(crate) fn module(m: &Module, rule: StepRule, target: Target) -> R<Ptx> {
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
        step_fn(&k, rule, &m.meta.tlc_action_ids, &mut data)?,
        start(w),
        walk(w),
        replay(w),
        init_codes(w),
    ];
    let mut all = data.functions(&cx)?;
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

/// An array in a step's own memory
#[derive(Clone, Copy)]
struct Table {
    base: Reg,
    mt: Mt,
    sp: Space,
}

impl Table {
    fn local(b: &mut Body, len: u32, mt: Mt) -> Self {
        let bytes = mt.bytes();
        let sym = b.local(u64::from(len) * bytes, bytes);
        Self {
            base: b.addr(sym),
            mt,
            sp: Space::Local,
        }
    }

    fn data(b: &mut Body, sym: Sym) -> Self {
        Self {
            base: b.addr(sym),
            mt: Mt::U32,
            sp: Space::Global,
        }
    }

    /// The address of the element at the u64 `i`
    fn at(self, b: &mut Body, i: Reg) -> Reg {
        let off = b.op2(Op2::Mul, It::U64, i, self.mt.bytes());
        b.op2(Op2::Add, It::U64, self.base, off)
    }

    fn get(self, b: &mut Body, i: Reg) -> Reg {
        let a = self.at(b, i);
        b.ld(self.sp, self.mt, a, 0)
    }

    fn set(self, b: &mut Body, i: Reg, v: impl Into<Src>) {
        let a = self.at(b, i);
        b.push(Inst::St {
            sp: self.sp,
            mt: self.mt,
            a,
            off: 0,
            v: v.into(),
        });
    }
}

/// A reservoir of one over a step's kept successors
struct Reservoir {
    pick: Vec<Reg>,
    rng: Reg,
    /// Successors offered so far, a u64
    kept: Reg,
}

impl Reservoir {
    fn new(b: &mut Body, s: &[Reg], rng: Reg) -> Self {
        Self {
            pick: s.iter().map(|&x| b.copy(x)).collect(),
            rng: b.copy(rng),
            kept: b.imm(Class::B64, 0),
        }
    }

    /// Offers one kept successor, which the first takes with no draw
    fn offer(&self, b: &mut Body, state: &[Reg]) {
        update(b, Op2::Add, It::U64, self.kept, 1);
        let (take, done) = (b.label(), b.label());
        let first = b.setp(Cmp::Eq, It::U64, self.kept, 1);
        b.branch(first, true, take);
        let v = below(b, self.rng, self.kept);
        let hit = b.setp(Cmp::Eq, It::U64, v, 0);
        b.branch(hit, false, done);
        b.place(take);
        for (&d, &v) in self.pick.iter().zip(state) {
            mov(b, d, v);
        }
        b.place(done);
    }
}

/// `ws_below`'s number below `n`, stepping the generator `rng` in place
fn below(b: &mut Body, rng: Reg, n: Reg) -> Reg {
    let r = b.call_n(BELOW_FN, &[Class::B64; 2], vec![rng, n]);
    mov(b, rng, r[1]);
    r[0]
}

/// `v` if the build's `outcome` is `want`
fn is(b: &mut Body, outcome: Reg, want: TracedBuild) -> Reg {
    b.setp(Cmp::Eq, It::U32, outcome, u64::from(want.as_wire()))
}

fn invariants(b: &mut Body, state: &[Reg]) -> Reg {
    b.call(INVARIANTS_FN, Some(Class::B32), state.to_vec())
        .expect("a return register")
}

/// The error of a pruned successor's failed check `code`: only an invariant is an answer the
/// device can give, so a sequence cut short or a PROPERTY goes to the host
fn pruned_err(b: &mut Body, codes: PrunedCodes, code: Reg) -> Reg {
    let (_, inv) = codes.classify(b, code);
    b.selp(It::U64, ERR_INVARIANT, ERR_ENCODING, inv)
}

/// One step's builds under [`StepRule::Action`], cu/sim.cuh's WsSimSink: each judged by the
/// turn its action takes in the shuffled order, `best` the earliest that kept a successor or
/// failed a check
struct ActionSink {
    codes: PrunedCodes,
    actions: u32,
    /// The TLC action of each slot
    action: Table,
    /// The turn of each action
    turn: Table,
    /// Successors tried, by turn
    count: Table,
    reservoir: Reservoir,
    /// The generator once the order is drawn
    start: Reg,
    best: Reg,
    err: Reg,
    code: Reg,
    /// A build the step cannot judge
    lost: Reg,
}

impl ActionSink {
    fn counted(&self, b: &mut Body, turn: Reg, add: impl Into<Src>) {
        let n = self.count.get(b, turn);
        let n = b.op2(Op2::Add, It::U64, n, add);
        self.count.set(b, turn, n);
    }
}

impl Sink for ActionSink {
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
            state,
            ..
        } = ev
        else {
            return Err(format!("{ev:?}: an event the ordered walk does not report"));
        };
        let stop = b.imm(Class::Pred, 0);
        let end = b.label();
        let intermediate = is(b, outcome, TracedBuild::Intermediate);
        b.branch(intermediate, true, end);
        let kept = is(b, outcome, TracedBuild::Kept);
        let pruned = is(b, outcome, TracedBuild::Pruned);
        // the walk stops at a build that raised, so what other actions hold is unknown
        let known = b.plogic(PLogic::Or, kept, pruned);
        let judged = b.label();
        b.branch(known, true, judged);
        mov(b, self.lost, 1);
        mov(b, stop, 1);
        b.goto(end);

        b.place(judged);
        let slot = b.cvt(It::U64, It::U32, slot);
        let action = self.action.get(b, slot);
        let action = b.cvt(It::U64, It::U32, action);
        let turn = self.turn.get(b, action);
        let turn = b.cvt(It::U64, It::U32, turn);
        let later = b.setp(Cmp::Lt, It::U64, self.best, turn);
        b.branch(later, true, end);
        let settled = b.setp(Cmp::Eq, It::U64, turn, self.best);
        let failed = b.setp(Cmp::Ne, It::U64, self.err, 0);
        let over = b.plogic(PLogic::And, settled, failed);
        b.branch(over, true, end);
        let copies = b.cvt(It::U64, It::U32, copies);
        let passes = b.setp(Cmp::Eq, It::U32, code, 0);
        let quiet = b.plogic(PLogic::And, pruned, passes);
        let settles = b.label();
        b.branch(quiet, false, settles);
        self.counted(b, turn, copies);
        b.goto(end);

        b.place(settles);
        let same = b.label();
        b.branch(settled, true, same);
        mov(b, self.best, turn);
        mov(b, self.reservoir.kept, 0);
        mov(b, self.reservoir.rng, self.start);
        b.place(same);
        let (dropped, fails) = (b.label(), b.label());
        b.branch(kept, false, dropped);
        let c = invariants(b, &state);
        mov(b, self.code, c);
        let hit = b.setp(Cmp::Ne, It::U32, c, 0);
        let e = b.selp(It::U64, ERR_INVARIANT, 0, hit);
        mov(b, self.err, e);
        b.branch(hit, true, fails);
        self.counted(b, turn, copies);
        let left = b.copy(copies);
        let top = b.label();
        b.place(top);
        let gone = b.setp(Cmp::Eq, It::U64, left, 0);
        b.branch(gone, true, end);
        update(b, Op2::Sub, It::U64, left, 1);
        self.reservoir.offer(b, &state);
        b.goto(top);

        b.place(dropped);
        mov(b, self.code, code);
        let e = pruned_err(b, self.codes, code);
        mov(b, self.err, e);
        b.place(fails);
        // the first copy fails
        self.counted(b, turn, 1u64);
        if self.actions == 1 {
            // no other action can come before a lone one's failure
            mov(b, stop, 1);
        }
        b.place(end);
        Ok(stop)
    }
}

/// One step's builds under [`StepRule::Successor`], cu/sim.cuh's WsSimSink with
/// WS_SIM_GENERATE: a reservoir of the kept ones, and the others' failing codes
struct SuccessorSink {
    reservoir: Reservoir,
    /// Successors not kept, a u64, and the codes of the first [`MAX_DEVICE_RETRIES`]
    other: Reg,
    codes: Table,
    /// Some other build fails a check
    failing: Reg,
    /// A build the step cannot judge
    lost: Reg,
}

impl Sink for SuccessorSink {
    fn generated(&self, _: &mut Body) {}
    fn overflow(&self, _: &mut Body) {}
    fn emit(&self, _: &mut Body, _: Vec<Reg>) {}
    fn pruned(&self, _: &mut Body, _: Reg) {}

    fn trace(&self, b: &mut Body, ev: TraceArgs) -> R<Reg> {
        let TraceArgs::Build {
            copies,
            outcome,
            code,
            state,
            ..
        } = ev
        else {
            return Err(format!("{ev:?}: an event the ordered walk does not report"));
        };
        let stop = b.imm(Class::Pred, 0);
        let (end, judged, dropped) = (b.label(), b.label(), b.label());
        let intermediate = is(b, outcome, TracedBuild::Intermediate);
        b.branch(intermediate, true, end);
        let kept = is(b, outcome, TracedBuild::Kept);
        let pruned = is(b, outcome, TracedBuild::Pruned);
        let known = b.plogic(PLogic::Or, kept, pruned);
        // a drawn copy alone cannot name the emissions of its build before it
        let single = b.setp(Cmp::Eq, It::U32, copies, 1);
        let known = b.plogic(PLogic::And, known, single);
        b.branch(known, true, judged);
        mov(b, self.lost, 1);
        mov(b, stop, 1);
        b.goto(end);
        b.place(judged);
        b.branch(kept, false, dropped);
        self.reservoir.offer(b, &state);
        b.goto(end);
        b.place(dropped);
        let full = b.label();
        let fits = b.setp(Cmp::Lt, It::U64, self.other, u64::from(MAX_DEVICE_RETRIES));
        b.branch(fits, false, full);
        self.codes.set(b, self.other, code);
        b.place(full);
        let bad = b.setp(Cmp::Ne, It::U32, code, 0);
        let failing = b.plogic(PLogic::Or, self.failing, bad);
        mov(b, self.failing, failing);
        update(b, Op2::Add, It::U64, self.other, 1);
        b.place(end);
        Ok(stop)
    }
}

/// The step's parameters, the state's words then these, and its return values, these then
/// the state's words
const STEP_IN: usize = 5;
const STEP_OUT: usize = 7;

/// A step's results in registers, its jump target once they are final and the state it moves
/// to while `status` is [`RUNNING`]
struct Step {
    status: Reg,
    rng: Reg,
    retries: Reg,
    generated: Reg,
    steps: Reg,
    err: Reg,
    code: Reg,
    next: Vec<Reg>,
    deadlock: Reg,
    end: u32,
}

impl Step {
    /// Ends the step at a state that kept no successor
    fn stuck(&self, b: &mut Body) {
        let check = b.setp(Cmp::Ne, It::U64, self.deadlock, 0);
        let status = b.selp(It::U64, FAILED, DONE, check);
        mov(b, self.status, status);
        let err = b.selp(It::U64, ERR_DEADLOCK, 0, check);
        mov(b, self.err, err);
        b.goto(self.end);
    }

    /// Moves the walk on to `pick`
    fn moves(&self, b: &mut Body, pick: &[Reg]) {
        mov(b, self.status, RUNNING);
        mov(b, self.err, 0);
        update(b, Op2::Add, It::U64, self.steps, 1);
        for (&d, &v) in self.next.iter().zip(pick) {
            mov(b, d, v);
        }
        b.goto(self.end);
    }

    /// Ends the step with the error `err` and the u32 `code` where `err` is not 0
    fn fails_on(&self, b: &mut Body, err: Reg, code: Reg) {
        let passed = b.label();
        let failed = b.setp(Cmp::Ne, It::U64, err, 0);
        b.branch(failed, false, passed);
        mov(b, self.err, err);
        let code = b.cvt(It::U64, It::U32, code);
        mov(b, self.code, code);
        b.goto(self.end);
        b.place(passed);
    }
}

/// `ws_sim_step(s..., rng, retries, generated, steps, deadlock) -> (status, rng, retries,
/// generated, steps, err, code, s...)`: one step of a walk from `s`, cu/sim.cuh's
/// `ws_sim_step`; the state moves on only while the walk runs
fn step_fn(k: &Kernels, rule: StepRule, slots: &[u32], data: &mut DataSet) -> R<Function> {
    let w = k.w as usize;
    let classes = vec![Class::B64; w + STEP_IN];
    let rets = vec![Class::B64; w + STEP_OUT];
    let (mut f, p, r) = func_n(STEP_FN, &classes, &rets);
    let b = &mut f.body;
    let s = &p[..w];
    // a step the kernel cannot judge ends as it begins here
    let step = Step {
        status: b.imm(Class::B64, FAILED),
        rng: b.copy(p[w]),
        retries: b.copy(p[w + 1]),
        generated: b.copy(p[w + 2]),
        steps: b.copy(p[w + 3]),
        err: b.imm(Class::B64, ERR_ENCODING),
        code: b.imm(Class::B64, 0),
        next: s.iter().map(|&x| b.copy(x)).collect(),
        deadlock: p[w + 4],
        end: b.label(),
    };
    match rule {
        StepRule::Action { actions } => by_action(k, data, b, s, &step, actions, slots)?,
        StepRule::Successor => by_successor(k, data, b, s, &step)?,
    }
    b.place(step.end);
    let head = [
        step.status,
        step.rng,
        step.retries,
        step.generated,
        step.steps,
        step.err,
        step.code,
    ];
    for (&d, &v) in r.iter().zip(head.iter().chain(&step.next)) {
        mov(b, d, v);
    }
    b.push(Inst::Ret);
    Ok(f)
}

/// The model's ordered walk from `s`, its builds to `sink`: the u32 number of builds
fn ordered(k: &Kernels, data: &mut DataSet, b: &mut Body, s: &[Reg], sink: &dyn Sink) -> R<Reg> {
    let state = Val::Agg(s.iter().map(|&x| Val::S(x)).collect());
    let walk = k.cx.func(TraceWalk::Ordered.name())?;
    match translate(k.cx, data, b, walk, vec![state], Some(sink))? {
        Val::S(n) if n.class == Class::B32 => Ok(n),
        _ => Err("the ordered walk returns no u32".into()),
    }
}

/// Ends the step where the walk lost a build or its count saturated, unless `failed` holds
fn lost(b: &mut Body, step: &Step, lost: Reg, n: Reg, failed: Reg) {
    let saturated = b.setp(Cmp::Eq, It::U32, n, u64::from(warpspec_abi::SATURATED));
    let open = b.pnot(failed);
    let saturated = b.plogic(PLogic::And, saturated, open);
    let lost = b.plogic(PLogic::Or, lost, saturated);
    b.branch(lost, true, step.end);
}

fn by_action(
    k: &Kernels,
    data: &mut DataSet,
    b: &mut Body,
    s: &[Reg],
    step: &Step,
    actions: u32,
    slots: &[u32],
) -> R<()> {
    let n = u64::from(actions);
    let order = Table::local(b, actions, Mt::U32);
    let turn = Table::local(b, actions, Mt::U32);
    let count = Table::local(b, actions, Mt::U64);
    // each loop below runs its u64 counter over the actions
    let i = b.imm(Class::B64, 0);
    let top = b.label();
    b.place(top);
    let v = b.cvt(It::U32, It::U64, i);
    order.set(b, i, v);
    count.set(b, i, 0u64);
    update(b, Op2::Add, It::U64, i, 1);
    let more = b.setp(Cmp::Lt, It::U64, i, n);
    b.branch(more, true, top);

    // Fisher-Yates from the last action down, `i` one past the place it fills
    let (top, drawn) = (b.label(), b.label());
    b.place(top);
    let more = b.setp(Cmp::Lt, It::U64, 1u64, i);
    b.branch(more, false, drawn);
    let j = below(b, step.rng, i);
    update(b, Op2::Sub, It::U64, i, 1);
    let (x, y) = (order.get(b, i), order.get(b, j));
    order.set(b, i, y);
    order.set(b, j, x);
    b.goto(top);
    b.place(drawn);

    mov(b, i, 0);
    let top = b.label();
    b.place(top);
    let a = order.get(b, i);
    let a = b.cvt(It::U64, It::U32, a);
    let v = b.cvt(It::U32, It::U64, i);
    turn.set(b, a, v);
    update(b, Op2::Add, It::U64, i, 1);
    let more = b.setp(Cmp::Lt, It::U64, i, n);
    b.branch(more, true, top);

    let table = data.table(slots);
    let sink = ActionSink {
        codes: k.pruned,
        actions,
        action: Table::data(b, table),
        turn,
        count,
        reservoir: Reservoir::new(b, s, step.rng),
        start: b.copy(step.rng),
        best: b.imm(Class::B64, n),
        err: b.imm(Class::B64, 0),
        code: b.imm(Class::B32, 0),
        lost: b.imm(Class::Pred, 0),
    };
    let built = ordered(k, data, b, s, &sink)?;
    // a lone action's earlier failure stands, since the walk stopped there
    let failed = b.setp(Cmp::Ne, It::U64, sink.err, 0);
    lost(b, step, sink.lost, built, failed);

    mov(b, i, 0);
    let (top, counted) = (b.label(), b.label());
    b.place(top);
    let more = b.setp(Cmp::Lt, It::U64, i, n);
    b.branch(more, false, counted);
    let unvisited = b.setp(Cmp::Lt, It::U64, sink.best, i);
    b.branch(unvisited, true, counted);
    let c = count.get(b, i);
    update(b, Op2::Add, It::U64, step.generated, c);
    update(b, Op2::Add, It::U64, i, 1);
    b.goto(top);
    b.place(counted);
    mov(b, step.rng, sink.reservoir.rng);
    step.fails_on(b, sink.err, sink.code);
    let kept = b.label();
    let none = b.setp(Cmp::Eq, It::U64, sink.best, n);
    b.branch(none, false, kept);
    step.stuck(b);
    b.place(kept);
    step.moves(b, &sink.reservoir.pick);
    Ok(())
}

fn by_successor(k: &Kernels, data: &mut DataSet, b: &mut Body, s: &[Reg], step: &Step) -> R<()> {
    let sink = SuccessorSink {
        reservoir: Reservoir::new(b, s, step.rng),
        other: b.imm(Class::B64, 0),
        codes: Table::local(b, MAX_DEVICE_RETRIES, Mt::U32),
        failing: b.imm(Class::Pred, 0),
        lost: b.imm(Class::Pred, 0),
    };
    let built = ordered(k, data, b, s, &sink)?;
    let Reservoir { pick, rng, kept } = &sink.reservoir;
    let (kept, other) = (*kept, sink.other);
    mov(b, step.rng, *rng);
    let open = b.imm(Class::Pred, 0);
    lost(b, step, sink.lost, built, open);
    let wide = b.setp(Cmp::Lt, It::U64, u64::from(MAX_DEVICE_RETRIES), other);
    let untracked = b.plogic(PLogic::And, sink.failing, wide);
    b.branch(untracked, true, step.end);

    let (top, chosen) = (b.label(), b.label());
    b.place(top);
    let none = b.setp(Cmp::Eq, It::U64, other, 0);
    b.branch(none, true, chosen);
    let retry = b.label();
    let forced = b.setp(Cmp::Eq, It::U64, kept, 0);
    b.branch(forced, true, retry);
    let all = b.op2(Op2::Add, It::U64, kept, other);
    let v = below(b, step.retries, all);
    let takes_kept = b.setp(Cmp::Lt, It::U64, v, kept);
    b.branch(takes_kept, true, chosen);
    b.place(retry);
    let i = b.imm(Class::B64, 0);
    let drawn = b.label();
    let last = b.setp(Cmp::Eq, It::U64, other, 1);
    b.branch(last, true, drawn);
    let v = below(b, step.retries, other);
    mov(b, i, v);
    b.place(drawn);
    update(b, Op2::Sub, It::U64, other, 1);
    update(b, Op2::Add, It::U64, step.generated, 1);
    b.branch(sink.failing, false, top);
    let c = sink.codes.get(b, i);
    let passes = b.label();
    let bad = b.setp(Cmp::Ne, It::U32, c, 0);
    b.branch(bad, false, passes);
    let e = pruned_err(b, k.pruned, c);
    step.fails_on(b, e, c);
    b.place(passes);
    let moved = sink.codes.get(b, other);
    sink.codes.set(b, i, moved);
    b.goto(top);

    b.place(chosen);
    let some = b.label();
    let none = b.setp(Cmp::Eq, It::U64, kept, 0);
    b.branch(none, false, some);
    step.stuck(b);
    b.place(some);
    update(b, Op2::Add, It::U64, step.generated, 1);
    let c = invariants(b, pick);
    let hit = b.setp(Cmp::Ne, It::U32, c, 0);
    let e = b.selp(It::U64, ERR_INVARIANT, 0, hit);
    step.fails_on(b, e, c);
    step.moves(b, pick);
    Ok(())
}

/// A walk's words in registers that change as it steps
struct Walk {
    rng: Reg,
    retries: Reg,
    generated: Reg,
    steps: Reg,
    status: Reg,
    err: Reg,
    code: Reg,
}

impl Walk {
    /// Stores the walk's six words at `a`
    fn store(&self, b: &mut Body, a: Reg) {
        let hi = b.op2(Op2::Shl, It::U64, self.err, 32);
        let ended = b.op2(Op2::Or, It::U64, self.status, hi);
        store_state(
            b,
            a,
            &[
                self.rng,
                self.retries,
                self.generated,
                self.steps,
                ended,
                self.code,
            ],
        );
    }

    /// One step from the state `s`, cu/sim.cuh's ws_sim_step, which moves `s` on
    fn step(&self, b: &mut Body, s: &[Reg], deadlock: Reg) {
        let mut args = s.to_vec();
        args.extend([self.rng, self.retries, self.generated, self.steps, deadlock]);
        let rets = vec![Class::B64; s.len() + STEP_OUT];
        let r = b.call_n(STEP_FN, &rets, args);
        for (&d, &v) in [
            self.status,
            self.rng,
            self.retries,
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

/// `ws_sim_begin`: behavior `id`'s walk of a run from `seed` and its initial state, drawn from
/// Init's `n_init`
fn begin(b: &mut Body, w: u64, init: Reg, n_init: Reg, seed: Reg, id: Reg) -> (Walk, Vec<Reg>) {
    let z = b.op2(Op2::Add, It::U64, id, GAMMA);
    let behavior = mix(b, z);
    let z = mix(b, seed);
    let rng = b.op2(Op2::Xor, It::U64, z, behavior);
    let z = b.op2(Op2::Xor, It::U64, seed, RETRY_SEED);
    let z = mix(b, z);
    let z = mix(b, z);
    let retries = b.op2(Op2::Xor, It::U64, z, behavior);
    let r = b.call_n(BELOW_FN, &[Class::B64; 2], vec![rng, n_init]);
    let a = entry_addr(b, init, r[0], w);
    let s = load_state(b, a, w);
    let walk = Walk {
        rng: b.copy(r[1]),
        retries: b.copy(retries),
        generated: b.imm(Class::B64, 0),
        steps: b.imm(Class::B64, 0),
        status: b.imm(Class::B64, RUNNING),
        err: b.imm(Class::B64, 0),
        code: b.imm(Class::B64, 0),
    };
    (walk, s.iter().map(|&x| b.copy(x)).collect())
}

/// `ws_sim_start(init, n_init, seed, base, n, cur, walks)`: starts the chunk's `n`
/// behaviors, from behavior `base` on, at their initial states
fn start(w: u64) -> Function {
    const P: [&str; 7] = [
        "p_init", "p_n_init", "p_seed", "p_base", "p_n", "p_cur", "p_walks",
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
    let status = b.op2(Op2::And, It::U64, words[4], 0xffff_ffffu64);
    let running = b.setp(Cmp::Eq, It::U64, status, RUNNING);
    b.branch(running, false, count);
    let walk = Walk {
        rng: b.copy(words[0]),
        retries: b.copy(words[1]),
        generated: b.copy(words[2]),
        steps: b.copy(words[3]),
        status: b.copy(status),
        err: b.op2(Op2::Shr, It::U64, words[4], 32),
        code: b.op2(Op2::And, It::U64, words[5], 0xffff_ffffu64),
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

/// `ws_sim_replay(init, n_init, seed, id, depth, deadlock, path, out)`: walks behavior
/// `id` alone, on one thread, for at most `depth` steps, writing each state it reaches to
/// `path` and how it ended to `out`
fn replay(w: u64) -> Function {
    const P: [&str; 8] = [
        "p_init",
        "p_n_init",
        "p_seed",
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
    let [init, n_init, seed, id, depth, deadlock, path, out] =
        [p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]];
    let t = tid(&mut b);
    let done = b.label();
    let other = b.setp(Cmp::Ne, It::U64, t, 0);
    b.branch(other, true, done);
    let (walk, s) = begin(&mut b, w, init, n_init, seed, id);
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
