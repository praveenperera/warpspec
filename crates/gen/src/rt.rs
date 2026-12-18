//! TLC's operators that read or change what the checker keeps as it explores: `TLCGet("level")`,
//! the registers `TLCSet(i, v)` writes and `TLCGet(i)` reads, and the lines `Print` and
//! `PrintT` print
//!
//! What they do depends on when TLC evaluates them ([`When`]). In Init, and in the CONSTRAINT
//! on its states, which the generator evaluates itself, the level is a constant (0 in Init, 1
//! on an initial state), registers live in [`Runtime`], and each print or register write is
//! kept as a [`Start`] the model replays when a run starts (`rt_start`). In Next, the
//! CONSTRAINT and the invariants they become calls of the checker's runtime, `rt::name(..)`,
//! which the CPU backends provide (host/src/rt.rs) and the GPU backends refuse
//!
//! An effect (a print or a register write) is staged as a chain of `let vN: u64 = rt::..`
//! calls, each taking the temp of the call before it, so the last temp roots the chain in the
//! code that runs it. It carries the guard under which TLC evaluates it: the IF arms and
//! short-circuits around it, and in Next the guards of its branch evaluated before it. A
//! print's text is TLC's one-line form of the value, passed as bytes, with the integers left
//! to the runtime; the runtime wraps it at 80 columns as TLC does

use crate::plan::Shape;
use crate::stage::BindTy;
use crate::stage::Root;
use crate::stage::{StageExpr, expr::RuntimeOp};
use crate::univ::Staged;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;
use warpspec_lir::ir::BinOp;
use warpspec_lir::ir::HostFn;

use warpspec_lir::gpu::{Blocker, Kind as BlockerKind, Location, SubjectKind};
use warpspec_syntax::lower::Ast;

use crate::stage::{Cx, Env, Gen, Kind, NextLevel, V};
use crate::ty::Ty;
use crate::univ::{R, Univ, Value, eval_error};

/// When TLC evaluates an expression, which decides what the runtime operators do there
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum When {
    /// Outside the evaluation of a state: an ASSUME, a constant, a liveness atom; the
    /// operators are left to the rest of the evaluator
    #[default]
    Other,
    /// Init, which TLC evaluates before any state exists: the level is 0
    Init,
    /// The CONSTRAINT and invariants on an initial state, evaluated while generating: level 1
    InitState,
    /// Next and the ACTION_CONSTRAINT, from a state the run expands: that state's level
    Next,
    /// The CONSTRAINT and the invariants on a state the run reached: its level, one past the
    /// level of the state it was expanded from
    Successor,
}

impl When {
    /// Whether the code runs as the model runs, rather than while generating
    pub(crate) fn runs(self) -> bool {
        matches!(self, When::Next | When::Successor)
    }
}

/// Set in the number of an effect the CONSTRAINT made on an initial state, beside the state's
/// place in Init's order: TLC's breadth-first search does Init's own effects and these in Init's
/// order, while its `-dfid` computes all of Init, doing Init's own, before it checks any state.
/// The host's `rt::CHECK_EFFECT`
pub const CHECK_EFFECT: u64 = 1 << 32;

/// An effect evaluated while generating, which the model replays when a run starts
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Start {
    /// The effect's number, which two branches that share it share
    pub id: u64,
    pub what: StartKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StartKind {
    /// A print: the one-line text of each value, `Print`'s two or `PrintT`'s one
    Print(Vec<String>),
    /// `TLCSet(i, v)`
    Set(i64, i64),
}

/// The runtime effects staged on a branch, boxed so the many branches with none, which the
/// generator copies down every level of a recursion, each hold one word
#[derive(Clone, Debug, Default)]
pub struct Effects(Option<Box<EffectsIn>>);

#[derive(Clone, Debug, Default)]
struct EffectsIn {
    /// The temps of the effects the model runs, in evaluation order; the code that runs the
    /// branch keeps each as a root
    run: Vec<String>,
    /// The effects evaluated while generating, in Init and the CONSTRAINT on its states,
    /// which the model replays when a run starts
    start: Vec<Start>,
}

impl Effects {
    fn get(&mut self) -> &mut EffectsIn {
        self.0.get_or_insert_default()
    }

    /// The temps of the effects the model runs
    pub fn run(&self) -> &[String] {
        self.0.as_ref().map_or(&[], |e| &e.run)
    }

    /// Adds effect `t` to those the model runs; a value it reads that was staged past its
    /// encoding is checked first, where the effect stands, so the effect never sees the value
    /// the encoding holds in its place, as a guard does not
    fn push_run(cx: &mut Cx, t: String) {
        cx.raise_cuts_read_by(&t);
        cx.effects.get().run.push(t);
    }

    fn push_start(&mut self, x: Start) {
        self.get().start.push(x);
    }

    /// Keeps only the first `len` runtime effects (those staged before an earlier check)
    pub fn truncate_run(&mut self, len: usize) {
        if let Some(e) = &mut self.0 {
            e.run.truncate(len);
        }
    }

    /// Drops the effects the model runs, keeping those evaluated while generating
    pub fn clear_run(&mut self) {
        self.truncate_run(0);
    }

    /// Appends the effects `other` staged that these do not hold yet, in `other`'s order, as
    /// where code evaluated on a branch of its own runs on this one too
    pub fn absorb(&mut self, other: &Effects) {
        let Some(o) = &other.0 else {
            return;
        };
        let e = self.get();
        for t in &o.run {
            if !e.run.contains(t) {
                e.run.push(t.clone());
            }
        }
        for x in &o.start {
            if !e.start.contains(x) {
                e.start.push(x.clone());
            }
        }
    }

    /// Takes the effects the model runs
    pub fn take_run(&mut self) -> Vec<String> {
        self.0
            .as_mut()
            .map(|e| std::mem::take(&mut e.run))
            .unwrap_or_default()
    }

    /// The effects evaluated while generating
    pub fn start(&self) -> &[Start] {
        self.0.as_ref().map_or(&[], |e| &e.start)
    }

    /// Takes the effects evaluated while generating
    pub fn take_start(&mut self) -> Vec<Start> {
        self.0
            .as_mut()
            .map(|e| std::mem::take(&mut e.start))
            .unwrap_or_default()
    }
}

/// How much staging has touched TLC's runtime operators, from [`Runtime::mark`]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RtMark {
    reads: u64,
    sets: u64,
    uses: u64,
}

/// The generator's side of the runtime operators
#[derive(Default)]
pub struct Runtime {
    /// TLC's registers while generating, as Init has set them so far
    regs: RefCell<BTreeMap<i64, i64>>,
    /// The registers before Init, which every evaluation of Init starts from
    base: RefCell<BTreeMap<i64, i64>>,
    /// The operators the model runs, in the order first staged
    ops: RefCell<Vec<RtOp>>,
    /// The user operator calls being staged, outermost first
    calls: RefCell<Vec<String>>,
    /// Whether the model writes a register as it runs, which needs one worker
    writes: Cell<bool>,
    /// Whether the model prints with Print or PrintT as it searches, in Next, a CONSTRAINT,
    /// an invariant or a property, which fixes one-worker check order; a print the generator
    /// does, in Init or an ASSUME, is one of the start's effects, which every search does in
    /// Init's order
    prints: Cell<bool>,
    /// The last effect number given out; 0 names no effect
    fx: Cell<u64>,
    last_effect: Cell<u64>,
    /// The registers the ASSUMEs set, as the model sets them when a run starts
    seeded: RefCell<Vec<Start>>,
    /// The registers the ASSUMEs set to a value other than an integer, with its text, which
    /// a read refuses
    opaque: RefCell<BTreeMap<i64, String>>,
    /// How many register reads and writes have been staged, so a caller can tell whether
    /// what it staged touched the registers
    reads: Cell<u64>,
    sets: Cell<u64>,
    /// How many uses of an operator have been staged where it runs, so a caller can tell
    /// whether what it staged runs one
    uses: Cell<u64>,
    /// Nesting depth of speculative `probe` calls: while non-zero, global generator caches
    /// for function normalization must not be mutated
    probing: Cell<u32>,
}

impl Runtime {
    /// Sets register `i` to `v` before Init, as an ASSUME's `TLCSet` leaves it
    pub fn seed(&self, i: i64, v: &Value) {
        let Value::Int(n) = v else {
            self.opaque.borrow_mut().insert(i, tlc_text(v));
            return;
        };
        self.base.borrow_mut().insert(i, *n);
        self.regs.borrow_mut().insert(i, *n);
        let id = self.next_fx();
        self.seeded.borrow_mut().push(Start {
            id,
            what: StartKind::Set(i, *n),
        });
    }

    /// What the ASSUMEs set in the registers, which a model that reads them as it runs sets
    /// first when a run starts
    pub fn seeded(&self) -> Vec<Start> {
        self.seeded.borrow().clone()
    }

    /// Puts the registers back to how they were before Init, for another evaluation of it
    pub fn restart(&self) {
        *self.regs.borrow_mut() = self.base.borrow().clone();
    }

    /// Does again what effect `x` did to the registers
    pub fn replay(&self, x: &Start) {
        if let StartKind::Set(i, v) = x.what {
            self.regs.borrow_mut().insert(i, v);
        }
    }

    fn note(&self, op: &str) {
        self.uses.set(self.uses.get() + 1);
        let mut ops = self.ops.borrow_mut();
        if !ops.iter().any(|o| o.name == op) {
            ops.push(RtOp {
                name: op.to_string(),
                via: self.calls.borrow().clone(),
            });
        }
    }

    /// Starts staging a call of user operator `n`, which an operator it runs is reached
    /// through; [`Runtime::leave`] ends it
    pub fn enter(&self, n: &str) {
        self.calls.borrow_mut().push(n.to_string());
    }

    /// Ends the call [`Runtime::enter`] started
    pub fn leave(&self) {
        self.calls.borrow_mut().pop();
    }

    /// Last staged print or register write, excluding reads
    pub(crate) fn last_effect(&self) -> u64 {
        self.last_effect.get()
    }

    fn next_fx(&self) -> u64 {
        self.fx.set(self.fx.get() + 1);
        self.fx.get()
    }

    /// The operators the model runs, first staged first
    pub fn ops(&self) -> Vec<RtOp> {
        self.ops.borrow().clone()
    }

    /// Whether the model writes a register as it runs
    pub fn writes(&self) -> bool {
        self.writes.get()
    }

    /// Whether the model prints with Print or PrintT as it searches
    pub fn prints(&self) -> bool {
        self.prints.get()
    }

    /// How many register reads have been staged so far
    pub fn reads(&self) -> u64 {
        self.reads.get()
    }

    /// How many register writes have been staged so far
    pub fn sets(&self) -> u64 {
        self.sets.get()
    }

    /// How many uses of runtime operators have been staged so far
    pub fn uses(&self) -> u64 {
        self.uses.get()
    }

    /// The register reads and writes and runtime operator uses staged so far, which differs
    /// from an earlier mark exactly where what was staged since touches TLC's runtime
    /// operators, however often it runs one
    pub fn mark(&self) -> RtMark {
        RtMark {
            reads: self.reads.get(),
            sets: self.sets.get(),
            uses: self.uses.get(),
        }
    }

    /// Snapshot of runtime-operator tracking state, restored by [`Runtime::restore`] when a
    /// speculative staging attempt is discarded
    pub fn snap(&self) -> RuntimeSnap {
        RuntimeSnap {
            ops: self.ops.borrow().clone(),
            regs: self.regs.borrow().clone(),
            calls: self.calls.borrow().clone(),
            writes: self.writes.get(),
            prints: self.prints.get(),
            fx: self.fx.get(),
            last_effect: self.last_effect.get(),
            reads: self.reads.get(),
            sets: self.sets.get(),
            uses: self.uses.get(),
        }
    }

    /// Restores runtime-operator tracking state from a snapshot taken by [`Runtime::snap`]
    pub fn restore(&self, snap: &RuntimeSnap) {
        *self.ops.borrow_mut() = snap.ops.clone();
        *self.regs.borrow_mut() = snap.regs.clone();
        *self.calls.borrow_mut() = snap.calls.clone();
        self.writes.set(snap.writes);
        self.prints.set(snap.prints);
        self.fx.set(snap.fx);
        self.last_effect.set(snap.last_effect);
        self.reads.set(snap.reads);
        self.sets.set(snap.sets);
        self.uses.set(snap.uses);
    }

    /// Whether staging is currently inside a speculative [`Runtime::probe`]
    pub fn probing(&self) -> bool {
        self.probing.get() > 0
    }

    /// Whether `f` stages a use of an operator where it runs, with what it staged forgotten,
    /// so a caller can choose how to stage an expression before staging it in earnest
    pub fn probe<T>(&self, f: impl FnOnce() -> T) -> (T, bool) {
        let snap = self.snap();
        let depth = self.probing.get();
        self.probing.set(depth + 1);
        let r = f();
        self.probing.set(depth);
        let used = self.uses.get() != snap.uses;
        self.restore(&snap);
        (r, used)
    }
}

/// Snapshot of [`Runtime`] state for speculative probes
pub struct RuntimeSnap {
    ops: Vec<RtOp>,
    regs: BTreeMap<i64, i64>,
    calls: Vec<String>,
    writes: bool,
    prints: bool,
    fx: u64,
    last_effect: u64,
    reads: u64,
    sets: u64,
    uses: u64,
}

/// A runtime operator the model runs
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RtOp {
    /// The operator as diagnostics name it, such as `TLCGet("level")`
    pub name: String,
    /// The user operator calls its first staging was reached through, outermost first, such
    /// as TLCExt's AssertEq for its PrintT
    pub via: Vec<String>,
}

/// `ops` by name, as a note lists them
pub fn names(ops: &[RtOp]) -> String {
    ops.iter()
        .map(|o| o.name.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

/// What a model that runs TLC's runtime operators needs from the checker
#[derive(Clone, Debug, Default)]
pub struct RtModel {
    /// What Init and the CONSTRAINT on its states printed and set, in order, each numbered by
    /// how many initial states Init generated before it, whose checks TLC runs first, with
    /// [`CHECK_EFFECT`] set for the CONSTRAINT's
    pub start: Vec<(u64, Start)>,
    /// The search must run on one worker, as registers written as it runs are shared
    pub one_worker: bool,
    /// The model prints with Print or PrintT as it searches, so one worker checks in TLC's
    /// order; Init's prints alone are `start`'s
    pub prints: bool,
    /// Operations TLC repeats during trace recovery
    pub recovery: warpspec_lir::ir::RecoveryEffects,
    /// The operators the model runs
    pub ops: Vec<RtOp>,
    /// The residual CONSTRAINT, when it or an invariant runs an operator here, staged on the
    /// packed successor so its effects run as TLC runs them; otherwise each slot checks it
    pub constraint: Option<RtConstraint>,
    /// The effects of each invariant, in the order `invariants_hold` checks them
    pub invariants: Vec<Vec<String>>,
}

/// The CONSTRAINT conjuncts not compiled into bounds, staged on the packed successor `t`
#[derive(Clone, Debug)]
pub struct RtConstraint {
    pub stmts: Vec<crate::stage::Stmt>,
    /// Whether the conjuncts hold, which prunes the successor where they do not
    pub holds: crate::stage::Root,
    /// The checks evaluating them raised, each of which stops the run where it fails, in
    /// evaluation order, with what it stops the run as
    pub checks: Vec<(crate::stage::Root, Kind)>,
    /// The temps of its effects, in evaluation order
    pub effects: Vec<String>,
}

/// The most members of a universe a print lists by value, one guarded text each
const MAX_LISTED: usize = 4096;

/// The TLC register a `TLCGet` reads, the counter, or a constant the TLC module's builtins
/// answer
enum Key {
    Level,
    Counter(String),
    Reg(i64),
    /// A key evaluated to a constant that names no register or counter, such as `"config"`
    /// or one TLC refuses, which the builtins answer without evaluating it again
    Const(Value),
}

impl<
    'a,
    B: crate::const_eval::BuiltinsAccess,
    C: std::borrow::Borrow<crate::stage::GenCore<'a>> + Clone,
> Gen<'a, B, C>
{
    /// `TLCGet`, `TLCSet`, `Print` and `PrintT` where TLC evaluates them for a state, or
    /// `None` to leave the call to the rest of the evaluator
    pub fn runtime_op(&self, cx: &mut Cx, env: &Env<'a>, n: &str, args: &'a [Ast]) -> Option<R<V>> {
        if cx.when == When::Other {
            // a state whose level is known, as a trace's state an ALIAS reads, reads it, and
            // under a prime the level of the state it steps to
            if let (Some(l), ("TLCGet", [k])) = (cx.level, (n, args))
                && let Ok(Some(Key::Level)) = self.tlc_key(cx, env, k)
            {
                self.volatile();
                let level = match cx.step_levels.next {
                    _ if !cx.primed => l,
                    NextLevel::Past(p) => l + p,
                    NextLevel::Fixed(f) => f,
                };
                return Some(Ok(V::C(Value::Int(level))));
            }
            return None;
        }
        match (n, args) {
            ("TLCGet", [k]) => {
                let key = match self.tlc_key(cx, env, k) {
                    Ok(Some(key)) => key,
                    Ok(None) => return None,
                    Err(m) => return Some(Err(m)),
                };
                Some(match key {
                    Key::Level => self.level(cx),
                    Key::Counter(c) => Err(format!(
                        "TLCGet(\"{c}\") where TLC evaluates it for each state is not supported: \
                         the count depends on the order TLC explores states in"
                    )
                    .into()),
                    Key::Reg(i) => self.reg_get(cx, i),
                    Key::Const(c) => self.const_get(cx, c),
                })
            }
            // TLCSet("exit", ..) and other named settings are not registers
            ("TLCSet", [Ast::Str(_), _]) => None,
            ("TLCSet", [k, v]) => {
                let i = match self.ev(cx, env, k) {
                    Ok(V::C(Value::Int(i))) => i,
                    Ok(V::C(_)) => return None,
                    Ok(v) => {
                        return Some(Err(format!(
                            "TLCSet of a register known only at run time ({v:?}) is not supported"
                        )
                        .into()));
                    }
                    Err(m) => return Some(Err(m)),
                };
                Some(self.reg_set(cx, env, i, v))
            }
            ("PrintT", [x_ast]) => Some((|| {
                let x = self.ev(cx, env, x_ast)?;
                let x_orig = std::mem::take(&mut cx.fn_origins);
                self.record_print_norm(cx, &x, &x_orig)?;
                self.print(cx, env, "PrintT", &[(x_ast, x)])?;
                Ok(V::C(Value::Bool(true)))
            })()),
            ("Print", [o_ast, x_ast]) => Some((|| {
                let o = self.ev(cx, env, o_ast)?;
                let o_orig = std::mem::take(&mut cx.fn_origins);
                let x = self.ev(cx, env, x_ast)?;
                let x_orig = std::mem::take(&mut cx.fn_origins);
                let x_lazy = cx.lazy_dom.take();
                // TLC evaluates both arguments before `Print` formats the first, so the
                // second sees a function the first holds as it was
                self.record_print_norm(cx, &o, &o_orig)?;
                self.record_print_norm(cx, &x, &x_orig)?;
                self.print(cx, env, "Print", &[(o_ast, o), (x_ast, x.clone())])?;
                cx.fn_origins = x_orig;
                cx.lazy_dom = x_lazy;
                Ok(x)
            })()),
            _ => None,
        }
    }

    /// What `TLCGet(k)` reads, or `None` for a setting the rest of the evaluator knows, such
    /// as `"config"`
    fn tlc_key(&self, cx: &mut Cx, env: &Env<'a>, k: &'a Ast) -> R<Option<Key>> {
        let named = |s: &str| match s {
            "level" => Some(Key::Level),
            "distinct" | "diameter" | "queue" | "generated" => Some(Key::Counter(s.to_string())),
            _ => None,
        };
        Ok(match k {
            Ast::Str(s) => named(s),
            Ast::Num(i) => Some(Key::Reg(*i)),
            _ => match self.ev(cx, env, k)? {
                V::C(Value::Int(i)) => Some(Key::Reg(i)),
                V::C(c) => match &c {
                    Value::Str(s) => named(s),
                    _ => None,
                }
                .or(Some(Key::Const(c))),
                // a key that is never an integer or a string is TLC's error on any state
                v if !crate::stage::may_be_get_key(&v) => {
                    return Err(crate::const_eval::invalid_get_key(
                        crate::stage::NEVER_GET_KEY,
                    ));
                }
                v => {
                    return Err(format!(
                        "TLCGet of a register known only at run time ({v:?}) is not supported"
                    )
                    .into());
                }
            },
        })
    }

    /// `TLCGet` of the constant `c` its argument evaluated to, which the TLC module's builtins
    /// answer: evaluating the argument again would run its effects, such as a `Print`, twice
    fn const_get(&self, cx: &mut Cx, c: Value) -> R<V> {
        // a string or a value TLC refuses holds no function the result could share
        cx.fn_origins = Default::default();
        let args = [c];
        let answer = self
            .with_effects(|b| b.tlc("TLCGet", &args, &[]))
            .unwrap_or_else(|| self.read_builtins(|b| b.tlc_pure("TLCGet", &args, &[])));
        match answer {
            Some(r) => r.map(V::C),
            None => unreachable!("the TLC module's builtins answer TLCGet of any constant"),
        }
    }

    /// Marks the value staged as one a named operator's memo must not keep, as it reads or
    /// changes what the checker keeps rather than the state
    fn volatile(&self) {
        self.state_reads.set(self.state_reads.get() + 1);
    }

    /// `TLCGet("level")`
    fn level(&self, cx: &mut Cx) -> R<V> {
        self.volatile();
        // TLC's integers are 32-bit, and a run never reaches the last level
        let max = i64::from(i32::MAX);
        // a state whose level is known reads it as a constant: Next's state and an
        // invariant's are both at it, and a successor is one level past it
        // past the level of the state Next expands: its successor's under a prime, and an
        // action composition's states inside one
        let past = match cx.when {
            When::Next if cx.primed => match cx.step_levels.next {
                NextLevel::Past(p) => Some(p),
                NextLevel::Fixed(f) => return Ok(V::C(Value::Int(f))),
            },
            When::Next => Some(cx.step_levels.now),
            _ => None,
        };
        if let Some(l) = cx.level {
            return Ok(V::C(Value::Int(l + past.unwrap_or(0))));
        }
        Ok(match cx.when {
            When::Init => V::C(Value::Int(0)),
            When::InitState => V::C(Value::Int(1)),
            // `TLCGet("level")'` is the level of the successor, as TLC evaluates it there
            When::Next => {
                self.rt.note("TLCGet(\"level\")");
                let past = past.unwrap_or(0);
                let l = self.runtime_int(
                    cx,
                    RuntimeOp::Host(HostFn::Level, vec![]),
                    Some((1, max - past.max(0))),
                );
                if past == 0 {
                    return Ok(l);
                }
                let V::I(l) = l else { unreachable!() };
                self.ti(
                    cx,
                    Root::from(&l).binary(BinOp::Add, Root::from(&past)),
                    Some((1 + past, max)),
                )
            }
            When::Successor => {
                self.rt.note("TLCGet(\"level\")");
                let l = self.runtime_int(
                    cx,
                    RuntimeOp::Host(HostFn::Level, vec![]),
                    Some((0, max - 1)),
                );
                let V::I(l) = l else { unreachable!() };
                self.ti(
                    cx,
                    Root::from(&l).binary(BinOp::Add, Root::from(1)),
                    Some((1, max)),
                )
            }
            When::Other => unreachable!("left to the evaluator"),
        })
    }

    /// `TLCGet(i)` for register `i`
    fn reg_get(&self, cx: &mut Cx, i: i64) -> R<V> {
        self.volatile();
        if i < 0 {
            return Err(crate::const_eval::invalid_get_key(i));
        }
        self.rt.reads.set(self.rt.reads.get() + 1);
        if let Some(v) = self.rt.opaque.borrow().get(&i) {
            return Err(format!(
                "TLCGet({i}) where TLC evaluates it for a state reads {v}, which an ASSUME set; only integer registers are supported as states are explored"
            ).into());
        }
        if !cx.when.runs() {
            return match self.rt.regs.borrow().get(&i) {
                Some(&v) => Ok(V::C(Value::Int(v))),
                // TLC's TLCGet override re-raises its EvalException as a runtime exception
                None => Err(eval_error(format!("TLCGet({i}) was undefined."))),
            };
        }
        self.rt.note("TLCGet(i)");
        // each read is its own call, so a write between two reads is seen; in Next a read the
        // slots of one state share reads once, as TLC evaluates a shared prefix once
        let fx = self.fx_id(cx);
        let has = self.host(cx, HostFn::RegHas, [fx.clone(), Root::i64(i).into()]);
        // TLCGet's `@Evaluation` override re-raises TLCGetSet's EvalException through
        // `Assert.fail`, a runtime exception, which TLC's search exits 75 on
        self.check(cx, has, Kind::Error(crate::stage::Raise::Core));
        Ok(V::I(self.host(
            cx,
            HostFn::RegGet,
            [fx, Root::i64(i).into()],
        )))
    }

    /// `TLCSet(i, x)`, which is TRUE
    fn reg_set(&self, cx: &mut Cx, env: &Env<'a>, i: i64, x: &'a Ast) -> R<V> {
        // TLC evaluates both arguments left-to-right before validating the register key
        let x = self.ev(cx, env, x)?;
        if i < 0 {
            // emit as a check when running so an earlier Assert/Error from evaluating `x`
            // fires first instead of being discarded by an early Err
            // TLCSet's override raises TLCGetSet's EvalException as is, a module's error
            if cx.when.runs() {
                self.check(cx, false.into(), Kind::Error(crate::stage::Raise::Module));
                return Ok(V::C(Value::Bool(true)));
            }
            return Err(crate::univ::module_error(format!(
                "The first argument of TLCSet should be a nonnegative integer, but instead it is:\n{i}"
            )));
        }
        self.volatile();
        self.rt.sets.set(self.rt.sets.get() + 1);
        // a register Init sets is read as the model runs, by the GPU's kernels too, and a
        // checkpoint does not save it
        self.rt.note("TLCSet");
        self.rt.writes.set(true);
        if !cx.when.runs() {
            let V::C(Value::Int(v)) = x else {
                return Err(
                    format!("TLCSet({i}, {x:?}): only integer registers are supported").into(),
                );
            };
            if self.fires_now(cx)? {
                self.rt.regs.borrow_mut().insert(i, v);
                let id = self.rt.next_fx();
                cx.effects.push_start(Start {
                    id,
                    what: StartKind::Set(i, v),
                });
            }
            return Ok(V::C(Value::Bool(true)));
        }
        let code = match &x {
            V::C(Value::Int(v)) => Root::i64(v),
            V::I(c) => c.clone(),
            _ => {
                return Err(
                    format!("TLCSet({i}, {x:?}): only integer registers are supported").into(),
                );
            }
        };
        if let Some(on) = self.effect_guard(cx)? {
            let fx = self.effect_id(cx);
            let t = self.host(
                cx,
                HostFn::RegSet,
                [on.into(), fx, Root::i64(i).into(), code.into()],
            );
            Effects::push_run(cx, t.to_string());
        }
        Ok(V::C(Value::Bool(true)))
    }

    /// `Print` (two values) or `PrintT` (one)
    fn print(&self, cx: &mut Cx, env: &Env<'a>, op: &str, vals: &[(&'a Ast, V)]) -> R<()> {
        self.volatile();
        // the effect guard includes all preceding checks. Both values must
        // format successfully before PrBegin can start a line
        for (_, v) in vals {
            self.check_print(cx, v)?;
        }
        if cx.mute_prints {
            if cx.live {
                return Err(
                    "Print, PrintT or TLCSet inside ENABLED or a liveness PROPERTY is not supported"
                        .into(),
                );
            }
            let Some(on) = self.effect_condition(cx)? else {
                return Ok(());
            };
            let mut o = Out {
                op,
                tok: Root::u64(0),
                text: String::new(),
                on: true.into(),
                muted: true,
                interval_free: false,
            };
            for (_, v) in vals {
                self.print_value(cx, &mut o, &on, v)?;
            }
            return Ok(());
        }
        self.rt.note(op);
        if !cx.when.runs() {
            if cx.always_raises().is_some() || !self.fires_now(cx)? {
                return Ok(());
            }
            let mut parts = Vec::new();
            for (ast, v) in vals {
                match self.const_for_format(v) {
                    Some(c) => {
                        let c = self.resolve_int_set_format(Some(cx), env, ast, &c, op)?;
                        parts.push(self.read_builtins(|b| b.normalized_string(&c))?);
                    }
                    None => {
                        return Err(
                            format!("{op} of a value known only at run time in Init").into()
                        );
                    }
                }
            }
            let id = self.rt.next_fx();
            cx.effects.push_start(Start {
                id,
                what: StartKind::Print(parts),
            });
            return Ok(());
        }
        let Some(on) = self.effect_guard(cx)? else {
            return Ok(());
        };
        // only reachable prints constrain the order of successor checks
        self.rt.prints.set(true);
        let fx = self.effect_id(cx);
        let tok = self.host(cx, HostFn::PrBegin, [on.into(), fx]);
        let mut o = Out {
            op,
            tok,
            text: String::new(),
            on: true.into(),
            muted: false,
            interval_free: false,
        };
        for (i, (ast, v)) in vals.iter().enumerate() {
            if i > 0 {
                self.flush(cx, &mut o);
                o.tok = self.host(cx, HostFn::PrNext, [o.tok.into(), StageExpr::from(true)]);
            }
            self.print_root_value(cx, env, &mut o, &true.into(), ast, v)?;
        }
        self.flush(cx, &mut o);
        let end = self.host(cx, HostFn::PrEnd, [o.tok.into(), StageExpr::from(true)]);
        Effects::push_run(cx, end.to_string());
        Ok(())
    }

    /// Whether an effect while generating happens: every condition it is under is TRUE
    fn fires_now(&self, cx: &Cx) -> R<bool> {
        let mut fires = true;
        for c in &cx.conds {
            match c.as_str() {
                "true" => {}
                "false" => fires = false,
                _ => {
                    return Err(format!(
                        "Print, PrintT or TLCSet in Init under a condition known only at run time ({c})"
                    ).into());
                }
            }
        }
        Ok(fires)
    }

    fn effect_id(&self, cx: &Cx) -> StageExpr {
        let fx = self.fx_id(cx);
        self.rt.last_effect.set(self.rt.fx.get());
        fx
    }

    /// The code of the number the runtime knows an effect in Next by, so a branch that shares
    /// it with an earlier one does not repeat it from the same state; 0 elsewhere, where each
    /// evaluation is its own. Inside a runtime loop the number is mixed with the iteration's,
    /// since each iteration evaluates the effect again
    fn fx_id(&self, cx: &Cx) -> StageExpr {
        if cx.when != When::Next {
            return StageExpr::from(Root::u64(0));
        }
        let id = self.rt.next_fx();
        match &cx.fx_salt {
            Some(salt) => StageExpr::runtime(RuntimeOp::Effect(id, salt.clone())),
            None => StageExpr::from(Root::u64(id)),
        }
    }

    /// The condition under which TLC evaluates an effect staged now, or `None` when it never
    /// does: the IF arms and short-circuits around it, and in Next the guards of its branch
    /// evaluated before it
    fn effect_guard(&self, cx: &mut Cx) -> R<Option<Root>> {
        if cx.effects_barred || cx.live {
            return Err(
                "Print, PrintT or TLCSet inside ENABLED or a liveness PROPERTY is not supported"
                    .into(),
            );
        }
        self.effect_condition(cx)
    }

    fn effect_condition(&self, cx: &mut Cx) -> R<Option<Root>> {
        // the branch then unrolls, and each value of the domain is a slot of its own
        if !cx.family.is_empty() {
            return Err(
                "Print, PrintT or TLCSet inside \\E over a large domain known at run time".into(),
            );
        }
        if cx.failed.is_some() || cx.dead {
            return Ok(None);
        }
        let mut parts = Vec::new();
        // an argument that raises never reaches the enclosing print or write
        let checks = cx
            .checks
            .iter()
            .skip(cx.check_floor)
            .filter(|(_, kind)| kind.raises())
            .map(|(ok, _)| Root::from(ok));
        for c in cx
            .conds
            .iter()
            .chain(&cx.pre)
            .chain(&cx.post)
            .cloned()
            .chain(checks)
        {
            match c.boolean() {
                Some(true) => {}
                Some(false) => return Ok(None),
                None => parts.push(c),
            }
        }
        Ok(Some(if parts.is_empty() {
            true.into()
        } else {
            self.t(cx, BindTy::Bool, Root::combine(&parts, BinOp::And))
        }))
    }

    fn host<const N: usize>(&self, cx: &mut Cx, op: HostFn, args: [StageExpr; N]) -> Root {
        let ty = match op.sig().1 {
            warpspec_lir::ir::Ty::Bool => BindTy::Bool,
            warpspec_lir::ir::Ty::Int(i) => BindTy::Int(i),
            _ => unreachable!("host scalar"),
        };
        self.fresh_expr(cx, ty, StageExpr::runtime(RuntimeOp::Host(op, args.into())))
    }

    /// A temp for `expr` that no other staging reuses, as each runtime call is its own
    pub(crate) fn fresh_expr(
        &self,
        cx: &mut Cx,
        ty: BindTy,
        expr: crate::stage::StageExpr,
    ) -> Root {
        let n = self.tmp.get();
        self.tmp.set(n + 1);
        let name = crate::stage::temp::Temp(n);
        cx.stmts.push(crate::stage::Stmt::impure(name, ty, expr));
        Root::from(name)
    }

    /// Appends `s` to the print, printed where `on` holds
    fn put(&self, cx: &mut Cx, o: &mut Out<'_>, on: &Root, s: &str) {
        if o.muted || s.is_empty() {
            return;
        }
        if &o.on != on {
            self.flush(cx, o);
            o.on = on.clone();
        }
        o.text.push_str(s);
    }

    /// Passes the text gathered so far to the runtime, eight bytes a call
    fn flush(&self, cx: &mut Cx, o: &mut Out<'_>) {
        if o.muted {
            o.text.clear();
            return;
        }
        let text = std::mem::take(&mut o.text);
        for chunk in text.as_bytes().chunks(8) {
            let mut b = [0u8; 8];
            b[..chunk.len()].copy_from_slice(chunk);
            let word = u64::from_le_bytes(b);
            o.tok = self.host(
                cx,
                HostFn::PrText,
                [
                    o.tok.clone(),
                    o.on.clone(),
                    Root::u64(word),
                    Root::u32(chunk.len()),
                ]
                .map(StageExpr::from),
            );
        }
    }

    /// `on && c`, as a temp
    fn both(&self, cx: &mut Cx, on: &Root, c: &Root) -> Root {
        if on.is_true() {
            return self.t(cx, BindTy::Bool, c.clone());
        }
        self.t(
            cx,
            BindTy::Bool,
            Root::from(&on).binary(BinOp::And, Root::from(&c)),
        )
    }

    // a failing alternative is excluded by check_print at run time. It
    // must not prevent other alternatives from producing their own text
    fn print_constant(&self, cx: &mut Cx, o: &mut Out<'_>, on: &Root, c: &Value) -> R<()> {
        if !crate::univ::Formatting::Print.raises_core(c, &self.order)? {
            if !o.muted && !o.interval_free {
                crate::stage::check_constant_int_set_format(c, o.op)?;
            }
            let text = self.read_builtins(|b| b.normalized_string(c))?;
            self.put(cx, o, on, &text);
        }
        Ok(())
    }

    /// Appends a top-level printed argument `v` whose source expression is `ast`: proven
    /// intervals format as `a..b`, proven listed sets format as `{...}`, and unproved integer
    /// sets are refused cleanly
    fn print_root_value(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        o: &mut Out<'_>,
        on: &Root,
        ast: &'a Ast,
        v: &V,
    ) -> R<()> {
        let prev_free = o.interval_free;
        if !prev_free && self.expr_free_of_intervals(env, ast) {
            o.interval_free = true;
        }
        let res = self.print_root_value_inner(cx, env, o, on, ast, v);
        o.interval_free = prev_free;
        res
    }

    fn print_root_value_inner(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        o: &mut Out<'_>,
        on: &Root,
        ast: &'a Ast,
        v: &V,
    ) -> R<()> {
        match v {
            V::C(c) => {
                if !crate::univ::Formatting::Print.raises_core(c, &self.order)? {
                    let text = if o.muted {
                        self.read_builtins(|b| b.normalized_string(c))?
                    } else {
                        let c = self.resolve_int_set_format(Some(cx), env, ast, c, o.op)?;
                        self.read_builtins(|b| b.normalized_string(&c))?
                    };
                    self.put(cx, o, on, &text);
                }
                Ok(())
            }
            V::E(u, c) => {
                if u.list.len() > MAX_LISTED {
                    return Err(format!(
                        "printing a value of {} possible values, past the {MAX_LISTED} a print lists",
                        u.list.len()
                    )
                    .into());
                }
                if !o.muted {
                    for (j, x) in u.list.iter().enumerate() {
                        let g = self.both(cx, on, &Root::from(&c).binary(BinOp::Eq, Root::u64(j)));
                        if !crate::univ::Formatting::Print.raises_core(x, &self.order)? {
                            let x = self.resolve_int_set_format(Some(cx), env, ast, x, o.op)?;
                            let text = self.read_builtins(|b| b.normalized_string(&x))?;
                            self.put(cx, o, &g, &text);
                        }
                    }
                }
                Ok(())
            }
            V::Set(u, ws) => {
                if !o.muted
                    && let Some(c) = self.const_bitset(u, ws)
                {
                    if !crate::univ::Formatting::Print.raises_core(&c, &self.order)? {
                        let c = self.resolve_int_set_format(Some(cx), env, ast, &c, o.op)?;
                        let text = self.read_builtins(|b| b.normalized_string(&c))?;
                        self.put(cx, o, on, &text);
                    }
                    return Ok(());
                }
                let rep = self.set_rep_for_format(Some(cx), env, ast);
                self.print_set(cx, o, on, u, ws, rep)
            }
            V::Elems(_) | V::X(_) => {
                let m = self.materialize(cx, v)?;
                self.print_root_value(cx, env, o, on, ast, &m)
            }
            V::Tup(xs)
                if let Some((Ast::Tuple(asts), e2)) = self.set_form_env(env, ast)
                    && xs.len() == asts.len() =>
            {
                self.put(cx, o, on, "<<");
                for (i, (a, x)) in asts.iter().zip(xs.iter()).enumerate() {
                    if i > 0 {
                        self.put(cx, o, on, ", ");
                    }
                    self.print_root_value(cx, &e2, o, on, a, x)?;
                }
                self.put(cx, o, on, ">>");
                Ok(())
            }
            V::Rec(fs)
                if let Some((Ast::Record(field_asts), e2)) = self.set_form_env(env, ast)
                    && fs.len() == field_asts.len()
                    && fs
                        .iter()
                        .all(|(k, _)| field_asts.iter().any(|(fk, _)| fk == k)) =>
            {
                self.put(cx, o, on, "[");
                for (i, (k, x)) in fs.iter().enumerate() {
                    if i > 0 {
                        self.put(cx, o, on, ", ");
                    }
                    let (_, fa) = field_asts
                        .iter()
                        .find(|(fk, _)| fk == k)
                        .expect("matched record field");
                    self.put(cx, o, on, &format!("{k} |-> "));
                    self.print_root_value(cx, &e2, o, on, fa, x)?;
                }
                self.put(cx, o, on, "]");
                Ok(())
            }
            _ => self.print_value(cx, o, on, v),
        }
    }

    /// Appends value `v` as TLC prints it, where `on` holds
    fn print_value(&self, cx: &mut Cx, o: &mut Out<'_>, on: &Root, v: &V) -> R<()> {
        match v {
            V::C(c) => self.print_constant(cx, o, on, c)?,
            V::I(c) => {
                if !o.muted {
                    self.flush(cx, o);
                    o.tok = self.host(
                        cx,
                        HostFn::PrInt,
                        [o.tok.clone(), on.into(), c.clone()].map(StageExpr::from),
                    );
                }
            }
            V::B(c) => {
                if !o.muted {
                    let t = self.both(cx, on, c);
                    self.put(cx, o, &t, "TRUE");
                    let f = self.both(cx, on, &Root::from(&c).not());
                    self.put(cx, o, &f, "FALSE");
                }
            }
            V::E(u, c) => {
                if u.list.len() > MAX_LISTED {
                    return Err(format!(
                        "printing a value of {} possible values, past the {MAX_LISTED} a print lists",
                        u.list.len()
                    ).into());
                }
                if !o.muted {
                    for (j, x) in u.list.iter().enumerate() {
                        let g = self.both(cx, on, &Root::from(&c).binary(BinOp::Eq, Root::u64(j)));
                        self.print_constant(cx, o, &g, x)?;
                    }
                }
            }
            V::Tup(xs) => {
                self.put(cx, o, on, "<<");
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        self.put(cx, o, on, ", ");
                    }
                    self.print_value(cx, o, on, x)?;
                }
                self.put(cx, o, on, ">>");
            }
            V::Rec(fs) => {
                let kv: Vec<(Value, V)> = fs
                    .iter()
                    .map(|(n, x)| (self.order.string(n.clone()), x.clone()))
                    .collect();
                self.print_fun(cx, o, on, &kv, Shape::Rec)?;
            }
            V::Fun(kv) => self.print_fun(
                cx,
                o,
                on,
                kv,
                Shape::of(&kv.iter().map(|(k, _)| k).collect::<Vec<_>>()),
            )?,
            V::Seq(t, c, _) => {
                let Ty::Seq { cap: Some(cap), .. } = &**t else {
                    return Err(format!("printing a sequence of type {t:?}").into());
                };
                let len = self.seq_len(cx, t, c);
                let V::I(len) = len else { unreachable!() };
                self.put(cx, o, on, "<<");
                for k in 1..=*cap {
                    let here =
                        self.both(cx, on, &Root::from(&len).binary(BinOp::Ge, Root::from(&k)));
                    if k > 1 {
                        self.put(cx, o, &here, ", ");
                    }
                    let x = self.seq_at(cx, t, c, &V::C(Value::Int(k as i64)))?;
                    self.print_value(cx, o, &here, &x)?;
                }
                self.put(cx, o, on, ">>");
            }
            V::Set(u, ws) => self.print_set(cx, o, on, u, ws, None)?,
            V::Elems(_) | V::X(_) => {
                let m = self.materialize(cx, v)?;
                self.print_value(cx, o, on, &m)?;
            }
            // their members or keys are known only at run time, where no print lists them
            V::Sparse(..) => {
                return Err("printing a set kept as sparse slots is not supported".into());
            }
            V::RtFun(..) => {
                return Err("printing a function over a runtime set is not supported".into());
            }
            V::Map { .. } => {
                return Err("printing a function whose domain varies is not supported".into());
            }
            V::H(_) => {
                return Err("printing a value held in the interned arena is not supported".into());
            }
            V::Var(u, c, fields) => {
                for (j, shape) in u.list.iter().enumerate() {
                    let g = self.both(cx, on, &Root::from(&c).binary(BinOp::Eq, Root::u64(j)));
                    if crate::ty::is_atom_shape(shape) {
                        self.print_constant(cx, o, &g, shape)?;
                        continue;
                    }
                    let kv: Vec<(Value, V)> = fields
                        .iter()
                        .filter(|(n, _)| {
                            self.order
                                .string(n.clone())
                                .member(shape, &self.order)
                                .unwrap_or(false)
                        })
                        .map(|(n, x)| (self.order.string(n.clone()), x.clone()))
                        .collect();
                    self.print_fun(cx, o, &g, &kv, Shape::Rec)?;
                }
            }
        }
        Ok(())
    }

    /// Appends a function over constant keys, as TLC prints one: on 1..n (or nothing) as a
    /// sequence, on names as a record, any other as `k :> v` pairs
    fn print_fun(
        &self,
        cx: &mut Cx,
        o: &mut Out<'_>,
        on: &Root,
        kv: &[(Value, V)],
        sh: Shape,
    ) -> R<()> {
        let (open, close, sep) = match sh {
            Shape::Seq => ("<<", ">>", ", "),
            Shape::Rec => ("[", "]", ", "),
            Shape::Fun => ("(", ")", " @@ "),
        };
        self.put(cx, o, on, open);
        for (i, (k, x)) in kv.iter().enumerate() {
            if i > 0 {
                self.put(cx, o, on, sep);
            }
            match (sh, k) {
                (Shape::Seq, _) => {}
                (Shape::Rec, Value::Str(n)) => self.put(cx, o, on, &format!("{n} |-> ")),
                _ => {
                    if kv.len() == 1 {
                        if !o.muted && !o.interval_free {
                            crate::stage::check_constant_int_set_format(k, o.op)?;
                        }
                        let text = self.read_builtins(|b| b.singleton_key_string(k))?;
                        self.put(cx, o, on, &text);
                    } else {
                        self.print_constant(cx, o, on, k)?;
                    }
                    self.put(cx, o, on, " :> ");
                }
            }
            self.print_value(cx, o, on, x)?;
        }
        self.put(cx, o, on, close);
        Ok(())
    }

    /// Appends a bitset's members, in the universe's order, which is TLC's
    fn print_set(
        &self,
        cx: &mut Cx,
        o: &mut Out<'_>,
        on: &Root,
        u: &Rc<Univ>,
        ws: &[(Root, u64)],
        rep: Option<warpspec_value::kind::SetRep>,
    ) -> R<()> {
        let n = ws
            .iter()
            .map(|(_, m)| m.count_ones() as usize)
            .sum::<usize>();
        if n > MAX_LISTED {
            return Err(format!(
                "printing a set of up to {n} members, past the {MAX_LISTED} a print lists"
            )
            .into());
        }
        if o.muted {
            return Ok(());
        }
        if !o.interval_free {
            crate::stage::check_runtime_int_set_format(u, rep, o.op)?;
        }
        self.put(cx, o, on, "{");
        // whether a member before this one is present, so this one follows a separator
        let mut before: Option<Root> = None;
        for (j, x) in u.list.iter().enumerate() {
            let (code, m) = &ws[j / 64];
            let bit = j % 64;
            if (m >> bit) & 1 == 0 {
                continue;
            }
            let here = self.both(
                cx,
                on,
                &Root::from(&code)
                    .binary(BinOp::Shr, Root::from(&bit))
                    .binary(BinOp::BitAnd, Root::from(1))
                    .binary(BinOp::Ne, Root::from(0)),
            );
            if let Some(b) = &before {
                let sep = self.t(
                    cx,
                    BindTy::Bool,
                    Root::from(&here).binary(BinOp::And, Root::from(&b)),
                );
                self.put(cx, o, &sep, ", ");
            }
            self.print_constant(cx, o, &here, x)?;
            before = Some(match before {
                None => here,
                Some(b) => self.t(
                    cx,
                    BindTy::Bool,
                    Root::from(&b).binary(BinOp::Or, Root::from(&here)),
                ),
            });
        }
        self.put(cx, o, on, "}");
        Ok(())
    }
}

/// The GPU blockers of a model that runs TLC's runtime operators `ops` on `backend`: one per
/// operator, at its first call in `spec`, or else at the first call there of the operator it
/// was reached through, such as a library's AssertEq
pub fn blockers(ops: &[RtOp], spec: &std::path::Path, backend: &str) -> Vec<Blocker> {
    let text = std::fs::read_to_string(spec).ok();
    ops.iter()
        .map(|RtOp { name: op, via }| {
            let (what, hint) = match op.as_str() {
                "Print" | "PrintT" => (
                    "prints as states are explored",
                    format!("remove the {op} calls"),
                ),
                "TLCSet" | "TLCGet(i)" => (
                    "keeps TLC's registers as states are explored",
                    "remove the TLCSet and TLCGet(i) calls".to_string(),
                ),
                _ => (
                    "reads the level of the state being explored",
                    format!("remove the {op} calls, such as a CONSTRAINT bounding the depth"),
                ),
            };
            let name = op.split('(').next().unwrap_or(op);
            let site = |n: &str| text.as_deref().and_then(|t| call_site(t, n));
            // a call in a library module is at its caller's call in the spec
            let (at, through) = match site(name) {
                Some(at) => (Some(at), None),
                None => via
                    .iter()
                    .find_map(|n| site(n).map(|at| (Some(at), Some(n))))
                    .unwrap_or((None, None)),
            };
            let (through, hint) = match through {
                Some(n) => (format!(", which {n} calls,"), format!("remove the {n} calls")),
                None => (String::new(), hint),
            };
            let at = at.map(|(line, column)| Location {
                file: spec.display().to_string(),
                line,
                column,
            });
            Blocker::new(
                BlockerKind::CpuOnlyBuiltin,
                format!(
                    "`{op}`{through} is a CPU-only runtime builtin: it {what}, which the {backend} kernels do not"
                ),
                hint,
            )
            .about(SubjectKind::Operator, op.clone())
            .at(at)
        })
        .collect()
}

/// A print being staged: the temp of its last call, and text not yet passed with the
/// condition it prints under
struct Out<'o> {
    op: &'o str,
    tok: Root,
    text: String,
    on: Root,
    muted: bool,
    /// When true, the top-level argument is positively proven never to hold a TLC `IntervalValue`
    interval_free: bool,
}

/// Constant `c` on one line, as TLC's `toString` writes it
pub fn tlc_text(c: &Value) -> String {
    let mut o = String::new();
    write_tlc(c, &mut o);
    o
}

fn write_tlc(c: &Value, o: &mut String) {
    match c {
        warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
        Value::Bool(b) => o.push_str(if *b { "TRUE" } else { "FALSE" }),
        Value::Int(i) => o.push_str(&i.to_string()),
        Value::Str(s) => {
            o.push('"');
            for ch in s.chars() {
                match ch {
                    '"' => o.push_str("\\\""),
                    '\\' => o.push_str("\\\\"),
                    '\n' => o.push_str("\\n"),
                    '\r' => o.push_str("\\r"),
                    '\t' => o.push_str("\\t"),
                    '\x0c' => o.push_str("\\f"),
                    c => o.push(c),
                }
            }
            o.push('"');
        }
        Value::Model(s) => o.push_str(s),
        Value::Set(xs) => {
            o.push('{');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                write_tlc(x, o);
            }
            o.push('}');
        }
        Value::Seq(_, _) | Value::Rec(_, _) | Value::Fun(_, _) => {
            let kv = c.stage_graph().unwrap_or_default();
            let keys: Vec<&Value> = kv.iter().map(|(k, _)| k).collect();
            let sh = if matches!(c, Value::Rec(_, warpspec_tlc_value::RecordForm::Record)) {
                Shape::Rec
            } else {
                Shape::of(&keys)
            };
            let (open, close, sep) = match sh {
                Shape::Seq => ("<<", ">>", ", "),
                Shape::Rec => ("[", "]", ", "),
                Shape::Fun => ("(", ")", " @@ "),
            };
            o.push_str(open);
            for (i, (k, x)) in kv.iter().enumerate() {
                if i > 0 {
                    o.push_str(sep);
                }
                match (sh, k) {
                    (Shape::Seq, _) => {}
                    (Shape::Rec, Value::Str(n)) => {
                        o.push_str(n);
                        o.push_str(" |-> ");
                    }
                    _ => {
                        write_tlc(k, o);
                        o.push_str(" :> ");
                    }
                }
                write_tlc(x, o);
            }
            o.push_str(close);
        }
        Value::Lazy(_) => match crate::plan::listed(c) {
            Some(xs) => write_tlc(&Value::set_entries(xs), o),
            None => o.push_str(&crate::plan::cv_tla(c)),
        },
    }
}

/// The 1-based line and column of the first call of `op` in a module's text, outside
/// comments and strings
pub fn call_site(text: &str, op: &str) -> Option<(u32, u32)> {
    let b = text.as_bytes();
    let (mut i, mut line, mut col) = (0usize, 1u32, 1u32);
    let mut depth = 0u32;
    let advance = |i: &mut usize, line: &mut u32, col: &mut u32| {
        if b[*i] == b'\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
        *i += 1;
    };
    while i < b.len() {
        if b[i..].starts_with(b"(*") {
            depth += 1;
            advance(&mut i, &mut line, &mut col);
            advance(&mut i, &mut line, &mut col);
            continue;
        }
        if depth > 0 {
            if b[i..].starts_with(b"*)") {
                depth -= 1;
                advance(&mut i, &mut line, &mut col);
            }
            advance(&mut i, &mut line, &mut col);
            continue;
        }
        if b[i..].starts_with(b"\\*") {
            while i < b.len() && b[i] != b'\n' {
                advance(&mut i, &mut line, &mut col);
            }
            continue;
        }
        if b[i] == b'"' {
            advance(&mut i, &mut line, &mut col);
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() {
                    advance(&mut i, &mut line, &mut col);
                }
                advance(&mut i, &mut line, &mut col);
            }
            if i < b.len() {
                advance(&mut i, &mut line, &mut col);
            }
            continue;
        }
        let word_start = i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
        if word_start && b[i..].starts_with(op.as_bytes()) {
            let mut j = i + op.len();
            while j < b.len() && b[j] == b' ' {
                j += 1;
            }
            if j < b.len() && b[j] == b'(' {
                return Some((line, col));
            }
        }
        advance(&mut i, &mut line, &mut col);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_is_tlcs_one_line_form() {
        let empty_key = Value::Rec(
            warpspec_tlc_value::Items::small(vec![(
                crate::stage::TlcOrder::default().name(String::new()),
                Value::Int(1),
            )]),
            warpspec_tlc_value::RecordForm::Function,
        );
        assert_eq!(tlc_text(&empty_key), r#"("" :> 1)"#);
        let v = Value::tuple_entries(vec![
            crate::stage::TlcOrder::default().string("a\"b".into()),
            Value::Int(-3),
            Value::stage_listed(vec![Value::Int(2), Value::Int(1)]),
            crate::stage::TlcOrder::default().record(vec![("x".into(), Value::Bool(true))]),
            Value::function_entries(vec![(
                crate::stage::TlcOrder::default().model("p".into()),
                Value::Int(1),
            )]),
        ]);
        assert_eq!(
            tlc_text(&v),
            r#"<<"a\"b", -3, {1, 2}, [x |-> TRUE], (p :> 1)>>"#
        );
    }

    #[test]
    fn call_sites_skip_comments_and_strings() {
        let text = "---- MODULE M ----\n\\* PrintT(1)\n(* PrintT(2) *) X == \"PrintT(3)\"\nY == PrintT (4)\n====\n";
        assert_eq!(call_site(text, "PrintT"), Some((4, 6)));
        assert_eq!(call_site(text, "Print"), None);
    }
}
