//! What TLC's startup computed, frozen once so another machine can start where it ended
//! without computing it again: the values of constant definitions, the strings startup
//! interned in TLC's order, the model values it made, its registers and its prints
//!
//! [`FrozenConstants`] is the one codec every transfer of startup values goes through: the
//! parallel search's workers thaw it into their machines, and a [`StartupSnapshot`] carries
//! it to a [`crate::ReferenceMachine`] any number of times

use std::cell::Cell;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;

use serde_json::Value as Json;
use warpspec_sema::hir::OpId;
use warpspec_sema::plan::{CheckPlan, ResolvedProgram};
use warpspec_sema::{Atom, Interner};

use crate::ReplayInputs;
use crate::action::{Sink, enumerate_init, enumerate_named};
use crate::capability::{Authority, Capability, RunHost, grant};
use crate::check::{Begun, Limits, Stop, UnderSymmetry, Verdict, run_startup, show_state, stop};
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, Register, St, Stage};
use crate::list::List;
use crate::load::{FrozenProgram, LoadMode, Options, Program, load};
use crate::par::{decode_value, encode_value, value_holds_opaque};
use crate::value::{self, Budget, Cutoff, Items, Value, visit_lazy_values};

/// A shared unbuilt union reached from one bound of a recursive function's cached domain
struct SharedCupRecDom {
    op_idx: usize,
    bound_idx: usize,
    hits: Vec<(usize, String)>,
}

/// The values a machine kept for its constant definitions, encoded apart from the interner
/// and the closure arena that made them
pub(crate) struct FrozenConstants {
    buf: Vec<u8>,
    /// The values the cfg gives constants, by [`warpspec_sema::hir::ConstId`]
    cfg: Vec<Range<usize>>,
    /// Each operator's kept value, by its id's index
    memos: Vec<Option<Range<usize>>>,
    /// Each recursive function's kept domain, a set per bound, by its id's index
    rec_doms: Vec<Option<Vec<Range<usize>>>>,
    /// For each kept value holding a shared unbuilt union ([`Machine::push_shared_cup`]),
    /// `(lazy_idx, name)` pairs in [`visit_lazy_values`] order, so a machine thawing it
    /// shares the same union again
    shared_cup_memos: Vec<(usize, Vec<(usize, String)>)>,
    /// Same as `shared_cup_memos`, for each bound of a kept recursive-function domain
    shared_cup_rec_doms: Vec<SharedCupRecDom>,
}

impl FrozenConstants {
    /// The values `m` keeps, encoded against the first `base_ranked` strings of its
    /// interner; none where one holds a lazy function or filter, which lives in `m`'s own
    /// arena and cannot move to another machine
    pub(crate) fn freeze(m: &Machine<'_>, base_ranked: usize) -> Option<Self> {
        let prog = m.prog;
        if prog.caches.iter().any(|op| {
            op.memo.borrow().as_ref().is_some_and(value_holds_opaque)
                || op
                    .rec_dom
                    .borrow()
                    .as_ref()
                    .is_some_and(|sets| sets.iter().any(value_holds_opaque))
        }) {
            return None;
        }
        let mut fresh = false;
        let mut buf = Vec::new();
        let has_shared_cups = m.has_shared_cups();
        let shared_cups = |v: &Value| {
            let mut hits = Vec::new();
            if has_shared_cups {
                let mut lazy_idx = 0usize;
                visit_lazy_values(v, &mut |l| {
                    if let Some(name) = m.shared_cup_direct(l) {
                        hits.push((lazy_idx, name));
                    }
                    lazy_idx += 1;
                });
            }
            hits
        };
        let cfg = prog
            .consts
            .iter()
            .map(|v| {
                let s = buf.len();
                encode_value(&mut buf, v, base_ranked, &mut fresh);
                s..buf.len()
            })
            .collect();
        let mut shared_cup_memos = Vec::new();
        let memos = prog
            .caches
            .iter()
            .enumerate()
            .map(|(idx, op)| {
                op.memo.borrow().as_ref().map(|v| {
                    let hits = shared_cups(v);
                    if !hits.is_empty() {
                        shared_cup_memos.push((idx, hits));
                    }
                    let s = buf.len();
                    encode_value(&mut buf, v, base_ranked, &mut fresh);
                    s..buf.len()
                })
            })
            .collect();
        let mut shared_cup_rec_doms = Vec::new();
        let rec_doms = prog
            .caches
            .iter()
            .enumerate()
            .map(|(op_idx, op)| {
                op.rec_dom.borrow().as_ref().map(|sets| {
                    sets.iter()
                        .enumerate()
                        .map(|(bound_idx, v)| {
                            let hits = shared_cups(v);
                            if !hits.is_empty() {
                                shared_cup_rec_doms.push(SharedCupRecDom {
                                    op_idx,
                                    bound_idx,
                                    hits,
                                });
                            }
                            let s = buf.len();
                            encode_value(&mut buf, v, base_ranked, &mut fresh);
                            s..buf.len()
                        })
                        .collect()
                })
            })
            .collect();
        Some(FrozenConstants {
            buf,
            cfg,
            memos,
            rec_doms,
            shared_cup_memos,
            shared_cup_rec_doms,
        })
    }

    /// The values the cfg gives constants, decoded into `interner`, whose first strings are
    /// `atoms` by rank as the frozen machine's were
    pub(crate) fn cfg_constants(&self, atoms: &[Atom], interner: &Interner) -> R<Vec<Value>> {
        self.cfg
            .iter()
            .map(|range| {
                // the loader builds the cfg's values outside any evaluation, so they are
                // decoded there too
                decode_value(
                    &self.buf[range.clone()],
                    atoms,
                    interner,
                    Budget::OUTSIDE_EVAL,
                )
            })
            .collect()
    }

    /// Keeps the frozen values in `m`, a machine over a program loaded with the same
    /// interned strings, `atoms` by rank
    pub(crate) fn thaw(&self, m: &Machine<'_>, atoms: &[Atom]) -> R<()> {
        let prog = m.prog;
        let decode = |range: &Range<usize>| -> R<Value> {
            let v = decode_value(&self.buf[range.clone()], atoms, &prog.interner, m.budget())?;
            value::clear_inline_sources(&v);
            Ok(v)
        };
        for (op, range) in prog.caches.iter().zip(&self.memos) {
            if let Some(range) = range {
                *op.memo.borrow_mut() = Some(decode(range)?);
            }
        }
        for (op, ranges) in prog.caches.iter().zip(&self.rec_doms) {
            if let Some(ranges) = ranges {
                let sets = ranges.iter().map(decode).collect::<R<Vec<_>>>()?;
                *op.rec_dom.borrow_mut() = Some(sets);
            }
        }
        let share = |v: &Value, hits: &[(usize, String)]| {
            let mut lazy_idx = 0usize;
            let mut next = 0usize;
            visit_lazy_values(v, &mut |l| {
                if let Some((target_idx, name)) = hits.get(next)
                    && *target_idx == lazy_idx
                {
                    m.push_shared_cup(l.clone(), name.clone());
                    next += 1;
                }
                lazy_idx += 1;
            });
            next == hits.len()
        };
        for (op_idx, hits) in &self.shared_cup_memos {
            if let Some(op) = prog.caches.get(*op_idx)
                && let Some(v) = op.memo.borrow().as_ref()
                && !share(v, hits)
            {
                return Err(Fault::unsupported(
                    "a shared union startup kept that its thawed value no longer holds",
                ));
            }
        }
        for SharedCupRecDom {
            op_idx,
            bound_idx,
            hits,
        } in &self.shared_cup_rec_doms
        {
            if let Some(op) = prog.caches.get(*op_idx)
                && let Some(sets) = op.rec_dom.borrow().as_ref()
                && let Some(v) = sets.get(*bound_idx)
                && !share(v, hits)
            {
                return Err(Fault::unsupported(
                    "a shared union startup kept that its thawed domain no longer holds",
                ));
            }
        }
        Ok(())
    }
}

/// A register's key as it crosses to another machine, its name apart from any interner
#[derive(Clone, Debug, PartialEq, Eq)]
enum FrozenRegister {
    Index(i64),
    Named(String),
}

/// What a machine's registers held, encoded apart from its interner
struct FrozenRegisters {
    buf: Vec<u8>,
    regs: Vec<(FrozenRegister, Range<usize>)>,
}

impl FrozenRegisters {
    /// `m`'s registers, in key order so the snapshot does not depend on hashing; none where
    /// one holds a lazy function or filter, or an unbuilt union a constant definition shares,
    /// whose sharing a register's copy would lose
    fn freeze(m: &Machine<'_>, base_ranked: usize) -> Option<Self> {
        let regs = m.regs.borrow();
        let shares_cup = |v: &Value| {
            let mut shared = false;
            if m.has_shared_cups() {
                visit_lazy_values(v, &mut |l| shared |= m.shared_cup_direct(l).is_some());
            }
            shared
        };
        if regs
            .values()
            .any(|v| value_holds_opaque(v) || shares_cup(v))
        {
            return None;
        }
        let mut keyed: Vec<(FrozenRegister, &Value)> = regs
            .iter()
            .map(|(k, v)| {
                let k = match k {
                    Register::Index(i) => FrozenRegister::Index(*i),
                    Register::Named(a) => FrozenRegister::Named(a.as_str().to_string()),
                };
                (k, v)
            })
            .collect();
        keyed.sort_by(|(a, _), (b, _)| match (a, b) {
            (FrozenRegister::Index(x), FrozenRegister::Index(y)) => x.cmp(y),
            (FrozenRegister::Index(_), FrozenRegister::Named(_)) => std::cmp::Ordering::Less,
            (FrozenRegister::Named(_), FrozenRegister::Index(_)) => std::cmp::Ordering::Greater,
            (FrozenRegister::Named(x), FrozenRegister::Named(y)) => x.cmp(y),
        });
        let mut buf = Vec::new();
        let mut fresh = false;
        let regs = keyed
            .into_iter()
            .map(|(k, v)| {
                let s = buf.len();
                encode_value(&mut buf, v, base_ranked, &mut fresh);
                (k, s..buf.len())
            })
            .collect();
        Some(FrozenRegisters { buf, regs })
    }

    /// Writes the frozen registers into `m`'s, `atoms` by rank
    fn thaw(&self, m: &Machine<'_>, atoms: &[Atom]) -> R<()> {
        let mut regs = m.regs.borrow_mut();
        for (k, range) in &self.regs {
            let v = decode_value(
                &self.buf[range.clone()],
                atoms,
                &m.prog.interner,
                m.budget(),
            )?;
            let k = match k {
                FrozenRegister::Index(i) => Register::Index(*i),
                FrozenRegister::Named(n) => Register::Named(m.prog.interner.atom(n)),
            };
            regs.insert(k, v);
        }
        Ok(())
    }
}

/// What TLC's startup computed for one spec and cfg, frozen once: the values of the constant
/// definitions it kept, the strings it interned in TLC's order, the model values it made,
/// its registers, its prints and its draws. A [`ReferenceMachine`] thawed from it starts
/// where the check's search starts, however many times it is thawed, and runs no startup
/// effect again
pub struct StartupSnapshot {
    /// The program every machine thawed from this reads
    program: Arc<FrozenProgram>,
    /// Every string interned when startup ended, by rank
    names: Vec<String>,
    constants: FrozenConstants,
    registers: FrozenRegisters,
    made_models: Vec<String>,
    prints: Vec<Vec<String>>,
    replay: Result<ReplayInputs, String>,
    rng: u64,
    vars: Vec<String>,
    notes: Vec<String>,
}

/// How a spec's startup ended
pub enum StartupOutcome {
    /// Ready to search, with what startup computed frozen
    Ready(Box<StartupSnapshot>),
    /// Settled before any state, as TLC settles it: a false ASSUME, a cfg TLC refuses, a
    /// tableau it cannot build
    Settled {
        verdict: Verdict,
        /// What startup printed before it settled, a line of strings for each Print or PrintT
        prints: Vec<Vec<String>>,
        /// Why each PROPERTY is checked as it is, as far as startup got
        notes: Vec<String>,
        /// The temporal PROPERTIES under a SYMMETRY, where startup listed them
        under_symmetry: Option<UnderSymmetry>,
    },
}

/// Loads the spec `spec` under the cfg `cfg` and runs TLC's startup once, in the order a
/// check runs it, with the effects `opts` grants, on a thread whose stack fits recursive
/// definitions; the outcome freezes what it computed
pub fn startup(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    limits: Limits,
) -> Result<StartupOutcome, Stop> {
    let (spec, cfg, opts) = (spec.to_path_buf(), cfg.to_path_buf(), opts.clone());
    let stack = crate::eval::stack_for(limits.memory.address_space);
    on_stack(stack, "warpspec-interp-startup", move || {
        let prog = load(&spec, &cfg, &opts, LoadMode::Bfs)?;
        let host = RunHost::of(opts.effects.clone());
        let outcome = freeze_startup(&prog, host.authority(), &limits, stack);
        prog.interner.check_order().map_err(Stop::Unsupported)?;
        outcome
    })
}

/// Runs `f` on a thread of its own whose stack is `stack` bytes deep
fn on_stack<T: Send>(
    stack: usize,
    name: &str,
    f: impl FnOnce() -> Result<T, Stop> + Send,
) -> Result<T, Stop> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .name(name.into())
            .stack_size(stack)
            .spawn_scoped(scope, f);
        match worker {
            Ok(h) => h.join().unwrap_or_else(|_| {
                Err(Stop::Unsupported(
                    "the interpreter panicked, which is a bug in it".into(),
                ))
            }),
            Err(e) => Err(Stop::Memory(format!(
                "the interpreter's thread did not get its {} MiB stack: {e}",
                stack >> 20
            ))),
        }
    })
}

fn freeze_startup<'p>(
    prog: &'p Program,
    authority: Authority<'p>,
    limits: &Limits,
    stack: usize,
) -> Result<StartupOutcome, Stop> {
    let cutoff = Cutoff {
        deadline: Cell::new(limits.max_elapsed.map(|d| std::time::Instant::now() + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, authority, cutoff, limits.memory, stack);
    let mut notes = prog.notes.clone();
    let begun = run_startup(&m, &mut notes);
    if let Some(why) = m.memory.stopped() {
        return Err(Stop::Memory(why));
    }
    match begun? {
        Begun::Settled {
            verdict,
            under_symmetry,
        } => {
            return Ok(StartupOutcome::Settled {
                verdict,
                prints: m.prints.take(),
                notes,
                under_symmetry,
            });
        }
        Begun::Searching(_) => {}
    }
    // what TLC computes once at startup is done, as the check's search begins
    m.enter_stage(Stage::Search);
    if !prog.interner.can_snapshot_order() {
        return Err(Stop::Unsupported(
            "a startup snapshot where startup interned strings in an order the interpreter \
             cannot carry to another machine"
                .into(),
        ));
    }
    // TLCCache keys its entries by the expression of one loaded program, so a machine
    // thawed over another load would miss what startup cached and compute it again
    if !m.cache.borrow().is_empty() {
        return Err(Stop::Unsupported(
            "a startup snapshot after startup filled TLCExt!TLCCache, whose entries live in \
             one machine"
                .into(),
        ));
    }
    let names = prog.interner.names();
    let opaque = || {
        Stop::Unsupported(
            "a startup snapshot of a lazy function or filter, which lives in one machine".into(),
        )
    };
    let constants = FrozenConstants::freeze(&m, names.len()).ok_or_else(opaque)?;
    let registers = FrozenRegisters::freeze(&m, names.len()).ok_or_else(|| {
        Stop::Unsupported(
            "a startup snapshot of a register holding a lazy function or filter, or a union a \
             constant definition shares, which live in one machine"
                .into(),
        )
    })?;
    let snapshot = StartupSnapshot {
        program: Arc::clone(prog.frozen()),
        constants,
        registers,
        made_models: m.made_models_order.borrow().clone(),
        prints: m.prints.take(),
        replay: m.take_replay_inputs(),
        rng: m.rng_state(),
        vars: prog.hir.vars.clone(),
        notes,
        names,
    };
    Ok(StartupOutcome::Ready(Box::new(snapshot)))
}

impl StartupSnapshot {
    /// The state variables, in TLC's order, which every state this snapshot's machines read
    /// lists its values in
    pub fn variables(&self) -> &[String] {
        &self.vars
    }

    /// What startup printed, a line of strings for each Print or PrintT
    pub fn prints(&self) -> &[Vec<String>] {
        &self.prints
    }

    /// What a replay of startup needs that the spec does not say: its draws and the names it
    /// interned, or why they cannot be recorded
    pub fn replay_inputs(&self) -> Result<&ReplayInputs, &str> {
        self.replay.as_ref().map_err(String::as_str)
    }

    /// Every string startup left interned, in TLC's order
    pub fn interned(&self) -> &[String] {
        &self.names
    }

    /// Why each PROPERTY is checked as it is
    pub fn notes(&self) -> &[String] {
        &self.notes
    }

    /// Thaws a machine from this snapshot with the effects `cap` grants, and runs `f` on it,
    /// on a thread whose stack fits recursive definitions. The machine starts where the
    /// check's search starts: no startup effect runs again. Values belong to the machine's
    /// interner and stay inside `f`
    pub fn with_machine<C: Capability<'static> + Send, T: Send>(
        &self,
        cap: C,
        limits: Limits,
        f: impl FnOnce(&ReferenceMachine<'_>) -> T + Send,
    ) -> Result<T, Stop> {
        let stack = crate::eval::stack_for(limits.memory.address_space);
        on_stack(stack, "warpspec-interp-reference", move || {
            let prog = self.reload()?;
            let cutoff = Cutoff {
                deadline: Cell::new(limits.max_elapsed.map(|d| std::time::Instant::now() + d)),
                cancel: limits.cancel.clone(),
            };
            let m = Machine::with_limits(&prog, grant(cap), cutoff, limits.memory, stack);
            let thawed = self.thaw(&m);
            if let Some(why) = m.memory.stopped() {
                return Err(Stop::Memory(why));
            }
            thawed.map_err(stop)?;
            let machine = ReferenceMachine { m };
            let out = f(&machine);
            if let Some(why) = machine.m.memory.stopped() {
                return Err(Stop::Memory(why));
            }
            prog.interner.check_order().map_err(Stop::Unsupported)?;
            Ok(out)
        })
    }

    /// A program of its own over the frozen one, with its strings interned in startup's order
    fn reload(&self) -> Result<Program, Stop> {
        Program::instance(Arc::clone(&self.program), &self.names, &self.constants).map_err(stop)
    }

    /// Writes what startup computed into `m`, a machine over [`Self::reload`]'s program
    fn thaw(&self, m: &Machine<'_>) -> R<()> {
        let prog = m.prog;
        let atoms: Vec<Atom> = self.names.iter().map(|n| prog.interner.atom(n)).collect();
        self.constants.thaw(m, &atoms)?;
        self.registers.thaw(m, &atoms)?;
        for mv in &self.made_models {
            if m.made_models.borrow_mut().insert(mv.clone()) {
                m.made_models_order.borrow_mut().push(mv.clone());
            }
        }
        m.set_rng_state(self.rng);
        m.enter_stage(Stage::Search);
        Ok(())
    }
}

/// Why the reference machine gave no value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalFailure {
    /// An error TLC raises evaluating the same, in the interpreter's words
    Error(String),
    /// The interpreter cannot follow TLC here, so no answer may be taken from it
    Refused(String),
}

impl From<Fault> for EvalFailure {
    fn from(f: Fault) -> Self {
        match f {
            Fault::Eval(w)
            | Fault::Method(w)
            | Fault::Sourced(w)
            | Fault::Undefined(w)
            | Fault::Module(w)
            | Fault::Arithmetic(_, w)
            | Fault::Overflow(w)
            | Fault::Assert(w) => EvalFailure::Error(w),
            Fault::MaybeEval(w) | Fault::Unsupported(w) => EvalFailure::Refused(w),
            Fault::EffectRequired => EvalFailure::Refused(f.to_string()),
        }
    }
}

/// A state as TLC prints it in a trace, and as the runner's JSON gives it
#[derive(Clone, Debug, PartialEq)]
pub struct ShownState {
    /// TLC's lines, `/\ x = 1` for each variable where there are several
    pub text: String,
    /// Each variable's value as JSON
    pub vars: Json,
    /// Each variable's TLA+ text
    pub tla: Json,
}

/// How a step of a replayed path was reached
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepAction {
    /// An initial state, which TLC names `<Initial predicate>`
    Initial,
    /// A successor, by the first of TLC's actions that generates it
    Next {
        /// The action's operator, as the check's report names the step
        name: String,
        /// The application with its arguments, `Send(p1, <<0, 1>>)`, where the action's
        /// operator has parameters
        call: Option<String>,
    },
}

/// One state of a replayed path
#[derive(Clone, Debug, PartialEq)]
pub struct ReplayedStep {
    pub action: StepAction,
    pub state: ShownState,
}

/// A machine thawed from a [`StartupSnapshot`] that evaluates the spec on concrete states,
/// with exactly the effects its [`Capability`] grants
pub struct ReferenceMachine<'p> {
    m: Machine<'p>,
}

impl<'p> ReferenceMachine<'p> {
    /// The spec's resolved names
    pub fn program(&self) -> &'p ResolvedProgram {
        &self.m.prog.hir
    }

    /// The cfg's parts the check evaluates
    pub fn plan(&self) -> &'p CheckPlan {
        &self.m.prog.plan
    }

    /// The interner every string of this machine's values comes from, in startup's order
    pub fn interner(&self) -> &'p Interner {
        &self.m.prog.interner
    }

    /// What this machine printed since it was thawed
    pub fn prints(&self) -> Vec<Vec<String>> {
        self.m.prints.borrow().clone()
    }

    /// `state` as TLC prints it in a trace
    pub fn show(&self, state: &[Value]) -> Result<ShownState, EvalFailure> {
        self.expect_state(state)?;
        let (text, vars, tla) = show_state(self.m.prog, state.iter().map(Some))?;
        Ok(ShownState { text, vars, tla })
    }

    /// The parameterless definition `op` evaluated on the step from `state` to `next`, or at
    /// constant level where there is no state: the ALIAS on a trace's states, a
    /// POSTCONDITION once the search is done
    pub fn evaluate(
        &self,
        op: OpId,
        step: Option<(&[Value], &[Value])>,
    ) -> Result<Value, EvalFailure> {
        let def = self
            .m
            .prog
            .hir
            .ops
            .get(op)
            .ok_or_else(|| EvalFailure::Refused(format!("no operator {op} in this program")))?;
        if !def.params.is_empty() {
            return Err(EvalFailure::Refused(format!(
                "{} takes parameters, which a definition the cfg names may not",
                def.name
            )));
        }
        let cx = match step {
            Some(_) if self.m.prog.uses_pick_successor => {
                return Err(EvalFailure::Refused(
                    "a step through TLCExt!PickSuccessor, which reads the states the search has \
                     seen"
                        .into(),
                ));
            }
            Some((s, t)) => {
                self.expect_state(s)?;
                self.expect_state(t)?;
                Ctx {
                    cur: St::Full(s),
                    next: St::Full(t),
                    primed: false,
                    enabled: false,
                }
            }
            None => Ctx::CONSTANT,
        };
        Ok(self.m.call_global(op, &[], &None, &cx)?)
    }

    /// The path `path` replayed as TLC prints a trace of it: its first state one Init
    /// generates, and each next one generated from the one before by the first of TLC's
    /// actions that generates it, named. A path no behavior of the spec takes is refused, as
    /// is one under a VIEW or SYMMETRY, where TLC matches successors by fingerprint, one whose
    /// Next draws at random, and one that reads `TLCExt!Trace`
    pub fn replay(&self, path: &[Vec<Value>]) -> Result<Vec<ReplayedStep>, EvalFailure> {
        let (m, prog) = (&self.m, self.m.prog);
        let refuse = |why: &str| Err(EvalFailure::Refused(format!("replaying a path {why}")));
        if prog.plan.view.is_some() || prog.plan.symmetry.is_some() {
            return refuse("under a VIEW or SYMMETRY, which TLC matches by fingerprint");
        }
        if prog.uses_random_search {
            return refuse("whose Next draws at random");
        }
        if prog.uses_trace {
            return refuse("that reads TLCExt!Trace");
        }
        if prog.uses_pick_successor {
            return refuse(
                "through TLCExt!PickSuccessor, which reads the states the search has seen",
            );
        }
        let Some(first) = path.first() else {
            return Ok(Vec::new());
        };
        let Some(init) = prog.plan.init.as_ref() else {
            return refuse("of a spec with no initial predicate");
        };
        for s in path {
            self.expect_state(s)?;
        }
        let mut buf = vec![None; prog.hir.vars.len()];
        let mut steps = Vec::with_capacity(path.len());
        m.level.set(0);
        let want = self.normal(first)?;
        let mut found = false;
        {
            let mut emit = |t: crate::action::Succ<'_>, _: &crate::action::Act, _: &_| {
                found = self.normal(&t.to_list())? == want;
                Ok(!found)
            };
            enumerate_init(m, init, &mut buf, &mut Sink::new(&mut emit), None)
                .map_err(|f| EvalFailure::from(f.fault))?;
        }
        if !found {
            return refuse("whose first state Init does not generate");
        }
        steps.push(ReplayedStep {
            action: StepAction::Initial,
            state: self.show(first)?,
        });
        for (j, pair) in path.windows(2).enumerate() {
            let (from, to) = (&pair[0], &pair[1]);
            buf.iter_mut().for_each(|x| *x = None);
            m.level.set(j as u64 + 1);
            let want = self.normal(to)?;
            let mut label = None;
            {
                let mut emit = |t: crate::action::Succ<'_>, act: &crate::action::Act, _: &_| {
                    if self.normal(&t.to_list())? == want {
                        label = Some(act.label());
                        return Ok(false);
                    }
                    Ok(true)
                };
                let res = enumerate_named(m, from, &mut buf, &mut Sink::new(&mut emit));
                if let Err(f) = res
                    && label.is_none()
                {
                    return Err(f.fault.into());
                }
            }
            let Some(label) = label else {
                return refuse(&format!("whose state {} no action generates", j + 2));
            };
            steps.push(ReplayedStep {
                action: StepAction::Next {
                    name: label.name.to_string(),
                    call: label.call(),
                },
                state: self.show(to)?,
            });
        }
        Ok(steps)
    }

    /// `state` as one value, its lazy parts built, so two states compare as TLC's
    /// fingerprints do
    fn normal(&self, state: &[Value]) -> R<Value> {
        let listed: List<Value> = state.iter().cloned().collect();
        Value::tuple(Items::small_shared(listed)).normalized_for_fingerprint(self.m.budget())
    }

    fn expect_state(&self, state: &[Value]) -> Result<(), EvalFailure> {
        let want = self.m.prog.hir.vars.len();
        if state.len() == want {
            return Ok(());
        }
        Err(EvalFailure::Refused(format!(
            "a state of {} values, where the spec has {want} variables",
            state.len()
        )))
    }
}
