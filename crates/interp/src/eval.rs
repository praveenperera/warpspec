//! Evaluating resolved expressions to values, as TLC evaluates them: left to right, with
//! `/\`, `\/`, `=>`, IF and CASE short-circuiting, and TLC's errors

mod call;
mod closures;
mod context;
mod effects;
mod elements;
mod env;
mod filter;
mod function;
mod lazy;
mod levels;
mod made;
mod member_of;
mod members;
mod memo;
mod node;
mod op_cache;
mod passed;
mod recursion;
mod registers;
mod rehearsal;
mod startup;
mod state;
mod state_memo;

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::rc::Rc;

use warpspec_sema::hir::{Expr, VarId};

use crate::check::MemoryLimit;
use crate::error::{Fault, R};
use crate::load::Program;
use crate::memory::Gate;
use crate::value::{self, Cutoff, Value};

use recursion::{DepthGuard, MAX_DEPTH, stack_budget, stack_here};
use state::{
    EvalLimits, LazyArena, Output, Random, Registers, SearchView, StageCell, StartupState, TlcCache,
};

pub(crate) use call::{ActionApplication, undefined_java_operand};
pub(crate) use closures::{
    ClosureRoots, CompletedBatch, Handle, KeptValues, OpenBatch, SearchClosures, TemporalRoots,
};
pub(crate) use context::{Control, Ctx, St};
pub use effects::{Deferral, Effects};
pub(crate) use elements::Elements;
pub(crate) use env::{
    Binding, Closure, Env, Frame, LetFrom, bind_slots, let_frame, lookup, push, reentered,
};
pub(crate) use function::{apply, concrete_function};
pub(crate) use levels::Callback;
pub(crate) use made::{Drawn, Made};
pub(crate) use members::{AssignmentWalk, Members};
pub(crate) use memo::Memo;
pub(crate) use node::temporal_formula_error;
pub(crate) use op_cache::{CachePlan, Fold, OpCache, PredicatePlan, RootEntry};
#[cfg(test)]
pub(crate) use recursion::STACK;
pub(crate) use recursion::stack_for;
pub use registers::Draws;
pub(crate) use registers::{CacheKey, NAMED_PREFIX, Register, Shared};
pub(crate) use state::Queue;
pub use state::Stage;
pub(crate) use state_memo::MemoShape;
pub(crate) use warpspec_sema::evaluation::Defer;

/// Evaluates a program's expressions
pub(crate) struct Machine<'p> {
    pub prog: &'p Program,
    /// What the machine may do outside its evaluation, fixed when it is made
    pub(crate) authority: crate::capability::Authority<'p>,
    /// When the run began, which its time limit and TLC's `TLCGet("duration")` count from. How
    /// long the search took is the search's own measurement (`Stats::seconds`)
    pub(crate) began: std::time::Instant,
    pub(crate) actions: std::cell::OnceCell<Vec<crate::action::split::Planned<'p>>>,
    /// The constraints startup kept, read through [`Machine::constraints`]
    pub(crate) constraints:
        std::cell::OnceCell<std::sync::Arc<crate::constraints::ActiveConstraints>>,
    pub(crate) limits: EvalLimits,
    pub(crate) output: Output,
    pub(crate) registers: Registers,
    pub(crate) random: Random,
    pub(crate) search: SearchView,
    pub(crate) startup: StartupState,
    pub(crate) lazy: LazyArena<'p>,
    pub(crate) tlc_cache: TlcCache,
    constant_invariants: passed::ConstantInvariants,
    /// Whether a builtin with an effect or a varying value may run where it is evaluated
    effects: Cell<Effects>,
    /// Whether TLC is still computing what it computes once at startup, where a file write
    /// or a process runs once, or searching, where it would run for each state
    pub(crate) stage: StageCell,
    /// What the evaluation in progress is part of, which only its phase owner sets
    context: RefCell<crate::execution::Context>,
    pub(crate) calls: crate::diagnostic::CallStack,
    /// The names IOUtils' process operators build each result on, from startup to the
    /// POSTCONDITIONs
    pub(crate) exec_names: Rc<warpspec_tlc_value::order::StaticNames>,
    /// Admitted states tracked for `TLCExt!PickSuccessor` (populated only when
    /// `prog.uses_pick_successor` is true so TLC's fingerprint-set shortcut runs lazily
    /// only when `PickSuccessor` itself is evaluated, in both `Next` and `ACTION_CONSTRAINT`).
    #[allow(clippy::mutable_key_type)]
    pub seen_states: RefCell<HashSet<Vec<Value>>>,
}

/// How many evaluation steps pass between looks at the clock
pub(crate) use crate::value::TICKS_PER_CLOCK;

/// How many evaluation steps pass between readings of the memory the process holds, which
/// bound what many small values built between two readings can hold
pub(crate) use crate::value::TICKS_PER_MEMORY;

impl<'p> Machine<'p> {
    /// Whether the caller can discard this run
    pub(crate) fn cancellable(&self) -> bool {
        self.limits.cutoff.cancel.is_some()
    }

    /// The machine on a thread whose stack is `stack` bytes deep, giving up once `cutoff`
    /// passes and short of the memory `memory` lets the check hold
    pub(crate) fn with_limits(
        prog: &'p Program,
        authority: crate::capability::Authority<'p>,
        cutoff: Cutoff,
        memory: MemoryLimit,
        stack: usize,
    ) -> Self {
        let run_seed = prog.simulation_seed.or(prog.seed).unwrap_or_else(|| {
            use std::hash::{BuildHasher, Hasher};
            std::collections::hash_map::RandomState::new()
                .build_hasher()
                .finish()
        });
        Machine {
            prog,
            authority,
            began: std::time::Instant::now(),
            actions: Default::default(),
            constraints: Default::default(),
            limits: EvalLimits {
                cutoff,
                ticks: Cell::new(0),
                expired: Cell::new(false),
                depth: Cell::new(0),
                stack_base: stack_here(),
                stack_budget: stack_budget(stack),
                memory: Rc::new(Gate::new(memory)),
            },
            output: Output::default(),
            registers: Registers::default(),
            random: Random::seeded(run_seed),
            search: SearchView::default(),
            startup: StartupState::default(),
            lazy: LazyArena::default(),
            tlc_cache: TlcCache::default(),
            constant_invariants: passed::ConstantInvariants::new(prog),
            effects: Cell::new(Effects::Run),
            stage: StageCell::default(),
            context: RefCell::new(crate::execution::Context::Running),
            calls: Default::default(),
            exec_names: Rc::default(),
            seen_states: RefCell::default(),
        }
    }

    /// Time, set-size and memory limits for this machine, with its lazy-value evaluator attached
    pub(crate) fn budget(&self) -> value::Budget<'_> {
        let budget = value::Budget::new(
            self.prog.integers,
            &self.limits.cutoff,
            &self.limits.ticks,
            &self.limits.expired,
            self.prog.max_set_size,
            &self.limits.memory,
        )
        .with_eval(self)
        .with_sources(self.value_sources());
        if self.startup.rereads_written.get() {
            budget.speculative()
        } else {
            budget
        }
    }

    /// Whether evaluation gave up at the deadline, rather than for what the spec needs
    pub fn expired(&self) -> bool {
        self.limits.expired.get()
    }

    /// The current deadline, if any (forwarded to parallel BFS workers)
    pub(crate) fn deadline(&self) -> Option<std::time::Instant> {
        self.limits.cutoff.deadline.get()
    }

    /// Runs `f` with no time limit, which holds again once it returns; cancellation still holds
    pub(crate) fn untimed<T>(&self, f: impl FnOnce() -> T) -> T {
        let deadline = self.limits.cutoff.deadline.take();
        let r = f();
        self.limits.cutoff.deadline.set(deadline);
        r
    }

    /// Whether the deadline has passed, noting that evaluation gives up
    pub fn past_deadline(&self) -> bool {
        if self.limits.cutoff.passed() {
            self.limits.expired.set(true);
        }
        self.limits.expired.get()
    }

    pub(crate) fn enter(&self) -> R<DepthGuard<'_>> {
        let t = self.limits.ticks.get().wrapping_add(1);
        self.limits.ticks.set(t);
        if t.is_multiple_of(TICKS_PER_CLOCK) {
            if self.past_deadline() {
                return Err(Fault::unsupported("evaluation passed the time limit"));
            }
            if t.is_multiple_of(TICKS_PER_MEMORY) {
                self.limits
                    .memory
                    .admit(0, || "a state being evaluated".into())?;
            }
        }
        let d = self.limits.depth.get() + 1;
        if d > MAX_DEPTH || self.limits.stack_base.abs_diff(stack_here()) > self.limits.stack_budget
        {
            return Err(Fault::unsupported(
                "evaluation recursed deeper than the interpreter allows",
            ));
        }
        self.limits.depth.set(d);
        Ok(DepthGuard(&self.limits.depth))
    }

    /// Variable `v` in `st`: TLC names an unassigned one without its prime, as it reads the
    /// variable inside the prime
    pub fn var(&self, st: St<'_>, v: VarId, control: Control) -> R<Value> {
        let i = v.index();
        let missing = || control.missing_variable(&self.prog.hir.vars[i], "");
        match st {
            St::Full(s) => Ok(s[i].clone()),
            St::Partial(s) => s[i].clone().ok_or_else(missing),
            St::None => {
                self.search.read_stateless.set(true);
                Err(missing())
            }
        }
    }

    pub fn bool(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<bool> {
        // `Tool` tests a condition is a Boolean itself, whatever value it reads
        self.eval(e, env, cx)?
            .as_bool()
            .inspect_err(|f| self.raised_here(f))
    }

    /// The value of `e`
    pub fn eval(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        // Tool.eval passes the target's control to every operand, including Java
        // arguments. Only the target of an application adds KeepLazy
        let result = self.frame(e, || {
            if self.lazy.keep.get() {
                self.eval_component(e, env, cx)
            } else {
                let _g = self.enter()?;
                self.eval_node(e, env, cx)
            }
        });
        self.prog
            .interner
            .check_order()
            .map_err(Fault::unsupported)?;
        result
    }
}
