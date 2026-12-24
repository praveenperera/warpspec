//! Evaluating resolved expressions to values, as TLC evaluates them: left to right, with
//! `/\`, `\/`, `=>`, IF and CASE short-circuiting, and TLC's errors

mod call;
mod closures;
mod context;
mod effects;
mod env;
mod filter;
mod function;
mod lazy;
mod member_of;
mod members;
mod memo;
mod node;
mod op_cache;
mod recursion;
mod registers;
mod startup;
mod state;
mod state_memo;

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::{Rc, Weak};

use warpspec_sema::hir::{Expr, ExprId, OpId, VarId};

use crate::check::MemoryLimit;
use crate::error::{Fault, R};
use crate::load::Program;
use crate::memory::{BudgetedVec, Gate};
use crate::value::{self, Cutoff, LazySet, Value};

use closures::Closures;
use filter::LazyFilterEntry;
use function::LazyFunEntry;
use recursion::{DepthGuard, MAX_DEPTH, stack_budget, stack_here};
use registers::StartupDraws;
use startup::Folding;
use state::StageCell;

pub(crate) use call::{ActionApplication, undefined_java_operand};
pub(crate) use context::{Ctx, St};
pub use effects::{Deferral, Effects};
pub(crate) use env::{Binding, Closure, Env, Frame, LetFrom, bind_slots, let_frame, lookup, push};
pub(crate) use function::{apply, concrete_function};
pub(crate) use members::Members;
pub(crate) use memo::Memo;
pub(crate) use node::temporal_formula_error;
pub(crate) use op_cache::{CachePlan, Fold, OpCache, RootEntry};
#[cfg(test)]
pub(crate) use recursion::STACK;
pub(crate) use recursion::stack_for;
pub use registers::Draws;
pub(crate) use registers::{NAMED_PREFIX, Register, Shared, TlcCacheKey};
pub(crate) use state::Queue;
pub use state::Stage;
pub(crate) use state_memo::MemoShape;
pub(crate) use warpspec_sema::evaluation::Defer;

/// Evaluates a program's expressions
pub(crate) struct Machine<'p> {
    pub(crate) actions: std::cell::OnceCell<Vec<crate::action::split::Planned<'p>>>,
    /// The constraints startup kept, read through [`Machine::constraints`]
    pub(crate) constraints:
        std::cell::OnceCell<std::sync::Arc<crate::constraints::ActiveConstraints>>,
    pub prog: &'p Program,
    /// What Print and PrintT printed, in order, as [`crate::Report::prints`] holds it
    pub prints: RefCell<Vec<Vec<String>>>,
    /// What the machine may do outside its evaluation, fixed when it is made
    pub(crate) authority: crate::capability::Authority<'p>,
    /// TLC's registers, which TLCSet writes and TLCGet reads
    pub regs: RefCell<HashMap<Register, Value>>,
    /// The registers once Init's states were all checked: TLC computes them on its main
    /// thread, whose writes land on every worker, so a worker that took no step holds these
    pub init_regs: RefCell<Option<HashMap<Register, Value>>>,
    /// Whether the search wrote a named register other than `_POSSIBLE`'s once Init's states
    /// were checked, which lands on whichever of TLC's workers took that step
    pub(crate) named_after_init: Cell<bool>,
    /// The named registers a finalizer (ALIAS or POSTCONDITION) wrote
    pub(crate) post_named: RefCell<HashMap<Register, Value>>,
    /// The named registers a finalizer wrote on only the failing worker's copy, with which
    /// finalizer wrote each
    pub(crate) post_caller_only: RefCell<HashMap<Register, crate::execution::FinalizerRole>>,
    /// Count of writes to `regs` (`TLCSet` / `TLCGetAndSet`), for O(1) mutation detection
    pub reg_writes: Cell<u64>,
    /// Shared accesses in evaluation order within a liveness row
    pub(crate) shared_log: RefCell<Option<Vec<Shared>>>,
    /// The depth of the state being expanded, which `TLCGet("level")` reads
    pub level: Cell<u64>,
    /// Explicit level of the next state (`TLCGet("level")'`), when it differs from `level + 1`
    /// (inside `ENABLED`, where `s1` is an empty state at level 1, or inside `\cdot`)
    pub next_level: Cell<Option<u64>>,
    /// The count of distinct states kept by the active BFS checker (`theFPSet.size()`),
    /// `Some(n)` during BFS search and `None` at startup, simulation, or unreduced liveness
    pub distinct: Cell<Option<u64>>,
    /// The maximum state level kept so far by TLC's breadth-first search (`ConcurrentTLCTrace.getLevel`),
    /// which `TLCGet("diameter")` reads (1 once the model checker exists); None outside BFS
    pub diameter: Cell<Option<u64>>,
    pub(crate) walk: Cell<Option<crate::simulate::WalkContext>>,
    depth: Cell<u32>,
    /// When evaluation gives up for the caller's time limit, checked every few thousand
    /// steps, so no one enumeration or closure outlasts the limit by much
    cutoff: Cutoff,
    ticks: Cell<u32>,
    /// Whether evaluation gave up at the deadline
    expired: Cell<bool>,
    /// Where the stack was when the machine was made, which evaluation's use is measured from
    stack_base: usize,
    /// The stack evaluation may use from `stack_base`
    stack_budget: usize,
    /// What the check may hold in memory, which the search's tables and the large values
    /// evaluation builds are admitted against
    pub(crate) memory: Rc<Gate>,
    /// Whether a builtin with an effect or a varying value may run where it is evaluated
    pub effects: Cell<Effects>,
    /// The unbuilt unions with a member on both sides that constant definitions computed,
    /// by definition: TLC shares one such value and builds it in place on the first
    /// operation that needs it built, such as `Cardinality`, after which it walks no repeat
    shared_cups: RefCell<Vec<(LazySet, String)>>,
    /// The step of TLC's startup being computed ([`warpspec_sema::plan::StartupPlan`]), where a
    /// definition may make a new string, or `None` outside startup
    pub(crate) startup_at: Cell<Option<usize>>,
    environment_loaded: Cell<bool>,
    /// Tool.getActions uses TLCState.Empty before any checker owns registers
    pub(crate) splitting_actions: Cell<bool>,
    early_domains: RefCell<Vec<(OpId, Vec<Value>)>>,
    /// Whether TLC is still computing what it computes once at startup, where a file write
    /// or a process runs once, or searching, where it would run for each state
    pub(crate) stage: StageCell,
    /// A stop finishes the current enumeration before the next dequeue
    pub queue: Cell<Queue>,
    /// The model values `TLCModelValue` made, which CBOR's decoder reads back
    pub made_models: RefCell<std::collections::HashSet<String>>,
    /// The model values `TLCModelValue` made, in creation order (for TLCFP / IOSerialize)
    pub made_models_order: RefCell<Vec<String>>,
    /// `TLCExt!TLCCache` constant-level memo table keyed by `(expression, closure_val)`
    #[allow(clippy::mutable_key_type)]
    pub cache: RefCell<HashMap<TlcCacheKey, Value>>,
    /// SANY's level of each expression `TLCExt!TLCCache` caches, by its node, which is
    /// the same wherever it is evaluated, as it reads the definition it is written in as
    /// written
    pub tlc_cache_levels: RefCell<HashMap<ExprId, crate::level::Level>>,
    /// Admitted states tracked for `TLCExt!PickSuccessor` (populated only when
    /// `prog.uses_pick_successor` is true so TLC's fingerprint-set shortcut runs lazily
    /// only when `PickSuccessor` itself is evaluated, in both `Next` and `ACTION_CONSTRAINT`).
    #[allow(clippy::mutable_key_type)]
    pub seen_states: RefCell<std::collections::HashSet<Vec<Value>>>,
    /// The current behavior prefix of state records for `TLCExt!Trace` (`None` outside a state)
    pub trace_prefix: RefCell<Option<Vec<Value>>>,
    /// What the evaluation in progress is part of, which only its phase owner sets
    context: RefCell<crate::execution::Context>,
    /// Whether evaluation read a variable where it has no state since this was last cleared,
    /// which tells a formula that short-circuits before reading one from one that reads one
    pub read_stateless: Cell<bool>,
    /// The variable whose missing value in a partial successor evaluation read last
    pub unassigned: Cell<Option<VarId>>,
    /// Whether the check wrote a file or started a process, which an evaluation after it
    /// would read past
    pub changed_world: Cell<bool>,
    /// State writes wait until the checker knows whether TLC would reconstruct a trace
    pub(crate) pending_writes: RefCell<BudgetedVec<crate::java::PendingWrite>>,
    /// The base seed chosen for this run, used to derive deterministic per-state RNG streams
    /// when `Randomization` runs in `Next` (matching TLC's state-keyed trace recovery)
    run_seed: u64,
    /// The state of the generator `RandomElement` / `Randomization` draws from, seeded from
    /// `-seed` when configured or at random otherwise
    rng: Cell<u64>,
    /// Choices a second evaluation may make differently
    pub(crate) draws: Cell<Draws>,
    pub(crate) enumerable: Cell<warpspec_sema::jvm::EnumerableRandom>,
    pub(crate) calls: crate::diagnostic::CallStack,
    pub(crate) init_diagnostic: RefCell<Option<crate::check::InitDiagnostic>>,
    pub(crate) init_end: Cell<Option<usize>>,
    pub(crate) messages: RefCell<crate::check::CheckMessages>,
    pub(crate) liveness_prints: RefCell<Vec<Vec<String>>>,
    startup_draws: RefCell<StartupDraws>,
    /// Nesting depth of active lazy `App` / `DOMAIN` evaluations
    lazy_depth: Cell<u32>,
    /// The definition being computed as TLC computes it at startup, if any ([`Machine::fold`])
    folding: Cell<Option<Folding>>,
    /// TLC carries KeepLazy into expressions nested in the target of an application
    keep_lazy: Cell<bool>,
    /// `LET` frames whose memos cached a strict-descendant `Cached::Lambda` during the current
    /// lazy evaluation; drained when `lazy_depth` unwinds to 0 to break indirect `Rc` cycles
    cyclic_frames: RefCell<Vec<Weak<Frame<'p>>>>,
    /// Arena of lazy functions (`FcnLambdaValue`) referenced by [`value::LazyFunId`]
    pub(crate) lazy_funs: RefCell<Closures<value::PendingFunction<LazyFunEntry<'p>>>>,
    /// Arena of lazy set filters (`SetPredValue`) referenced by [`value::LazyFilterId`]
    pub(crate) lazy_filters: RefCell<Closures<LazyFilterEntry<'p>>>,
}

/// How many evaluation steps pass between looks at the clock
pub(crate) use crate::value::TICKS_PER_CLOCK;

/// How many evaluation steps pass between readings of the memory the process holds, which
/// bound what many small values built between two readings can hold
pub(crate) use crate::value::TICKS_PER_MEMORY;

impl<'p> Machine<'p> {
    /// Whether the caller can discard this run
    pub(crate) fn cancellable(&self) -> bool {
        self.cutoff.cancel.is_some()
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
            actions: Default::default(),
            constraints: Default::default(),
            prog,
            prints: RefCell::new(Vec::new()),
            authority,
            regs: RefCell::new(HashMap::new()),
            init_regs: RefCell::new(None),
            named_after_init: Cell::new(false),
            post_named: RefCell::new(HashMap::new()),
            post_caller_only: RefCell::new(HashMap::new()),
            reg_writes: Cell::new(0),
            shared_log: RefCell::new(None),
            level: Cell::new(0),
            next_level: Cell::new(None),
            distinct: Cell::new(None),
            diameter: Cell::new(None),
            walk: Cell::new(None),
            depth: Cell::new(0),
            cutoff,
            ticks: Cell::new(0),
            expired: Cell::new(false),
            stack_base: stack_here(),
            stack_budget: stack_budget(stack),
            memory: Rc::new(Gate::new(memory)),
            effects: Cell::new(Effects::Run),
            shared_cups: RefCell::default(),
            startup_at: Cell::new(None),
            environment_loaded: Cell::new(false),
            splitting_actions: Cell::new(false),
            early_domains: RefCell::default(),
            stage: StageCell::default(),
            queue: Cell::new(Queue::Absent),
            made_models: RefCell::new(std::collections::HashSet::new()),
            made_models_order: RefCell::new(Vec::new()),
            cache: RefCell::new(HashMap::new()),
            tlc_cache_levels: RefCell::new(HashMap::new()),
            seen_states: RefCell::new(std::collections::HashSet::new()),
            trace_prefix: RefCell::new(None),
            context: RefCell::new(crate::execution::Context::Running),
            read_stateless: Cell::new(false),
            unassigned: Cell::new(None),
            changed_world: Cell::new(false),
            pending_writes: RefCell::new(BudgetedVec::new()),
            run_seed,
            rng: Cell::new(run_seed),
            draws: Cell::new(Draws::None),
            enumerable: Cell::new(warpspec_sema::jvm::EnumerableRandom::new(run_seed)),
            calls: Default::default(),
            init_diagnostic: RefCell::default(),
            init_end: Cell::default(),
            messages: RefCell::default(),
            liveness_prints: RefCell::default(),
            startup_draws: RefCell::default(),
            lazy_depth: Cell::new(0),
            folding: Cell::new(None),
            keep_lazy: Cell::new(false),
            cyclic_frames: RefCell::new(Vec::new()),
            lazy_funs: RefCell::default(),
            lazy_filters: RefCell::default(),
        }
    }

    /// Time, set-size and memory limits for this machine, with its lazy-value evaluator attached
    pub(crate) fn budget(&self) -> value::Budget<'_> {
        value::Budget::new(
            self.prog.integers,
            &self.cutoff,
            &self.ticks,
            &self.expired,
            self.prog.max_set_size,
            &self.memory,
        )
        .with_eval(self)
    }

    /// Whether evaluation gave up at the deadline, rather than for what the spec needs
    pub fn expired(&self) -> bool {
        self.expired.get()
    }

    /// The current deadline, if any (forwarded to parallel BFS workers)
    pub(crate) fn deadline(&self) -> Option<std::time::Instant> {
        self.cutoff.deadline.get()
    }

    /// Runs `f` with no time limit, which holds again once it returns; cancellation still holds
    pub(crate) fn untimed<T>(&self, f: impl FnOnce() -> T) -> T {
        let deadline = self.cutoff.deadline.take();
        let r = f();
        self.cutoff.deadline.set(deadline);
        r
    }

    /// Whether the deadline has passed, noting that evaluation gives up
    pub fn past_deadline(&self) -> bool {
        if self.cutoff.passed() {
            self.expired.set(true);
        }
        self.expired.get()
    }

    pub(crate) fn enter(&self) -> R<DepthGuard<'_>> {
        let t = self.ticks.get().wrapping_add(1);
        self.ticks.set(t);
        if t.is_multiple_of(TICKS_PER_CLOCK) {
            if self.past_deadline() {
                return Err(Fault::unsupported("evaluation passed the time limit"));
            }
            if t.is_multiple_of(TICKS_PER_MEMORY) {
                self.memory.admit(0, || "a state being evaluated".into())?;
            }
        }
        let d = self.depth.get() + 1;
        if d > MAX_DEPTH || self.stack_base.abs_diff(stack_here()) > self.stack_budget {
            return Err(Fault::unsupported(
                "evaluation recursed deeper than the interpreter allows",
            ));
        }
        self.depth.set(d);
        Ok(DepthGuard(&self.depth))
    }

    /// Variable `v` in `st`: TLC names an unassigned one without its prime, as it reads the
    /// variable inside the prime
    pub fn var(&self, st: St<'_>, v: VarId) -> R<Value> {
        let i = v.index();
        let name = || &self.prog.hir.vars[i];
        match st {
            St::Full(s) => Ok(s[i].clone()),
            St::Partial(s) => s[i].clone().ok_or_else(|| {
                self.unassigned.set(Some(v));
                Fault::undefined(format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    name()
                ))
            }),
            St::None => {
                self.read_stateless.set(true);
                Err(Fault::undefined(format!(
                    "In evaluation, the identifier {} is either undefined or not an operator",
                    name()
                )))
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
            if self.keep_lazy.get() {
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
