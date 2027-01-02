//! What the machine is computing: TLC's stage, its queue and the evaluation's context

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::{Rc, Weak};

use warpspec_sema::hir::{ExprId, OpId};
use warpspec_sema::jvm::EnumerableRandom;
use warpspec_tlc_value::memory::admit_hashmap_insert;

use crate::check::{CheckMessages, InitDiagnostic};
use crate::check::{PrintPhase, Printing};
use crate::error::R;
use crate::eval::Deferral;
use crate::eval::Machine;
use crate::eval::closures::Closures;
use crate::eval::depth::Unwinding;
use crate::eval::env::Frame;
use crate::eval::filter::LazyFilterEntry;
use crate::eval::function::LazyFunEntry;
use crate::eval::registers::{CacheKey, Draws, Register, Shared, StartupDraws};
use crate::eval::startup::Folding;
use crate::execution::FinalizerRole;
use crate::java::PendingWrite;
use crate::level::Level;
use crate::memory::{BudgetedVec, Gate};
use crate::regenerated::Regenerated;
use crate::simulate::WalkContext;
use crate::tlc_eval::Placement;
use crate::value::{Atom, Cutoff, LazySet, PendingFunction, Value};

#[derive(Clone, Copy, Debug)]
pub(super) struct StartupEnd {
    pub(super) interned: usize,
}

/// The current stage and the inputs available at the end of startup
/// Only [`Machine::enter_stage`] moves it, so wherever startup ends the boundary is kept
#[derive(Debug, Default)]
pub(crate) struct StageCell {
    pub(super) now: Cell<Stage>,
    pub(super) startup_end: Cell<Option<StartupEnd>>,
}

impl StageCell {
    pub(crate) fn get(&self) -> Stage {
        self.now.get()
    }
}

/// Whether the BFS checker can accept another dequeue
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Queue {
    /// No breadth-first checker runs
    #[default]
    Absent,
    Running,
    Finished,
}

/// What TLC is computing
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Stage {
    /// Sequential BFS enumeration including inline state checks, outside replay
    Ordered,
    /// The constant definitions, constant checks and ASSUMEs, each evaluated once
    #[default]
    Startup,
    /// Computing initial states from Init
    Init,
    /// Exploring successor states from Next
    Search,
}

/// What evaluation may use: time, depth, stack and memory
pub(crate) struct EvalLimits {
    /// When evaluation gives up for the caller's time limit, checked every few thousand
    /// steps, so no one enumeration or closure outlasts the limit by much
    pub(super) cutoff: Cutoff,
    pub(crate) ticks: Cell<u32>,
    /// Whether evaluation gave up at the deadline
    pub(super) expired: Cell<bool>,
    pub(super) depth: Cell<u32>,
    /// Where the stack was when the machine was made, which evaluation's use is measured from
    pub(super) stack_base: usize,
    /// The stack evaluation may use from `stack_base`
    pub(super) stack_budget: usize,
    /// What the check may hold in memory, which the search's tables and the large values
    /// evaluation builds are admitted against
    pub(crate) memory: Rc<Gate>,
    /// The calls a recursion too deep for the stack goes back through
    pub(super) unwinding: RefCell<Unwinding>,
}

/// What the check printed, recorded and wrote, which its report takes
#[derive(Default)]
pub(crate) struct Output {
    /// What Print and PrintT printed, as [`crate::Report::prints`] holds it
    pub(crate) prints: Printing,
    pub(crate) messages: RefCell<CheckMessages>,
    pub(crate) init_diagnostic: RefCell<Option<InitDiagnostic>>,
    /// Whether the check wrote a file or started a process, which an evaluation after it
    /// would read past
    pub(crate) changed_world: Cell<bool>,
    /// State writes wait until the checker knows whether TLC would reconstruct a trace
    pub(crate) pending_writes: RefCell<BudgetedVec<PendingWrite>>,
    /// What TLC generates again once its search has, for the coverage
    pub(crate) regenerated: Regenerated,
}

/// TLC's registers, which TLCSet writes and TLCGet reads
#[derive(Default)]
pub(crate) struct Registers {
    pub(crate) values: RefCell<HashMap<Register, Value>>,
    /// The registers once Init's states were all checked: TLC computes them on its main
    /// thread, whose writes land on every worker, so a worker that took no step holds these
    pub(crate) after_init: RefCell<Option<HashMap<Register, Value>>>,
    /// Whether the search wrote a named register other than `_POSSIBLE`'s once Init's states
    /// were checked, which lands on whichever of TLC's workers took that step
    pub(crate) named_after_init: Cell<bool>,
    /// The named registers a finalizer (ALIAS or POSTCONDITION) wrote
    pub(crate) post_named: RefCell<HashMap<Register, Value>>,
    /// The named registers a finalizer wrote on only the failing worker's copy, with which
    /// finalizer wrote each
    pub(crate) post_caller_only: RefCell<HashMap<Register, FinalizerRole>>,
    /// Count of writes to `values` (`TLCSet` / `TLCGetAndSet`), for O(1) mutation detection
    pub(crate) writes: Cell<u64>,
    /// Shared accesses in evaluation order within a liveness row
    pub(crate) shared_log: RefCell<Option<Vec<Shared>>>,
}

/// The generators `RandomElement` and `Randomization` draw from, and what they drew
pub(crate) struct Random {
    /// The base seed chosen for this run, used to derive deterministic per-state RNG streams
    /// when `Randomization` runs in `Next` (matching TLC's state-keyed trace recovery)
    pub(super) run_seed: u64,
    /// The state of the generator `RandomElement` / `Randomization` draws from, seeded from
    /// `-seed` when configured or at random otherwise
    pub(super) rng: Cell<u64>,
    /// Choices a second evaluation may make differently
    pub(crate) draws: Cell<Draws>,
    pub(crate) enumerable: Cell<EnumerableRandom>,
    pub(super) startup_draws: RefCell<StartupDraws>,
}

impl Random {
    pub(super) fn seeded(run_seed: u64) -> Self {
        Self {
            run_seed,
            rng: Cell::new(run_seed),
            draws: Cell::default(),
            enumerable: Cell::new(EnumerableRandom::new(run_seed)),
            startup_draws: RefCell::default(),
        }
    }
}

/// The search as the state being evaluated sees it
#[derive(Default)]
pub(crate) struct SearchView {
    pub(super) levels: Cell<super::levels::Levels>,
    /// Shared on the coordinator so Init and later pools contribute to the same run
    pub(crate) dispatch: Rc<Cell<warpspec_abi::wire::claim::Dispatch>>,
    /// The count of distinct states kept by the active BFS checker (`theFPSet.size()`),
    /// `Some(n)` during BFS search and `None` at startup, simulation, or unreduced liveness
    pub(crate) distinct: Cell<Option<u64>>,
    /// The maximum state level kept so far by TLC's breadth-first search (`ConcurrentTLCTrace.getLevel`),
    /// which `TLCGet("diameter")` reads (1 once the model checker exists); None outside BFS
    pub(crate) diameter: Cell<Option<u64>>,
    pub(crate) walk: Cell<Option<WalkContext>>,
    /// A stop finishes the current enumeration before the next dequeue
    pub(crate) queue: Cell<Queue>,
    /// The current behavior prefix of state records for `TLCExt!Trace` (`None` outside a state)
    pub(crate) trace_prefix: RefCell<Option<Vec<Value>>>,
    /// Whether evaluation read a variable where it has no state since this was last cleared,
    /// which tells a formula that short-circuits before reading one from one that reads one
    pub(crate) read_stateless: Cell<bool>,
}

/// What TLC's startup is computing, and what it left for the search
#[derive(Default)]
pub(crate) struct StartupState {
    /// The step of TLC's startup being computed ([`warpspec_sema::plan::StartupPlan`]), where a
    /// definition may make a new string, or `None` outside startup
    pub(crate) at: Cell<Option<crate::startup::StartupSite>>,
    /// The definition being computed as TLC computes it at startup, if any ([`Machine::fold`])
    pub(super) folding: Cell<Option<Folding>>,
    pub(super) early_domains: RefCell<Vec<(OpId, Vec<Value>)>>,
    /// The unbuilt unions with a member on both sides that constant definitions computed,
    /// by definition: TLC shares one such value and builds it in place on the first
    /// operation that needs it built, such as `Cardinality`, after which it walks no repeat
    pub(super) shared_cups: RefCell<Vec<(LazySet, String)>>,
    /// Whether one use of an instantiated definition can read twice a substitution whose value
    /// keeps written repeats. TLC drops the repeats for the second read if the first one sorts
    /// the set, so exceeding `-maxSetSize` there does not show that TLC would
    pub(crate) rereads_written: Cell<bool>,
    pub(super) environment_loaded: Cell<bool>,
    /// Whether startup observed the run's worker count or walk parameters via `TLCGet("config")`
    pub(crate) observed_run_config: Cell<bool>,
    /// Whether startup is unrolling a PROPERTY's quantifiers or splitting Next into actions, both
    /// of which TLC does on `TLCState.Empty` before any checker owns registers
    pub(crate) splitting: Cell<bool>,
    /// The model values `TLCModelValue` made, which CBOR's decoder reads back
    pub(crate) made_models: RefCell<HashSet<String>>,
    /// The model values `TLCModelValue` made, in creation order (for TLCFP / IOSerialize)
    pub(crate) made_models_order: RefCell<Vec<String>>,
}

/// The functions and filters TLC holds unbuilt, and the lazy evaluation in progress
#[derive(Default)]
pub(crate) struct LazyArena<'p> {
    /// Arena of lazy functions (`FcnLambdaValue`) referenced by [`crate::value::LazyFunId`]
    pub(crate) funs: RefCell<Closures<PendingFunction<LazyFunEntry<'p>>>>,
    /// Arena of lazy set filters (`SetPredValue`) referenced by [`crate::value::LazyFilterId`]
    pub(crate) filters: RefCell<Closures<LazyFilterEntry<'p>>>,
    /// How many functions TLC has converted in place so far
    pub(super) converted: Cell<u64>,
    /// Whether the evaluation in progress is the interpreter's alone ([`Machine::unobserved`])
    pub(crate) unobserved: Cell<bool>,
    /// The functions that evaluation has built
    pub(super) built_unobserved: RefCell<Vec<crate::value::LazyFunId>>,
    /// Which operators have an effect, found at the first question about a closure's
    pub(super) effectful: OnceCell<Vec<bool>>,
    /// Nesting depth of active lazy `App` / `DOMAIN` evaluations
    pub(super) depth: Cell<u32>,
    /// TLC carries KeepLazy into expressions nested in the target of an application
    pub(super) keep: Cell<bool>,
    /// Whether this machine, or the startup it continues, built a function TLC would still
    /// hold unbuilt there, after which a built function does not show which of the two TLC has
    pub(crate) built_early: Cell<bool>,
    /// `LET` frames whose memos cached a strict-descendant `Cached::Lambda` during the current
    /// lazy evaluation; drained when `depth` unwinds to 0 to break indirect `Rc` cycles
    pub(super) cyclic_frames: RefCell<Vec<Weak<Frame<'p>>>>,
}

/// The values TLC computes once for the run, of `TLCExt!TLCCache` and `TLCEval`
#[derive(Default)]
pub(crate) struct TlcCache {
    #[allow(clippy::mutable_key_type)]
    pub(crate) values: RefCell<HashMap<CacheKey, Value>>,
    /// SANY's level of each expression `TLCExt!TLCCache` caches, by its node, which is
    /// the same wherever it is evaluated, as it reads the definition it is written in as
    /// written
    pub(crate) levels: RefCell<HashMap<ExprId, Level>>,
    /// How each `TLCEval` is computed where TLC's context binds nothing
    pub(crate) placements: RefCell<HashMap<ExprId, Placement>>,
}

impl<'p> Machine<'p> {
    /// The value `key` names, from `compute` where the run has not kept it yet. An error is
    /// not kept
    pub(crate) fn once_per_run(
        &self,
        key: CacheKey,
        compute: impl FnOnce() -> R<Value>,
    ) -> R<Value> {
        if let Some(hit) = self.tlc_cache.values.borrow().get(&key) {
            self.log_shared(|| Shared::CacheHit(key.clone()));
            return Ok(hit.clone());
        }
        let value = compute()?;
        self.log_shared(|| Shared::CacheFill(key.clone()));
        let mut kept = self.tlc_cache.values.borrow_mut();
        let next_len = kept.len() + 1;
        admit_hashmap_insert(&mut kept, key, value.clone(), &self.limits.memory, || {
            format!("{next_len} values kept for the run")
        })?;
        Ok(value)
    }

    /// Moves evaluation to `stage`. What prints after the first move out of startup is Init's
    pub(crate) fn enter_stage(&self, stage: Stage) {
        let cell = &self.stage;
        if cell.now.get() == Stage::Startup
            && stage != Stage::Startup
            && cell.startup_end.get().is_none()
        {
            cell.startup_end.set(Some(StartupEnd {
                interned: self.prog.interner.ranked(),
            }));
            self.output.prints.enter(PrintPhase::Initial);
        }
        cell.now.set(stage);
    }

    /// Runs `f` at `stage`, then goes back to the stage before it
    pub(crate) fn in_stage<T>(&self, stage: Stage, f: impl FnOnce() -> T) -> T {
        let was = self.stage.now.get();
        self.enter_stage(stage);
        let out = f();
        self.enter_stage(was);
        out
    }

    /// Runs `f` for what it counts alone: what it prints, the registers it writes and the
    /// random numbers it draws are as they were before it
    pub(crate) fn recounting<T>(&self, f: impl FnOnce() -> T) -> T {
        let prints = self.output.prints.len();
        let registers = self.registers.values.borrow().clone();
        let rng = self.rng_state();
        let out = {
            let _deferred = self.defer_as(Deferral::Recount);
            f()
        };
        self.set_rng_state(rng);
        self.output.prints.truncate(prints);
        *self.registers.values.borrow_mut() = registers;
        out
    }

    /// Runs `f` in `context`, then puts back the context it replaced
    pub(crate) fn in_context<T>(
        &self,
        context: crate::execution::Context,
        f: impl FnOnce() -> T,
    ) -> T {
        let was = self.context.replace(context);
        let out = f();
        *self.context.borrow_mut() = was;
        out
    }

    /// The context of the evaluation in progress
    pub(crate) fn context(&self) -> std::cell::Ref<'_, crate::execution::Context> {
        self.context.borrow()
    }

    /// The 0-based index of model value `name` in TLC's model value table
    pub(crate) fn model_index(&self, name: &str) -> usize {
        if let Some(pos) = self.prog.model_order.iter().position(|m| m == name) {
            return pos;
        }
        let made = self.startup.made_models_order.borrow();
        if let Some(pos) = made.iter().position(|m| m == name) {
            return self.prog.model_order.len() + pos;
        }
        drop(made);
        let mut made = self.startup.made_models_order.borrow_mut();
        let idx = self.prog.model_order.len() + made.len();
        made.push(name.to_string());
        idx
    }

    /// All known model value names in 0-based TLC model index order
    pub(crate) fn all_models(&self) -> Vec<String> {
        let mut all = self.prog.model_order.clone();
        all.extend(self.startup.made_models_order.borrow().iter().cloned());
        all
    }

    /// Builds a state record `[v1 |-> s[0], ...]` for `TLCExt!Trace`, unnormalized in the
    /// variables' order as TLC's `RecordValue(TLCState)` builds it
    pub(crate) fn state_record(&self, vals: &[Value]) -> R<Value> {
        crate::render::check_width(self.prog, vals.len())?;
        let i = &self.prog.interner;
        let fields: Vec<(Atom, Value)> = self
            .prog
            .hir
            .vars
            .iter()
            .zip(vals)
            .map(|(name, v)| (i.atom(name), v.clone()))
            .collect();
        if fields.is_empty() {
            return Ok(Value::empty_seq());
        }
        Value::insertion_record(fields, self.budget())
    }
}
