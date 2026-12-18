//! The typed startup handoff shared between the reference machine (`warpspec-interp`) and the
//! compiler (`warpspec-gen`): resolved HIR, check plan, TLC's string/model-value order,
//! canonical startup values, checker options, and startup output, with no host handle,
//! interner, evaluation cache, or TLC object-model type

use warpspec_value::canon::{AdmissionError, CanonValue, Tree};

use crate::hir::Expr;
use crate::plan::{CheckPlan, ResolvedProgram};

/// A register's key as it crosses from startup to a worker or compiler, its name apart from
/// any interner
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StartupRegister {
    Index(i64),
    Named(String),
}

/// Startup's constant values, operator memos, recursive domains and registers projected once
/// into a single [`Tree`] ranked in TLC's intern order
pub struct CanonStartup {
    /// Store owning every canonical value in this startup, seeded with TLC's intern order
    pub tree: Tree,
    /// Configured constant values, indexed by [`crate::hir::ConstId`]
    pub cfg: Vec<Result<CanonValue, AdmissionError>>,
    /// Memoized constant-level operator values, indexed by [`crate::hir::OpId`]
    pub memos: Vec<Option<Result<CanonValue, AdmissionError>>>,
    /// Memoized recursive function domains, indexed by [`crate::hir::OpId`]
    pub rec_doms: Vec<Option<Vec<Result<CanonValue, AdmissionError>>>>,
    /// Registers left set by startup, in deterministic key order
    pub registers: Vec<(StartupRegister, Result<CanonValue, AdmissionError>)>,
    /// Whether startup printed, wrote files, set registers, or drew random values
    pub had_effects: bool,
}

/// What startup printed and noted, which no later phase changes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartupOutput {
    /// A line of strings for each Print or PrintT startup made
    pub prints: Vec<Vec<String>>,
    /// Why each PROPERTY is checked as it is
    pub notes: Vec<String>,
}

/// The checker options the run was loaded with, as TLC's command line gives them
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerOptions {
    /// TLC's `-workers`
    pub workers: u32,
    /// TLC's `-fp`, none where the run picks the polynomial
    pub fp: Option<u8>,
    /// TLC's `-seed`
    pub seed: Option<u64>,
    /// Whether the check reports deadlocks
    pub check_deadlock: bool,
    /// TLC's `-maxSetSize`
    pub max_set_size: u64,
}

/// What a compiler reads of a run's startup: the resolved program, the cfg's plan, startup's
/// strings, model values and canonical values in TLC's order, the run's options and its output.
/// It holds no host handle, interner, evaluation cache, or TLC object-model type
pub struct CompilerInput<'s> {
    pub program: &'s ResolvedProgram,
    pub plan: &'s CheckPlan,
    /// Every string startup left interned, in TLC's order
    pub names: &'s [String],
    /// The model values startup made, in the order it made them, after the cfg's own
    pub made_models: &'s [String],
    /// Canonical startup constants, memos, recursive domains and registers
    pub startup: CanonStartup,
    pub config: &'s CheckerOptions,
    pub output: &'s StartupOutput,
    /// The checks startup made active, each set in TLC's order
    pub checks: ActiveChecks<'s>,
    /// Next's actions as startup split them, in TLC's order
    pub actions: Vec<StartupAction<'s>>,
    /// What the compiled model is for and where it runs
    pub request: CompileRequest,
}

/// Whether a compiled model reports a verdict or only probes
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ModelPurpose {
    /// Exploratory compilation that never reports a verdict
    Probe,
    /// Verdict-bearing model verified to retain every check TLC makes
    VerdictReady,
}

/// Whether a CPU model may call the checker's runtime for TLC's effects
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectGrant {
    /// The model performs no effect: one the search reaches declines the compile
    Denied,
    /// The model calls the checker's runtime for prints, registers and draws
    Runtime,
}

/// Where a compiled model runs, which decides what it may do
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompileTarget {
    /// A CPU backend, with the effects it is granted
    Cpu(EffectGrant),
    /// A GPU backend: fixed-width state and no host effect, ever
    Gpu,
}

impl CompileTarget {
    /// The effects the target grants
    pub const fn effects(self) -> EffectGrant {
        match self {
            Self::Cpu(grant) => grant,
            Self::Gpu => EffectGrant::Denied,
        }
    }

    /// Whether the target is a GPU's
    pub const fn is_gpu(self) -> bool {
        matches!(self, Self::Gpu)
    }
}

/// Where a probe runs
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProbePlatform {
    /// The CPU
    Cpu,
    /// A GPU
    Gpu,
}

/// What a compile is asked for: the model's purpose and its target. A probe is speculative
/// and runs with no effects, so no request grants one any
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CompileRequest {
    purpose: ModelPurpose,
    target: CompileTarget,
}

impl CompileRequest {
    /// A probe on `platform`, granted no effect
    pub const fn probe(platform: ProbePlatform) -> Self {
        Self {
            purpose: ModelPurpose::Probe,
            target: match platform {
                ProbePlatform::Cpu => CompileTarget::Cpu(EffectGrant::Denied),
                ProbePlatform::Gpu => CompileTarget::Gpu,
            },
        }
    }

    /// A verdict model for `target`
    pub const fn verdict(target: CompileTarget) -> Self {
        Self {
            purpose: ModelPurpose::VerdictReady,
            target,
        }
    }

    /// What the model is for
    pub const fn purpose(self) -> ModelPurpose {
        self.purpose
    }

    /// Where the model runs, which decides the effects it may perform
    pub const fn target(self) -> CompileTarget {
        self.target
    }
}

/// Which of TLC's check sets a check is in, which decides where the search evaluates it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckKind {
    /// A cfg INVARIANT, or a `[]P` of a PROPERTY TLC promotes to one, on every state it checks
    Invariant,
    /// A state-level PROPERTY conjunct, on each initial state
    Init,
    /// A `[][A]_v` PROPERTY conjunct, on every transition
    Action,
    /// A temporal PROPERTY conjunct, over the state graph
    Temporal,
}

/// Where an active check comes from in the cfg
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CheckSource {
    /// The cfg's INVARIANT or PROPERTY name
    pub property: String,
    /// The check's name as TLC reports it
    pub name: String,
}

/// A binding of a captured scope that holds no value a compiler may read: the interpreter
/// evaluates it where the check reads it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeferredBinding {
    /// An operator argument not yet evaluated
    Argument,
    /// An operator passed as an argument
    Operator,
    /// A LET definition
    Definition,
}

/// One slot of a captured scope
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapturedBinding {
    /// A value startup computed, or why it has no canonical form
    Value(Result<CanonValue, AdmissionError>),
    /// A binding that is no value
    Deferred(DeferredBinding),
}

/// The lexical scope a check or an action was resolved in: its frames innermost first, each
/// slot where a local's depth and index address it
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CapturedScope {
    /// Each frame's bindings by slot index, the innermost frame first
    pub frames: Vec<Vec<CapturedBinding>>,
}

/// One check startup made active: where it comes from, its resolved expression, and the scope
/// it was resolved in
#[derive(Clone, Debug)]
pub struct ActiveCheck<'s> {
    /// The config entry or definition the check comes from, as reports name it
    pub source: CheckSource,
    /// The check's resolved expression
    pub expr: &'s Expr,
    /// The scope the expression was resolved in
    pub scope: CapturedScope,
}

/// The checks startup made active, each set in TLC's order (`SpecProcessor.processConfigProps`):
/// a check's place in its set is its order
#[derive(Clone, Debug, Default)]
pub struct ActiveChecks<'s> {
    /// State predicates checked on every state found, kept or discarded
    pub invariants: Vec<ActiveCheck<'s>>,
    /// PROPERTY conjuncts TLC checks on the initial states alone
    pub init: Vec<ActiveCheck<'s>>,
    /// PROPERTY conjuncts TLC checks on every step, as action properties
    pub action: Vec<ActiveCheck<'s>>,
    /// PROPERTY conjuncts the liveness pass checks
    pub temporal: Vec<ActiveCheck<'s>>,
}

impl<'s> ActiveChecks<'s> {
    /// The checks of the set `kind`
    pub fn of(&self, kind: CheckKind) -> &[ActiveCheck<'s>] {
        match kind {
            CheckKind::Invariant => &self.invariants,
            CheckKind::Init => &self.init,
            CheckKind::Action => &self.action,
            CheckKind::Temporal => &self.temporal,
        }
    }

    /// Every check with its set, the sets in the order above
    pub fn all(&self) -> impl Iterator<Item = (CheckKind, &ActiveCheck<'s>)> {
        [
            CheckKind::Invariant,
            CheckKind::Init,
            CheckKind::Action,
            CheckKind::Temporal,
        ]
        .into_iter()
        .flat_map(move |k| self.of(k).iter().map(move |c| (k, c)))
    }
}

/// The arguments a trace lists with an action's name
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActionArgs {
    /// None: the action is no operator applied to constant arguments
    None,
    /// The constant arguments, or why each has no canonical form
    Values(Vec<Result<CanonValue, AdmissionError>>),
    /// An operator argument, by the name TLC prints
    Operator(String),
}

/// One action of Next as startup split it (`Tool.getActions`): its label, its place in the
/// split, and its predicate with the scope it was resolved in
#[derive(Clone, Debug)]
pub struct StartupAction<'s> {
    /// The operator's name
    pub name: String,
    /// The arguments a trace lists with the name
    pub args: ActionArgs,
    /// The action's index in the ordered split
    pub split: u64,
    /// The action's predicate over the current and next state
    pub expr: &'s Expr,
    /// The scope the predicate was resolved in
    pub scope: CapturedScope,
}
