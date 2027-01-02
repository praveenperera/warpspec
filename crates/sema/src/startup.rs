//! The typed startup handoff shared between the reference machine (`warpspec-interp`) and the
//! compiler (`warpspec-gen`): resolved HIR, check plan, TLC's string/model-value order,
//! canonical startup values, checker options, and startup output, with no host handle,
//! interner, evaluation cache, or TLC object-model type

use std::collections::HashMap;
use std::fmt;
use std::ops::Deref;

use warpspec_abi::wire::claim::{ArtifactId, StartupId};
use warpspec_value::canon::{AdmissionError, CanonValue, Tree};

use crate::hir::{ConstId, Expr, ExprId, LetGroup};
use crate::plan::{CheckPlan, ResolvedProgram};
use crate::run_settings::RunSettings;
use crate::symmetry::SymmetryGroup;

/// A register's key as it crosses from startup to a worker or compiler, its name apart from
/// any interner
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StartupRegister {
    Index(i64),
    Named(String),
}

/// One register and the result of admitting its startup value
pub type RegisterEntry = (StartupRegister, Result<CanonValue, AdmissionError>);

/// A read-only register file. A search takes its own entries for finalization without
/// draining the startup that the compiler borrowed
pub struct StartupRegisters(Box<[RegisterEntry]>);

impl FromIterator<RegisterEntry> for StartupRegisters {
    fn from_iter<T: IntoIterator<Item = RegisterEntry>>(entries: T) -> Self {
        Self(entries.into_iter().collect())
    }
}

impl Deref for StartupRegisters {
    type Target = [RegisterEntry];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<'a> IntoIterator for &'a StartupRegisters {
    type Item = RegisterEntry;
    type IntoIter = std::iter::Cloned<std::slice::Iter<'a, RegisterEntry>>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter().cloned()
    }
}

/// Storage facts from a configured value slot, never from an operator memo
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstantForm {
    /// A Boolean, integer, string or model value
    Scalar,
    /// A listed set of scalars, not an interval or a lazy set, with no repeated entry
    ScalarSet,
    /// Every set in the value, at any depth, is listed with no repeated entry
    Listed,
    /// No evidence about the form of the value or its parts
    Unknown,
}

/// Configured values and their forms before canonicalization, in constant slot order
pub struct StartupConstants {
    values: Vec<Result<CanonValue, AdmissionError>>,
    forms: Vec<ConstantForm>,
}

impl StartupConstants {
    /// The original form, unknown for missing or unadmitted constants
    pub fn form(&self, id: ConstId) -> ConstantForm {
        self.forms
            .get(id.index())
            .copied()
            .unwrap_or(ConstantForm::Unknown)
    }
}

impl FromIterator<Result<(CanonValue, ConstantForm), AdmissionError>> for StartupConstants {
    fn from_iter<T: IntoIterator<Item = Result<(CanonValue, ConstantForm), AdmissionError>>>(
        entries: T,
    ) -> Self {
        let (values, forms) = entries
            .into_iter()
            .map(|entry| match entry {
                Ok((value, form)) => (Ok(value), form),
                Err(error) => (Err(error), ConstantForm::Unknown),
            })
            .unzip();
        Self { values, forms }
    }
}

impl Deref for StartupConstants {
    type Target = [Result<CanonValue, AdmissionError>];

    fn deref(&self) -> &Self::Target {
        &self.values
    }
}

impl<'a> IntoIterator for &'a StartupConstants {
    type Item = &'a Result<CanonValue, AdmissionError>;
    type IntoIter = std::slice::Iter<'a, Result<CanonValue, AdmissionError>>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Startup's constant values, operator memos, recursive domains and registers projected once
/// into a single [`Tree`] ranked in TLC's intern order
pub struct CanonStartup {
    /// Store owning every canonical value in this startup, seeded with TLC's intern order
    pub tree: Tree,
    /// Configured constant values, indexed by [`crate::hir::ConstId`]
    pub cfg: StartupConstants,
    /// Memoized constant-level operator values, indexed by [`crate::hir::OpId`]
    pub memos: Vec<Option<Result<CanonValue, AdmissionError>>>,
    /// Memoized recursive function domains, indexed by [`crate::hir::OpId`]
    pub rec_doms: Vec<Option<Vec<Result<CanonValue, AdmissionError>>>>,
    /// Registers left set by startup, in deterministic key order
    pub registers: StartupRegisters,
    /// Whether startup printed, held a write, left a register set, changed the world, loaded
    /// IOUtils' environment or drew a random value, which a fresh evaluator cannot repeat
    /// silently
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

#[cfg(kani)]
use warpspec_value::integer_diagnostic as format;
use warpspec_value::{
    Fault,
    integer::{self, Division},
};

/// Integer semantics selected before reading the configuration or any module
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum IntegerPolicy {
    /// Mathematical integers within the implementation's signed 64-bit range
    #[default]
    Math,
    /// TLC's signed 32-bit integers and catchable module errors
    Tlc32,
}

impl IntegerPolicy {
    /// Select the policy for a command with an optional TLC compatibility switch
    pub fn from_tlc_flag(enabled: bool) -> Self {
        if enabled { Self::Tlc32 } else { Self::Math }
    }

    /// Range accepted by the configuration parser
    pub fn range(self) -> std::ops::RangeInclusive<i64> {
        match self {
            Self::Math => i64::MIN..=i64::MAX,
            Self::Tlc32 => i64::from(i32::MIN)..=i64::from(i32::MAX),
        }
    }

    /// Check a computed result before it becomes a model value
    pub fn checked(self, n: Option<i64>, operation: impl FnOnce() -> String) -> Result<i64, Fault> {
        match (self, n) {
            (Self::Math, Some(n)) => Ok(n),
            (Self::Math, None) => Err(Fault::unsupported(format!(
                "integer outside signed 64-bit range computing {}",
                operation()
            ))),
            (Self::Tlc32, Some(n)) if i32::try_from(n).is_ok() => Ok(n),
            (Self::Tlc32, _) => Err(Fault::integer_overflow(&operation())),
        }
    }

    /// Checked addition
    pub fn add(self, x: i64, y: i64) -> Result<i64, Fault> {
        self.checked(x.checked_add(y), || format!("{x}+{y}"))
    }
    /// Checked subtraction
    pub fn subtract(self, x: i64, y: i64) -> Result<i64, Fault> {
        self.checked(x.checked_sub(y), || format!("{x}-{y}"))
    }
    /// Checked multiplication
    pub fn multiply(self, x: i64, y: i64) -> Result<i64, Fault> {
        self.checked(x.checked_mul(y), || format!("{x}*{y}"))
    }
    /// Checked unary negation
    pub fn negate(self, x: i64) -> Result<i64, Fault> {
        self.checked(x.checked_neg(), || format!("-{x}"))
    }

    fn finish(self, result: Result<i64, Fault>, op: impl FnOnce() -> String) -> Result<i64, Fault> {
        match result {
            Ok(n) => self.checked(Some(n), op),
            Err(Fault::Overflow(_)) => self.checked(None, op),
            Err(f) => Err(f),
        }
    }

    /// Checked floor quotient or positive-divisor remainder
    pub fn divide(self, div: Division, x: i64, y: i64) -> Result<i64, Fault> {
        self.finish(div.eval(x, y), || format!(r"{x} \div {y}"))
    }

    /// Checked exponentiation
    pub fn power(self, x: i64, y: i64) -> Result<i64, Fault> {
        self.finish(integer::power(x, y), || format!("{x}^{y}"))
    }
}

/// Which states the search can expand after checking their invariants
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExpansionPolicy {
    /// The first violation ends the search before the state can be expanded
    StopOnViolation,
    /// A kept state may be expanded even if it violates an invariant
    Continue,
}

/// Whether state admission fingerprints a key. A VIEW can still hide parts of the state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StateAdmission {
    Fingerprint,
    RandomWalk,
}

/// The checker options the run was loaded with, as TLC's command line gives them
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerOptions {
    pub admission: StateAdmission,
    /// Whether a false invariant prevents expansion of a kept state
    pub expansion: ExpansionPolicy,
    /// Arithmetic and literal semantics for the entire check
    pub integers: IntegerPolicy,
    /// How Next enters predicates after every variable is assigned
    pub after_assigned: crate::evaluation::AfterAssigned,
    /// What the spec can read of them, with whether the check reports deadlocks
    pub run: RunSettings,
    /// TLC's `-maxSetSize`
    pub max_set_size: u64,
}

/// One immutable projection of a single startup. Only a shared view is exposed: even the
/// owner of the input cannot replace a field, change the request or splice two runs together
pub struct CompilerInput<'s>(CompilerView<'s>);

impl<'s> Deref for CompilerInput<'s> {
    type Target = CompilerView<'s>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// The producer of compiler inputs, implemented by the interpreter's frozen snapshot
///
/// # Safety
/// Generated code relies on the correspondence between HIR slots, canonical values and
/// the check and action scopes. All fields must come from the same completed startup,
/// with one stable, unique output object per run, and the request must be passed unchanged
pub unsafe trait StartupSource {
    /// Why the startup cannot be projected
    type Decline;

    /// Project this snapshot without evaluating the spec
    fn project(&self, request: CompileRequest) -> Result<CompilerView<'_>, Self::Decline>;
}

impl<'s> CompilerInput<'s> {
    /// Seal a projection directly from its source, without accepting caller-supplied fields
    pub fn project<S: StartupSource>(
        source: &'s S,
        request: CompileRequest,
    ) -> Result<Self, S::Decline> {
        source.project(request).map(Self)
    }

    /// Whether this projection belongs to the startup that owns `output`, not merely one
    /// that happened to print the same lines
    pub fn belongs_to(&self, output: &StartupOutput) -> bool {
        std::ptr::eq(self.output, output)
    }

    /// Names of the active state and action constraints in the order they are asked, `None`
    /// for one that tracks a `_POSSIBLE` predicate
    pub fn constraint_names(&self) -> (Vec<Option<&str>>, Vec<Option<&str>>) {
        let names = |cs: &[ActiveConstraint<'s>]| {
            cs.iter()
                .map(|c| match c.asks {
                    ConstraintUse::Prunes => Some(c.name),
                    ConstraintUse::Counts { .. } | ConstraintUse::Tracks => None,
                })
                .collect()
        };
        (
            names(&self.checks.constraints),
            names(&self.checks.action_constraints),
        )
    }
}

/// A definition as a message names it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Definition {
    /// Its name, with the instances it is reached through
    pub name: String,
    /// `FILE:LINE:COLUMN`, none where the spec's own files do not write it
    pub place: Option<String>,
}

impl fmt::Display for Definition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.place {
            Some(place) => write!(f, "{} ({place})", self.name),
            None => f.write_str(&self.name),
        }
    }
}

/// Names a spec's definitions
pub trait Definitions: Sync {
    /// The definition whose body is `body`, global or in a LET
    fn definition(&self, body: ExprId) -> Option<Definition>;
}

/// What a compiler reads of a run's startup. A view alone is not a compiler input
pub struct CompilerView<'s> {
    /// JVM properties in effect for this check.
    pub jvm: &'s crate::JvmProperties,
    /// Identity shared by projections of this exact snapshot
    pub identity: &'s StartupIdentity,
    /// The resolved spec
    pub program: &'s ResolvedProgram,
    /// The cfg resolved against that spec
    pub plan: &'s CheckPlan,
    /// Every string startup left interned, in TLC's order
    pub names: &'s [String],
    /// The model values startup made, in the order it made them, after the cfg's own
    pub made_models: &'s [String],
    /// Canonical startup constants, memos, recursive domains and registers
    pub startup: CanonStartup,
    /// The options in effect during startup
    pub config: &'s CheckerOptions,
    /// What the run printed and noted before search
    pub output: &'s StartupOutput,
    /// The checks startup made active, each set in TLC's order
    pub checks: ActiveChecks<'s>,
    /// Next's actions as startup split them, in TLC's order
    pub actions: Vec<StartupAction<'s>>,
    /// LET groups indexed by the first definition's body id, for resolving captured definitions
    pub let_groups: HashMap<ExprId, &'s LetGroup>,
    /// What a message calls each definition
    pub definitions: &'s dyn Definitions,
    /// The evaluated symmetry group, decomposed into independent direct-product factors
    pub symmetry: SymmetryGroup<CanonValue>,
    /// The properties checked under symmetry, when both symmetry and liveness are active
    pub under_symmetry: Option<&'s UnderSymmetry>,
    /// The prepared temporal checks, absent only when startup prepared none
    pub temporal: Option<TemporalPlan<'s>>,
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
    /// A LET definition, identified by its body expression id
    Definition(ExprId),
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

/// One constraint startup left as a definition. TLC drops one its startup replaced with TRUE
#[derive(Clone, Copy, Debug)]
pub struct ActiveConstraint<'s> {
    /// The cfg's name for it or for the `_POSSIBLE` predicate it tracks
    pub name: &'s str,
    /// The expression TLC asks
    pub expr: &'s Expr,
    pub asks: ConstraintUse<'s>,
}

/// What TLC asks a constraint for
#[derive(Clone, Copy, Debug)]
pub enum ConstraintUse<'s> {
    /// Whether to keep the state or step
    Prunes,
    /// TLC's `_Possible!_Track` as its module writes it, which keeps every state and step and
    /// counts those where `predicate` held
    Counts {
        /// The predicate's place among the cfg's `_POSSIBLE` names
        place: u32,
        predicate: &'s Expr,
    },
    /// `_Possible!_Track` where the cfg binds a name its module reads to something else
    Tracks,
}

impl<'s> ActiveConstraint<'s> {
    /// The expression of the spec that TLC evaluates, without the counting of what it gives
    pub fn asked(&self) -> &'s Expr {
        match self.asks {
            ConstraintUse::Counts { predicate, .. } => predicate,
            ConstraintUse::Prunes | ConstraintUse::Tracks => self.expr,
        }
    }

    /// The expression that holds on every state or step kept, none where it tells nothing
    pub fn kept_where(&self) -> Option<&'s Expr> {
        match self.asks {
            ConstraintUse::Prunes => Some(self.expr),
            ConstraintUse::Counts { .. } | ConstraintUse::Tracks => None,
        }
    }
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
    /// State constraints asked of every state, the cfg's before those that track `_POSSIBLE`
    pub constraints: Vec<ActiveConstraint<'s>>,
    /// Action constraints asked of every step, in the same order
    pub action_constraints: Vec<ActiveConstraint<'s>>,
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

/// The report's liveness annotation when a SYMMETRY is in force
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnderSymmetry {
    /// Properties that need a tableau, in cfg order
    pub tableau: Vec<String>,
}

/// What a liveness atom evaluates, with its original subscript and source-state guard
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TemporalTest<X> {
    /// A state predicate
    Pred(X),
    /// ENABLED of the non-stuttering action
    Enabled { act: X, sub: X },
    /// A non-stuttering step, guarded by a state atom where required
    Angle {
        act: X,
        sub: X,
        enabled: Option<usize>,
    },
    /// An action or stuttering step inside a temporal formula
    Square { act: X, sub: X },
    /// An action a formula gives no subscript, evaluated alone. Only the formulas a violated
    /// lasso evaluates again hold one
    Bare(X),
    /// An action property checked on each generated transition
    Implied { act: X, sub: X },
}

/// One prepared atom in the lexical scope startup captured
#[derive(Debug)]
pub struct TemporalAtom<'s> {
    /// The resolved HIR read by the atom
    pub test: TemporalTest<&'s Expr>,
    /// The bindings of both the body and its subscript
    pub scope: CapturedScope,
    /// The name used for diagnostics
    pub label: &'s str,
}

/// A scheduled action check, preserving the short circuit of weak fairness
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionCheck {
    /// Check a state predicate on the source
    State(usize),
    /// Check a predicate on the step
    Step(usize),
    /// Check the step only if its source enables it
    Wf { enabled: usize, step: usize },
}

/// One fairness condition and the two atoms it reads
#[derive(Debug, PartialEq, Eq)]
pub struct Fairness {
    /// Strong fairness rather than weak fairness
    pub strong: bool,
    /// State atom for ENABLED
    pub enabled: usize,
    /// Non-stuttering action atom
    pub step: usize,
}

/// A short-circuit compound over two state literals, left first
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Compound {
    /// Conjunction rather than disjunction
    pub and: bool,
    /// State atom index shifted left once, with polarity in the low bit
    pub parts: [u32; 2],
}

/// One of TLC's ordered solutions, as the compiled pipeline evaluates it
#[derive(Debug, PartialEq, Eq)]
pub struct TemporalSolution {
    /// Packed action atoms (step in the low bit)
    pub action: Vec<u32>,
    /// The guarded evaluation order
    pub action_checks: Vec<ActionCheck>,
    /// State atoms checked on expansion
    pub state: Vec<u32>,
    /// Number of initial nodes at the front of the node list
    pub init_nodes: usize,
    /// Ordered state literals per node (polarity in the low bit)
    pub nodes: Vec<Vec<u32>>,
    /// The particles of TLC's tableau graph in its order, which decide the states it expands
    /// again
    pub particles: Vec<TemporalParticle>,
    /// Number of initial particles at the front of the list
    pub init_particles: usize,
    /// Whether reaching an accepting particle violates a check
    pub safety: bool,
}

/// One particle of TLC's tableau graph
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemporalParticle {
    /// Ordered state literals (polarity in the low bit)
    pub literals: Vec<u32>,
    /// Whether a constant FALSE follows the literals, so no state is consistent with it
    pub blocked: bool,
    /// The particles it may step to, in TLC's order
    pub next: Vec<u32>,
    /// Whether it accepts every behavior from here on
    pub accepting: bool,
}

/// A formula over the atom numbering of its check or replay
#[derive(Debug, PartialEq, Eq)]
pub enum TemporalFormula {
    /// A folded Boolean
    Bool(bool),
    /// State atom and polarity
    State(usize, bool),
    /// Step atom and polarity
    Step(usize, bool),
    /// Conjunction in evaluation order
    And(Vec<Self>),
    /// Disjunction in evaluation order
    Or(Vec<Self>),
    /// Always
    Always(Box<Self>),
    /// Eventually
    Eventually(Box<Self>),
}

/// One node of the accepting automaton
#[derive(Debug, PartialEq, Eq)]
pub struct TemporalNode {
    /// Whether a behavior can start here
    pub init: bool,
    /// Atom indices with step and polarity in the low two bits
    pub lits: Vec<u32>,
    /// Successor node indices
    pub succ: Vec<usize>,
}

/// A prepared check of one disjunct of a negated property
#[derive(Debug, PartialEq, Eq)]
pub struct TemporalCheck {
    /// The cfg property
    pub property: String,
    /// Formula over the prepared atoms
    pub formula: TemporalFormula,
    /// Whether TLC checks this directly on graph nodes
    pub tableau_free: bool,
    /// State atoms checked when a node is reached
    pub tableau_atoms: Vec<usize>,
    /// State atoms checked on expansion
    pub source_atoms: Vec<usize>,
    /// Step atoms used by this check
    pub step_atoms: Vec<usize>,
    /// Automaton in traversal order
    pub nodes: Vec<TemporalNode>,
    /// Node sets an accepting run must visit infinitely often
    pub accept: Vec<Vec<usize>>,
    /// Accepting sink for a safety-temporal check
    pub safety_sink: Option<usize>,
}

/// Startup's complete temporal evaluation order, shared by all projections
#[derive(Debug, PartialEq, Eq)]
pub struct TemporalSchedule {
    /// Every step atom the search records
    pub used_step: Vec<usize>,
    /// Fairness constraints of the specification
    pub fair: Vec<Fairness>,
    /// Checks in failure order
    pub checks: Vec<TemporalCheck>,
    /// Properties with tableaux in cfg order
    pub tableau_props: Vec<String>,
    /// State atoms tested on initial and newly kept states
    pub tableau_atoms: Vec<usize>,
    /// State atoms tested on expansion
    pub source_atoms: Vec<usize>,
    /// TLC's evaluation schedule
    pub solutions: Vec<TemporalSolution>,
    /// Numbered registers the search uses only as counters, whose bumps give one value in
    /// every order
    pub counters: Vec<i64>,
    /// State atom number of the first compound
    pub first_compound: usize,
    /// Compound predicates in dependency order
    pub compounds: Vec<Compound>,
}

impl TemporalSchedule {
    /// Whether the PROPERTIES simplified to TRUE, which leaves no check, solution or fairness
    /// for a search to record a graph for
    pub fn is_vacuous(&self) -> bool {
        self.checks.is_empty() && self.solutions.is_empty() && self.fair.is_empty()
    }
}

/// Original atoms and formulas for effectful trace recovery, before renumbering
#[derive(Debug)]
pub struct TemporalReplay<'s> {
    /// Original state atoms
    pub state: Vec<TemporalAtom<'s>>,
    /// Original step atoms
    pub step: Vec<TemporalAtom<'s>>,
    /// Formulas in evaluation order
    pub formulas: &'s [TemporalFormula],
}

/// The prepared temporal checks and the exact atom numbering their schedule uses
#[derive(Debug)]
pub struct TemporalPlan<'s> {
    /// State atoms in schedule order
    pub state: Vec<TemporalAtom<'s>>,
    /// Step atoms in schedule order, with guards in the state numbering above
    pub step: Vec<TemporalAtom<'s>>,
    /// The order and guards decided at startup
    pub schedule: &'s TemporalSchedule,
    /// Original formulas and atoms where startup enabled effectful replay
    pub replay: Option<TemporalReplay<'s>>,
}

/// Provenance of all projections of one immutable startup
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartupIdentity {
    /// Unique to the frozen snapshot, independent of the target
    pub id: StartupId,
    /// Root module name from the loader
    pub name: String,
}

/// A compiled model supplies the decoder for its own states
pub trait PackedModel {
    /// Names outside startup, including the installed runner arena.
    fn made_strings(&self) -> warpspec_value::canon::MadeStrings;
    /// Frozen startup that lowering consumed
    fn startup(&self) -> &StartupIdentity;
    /// Purpose and target of the projection
    fn projection(&self) -> CompileRequest;
    /// Identity of the optimized module and verified decoder
    fn artifact_id(&self) -> ArtifactId;
    /// Whether every occurrence names a slot and cursor of this model
    fn matches_slots(&self, claim: &warpspec_abi::wire::claim::ExitClaim) -> bool;
    /// State width in words
    fn words(&self) -> u64;
    /// Read one state in the projection's canonical tree
    fn decode(&self, tree: &Tree, state: &[u64]) -> Result<Vec<CanonValue>, String>;
}

#[cfg(kani)]
#[path = "../proofs/integer.rs"]
mod kani_integer;
