//! Partial-evaluation specializer from `CompilerInput` to the region-based [`CoreProgram`]
//!
//! The specializer walks the resolved program once per part of the check (Init, Next, each
//! invariant, the VIEW, each atom the PROPERTIES read) over values that are either known at compile time
//! ([`CoreVal::Static`], computed by `warpspec_value::canon::ops`, the one implementation of
//! TLC's value operations) or only at run time ([`CoreVal::Dynamic`], a temporary). It writes
//! regions through [`CoreBuilder`]:
//!
//! - every TLC runtime error the walk can reach is an explicit [`Stmt::Check`] at the point
//!   TLC raises it, or a raise that ends its region, never folded away or reordered;
//! - every effect (`Print`, `PrintT`, `TLCSet`, `TLCGet`) is an explicit statement in
//!   evaluation order, tagged with its phase and numbered by the builder;
//! - every disjunction and existential of an action is an [`Action::Choose`] (or an
//!   [`Action::ForEach`] over sets known only at run time) in TLC's order, in Init as in Next,
//!   and every generated successor an [`Action::Generate`] judged by the constraints in order.
//!
//! Actions are walked in continuation-passing style (`action`): the conjuncts after a branch
//! point are specialized inside each branch, so which primed variables a path has assigned is
//! known statically and a path ends exactly where its region says. Value expressions (`value`)
//! never branch actions: a condition known only at run time evaluates each arm as a block of
//! its own, joined by the one temporary its [`Stmt::If`] defines, and a walk that certainly
//! fails hands back the regions that raise (`Fails`) instead of a value.
//!
//! Whatever the walk cannot compile exactly is a [`DeclineReason`] for the whole check, which
//! `warpspec-interp` then runs: a value whose TLC behavior depends on its Java form, an
//! argument or LET definition with effects, recursion with no static bound, a choice TLC makes
//! by an option `CompilerInput` does not carry, or a construct this pass does not lower. On a
//! path a run takes only where a condition known at run time holds, it is a trap instead: that
//! path stops the run without an answer and the rest of the check compiles
//!
//! The walk knows of the state only what the layout says it stores ([`stored`])

mod action;
mod apply;
mod bags;
mod builtin;
mod entries;
mod env;
mod folds;
mod guard;
mod kinds;
mod lexical;
mod sets;
pub(crate) mod sorts;
mod steps;
mod stored;
mod value;
mod varying;

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use warpspec_abi::{FaultCause, FaultKind, FaultStage};
use warpspec_lir::budget::NodeBudget;
use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{Expr, ExprId, ExprKind, VarId};
use warpspec_sema::startup::{
    ActiveCheck, CompilerInput, StartupRegister, TemporalAtom, TemporalTest,
};
use warpspec_value::ResourceStop;
use warpspec_value::canon::{
    AdmissionError, CanonValue, Decline, Node, OpError, OpErrorClass, Read, Reader, Tree,
};

use super::analysis::{
    self, Capture, FrozenVars, ProgramFacts, Scoped, SearchPlan, ShapeId, Shapes, kept_domain,
};
use super::control::{self, ControlledError, Polling};
use super::core_ir::{
    Action, AtomEval, AtomSource, Block, CoreBuilder, CoreParts, CoreProgram, Domain, EffectPhase,
    End, Generated, Invariant, IterPlan, Judge, LiveProgram, LoopPlan, Mark, SiteCause, Slot,
    StateAtom, StateValue, StepAtom, Stmt, TempId, action_raises, needs_runtime,
};
use super::schema::Layout;
use super::types::{
    CoreVal, DeclineReason, EffectGrant, FaultSiteId, LayoutPlan, LowerError, Sort, TrapReason,
};

pub use env::Env;
pub(crate) use stored::{Registers, Stored};
use varying::ModelTypes;

/// How deep the specializer unfolds operator calls before it declines: recursion whose depth
/// static arguments do not bound is no loop this pass can lower
const MAX_UNFOLD: u32 = 256;

/// How many members a set known at compile time may have for the specializer to list
const MAX_UNROLL: usize = 4096;

/// How many contexts a quantifier over sets known at compile time may have to be unrolled, which
/// lets each member simplify its own copy: from the most, which runs fastest, to the fewest, for
/// a program too large otherwise
pub(super) const UNROLLS: [usize; 4] = [MAX_UNROLL, 16, 2, 1];

#[derive(Clone, Copy, PartialEq, Eq)]
enum InitExpansion {
    UnrollOnly,
    Standard,
    /// Expansion ran out inside a binding the continuation may only store
    CanShare,
    ShareStored,
}

/// All Init loop trials share one allowance, including abandoned and nested walks
#[derive(Default)]
struct InitTrials {
    work: NodeBudget,
    active: bool,
}

/// Expand Init with its own unroll limit before trying smaller search expansions.
pub(super) fn unrolled<'i, 's, T>(
    layout: Rc<Layout<'i, 's>>,
    control: Polling<'_>,
    limits: impl IntoIterator<Item = usize>,
    mut finish: impl FnMut(Specialized<'i, 's>) -> Result<T, ControlledError>,
    fits: impl Fn(&T) -> bool,
    under: impl Fn(&T, &T) -> bool,
) -> Result<T, ControlledError> {
    let mut least: Option<T> = None;
    let mut large = None;
    let mut used = usize::MAX;
    let facts = layout.program();
    let mut expansion = if std::iter::once(facts.search.init)
        .chain(layout.input().checks.constraints.iter().map(|c| c.expr))
        .any(|e| facts.effects.at(e.id()).any())
    {
        InitExpansion::UnrollOnly
    } else {
        InitExpansion::Standard
    };
    let mut init_unroll = MAX_UNROLL;
    let mut smaller_init_limits = UNROLLS.into_iter().skip(1);
    for unroll in limits {
        // a program with nothing more to loop over is as large as it was
        if used <= unroll {
            continue;
        }
        let (s, init) = loop {
            match initialize(&layout, &mut expansion, control, init_unroll) {
                Ok(initialized) => break initialized,
                Err(
                    e @ ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_))),
                ) => {
                    let Some(smaller) = smaller_init_limits.next() else {
                        return Err(e);
                    };
                    init_unroll = smaller;
                }
                Err(e) => return Err(e),
            }
        };
        let attempt = specialize_search(layout.clone(), s, init, unroll).and_then(|made| {
            // Even if lowering overflows, a higher limit would emit the same code.
            used = made.unrolled;
            finish(made)
        });
        match attempt {
            Ok(made) => {
                if fits(&made) {
                    return Ok(made);
                }
                if least.as_ref().is_none_or(|least| under(&made, least)) {
                    least = Some(made);
                }
            }
            Err(ControlledError::Lower(LowerError::Declined(
                why @ DeclineReason::Expansion(_),
            ))) => {
                large.get_or_insert(why);
            }
            // a program that needs a set's members apart is as large as it was
            Err(ControlledError::Lower(LowerError::Declined(_)))
                if least.is_some() || large.is_some() => {}
            Err(e) => return Err(e),
        }
    }
    match (least, large) {
        (Some(made), _) => Ok(made),
        (None, Some(why)) => Err(why.into()),
        (None, None) => Err(LowerError::Internal("no limit on unrolling was tried".into()).into()),
    }
}

/// A check specialized for its layout: the region program and the layout it was written for,
/// which only [`specialize`] pairs and [`verify_core`](super::core_ir::verify_core) checks
pub struct Specialized<'i, 's> {
    budget: NodeBudget,
    layout: Rc<Layout<'i, 's>>,
    program: CoreProgram,
    stored: Stored<'i>,
    unrolled: usize,
}

impl<'i, 's> Specialized<'i, 's> {
    /// The layout the program was specialized for
    pub fn layout(&self) -> &Layout<'i, 's> {
        &self.layout
    }

    /// The region program
    pub fn program(&self) -> &CoreProgram {
        &self.program
    }

    /// The layout and the program, with what its stored forms prove, for the verifier
    pub(crate) fn into_parts(self) -> (Rc<Layout<'i, 's>>, CoreProgram, NodeBudget, Stored<'i>) {
        (self.layout, self.program, self.budget, self.stored)
    }
}

/// Specializes the check `layout` was laid out for into a region program, or declines it
///
/// The layout gives the sort of each state variable, which a read of it carries. The program
/// still has to pass [`verify_core`](super::core_ir::verify_core) before lowering
pub fn specialize<'i, 's>(layout: Layout<'i, 's>) -> Result<Specialized<'i, 's>, LowerError> {
    let state = super::control::PollState::default();
    let control = Polling::new(&super::control::Unbounded, &state);
    unrolled(
        Rc::new(layout),
        control,
        UNROLLS,
        Ok,
        |_| true,
        |_, _| false,
    )
    .map_err(ControlledError::unbounded)
}

/// Init under `layout`, unless no state gives a variable a value
fn initialize<'a>(
    layout: &'a Layout<'_, '_>,
    expansion: &mut InitExpansion,
    control: Polling<'a>,
    unroll: usize,
) -> Result<(Spec<'a>, Action), ControlledError> {
    let made = expand_init(layout, expansion, control, unroll);
    let Some(no_state) = layout.no_state() else {
        return made;
    };
    Err(match made {
        Ok((_, init)) if super::core_ir::init_only_fails(&init, control)? => {
            DeclineReason::InitialEvaluation.into()
        }
        Err(e @ ControlledError::Halted(_)) => e,
        Ok(_) | Err(ControlledError::Lower(_)) => no_state.into(),
    })
}

fn expand_init<'a>(
    layout: &'a Layout<'_, '_>,
    expansion: &mut InitExpansion,
    control: Polling<'a>,
    unroll: usize,
) -> Result<(Spec<'a>, Action), ControlledError> {
    let input = layout.input();
    let plan = layout.plan();
    let vars = input.program.vars.len();
    if plan.schema.vars.len() != vars {
        return Err(DeclineReason::LayoutLimit {
            var: None,
            why: format!(
                "the layout places {} variables, the program declares {vars}",
                plan.schema.vars.len()
            ),
        }
        .into());
    }
    let facts = layout.program();
    let init = facts.search.init;
    loop {
        control.check()?;
        let mut s = Spec::new(facts, plan, *expansion, control);
        s.unroll = unroll;
        match s.init(init) {
            Ok(action) => return Ok((s, action)),
            Err(ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_))))
                if s.init_expansion == InitExpansion::CanShare =>
            {
                *expansion = InitExpansion::ShareStored;
            }
            Err(e @ ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_)))) => {
                if *expansion != InitExpansion::UnrollOnly
                    && input.checks.constraints.is_empty()
                    && input.startup.registers.is_empty()
                {
                    let mut compact = Spec::new(facts, plan, InitExpansion::ShareStored, control);
                    compact.unroll = unroll;
                    match compact.product(init) {
                        Ok(Some(action)) => return Ok((compact, action)),
                        Err(Halt::Halted(h)) => return Err(h.into()),
                        Ok(None) | Err(_) => {}
                    }
                }
                return Err(e);
            }
            Err(e) => return Err(e),
        }
    }
}

fn specialize_search<'i, 's>(
    layout: Rc<Layout<'i, 's>>,
    mut s: Spec<'_>,
    init: Action,
    unroll: usize,
) -> Result<Specialized<'i, 's>, ControlledError> {
    let input = layout.input();
    let plan = layout.plan();
    let vars = input.program.vars.len();
    let search = &s.facts.search;
    s.unroll = unroll;
    s.unrolled = 0;
    s.freeze(&init)?;
    // with no possible projected key, Init can only prune every row or stop
    let can_expand = input.plan.view.is_none() || plan.view.is_some();
    s.fold_spent = 0;
    let next = s.next(search, can_expand)?;
    s.fold_spent = 0;
    let invariants = s.invariants(search)?;
    let view = if !can_expand && super::core_ir::all_pruned(&init, s.control)? {
        None
    } else {
        s.view()?
    };
    s.fold_spent = 0;
    let live = s.live(search)?;
    let init_reads = s.init_reads;
    let budget = s.budget;
    let unrolled = s.unrolled;
    let (builder, stored) = s.into_stored(&input.startup.tree);
    let program = builder.finish(CoreParts {
        vars,
        init,
        next,
        invariants,
        view,
        live,
    });
    // an otherwise valid guard may have a continuation that needs ordinary
    // enumeration. Decline it before handing the program to the verifier
    super::core_ir::emission::check_guards(&program).map_err(DeclineReason::from)?;
    // a run replays Init's effects, and recovering a trace replays them again from the
    // registers startup left, which an Init that reads one would see differently
    if init_reads && needs_runtime(&program) {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "an Init that reads a register, with effects the run replays".into(),
        }
        .into());
    }
    Ok(Specialized {
        budget,
        layout,
        program,
        stored,
        unrolled,
    })
}

/// The regions a walk that certainly fails ends with: a raise, or a choice known only at run
/// time between two such regions. Nothing here yields a value, which [`Halt`] relies on
#[derive(Clone, Debug)]
pub(crate) enum Fails {
    Raise(FaultSiteId),
    If {
        cond: CoreVal,
        then: Box<Failing>,
        els: Box<Failing>,
    },
}

/// Statements, then the regions that end them by failing
#[derive(Clone, Debug)]
pub(crate) struct Failing {
    pub stmts: Vec<Stmt>,
    pub fails: Fails,
}

impl Fails {
    /// The end of a value block
    pub fn end(self) -> End {
        match self {
            Fails::Raise(s) => End::Raise(s),
            Fails::If { cond, then, els } => End::If {
                cond,
                then: Box::new(then.block()),
                els: Box::new(els.block()),
            },
        }
    }

    /// The end of an action region
    pub fn action(self) -> Action {
        match self {
            Fails::Raise(s) => Action::Raise(s),
            Fails::If { cond, then, els } => Action::If {
                cond,
                then: Box::new(then.action()),
                els: Box::new(els.action()),
            },
        }
    }

    /// The end of a judge
    pub fn judge(self) -> Judge {
        match self {
            Fails::Raise(s) => Judge::Raise(s),
            Fails::If { cond, then, els } => Judge::If {
                cond,
                then: Box::new(then.judge()),
                els: Box::new(els.judge()),
            },
        }
    }
}

impl Failing {
    fn block(self) -> Block {
        Block {
            stmts: self.stmts,
            end: self.fails.end(),
        }
    }

    fn action(self) -> Action {
        prefix(self.stmts, self.fails.action())
    }

    fn judge(self) -> Judge {
        judge_prefix(self.stmts, self.fails.judge())
    }
}

/// `a` after `stmts`
pub(crate) fn prefix(stmts: Vec<Stmt>, a: Action) -> Action {
    if stmts.is_empty() {
        a
    } else {
        Action::Do(stmts, Box::new(a))
    }
}

/// `j` after `stmts`
pub(crate) fn judge_prefix(stmts: Vec<Stmt>, j: Judge) -> Judge {
    if stmts.is_empty() {
        j
    } else {
        Judge::Do(stmts, Box::new(j))
    }
}

/// Why a walk stopped before giving a value
#[derive(Debug)]
pub(crate) enum Halt {
    /// Every path from here fails: the regions that raise, which close the enclosing one
    Fails(Fails),
    /// The compiler does not know TLC's answer from here: a trap on a path a run takes only
    /// under a condition, otherwise the whole check is declined
    Decline(Doubt),
    /// The control stopped the compilation
    Halted(control::Halt),
}

/// Why the compiler does not know TLC's answer past a point
#[derive(Debug)]
pub(crate) struct Doubt {
    /// The reason a trap there gives, none where the decline is about the whole check
    trap: Option<(TrapReason, Option<ExprId>)>,
    reason: DeclineReason,
}

impl Doubt {
    fn failed_guard(trap: TrapReason, label: &str, expr: Option<ExprId>) -> Self {
        let why = label.to_owned();
        let reason = match trap {
            TrapReason::Capacity
            | TrapReason::OutsideUniverse
            | TrapReason::IntervalRoom
            | TrapReason::RecursionDepth => DeclineReason::LayoutLimit { var: None, why },
            TrapReason::MixedKinds | TrapReason::SetOrder => DeclineReason::IdentitySensitive {
                op: None,
                expr,
                why,
            },
            TrapReason::Unsupported | TrapReason::UnsupportedBuiltin | TrapReason::SetCharge => {
                DeclineReason::UnsupportedFeature { why }
            }
        };
        Self {
            trap: Some((trap, expr)),
            reason,
        }
    }

    /// Whether deferring this decision could change which operand error comes first
    fn needs_order(&self) -> bool {
        self.trap
            .is_some_and(|(reason, _)| Self::order_sensitive(reason))
    }

    fn order_sensitive(reason: TrapReason) -> bool {
        matches!(
            reason,
            TrapReason::Unsupported
                | TrapReason::UnsupportedBuiltin
                | TrapReason::SetOrder
                | TrapReason::MixedKinds
        )
    }

    pub fn new(trap: TrapReason, reason: DeclineReason) -> Self {
        Doubt {
            trap: Some((trap, reason.expr())),
            reason,
        }
    }
}

impl From<DeclineReason> for Halt {
    fn from(reason: DeclineReason) -> Self {
        Halt::Decline(Doubt {
            trap: reason.trap_reason().map(|trap| (trap, reason.expr())),
            reason,
        })
    }
}

impl From<control::Halt> for Halt {
    fn from(h: control::Halt) -> Self {
        Halt::Halted(h)
    }
}

type R<T> = Result<T, Halt>;

/// When a conditional operand must have a known evaluation order
#[derive(Clone, Copy, PartialEq, Eq)]
enum OperandOrder {
    OnDemand,
    BeforeCall,
}

/// What a walk evaluates against, which decides what a variable read means
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// Init: an unprimed variable is the one being assigned
    Init,
    /// Next: an unprimed variable is the current state's, a primed one the successor's
    Next,
    /// A search for an ENABLED or fairness witness, with its own primed slots
    Witness,
    /// Inside a prime in a witness, ordinary variables name witness slots
    WitnessPrime,
    /// An invariant over one state
    State,
    /// A VIEW over one state, which under SYMMETRY is the state's least image
    View,
    /// A CONSTRAINT over a complete candidate: an unprimed variable is the candidate's, and
    /// a primed one names nothing, as TLC evaluates it with no next state
    Candidate,
    /// An ACTION_CONSTRAINT over the current state and a complete candidate
    Step,
    /// `e'` inside an action: an unprimed variable is the successor's
    Primed,
    /// An atom over one state the search keeps, or an initial one
    Atom,
    /// An atom over a step between two stored states: an unprimed variable is the first's, a
    /// primed one the second's
    Edge,
    /// `e'` inside an atom over a step: an unprimed variable is the second state's
    Post,
}

impl Mode {
    fn action(self) -> bool {
        matches!(self, Self::Next | Self::Witness)
    }
}

/// Each branch owns its bindings. Clones share only the observations of a
/// binding already made before the branch
#[derive(Clone)]
pub(crate) struct St<'a> {
    mode: Mode,
    primed: Vec<Option<Assignment<'a>>>,
}

#[derive(Clone)]
struct Assignment<'a> {
    value: CoreVal,
    facts: Binding<'a>,
}

#[derive(Clone)]
enum Binding<'a> {
    Stored,
    Witness(Rc<WitnessValue<'a>>),
}

impl<'a> Binding<'a> {
    fn bind(&self, value: CoreVal) -> Assignment<'a> {
        Assignment {
            value,
            facts: self.clone(),
        }
    }
}

/// What an error raised at a point does to the run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Raising {
    /// TLC reports it there
    Own,
    /// FastTool tests temporal atoms without attaching sources to composite values
    Liveness,
    /// Inside a filter's member test or a TLCEval, which turn an `EvalException`, such as a
    /// module's error or a false Assert, into a core evaluation error and pass on an undefined
    /// identifier's
    Demoted,
    /// Inside an operation on a composite set TLC gave a source, which wraps every runtime
    /// exception as a core evaluation error, an undefined identifier's too
    Sourced,
    /// In an entry of a function TLC may leave unbuilt or build later, where the point says
    /// nothing of when, or whether, TLC reports it: the run stops without an answer
    Entry,
    /// In a walk of a set TLC may list in another order, where which member fails first, or
    /// whether TLC reaches one that does, is not known: the run stops without an answer
    Unordered,
    /// In a VIEW, which TLC evaluates to fingerprint a state: a function built there has no
    /// source to wrap with, so an error in an entry keeps its class
    Fingerprint,
    /// TLCEval wraps errors in a VIEW but still forces entries while fingerprinting
    FingerprintDemoted,
}

impl Raising {
    /// Both VIEW contexts use the permuted state and have no runtime arena
    fn is_fingerprint(self) -> bool {
        matches!(self, Self::Fingerprint | Self::FingerprintDemoted)
    }

    /// A composite value wraps errors only when TLC attached a source
    fn source_demoted(self) -> Self {
        match self {
            Self::Own | Self::Demoted => Self::Sourced,
            Self::Liveness
            | Self::Sourced
            | Self::Entry
            | Self::Unordered
            | Self::Fingerprint
            | Self::FingerprintDemoted => self,
        }
    }

    /// TLC's SetPredValue.member and EvaluatingValue.eval catch the error and raise their own,
    /// even without a source
    fn caught(self) -> Self {
        match self {
            Self::Own | Self::Liveness | Self::Demoted => Self::Demoted,
            Self::Sourced => Self::Sourced,
            Self::Fingerprint | Self::FingerprintDemoted => Self::FingerprintDemoted,
            Self::Entry | Self::Unordered => self,
        }
    }

    /// Inside an entry of a function TLC builds here
    fn entry(self) -> Self {
        match self {
            Self::Own | Self::Liveness | Self::Demoted | Self::Sourced | Self::Entry => Self::Entry,
            Self::Unordered | Self::Fingerprint | Self::FingerprintDemoted => self,
        }
    }

    /// Whether a value already evaluated on a dominating path under `self` satisfies a later
    /// use under `needed`. Only an evaluation that already raised real faults can satisfy a
    /// different mode, and only where the later use would stop without an answer
    pub(super) fn satisfies(self, needed: Self) -> bool {
        self == needed
            || match self {
                Self::Own
                | Self::Liveness
                | Self::Demoted
                | Self::Sourced
                | Self::Fingerprint
                | Self::FingerprintDemoted => {
                    matches!(needed, Self::Entry | Self::Unordered)
                }
                Self::Entry | Self::Unordered => false,
            }
    }
}

impl<'a> St<'a> {
    /// Where `e'` is evaluated from here
    fn successor(&self) -> R<Self> {
        let mode = match self.mode {
            Mode::Next | Mode::Step => Mode::Primed,
            Mode::Witness => Mode::WitnessPrime,
            Mode::Edge => Mode::Post,
            Mode::Primed | Mode::WitnessPrime | Mode::Post => {
                return unsupported("a doubly primed expression");
            }
            Mode::Candidate => return unsupported("a primed expression in a CONSTRAINT"),
            Mode::Init | Mode::State | Mode::View | Mode::Atom => {
                return unsupported("a primed expression outside an action");
            }
        };
        Ok(St {
            mode,
            primed: self.primed.clone(),
        })
    }
}

struct WitnessValue<'a> {
    form: analysis::ValueForm,
    union: Option<WitnessUnion<'a>>,
}

impl analysis::WitnessForms for St<'_> {
    fn assigned_form(&self, v: VarId) -> Option<analysis::ValueForm> {
        match &self.primed.get(v.index())?.as_ref()?.facts {
            Binding::Witness(w) => Some(w.form),
            Binding::Stored => None,
        }
    }
}

struct WitnessUnion<'a> {
    source: env::Scoped<'a>,
    before: St<'a>,
    order: Cell<UnionOrder>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UnionOrder {
    Fresh,
    Observed,
}

impl Assignment<'_> {
    fn observe(&self) -> &CoreVal {
        if let Binding::Witness(w) = &self.facts
            && let Some(union) = &w.union
        {
            union.order.set(UnionOrder::Observed);
        }
        &self.value
    }
}

type RegisterValue = Result<CanonValue, AdmissionError>;

/// Nested walks append to the same log so an outer rollback includes their changes.
#[derive(Default)]
struct Changes {
    arguments: Vec<env::ArgumentChange>,
    registers: Vec<(StartupRegister, Option<RegisterValue>)>,
    held: Vec<(TempId, Option<ShapeId>)>,
    branches: Vec<ExprId>,
}

#[must_use]
struct SpecMark {
    core: Mark,
    outer: Option<usize>,
    registers: usize,
    held: usize,
    branches: usize,
    joined: u32,
    init_reads: bool,
    init_expansion: InitExpansion,
    primed: Option<env::ReadMark>,
}

/// A proof describes a walk that will run separately. A folded result
/// replaces the walk, so its argument reads still count
enum Trial<T> {
    Proof(T),
    Folded(T),
}

/// One specialization run: the immutable input, the builder it writes and the small state of
/// the current walk
pub(crate) struct Spec<'a> {
    budget: NodeBudget,
    init_trials: InitTrials,
    init_expansion: InitExpansion,
    /// Cumulative node cost spent across speculative constant-mask probes, counted apart for
    /// Init, Next, the invariants and the properties, so none of them takes the masks of another
    fold_spent: u64,
    /// The set filters and maps already probed
    probes: folds::Probes,
    /// Whether `charge` is currently running inside a speculative constant-mask probe
    in_fold_trial: bool,
    /// The most contexts a quantifier over sets known at compile time is unrolled to
    unroll: usize,
    /// The most one was unrolled to
    unrolled: usize,
    control: Polling<'a>,
    input: &'a CompilerInput<'a>,
    facts: &'a ProgramFacts<'a, 'a>,
    tree: &'a Tree,
    layout: &'a LayoutPlan,
    shapes: Shapes<'a>,
    /// The shape of what the layout stores for each variable
    vars: Vec<ShapeId>,
    /// The shape of each temporary that has one
    held: HashMap<TempId, ShapeId>,
    /// The value of each variable no step changes, where the initial states agree on it
    fixed: HashMap<VarId, CanonValue>,
    /// Unprimed source while specializing a right operand.
    intermediate: Option<St<'a>>,
    /// The most elements an `Append` or `\o` so far gives, as [`Registers::joined`] counts them
    joined: u32,
    /// The domains startup kept ([`kept_domains`])
    kept_domains: HashMap<ExprId, CanonValue>,
    /// Deterministic allocator of lexical frame identifiers for this specialization run
    frames: env::FrameAlloc,
    changes: Option<Changes>,
    /// Stack of active dynamic primed-read recorders for nested cached local evaluations
    primed_reads: Vec<env::PrimedReads>,
    /// The values names were given in each open scope of the builder
    names: Vec<Vec<env::Named>>,
    /// The recursive definitions being unfolded, innermost last
    levels: Vec<apply::Level>,
    /// How many members the sets built on the current path may have listed in all, which
    /// bounds the repeats any one of them lists
    entries: u64,
    /// The effects the target grants, from the input's request
    effects: EffectGrant,
    b: CoreBuilder,
    /// The check stage faults are raised in now
    stage: FaultStage,
    /// How TLC reports an error raised now
    raising: Raising,
    /// The phase of the effects written now
    phase: EffectPhase,
    /// The guards whose branches the walk has to go on from one by one
    branching: HashSet<ExprId>,
    /// Whether the walk reads `v` in the successor for the `<<A>>_v` of an ENABLED, where TLC
    /// names a variable A left unassigned with an error of its own
    changing: bool,
    /// Whether the walk is inside an operator a module's Java called ([`Self::callback`])
    in_method: bool,
    /// How many conditions known only at run time guard the current point
    guards: u32,
    order: OperandOrder,
    /// TLC leaves constructors in the target of a function application lazy
    target: FunctionTarget,
    /// How many run-time loops enclose the current point, inside which an effect has no
    /// number
    loops: u32,
    /// Operator calls unfolded around the current point
    depth: u32,
    types: ModelTypes,
    /// Every model value a run may name, none where some constant has no canonical form
    models: Option<CanonValue>,
    /// Whether TLC may hold a set it has not listed in the member being tested
    unlisted: bool,
    /// The registers as Init's walk, which runs in TLC's order, has left them; none outside
    /// Init and its constraints, where registers are read at run time
    regs: Option<BTreeMap<StartupRegister, RegisterValue>>,
    /// The registers that hold an integer once Init is done, which Next may read at run time:
    /// Next writes only integers, so a read of one of these is an integer
    int_registers: BTreeSet<StartupRegister>,
    /// Whether Init read a register, which a run replaying Init would have to read from the
    /// registers startup left
    init_reads: bool,
}

/// The domain startup kept of each recursive function, by the set expression it evaluated. TLC
/// never evaluates that expression again
fn kept_domains(input: &CompilerInput<'_>) -> HashMap<ExprId, CanonValue> {
    let mut kept = HashMap::new();
    for (id, op) in input.program.ops.iter() {
        if op.rec_fn
            && let ExprKind::FuncCons(binds, _) = &op.body.kind
            && let [b] = binds.as_slice()
            && let Some(domain) = kept_domain(input, id)
        {
            kept.insert(b.set.id(), domain);
        }
    }
    kept
}

/// One conjunct of a fully bound initial predicate. A short circuit can read
/// different subsets of the slots. Index each result by exactly the inputs
/// observed on its path, using the product's mixed-radix row number.
struct InitTest<'a> {
    expr: &'a Expr,
    env: Env<'a>,
    tables: Vec<(Vec<usize>, HashMap<usize, bool>)>,
}

impl<'a> InitTest<'a> {
    fn holds(&mut self, s: &mut Spec<'a>, st: &St<'a>, digits: &[usize]) -> R<bool> {
        let key = |slots: &[usize]| slots.iter().map(|&i| digits[i]).sum::<usize>();
        for (slots, table) in &self.tables {
            if let Some(answer) = table.get(&key(slots)) {
                return Ok(*answer);
            }
        }
        // Only the memo entry survives. All evaluations together spend the
        // same trial allowance as the loops that supplied the domains.
        std::mem::swap(&mut s.budget, &mut s.init_trials.work);
        let result = s.trial(|s| {
            s.open();
            let (answer, reads) =
                s.track_primed_reads(|s| s.truth(self.expr, &self.env, st, "an initial predicate"));
            let statements = s.close();
            let answer = answer?;
            if !statements.is_empty() {
                return unsupported("a residual initial predicate");
            }
            match static_bool(&answer) {
                Some(b) => Ok((b, reads)),
                None => unsupported("a dynamic initial predicate"),
            }
        });
        std::mem::swap(&mut s.budget, &mut s.init_trials.work);
        let (answer, reads) = result?;
        s.charge(1)?;
        let slots: Vec<_> = match reads.into_deps(st, s.changing) {
            env::PrimedDeps::None => vec![],
            env::PrimedDeps::Slots { slots, .. } => slots.into_iter().map(|(i, _)| i).collect(),
        };
        let index = key(&slots);
        if let Some((_, table)) = self.tables.iter_mut().find(|(seen, _)| *seen == slots) {
            table.insert(index, answer);
        } else {
            // Bound the cost of looking up a short circuit with many paths.
            if self.tables.len() >= 16 {
                return unsupported("too many initial predicate projections");
            }
            s.charge(slots.len())?;
            self.tables.push((slots, HashMap::from([(index, answer)])));
        }
        Ok(answer)
    }
}

impl<'a> Spec<'a> {
    fn definition(&self, e: &'a Expr, entry: Entry) -> R<&'a Expr> {
        Ok(match analysis::application(self.input, e, entry)? {
            analysis::Application::Operator(analysis::OperatorCall::Global(op, [])) => {
                &self.input.program.ops[op].body
            }
            _ => e,
        })
    }

    /// Fold a bounded product followed by a universal conjunction. Require
    /// the ordinary Init walk to prove the prefix assigns every slot once
    /// from independent, ordered sets. Once bound, TLC tests the remainder
    /// as a value, so each successful tuple contributes exactly one state.
    fn product(&mut self, init: &'a Expr) -> R<Option<Action>> {
        let ExprKind::And(parts) = &self.definition(init, Entry::Init)?.kind else {
            return Ok(None);
        };
        let [prefix, guard] = parts.as_slice() else {
            return Ok(None);
        };
        let ExprKind::Quant(true, binds, body) = &self.definition(guard, Entry::Value)?.kind else {
            return Ok(None);
        };
        let ExprKind::And(tests) = &body.kind else {
            return Ok(None);
        };
        let mut st = St {
            mode: Mode::Init,
            primed: vec![None; self.vars()],
        };
        let product = self.trial(|s| s.action_root(prefix, &None, st.clone()))?;
        let mut at = &product;
        let mut bounds = Vec::new();
        while let Action::ForEach {
            plan: LoopPlan::Enumerate(plan),
            body,
        } = at
        {
            let [b] = plan.bounds.as_slice() else {
                return Ok(None);
            };
            let Domain::Set(CoreVal::Static(set)) = &b.domain else {
                return Ok(None);
            };
            let Node::Set(xs) = set.node() else {
                return Ok(None);
            };
            bounds.push((b, xs));
            at = body;
        }
        let Action::Generate(Generated::Complete {
            state,
            judge: Judge::Keep,
        }) = at
        else {
            return Ok(None);
        };
        if bounds.len() != state.len() {
            return Ok(None);
        }
        // The innermost loop changes fastest. Its accepted subsets are
        // shared across outer rows, without changing their enumeration order.
        let mut size = 1usize;
        let mut axes = Vec::new();
        for (bound, xs) in bounds.into_iter().rev() {
            let Some(i) = state
                .iter()
                .position(|v| matches!(v, CoreVal::Dynamic(t, _) if *t == bound.elem))
            else {
                return Ok(None);
            };
            axes.push((i, xs, size));
            size = size.saturating_mul(xs.len());
        }
        // At most twice the Init walk's output limit in candidate tuples.
        if size <= 1 || size > 1 << 21 {
            return Ok(None);
        }
        let (last, members, _) = axes[0];
        self.open();
        let domains = self.bind_domains(binds, &None, &st, Some(guard.id()))?;
        let Some(sets) = value::static_domains(&domains) else {
            return Ok(None);
        };
        let mut checks = Vec::new();
        for ctx in self.contexts(&sets)? {
            let env = self.bind_context(binds, &ctx, &None, Some(guard.id()))?;
            self.charge(tests.len())?;
            checks.extend(tests.iter().map(|expr| InitTest {
                expr,
                env: env.clone(),
                tables: Vec::new(),
            }));
        }
        if !self.close().is_empty() || size.saturating_mul(checks.len()) > 1 << 25 {
            return Ok(None);
        }
        let mut rows = Vec::new();
        let mut digits = vec![0; state.len()];
        let mut sets: HashMap<Vec<CanonValue>, CanonValue> = HashMap::new();
        for start in (0..size).step_by(members.len()) {
            for &(i, xs, stride) in &axes[1..] {
                let n = (start / stride) % xs.len();
                digits[i] = n * stride;
                st.primed[i] = Some(Binding::Stored.bind(CoreVal::Static(xs[n].clone())));
            }
            let mut accepted = Vec::new();
            'member: for (n, member) in members.iter().enumerate() {
                self.control.tick()?;
                digits[last] = n;
                st.primed[last] = Some(Binding::Stored.bind(CoreVal::Static(member.clone())));
                for test in &mut checks {
                    if !test.holds(self, &st, &digits)? {
                        continue 'member;
                    }
                }
                accepted.push(member.clone());
            }
            if accepted.is_empty() {
                continue;
            }
            self.charge(state.len() + 2)?;
            let set = match sets.entry(accepted) {
                std::collections::hash_map::Entry::Occupied(e) => e.get().clone(),
                std::collections::hash_map::Entry::Vacant(e) => {
                    self.charge(e.key().len())?;
                    let Ok(set) = self.tree.set(e.key().clone()) else {
                        return Ok(None);
                    };
                    e.insert(set).clone()
                }
            };
            let (bound, val) = self.bound(Domain::Set(CoreVal::Static(set)));
            let mut state: Vec<_> = st
                .primed
                .iter()
                .flatten()
                .map(|x| x.value.clone())
                .collect();
            state[last] = val;
            rows.push(Action::ForEach {
                plan: LoopPlan::Enumerate(IterPlan {
                    bounds: vec![bound],
                }),
                body: Box::new(Action::Generate(Generated::Complete {
                    state,
                    judge: Judge::Keep,
                })),
            });
        }
        Ok(Some(Action::Choose(rows)))
    }

    fn new(
        facts: &'a ProgramFacts<'a, 'a>,
        layout: &'a LayoutPlan,
        init_expansion: InitExpansion,
        control: Polling<'a>,
    ) -> Self {
        let input = facts.input();
        let models = varying::model_values(
            &input.startup.tree,
            input.startup.cfg.iter().map(|v| v.as_ref().ok()),
            input.made_models,
        );
        let mut s = Spec {
            budget: NodeBudget::default(),
            init_trials: InitTrials::default(),
            fold_spent: 0,
            probes: folds::Probes::default(),
            in_fold_trial: false,
            init_expansion,
            unroll: MAX_UNROLL,
            unrolled: 0,
            control,
            input,
            facts,
            tree: &input.startup.tree,
            layout,
            shapes: Shapes::new(&input.startup.tree),
            vars: Vec::new(),
            held: HashMap::new(),
            fixed: HashMap::new(),
            intermediate: None,
            frames: env::FrameAlloc::default(),
            changes: None,
            primed_reads: Vec::new(),
            names: vec![Vec::new()],
            joined: 0,
            kept_domains: kept_domains(input),
            levels: Vec::new(),
            entries: 0,
            guards: 0,
            order: OperandOrder::OnDemand,
            target: FunctionTarget::Reduce,
            effects: input.request.target().effects(),
            b: CoreBuilder::new(),
            stage: FaultStage::Next,
            raising: Raising::Own,
            phase: EffectPhase::Init,
            branching: HashSet::new(),
            changing: false,
            in_method: false,
            loops: 0,
            depth: 0,
            unlisted: false,
            types: ModelTypes::of(models.as_ref(), input.names.iter().chain(input.made_models)),
            models,
            regs: None,
            int_registers: BTreeSet::new(),
            init_reads: false,
        };
        for v in &layout.schema.vars {
            let shape = s.stored(&v.repr);
            s.vars.push(shape);
        }
        s
    }

    fn charge(&mut self, n: usize) -> R<()> {
        self.control.tick()?;
        let cost = u64::try_from(n).unwrap_or(u64::MAX);
        if self.in_fold_trial {
            self.fold_spent = self.fold_spent.saturating_add(cost);
        }
        if self.init_trials.active {
            self.init_trials
                .work
                .charge(cost)
                .map_err(DeclineReason::from)?;
        }
        self.budget
            .charge(cost)
            .map_err(|e| DeclineReason::from(e).into())
    }

    /// Whether an unprimed variable of `mode` is read from a state TLC fingerprinted whole. A
    /// VIEW fingerprints only its own value, a random walk fingerprints nothing, and an
    /// invariant also runs on the successors a constraint prunes before their fingerprint
    fn reads_fingerprinted(&self, mode: Mode) -> bool {
        let plan = &self.input.plan;
        if plan.view.is_some()
            || self.input.config.admission == warpspec_sema::startup::StateAdmission::RandomWalk
        {
            return false;
        }
        match mode {
            Mode::Next | Mode::Step => true,
            Mode::State => {
                let checks = &self.input.checks;
                checks.constraints.is_empty() && checks.action_constraints.is_empty()
            }
            // an ENABLED can sit in Init, a constraint or a prime
            Mode::Init
            | Mode::Witness
            | Mode::WitnessPrime
            | Mode::View
            | Mode::Candidate
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => false,
        }
    }

    /// All form queries read the same witness bindings, including queries in membership
    fn form_scope<'s>(&'s self, st: &'s St<'_>) -> analysis::FormScope<'s> {
        let scope = analysis::FormScope::new(&self.facts.forms, &self.facts.recursion, self.target)
            .fingerprinted(self.reads_fingerprinted(st.mode));
        match st.mode {
            Mode::WitnessPrime => scope.primed(st),
            Mode::Witness => scope.witness(st),
            _ => scope,
        }
    }

    /// The frozen variables' Init expressions once `Init` has agreed on them, except inside a
    /// `VIEW` under `SYMMETRY` where variables carry the permuted state rather than Init's literal
    pub(super) fn active_frozen(&self) -> Option<&FrozenVars<'a>> {
        (!self.fixed.is_empty()
            && !(self.raising.is_fingerprint() && self.input.plan.symmetry.is_some()))
        .then_some(&self.facts.frozen)
    }

    /// Notes the value of each variable no step changes, where every initial state gives it
    /// the same one
    fn freeze(&mut self, init: &Action) -> Result<(), ControlledError> {
        let frozen: Vec<VarId> = (0..self.vars())
            .map(VarId::from_index)
            .filter(|v| self.facts.frozen.holds(*v))
            .collect();
        if !frozen.is_empty() {
            let values = super::core_ir::agreed(init, &frozen, self.control)?;
            self.fixed = frozen
                .into_iter()
                .zip(values)
                .filter_map(|(v, x)| Some((v, x?)))
                .collect();
        }
        Ok(())
    }

    // scopes

    /// Opens a nested scope of the builder
    fn open(&mut self) {
        self.b.open();
        self.names.push(Vec::new());
    }

    /// Closes the innermost scope and gives its statements
    fn close(&mut self) -> Vec<Stmt> {
        self.names.pop();
        self.b.close()
    }

    /// Commits the innermost scope into its parent, keeping statements, CSE entries, and
    /// resolved zero-argument definitions visible in the parent scope
    fn merge_scope(&mut self) {
        if let (Some(child), Some(parent)) = (self.names.pop(), self.names.last_mut()) {
            parent.extend(child);
        }
        self.b.merge_scope();
    }

    /// Runs `f` where a run comes only under a condition known at run time
    fn conditional<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.guards += 1;
        let r = f(self);
        self.guards -= 1;
        r
    }

    /// A Java conversion may force a lazy value or format it while reporting another fault.
    /// A trap in just one branch cannot establish the order of those failures
    fn ordered_operand<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let outer = self.order;
        self.order = OperandOrder::BeforeCall;
        let first = self.b.sites().len();
        let mut result = f(self);
        self.order = outer;
        // some operations install conditional traps directly, without returning a Doubt
        if matches!(result, Ok(_) | Err(Halt::Fails(_))) && self.b.sites()[first..].iter().any(|site| {
            matches!(site.cause, SiteCause::Trap { reason, .. } if Doubt::order_sensitive(reason))
        }) {
            result = unsupported("a Java operand with an unresolved evaluation order");
        }
        if let Err(Halt::Decline(doubt)) = &mut result
            && doubt.needs_order()
        {
            doubt.trap = None;
        }
        result
    }

    /// Runs `f` as the body of a loop over members known only at run time
    fn looped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.loops += 1;
        let r = self.conditional(f);
        self.loops -= 1;
        r
    }

    /// Evaluates `f` while recording every primed-slot read it performs, unconditionally
    /// merging the recorded reads into any enclosing recorder even if `f` halts
    fn track_primed_reads<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> (R<T>, env::PrimedReads) {
        self.primed_reads.push(env::PrimedReads::default());
        let res = f(self);
        let reads = self
            .primed_reads
            .pop()
            .expect("balanced primed_reads frame");
        if let Some(parent) = self.primed_reads.last_mut() {
            parent.extend(&reads);
        }
        (res, reads)
    }

    /// Inspect a walk without performing its reads on the current path
    fn trial<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.probe(|s| f(s).map(Trial::Proof))
    }

    /// Only a successful fold replaces the original evaluation
    fn try_fold<T>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<T>>) -> R<Option<T>> {
        self.probe(|s| match f(s)? {
            Some(value) => Ok(Trial::Folded(Some(value))),
            None => Ok(Trial::Proof(None)),
        })
    }

    fn probe<T>(&mut self, f: impl FnOnce(&mut Self) -> R<Trial<T>>) -> R<T> {
        let mark = self.mark();
        let (names, levels, entries) = (self.names.len(), self.levels.len(), self.entries);
        self.open();
        let r = f(self);
        self.names.truncate(names);
        self.levels.truncate(levels);
        self.entries = entries;
        match r {
            Ok(Trial::Folded(value)) => {
                self.discard_code(mark);
                Ok(value)
            }
            Ok(Trial::Proof(value)) => {
                self.forget(mark);
                Ok(value)
            }
            Err(h) => {
                self.forget(mark);
                Err(h)
            }
        }
    }

    /// Keep a shared Init body only if it can run for every member. Charge the
    /// selected code to the model and never refund the separate trial allowance
    fn init_trial<T>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<T>>) -> R<Option<T>> {
        if self.init_trials.work.charge(1).is_err() {
            return Ok(None);
        }
        let outer = std::mem::replace(&mut self.init_trials.active, true);
        let mark = self.mark();
        let saved = (self.budget, self.unrolled);
        let result = f(self);
        self.init_trials.active = outer;
        if let Ok(Some(body)) = result {
            self.keep(mark);
            return Ok(Some(body));
        }
        self.forget(mark);
        (self.budget, self.unrolled) = saved;
        match result {
            Err(h @ Halt::Halted(_)) => Err(h),
            _ => Ok(None),
        }
    }

    fn mark(&mut self) -> SpecMark {
        let outer = self.changes.as_ref().map(|log| log.arguments.len());
        let log = self.changes.get_or_insert_default();
        SpecMark {
            core: self.b.mark(),
            outer,
            registers: log.registers.len(),
            held: log.held.len(),
            branches: log.branches.len(),
            joined: self.joined,
            init_reads: self.init_reads,
            init_expansion: self.init_expansion,
            primed: self.primed_reads.last().map(env::PrimedReads::mark),
        }
    }

    /// Keep the changes visible to any enclosing trial
    fn keep(&mut self, mark: SpecMark) {
        if mark.outer.is_none() {
            self.changes = None;
        }
    }

    /// The folded value survives, but none of its temporaries can dominate later uses
    fn discard_code(&mut self, mark: SpecMark) {
        self.b.rewind(mark.core);
        self.joined = mark.joined;
        self.init_expansion = mark.init_expansion;
        let log = self.changes.as_mut().expect("active mark");
        for (key, previous) in log.registers.drain(mark.registers..).rev() {
            let regs = self.regs.as_mut().expect("Init register write");
            if let Some(value) = previous {
                regs.insert(key, value);
            } else {
                regs.remove(&key);
            }
        }
        for (t, previous) in log.held.drain(mark.held..).rev() {
            if let Some(shape) = previous {
                self.held.insert(t, shape);
            } else {
                self.held.remove(&t);
            }
        }
        for id in log.branches.drain(mark.branches..) {
            self.branching.remove(&id);
        }
        self.keep(mark);
    }

    /// Undo the discarded walk, including reads through aliases in enclosing scopes
    fn forget(&mut self, mark: SpecMark) {
        self.init_reads = mark.init_reads;
        if let Some(reads) = mark.primed {
            self.primed_reads
                .last_mut()
                .expect("active recorder")
                .rewind(reads);
        }
        let log = self.changes.as_mut().expect("active mark");
        for change in log.arguments.drain(mark.outer.unwrap_or(0)..).rev() {
            change.undo();
        }
        self.discard_code(mark);
    }

    /// The number of state variables
    fn vars(&self) -> usize {
        self.input.program.vars.len()
    }

    /// The sort the layout gives variable `v`
    fn var_sort(&self, v: VarId) -> Sort {
        self.layout.schema.vars[v.index()].sort.clone()
    }

    /// Pushes a tracked lexical frame onto `env`
    fn push_env(&mut self, env: &Env<'a>, slots: Vec<env::Bound<'a>>) -> Env<'a> {
        env::push(&mut self.frames, env, slots)
    }

    /// Pushes a tracked lexical frame with provenance `from` onto `env`
    fn push_env_from(
        &mut self,
        env: &Env<'a>,
        slots: Vec<env::Bound<'a>>,
        from: env::Source<'a>,
    ) -> Env<'a> {
        env::push_from(&mut self.frames, env, slots, from)
    }

    /// Pushes the tracked lexical frame for LET group `g` onto `env`
    pub(super) fn let_env(
        &mut self,
        g: &'a warpspec_sema::hir::LetGroup,
        env: &Env<'a>,
    ) -> Env<'a> {
        env::let_frame(&mut self.frames, g, env)
    }

    /// The frames startup froze, whose values need no evaluation
    fn environment(&mut self, frames: &[Capture<'a>]) -> Env<'a> {
        self.captured(frames, env::Evaluation::MayShare)
    }

    fn captured(&mut self, frames: &[Capture<'a>], origin: env::Evaluation) -> Env<'a> {
        frames.iter().fold(None, |env, frame| match frame {
            Capture::Values(values) => self.push_env_from(
                &env,
                values
                    .iter()
                    .map(|&v| env::Bound::value(CoreVal::Static(v.clone())))
                    .collect(),
                env::Source::Startup,
            ),
            Capture::Definitions(group) => origin.bind(&mut self.frames, group, &env),
        })
    }

    fn init(&mut self, init: &'a Expr) -> Result<Action, ControlledError> {
        self.regs = Some(self.input.startup.registers.iter().cloned().collect());
        self.phase = EffectPhase::Init;
        let st = St {
            mode: Mode::Init,
            primed: vec![None; self.vars()],
        };
        let r = self.action_root(init, &None, st).map_err(refused);
        let left = self.regs.take().unwrap_or_default();
        self.int_registers = left
            .into_iter()
            .filter(|(_, v)| matches!(v, Ok(c) if matches!(c.node(), Node::Int(_))))
            .map(|(k, _)| k)
            .collect();
        r
    }

    fn next(
        &mut self,
        search: &SearchPlan<'a>,
        can_expand: bool,
    ) -> Result<Vec<Slot>, ControlledError> {
        self.phase = EffectPhase::Successor;
        let mut slots = Vec::with_capacity(search.actions.len());
        let mut can_raise = false;
        for action in &search.actions {
            let a = action.root;
            let tlc_action_id = u32::try_from(a.split).map_err(|_| DeclineReason::LayoutLimit {
                var: None,
                why: "a TLC action index past the ABI's range".into(),
            })?;
            let st = St {
                mode: Mode::Next,
                primed: vec![None; self.vars()],
            };
            let env = self.captured(&action.frames, env::Evaluation::ActionLet);
            let body = if !can_expand {
                Action::Disabled
            } else if can_raise {
                // a fault in an earlier action prevents this one from running
                self.conditional(|s| s.action_root(a.expr, &env, st))
                    .map_err(refused)?
            } else {
                self.action_root(a.expr, &env, st).map_err(refused)?
            };
            can_raise |= action_raises(&body);
            slots.push(Slot {
                tlc_action_id,
                split: a.split,
                source: a.expr.id(),
                name: a.name.clone(),
                args: a.args.clone(),
                scope: a.scope.clone(),
                body,
            });
        }
        Ok(slots)
    }

    fn invariants(&mut self, search: &SearchPlan<'a>) -> Result<Vec<Invariant>, ControlledError> {
        self.phase = EffectPhase::State;
        let mut out = Vec::with_capacity(search.invariants.len());
        for (index, check) in search.invariants.iter().enumerate() {
            let c = check.root;
            let env = self.environment(&check.frames);
            let body = self.atom(Mode::State, |s, st| s.invariant_truth(c.expr, &env, st))?;
            out.push(Invariant {
                index,
                name: c.source.name.clone(),
                property: c.source.property.clone(),
                source: c.expr.id(),
                scope: c.scope.clone(),
                body,
            });
        }
        Ok(out)
    }

    /// The atoms the PROPERTIES read, in startup's numbering: the temporal checks' own, then
    /// one per initial-state PROPERTY among the state atoms and one per `[][A]_v` PROPERTY
    /// among the step atoms
    fn live(&mut self, search: &SearchPlan<'a>) -> Result<Option<LiveProgram>, ControlledError> {
        if !analysis::has_properties(self.input) {
            return Ok(None);
        }
        self.phase = EffectPhase::State;
        let mut state = Vec::new();
        for atom in &search.state_atoms {
            state.push(StateAtom {
                name: atom.root.label.to_owned(),
                value: StateValue::Eval(
                    self.raising(Raising::Liveness, |s| s.test(atom, Mode::Atom))?,
                ),
            });
        }
        let compounds =
            analysis::temporal_plan(self.input).map_or(&[][..], |p| &p.schedule.compounds);
        state.extend(compounds.iter().enumerate().map(|(i, c)| StateAtom {
            name: format!("tableau node predicate {i}"),
            value: StateValue::Compound(*c),
        }));
        let first_init = state.len();
        for check in &search.init_properties {
            state.push(StateAtom {
                name: check.root.source.name.clone(),
                value: StateValue::Eval(self.property(check, Mode::Atom)?),
            });
        }
        let mut step = Vec::new();
        for atom in &search.step_atoms {
            step.push(StepAtom {
                name: atom.root.label.to_owned(),
                eval: self.raising(Raising::Liveness, |s| s.test(atom, Mode::Edge))?,
                guard: match atom.root.test {
                    TemporalTest::Angle { enabled, .. } => enabled,
                    TemporalTest::Pred(_)
                    | TemporalTest::Enabled { .. }
                    | TemporalTest::Square { .. }
                    | TemporalTest::Bare(_)
                    | TemporalTest::Implied { .. } => None,
                },
            });
        }
        let first_action = step.len();
        for check in &search.action_properties {
            step.push(StepAtom {
                name: check.root.source.name.clone(),
                eval: self.property(check, Mode::Edge)?,
                guard: None,
            });
        }
        Ok(Some(LiveProgram {
            state,
            step,
            first_init,
            first_action,
        }))
    }

    /// One PROPERTY conjunct TLC checks on each initial state or generated step
    fn property(
        &mut self,
        check: &Scoped<'a, ActiveCheck<'a>>,
        mode: Mode,
    ) -> Result<AtomEval, ControlledError> {
        let e = check.root.expr;
        let env = self.environment(&check.frames);
        Ok(AtomEval {
            source: AtomSource::Property(e.id()),
            body: self.atom(mode, |s, st| s.truth(e, &env, st, "a property"))?,
        })
    }

    /// One atom of the temporal checks, its parts in the order TLC evaluates them: `<<A>>_v`
    /// compares v first, so a step that leaves it unchanged never evaluates A, while `[A]_v`
    /// compares it only where A is false
    fn test(
        &mut self,
        atom: &Scoped<'a, TemporalAtom<'a>>,
        mode: Mode,
    ) -> Result<AtomEval, ControlledError> {
        let env = self.environment(&atom.frames);
        let (source, body) = match atom.root.test {
            TemporalTest::Pred(p) => (
                TemporalTest::Pred(p.id()),
                self.atom(mode, |s, st| s.truth(p, &env, st, "a state predicate"))?,
            ),
            TemporalTest::Enabled { act, sub } => (
                TemporalTest::Enabled {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, _| s.enabled(act, Some(sub), &env))?,
            ),
            TemporalTest::Angle { act, sub, enabled } => (
                TemporalTest::Angle {
                    act: act.id(),
                    sub: sub.id(),
                    enabled,
                },
                self.atom(mode, |s, st| {
                    let same = s.unchanged_value(sub, &env, st)?;
                    let changed = s.not(same);
                    s.short(true, changed, |s| s.truth(act, &env, st, "an action"))
                })?,
            ),
            TemporalTest::Square { act, sub } => (
                TemporalTest::Square {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, st| s.square(act, sub, &env, st))?,
            ),
            TemporalTest::Bare(act) => (
                TemporalTest::Bare(act.id()),
                self.atom(mode, |s, st| s.truth(act, &env, st, "an action"))?,
            ),
            TemporalTest::Implied { act, sub } => (
                TemporalTest::Implied {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, st| s.square(act, sub, &env, st))?,
            ),
        };
        Ok(AtomEval {
            source: AtomSource::Test(source),
            body,
        })
    }

    /// The block of an invariant or atom `f` evaluates in `mode`
    fn atom(
        &mut self,
        mode: Mode,
        f: impl FnOnce(&mut Self, &St<'a>) -> R<CoreVal>,
    ) -> Result<Block, ControlledError> {
        let st = St {
            mode,
            primed: vec![None; self.vars()],
        };
        let block = self.block(|s| {
            let outer = s.b.lift_block();
            let v = f(s, &st);
            s.b.lift_to(outer);
            v
        });
        let mut block = block.map_err(refused)?;
        self.b.drop_unread(&mut block);
        Ok(block)
    }

    fn view(&mut self) -> Result<Option<Block>, ControlledError> {
        let Some(e) = &self.input.plan.view else {
            return Ok(None);
        };
        self.phase = EffectPhase::State;
        let st = St {
            mode: Mode::View,
            primed: vec![None; self.vars()],
        };
        let block = self
            .raising(Raising::Fingerprint, |s| {
                s.block(|s| s.value(e, &None, &st))
            })
            .map_err(refused)?;
        if super::core_ir::block_needs_runtime(&block) {
            return Err(DeclineReason::UnsupportedEffect {
                op: None,
                why: "a VIEW key cannot use the checker's runtime".into(),
            }
            .into());
        }
        Ok(Some(block))
    }

    /// Runs `f` in a scope of its own, giving the block of what it wrote and how it ended
    fn block(&mut self, f: impl FnOnce(&mut Self) -> R<CoreVal>) -> R<Block> {
        self.open();
        let r = f(self);
        let end = match r {
            Ok(v) => Ok(End::Yield(v)),
            Err(h) => self.closed(h).map(Fails::end),
        };
        let stmts = self.close();
        Ok(Block { stmts, end: end? })
    }

    // checks, faults and declines

    /// The regions a path that stopped ends with. Doubt on a path a run takes only under a
    /// condition is a trap there; anywhere else it goes on to decline the check
    fn closed(&mut self, h: Halt) -> R<Fails> {
        match h {
            Halt::Fails(f) => Ok(f),
            Halt::Decline(doubt)
                if self.order == OperandOrder::BeforeCall && doubt.needs_order() =>
            {
                Err(Halt::Decline(doubt))
            }
            Halt::Decline(Doubt {
                trap: Some((reason, expr)),
                reason: why,
            }) if self.guards > 0 => {
                let label = match why {
                    DeclineReason::UnsupportedFeature { why }
                    | DeclineReason::LayoutLimit { why, .. }
                    | DeclineReason::IdentitySensitive { why, .. } => why,
                    other => other.to_string(),
                };
                Ok(Fails::Raise(self.trap(reason, label, expr)))
            }
            h @ (Halt::Decline(_) | Halt::Halted(_)) => Err(h),
        }
    }

    fn trap(&mut self, reason: TrapReason, label: String, expr: Option<ExprId>) -> FaultSiteId {
        let stage = self.stage;
        self.b.site(SiteCause::Trap { reason, stage }, label, expr)
    }

    /// Stops the run without an answer where `ok` does not hold
    fn trap_unless(
        &mut self,
        ok: CoreVal,
        reason: TrapReason,
        label: &str,
        expr: Option<ExprId>,
    ) -> R<()> {
        match static_bool(&ok) {
            Some(true) => Ok(()),
            Some(false) => Err(Halt::Decline(Doubt::failed_guard(reason, label, expr))),
            None => {
                let site = self.trap(reason, label.into(), expr);
                self.b.check(ok, site);
                Ok(())
            }
        }
    }

    /// Runs `f` with its errors reported as `raising` says
    fn raising<T>(&mut self, raising: Raising, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.raising, raising);
        let result = f(self);
        self.raising = outer;
        result
    }

    /// Runs `f`, an operator a module's Java calls. It runs under `EvalControl.Clear`, so a
    /// variable left unassigned is an undefined identifier whatever read it, and
    /// `MethodValue.eval` raises its own error in place of that one, which loses its code
    fn callback<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let changing = std::mem::replace(&mut self.changing, false);
        let in_method = std::mem::replace(&mut self.in_method, true);
        let result = f(self);
        self.changing = changing;
        self.in_method = in_method;
        result
    }

    /// Records a fault site of `cause` in the current stage
    fn site(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> FaultSiteId {
        let cause = match cause {
            FaultCause::UndefinedIdent if self.in_method => FaultCause::EvalError,
            other => other,
        };
        match self.raising {
            Raising::Entry => self.trap(TrapReason::Unsupported, label, expr),
            Raising::Unordered => self.trap(TrapReason::SetOrder, label, expr),
            Raising::Demoted | Raising::Sourced | Raising::FingerprintDemoted => {
                let cause = match cause {
                    FaultCause::UndefinedIdent if self.raising == Raising::Sourced => {
                        FaultCause::EvalError
                    }
                    FaultCause::ModuleError | FaultCause::AssertFalse => FaultCause::EvalError,
                    other => other,
                };
                let fault = FaultKind::new(cause, self.stage);
                self.b.site(SiteCause::Fault(fault), label, expr)
            }
            Raising::Own | Raising::Liveness | Raising::Fingerprint => {
                let fault = FaultKind::new(cause, self.stage);
                self.b.site(SiteCause::Fault(fault), label, expr)
            }
        }
    }

    /// Writes a check that `ok` holds where the current point is reached; a check that
    /// certainly fails ends the path as a raise instead
    fn check(
        &mut self,
        ok: CoreVal,
        cause: FaultCause,
        label: String,
        expr: Option<ExprId>,
    ) -> R<()> {
        match static_bool(&ok) {
            Some(true) => Ok(()),
            Some(false) => self.fail(cause, label, expr),
            None => {
                let site = self.site(cause, label, expr);
                self.b.check(ok, site);
                Ok(())
            }
        }
    }

    /// Raises TLC's error `cause` here: the path ends
    fn fail<T>(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> R<T> {
        Err(self.raise(cause, label, expr))
    }

    /// Only TLC faults become executable raises, deriving the fault cause from the operator's
    /// own typed error class. Preserve a refusal or a resource stop as a distinct reason to stop
    /// compilation, even in a conditional arm
    fn op<T>(&mut self, r: Result<T, impl Into<OpError>>, expr: Option<ExprId>) -> R<T> {
        match r.map_err(Into::into) {
            Ok(v) => Ok(v),
            Err(OpError::Tlc(f)) => {
                let cause = match f.error_class() {
                    OpErrorClass::Core => FaultCause::EvalError,
                    OpErrorClass::Module | OpErrorClass::Overflow => FaultCause::ModuleError,
                };
                self.fail(cause, f.to_string(), expr)
            }
            Err(OpError::Decline(d)) => Err(decline(d, expr).into()),
            Err(OpError::Stop(stop)) => Err(DeclineReason::ResourceLimit { expr, stop }.into()),
        }
    }

    fn bool(&self, b: bool) -> CoreVal {
        CoreVal::Static(self.tree.bool(b))
    }

    fn vector_limit(&self) -> u64 {
        warpspec_value::value_vec_limit(self.input.config.max_set_size)
    }

    /// Counts `n` members listed to build the set at `expr`, or stops where TLC may raise its
    /// `-maxSetSize` error growing it. The count runs over the whole path, so it covers the
    /// repeats a set TLC keeps lazily lists
    fn lists(&mut self, n: Option<u64>, expr: Option<ExprId>) -> R<()> {
        let limit = self.vector_limit();
        let entries = n.and_then(|n| self.entries.checked_add(n));
        match entries {
            Some(n) if n <= limit => {
                self.entries = n;
                Ok(())
            }
            Some(_) | None => Err(DeclineReason::UnboundedSet {
                expr,
                entries,
                limit,
            }
            .into()),
        }
    }
}

/// A walk that stopped a whole root
fn refused(h: Halt) -> ControlledError {
    match h {
        Halt::Decline(doubt) => doubt.reason.into(),
        Halt::Halted(h) => ControlledError::Halted(h),
        // a root closes every path that fails into its regions
        Halt::Fails(_) => DeclineReason::InitialEvaluation.into(),
    }
}

/// The Boolean `v` certainly is, if known
pub(crate) fn static_bool(v: &CoreVal) -> Option<bool> {
    match v {
        CoreVal::Static(c) => match c.node() {
            Node::Bool(b) => Some(b),
            _ => None,
        },
        CoreVal::Dynamic(..) => None,
    }
}

/// A canonical-value decline as the compiler's: TLC's answer depends on how its heap holds the
/// value, so the check runs in the interpreter
fn decline(d: Decline, expr: Option<ExprId>) -> DeclineReason {
    DeclineReason::IdentitySensitive {
        op: None,
        expr,
        why: d.to_string(),
    }
}

/// A value larger than this pass lists, of `size` members (none past `usize`) at `expr`: a
/// limit of the engine, never a TLC error
fn too_large<T>(what: &'static str, size: Option<usize>, expr: Option<ExprId>) -> R<T> {
    let size = size.and_then(|n| u64::try_from(n).ok()).unwrap_or(u64::MAX);
    Err(Halt::from(DeclineReason::ResourceLimit {
        expr,
        stop: ResourceStop::TooLarge { what, size },
    }))
}

/// A construct this pass does not compile
fn unsupported<T>(why: impl Into<String>) -> R<T> {
    Err(Halt::from(DeclineReason::UnsupportedFeature {
        why: why.into(),
    }))
}

/// A startup value that did not admit as canonical, named by `slot`
fn admission(slot: String, err: &AdmissionError) -> Halt {
    Halt::from(DeclineReason::StartupAdmission {
        slot,
        err: err.clone(),
    })
}

/// The members of a static set, or none for a value that is no set
pub(crate) fn members(v: &CanonValue) -> Option<Vec<CanonValue>> {
    match v.node() {
        Node::Set(xs) => Some(xs.to_vec()),
        _ => None,
    }
}

/// The parts of a static tuple, or none for a value that is no tuple
pub(crate) fn tuple_parts(v: &CanonValue) -> Option<Vec<CanonValue>> {
    match v.node() {
        Node::Seq(xs) => Some(xs.to_vec()),
        _ => None,
    }
}

/// The integer `v` is, when known
pub(crate) fn static_int(v: &CoreVal) -> Option<i32> {
    match v {
        CoreVal::Static(c) => match c.node() {
            Node::Int(i) => Some(i),
            _ => None,
        },
        CoreVal::Dynamic(..) => None,
    }
}

/// Whether the model value `x` is typed (`A_1`), which TLC compares with a value of another
/// kind only to fail: none where that is known only at run time
pub(crate) fn model_member(x: &CoreVal, typed_models: bool) -> Option<bool> {
    match x {
        CoreVal::Static(c) => match c.node() {
            Node::Model(m) => Some(m.model_type().is_some()),
            _ => None,
        },
        CoreVal::Dynamic(..) if typed_models => None,
        CoreVal::Dynamic(..) => Some(false),
    }
}

impl Spec<'_> {
    /// TLC's error `cause` raised here, as the halt that ends the path
    fn raise(&mut self, cause: FaultCause, label: String, expr: Option<ExprId>) -> Halt {
        match self.raising {
            Raising::Entry => Halt::from(DeclineReason::UnsupportedFeature {
                why: format!("a function entry that fails, which TLC may never build: {label}"),
            }),
            Raising::Unordered => Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr,
                why: format!(
                    "a test that fails on a member of a set whose order the syntax does not \
                     tell: {label}"
                ),
            }),
            Raising::Own
            | Raising::Liveness
            | Raising::Demoted
            | Raising::Sourced
            | Raising::Fingerprint
            | Raising::FingerprintDemoted => {
                Halt::Fails(Fails::Raise(self.site(cause, label, expr)))
            }
        }
    }
}

/// The text of a static string, or none for a value that is no string
pub(crate) fn static_str(v: &CanonValue) -> Option<String> {
    match v.node() {
        Node::Str(s) => Some(Reader.str_text(s).to_owned()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::{CompileOptions, CompileRequest, CompileTarget, schema};
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    #[test]
    fn failed_guards_preserve_their_cause_and_site() {
        let node = Expr::new(ExprKind::Lit(warpspec_sema::hir::Literal::Bool(false)));
        let at = Some(node.id());
        let mixed = Doubt::failed_guard(TrapReason::MixedKinds, "unlike keys", at);
        assert_eq!(mixed.trap, Some((TrapReason::MixedKinds, at)));
        assert!(mixed.needs_order());
        assert!(matches!(mixed.reason,
            DeclineReason::IdentitySensitive { expr, why, .. } if expr == at && why == "unlike keys"
        ));
        let capacity = Doubt::failed_guard(TrapReason::IntervalRoom, "interval length", at);
        assert_eq!(capacity.trap, Some((TrapReason::IntervalRoom, at)));
        assert!(matches!(capacity.reason,
            DeclineReason::LayoutLimit { why, .. } if why == "interval length"
        ));
    }

    #[test]
    fn a_discarded_outer_trial_undoes_inner_register_reads_and_writes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("NestedWrites.tla");
        let cfg = path.with_extension("cfg");
        std::fs::write(
            &path,
            r"---- MODULE NestedWrites ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == TLCSet(1, 1) /\ TLCSet(2, TLCGet(1)) /\ x = TLCGet(2)
Next == UNCHANGED x
Inv == x = 1
====",
        )
        .unwrap();
        std::fs::write(
            &cfg,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        let snapshot = startup(
            &path,
            &cfg,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| match outcome {
                StartupOutcome::Ready(ready) => Ok(ready.snapshot().unwrap().clone()),
                StartupOutcome::Settled(_) => panic!("expected a search"),
            },
        )
        .unwrap();
        for grant in [EffectGrant::Runtime, EffectGrant::Denied] {
            let input = snapshot
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(grant)))
                .unwrap();
            let layout =
                schema::infer_schema(analysis::analyze(&input, CompileOptions::default()).unwrap())
                    .unwrap();
            let polls = control::PollState::default();
            let control = Polling::new(&control::Unbounded, &polls);
            let facts = layout.program();
            let mut s = Spec::new(facts, layout.plan(), InitExpansion::Standard, control);
            s.regs = Some(input.startup.registers.iter().cloned().collect());
            let before = s.regs.clone();
            let st = St {
                mode: Mode::Init,
                primed: vec![None],
            };
            if grant == EffectGrant::Denied {
                assert!(matches!(
                    s.action_root(facts.search.init, &None, st),
                    Err(Halt::Decline(_))
                ));
            } else {
                let result = s
                    .init_trial(|s| {
                        let kept = s.init_trial(|s| {
                            s.action_root(facts.search.init, &None, st).map(Some)
                        })?;
                        assert!(kept.is_some() && s.init_reads);
                        let regs = s.regs.as_ref().unwrap();
                        for index in [1, 2] {
                            let value = regs[&StartupRegister::Index(index)].as_ref().unwrap();
                            assert!(matches!(value.node(), Node::Int(1)));
                        }
                        Ok(None::<Action>)
                    })
                    .unwrap();
                assert!(result.is_none());
            }
            assert_eq!(s.regs, before);
            assert!(!s.init_reads);
        }
    }
}
