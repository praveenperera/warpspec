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
//! The walk knows of the state only what the layout says it stores (`stored`)

mod action;
mod apply;
mod bags;
mod builtin;
mod deep;
mod entries;
mod env;
mod expansion;
pub(crate) mod folds;
mod guard;
mod join;
mod kinds;
mod lexical;
mod operand;
mod outcome;
mod product;
mod roots;
mod sets;
mod sites;
pub(crate) mod sorts;
mod steps;
mod stored;
mod tail;
mod undo;
mod value;
mod varying;

use crate::pipeline::DeclineRule;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use outcome::{admission, decline, too_large, unsupported};
use product::kept_domains;
use sites::Raising;
use undo::{Changes, Trial};
use varying::ModelTypes;
use warpspec_abi::FaultStage;
use warpspec_lir::budget::NodeBudget;
use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{Expr, ExprId, FreshVar, OpId, VarId};
use warpspec_sema::startup::{CompilerInput, StartupRegister};
use warpspec_value::canon::{AdmissionError, CanonValue, Held, Node, Read, Reader, Tree};

use super::admission::order_sensitive;
use super::analysis;
use super::analysis::{
    Capture, CaptureSlot, FrozenVars, PassedOperator, ProgramFacts, ShapeId, Shapes,
};
use super::control::{ControlledError, Polling};
use super::core_ir::{
    Action, Block, CoreBuilder, CoreProgram, EffectPhase, End, SiteCause, Stmt, TempId,
};
use super::schema::Layout;
use super::types::{CoreVal, DeclineReason, EffectGrant, LayoutPlan, Sort};

pub use env::Env;
pub use expansion::specialize;
pub(super) use expansion::unrolled;
pub(crate) use outcome::{Failing, Fails, Halt, judge_prefix, prefix};
pub(crate) use stored::{Registers, Stored};

/// How deep the specializer unfolds operator calls before it declines: recursion whose depth
/// static arguments do not bound is no loop this pass can lower
const MAX_UNFOLD: u32 = 256;

/// How many members of a set known at compile time get code of their own. A larger set is walked
/// by a loop
const MAX_UNROLL: usize = 4096;

/// The most members of a narrowed mask an action tests one by one. A loop walks every word of the
/// mask's universe and looks each member up, so a few tests cost less, while each one copies the
/// rest of the action
const MAX_NARROWED: usize = 4;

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
    /// The first action of a composition an ENABLED searches or a predicate tests. TLC builds
    /// its states with the walk Next takes, and keeps them only to start the second action
    Collect,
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
        matches!(self, Self::Next | Self::Collect | Self::Witness)
    }

    /// Whether each assigned value keeps the form TLC holds it in. Next's own assignments are
    /// facts of the variable
    fn keeps_forms(self) -> bool {
        matches!(self, Self::Collect | Self::Witness)
    }
}

/// Each branch owns its bindings. Clones share only the observations of a
/// binding already made before the branch
#[derive(Clone)]
pub(crate) struct St<'a> {
    mode: Mode,
    before: Before<'a>,
    /// The walk enters an action that TLC reached by no conjunct, so it is walked even where
    /// every variable is assigned
    entered: bool,
    primed: Vec<Option<Assignment<'a>>>,
}

/// The state a step starts from, which its unprimed variables name
#[derive(Clone)]
enum Before<'a> {
    /// The one the mode names
    Stored,
    /// What one path of a composition's first action assigned. TLC keeps the state as the path
    /// left it, neither complete nor normalized
    Walked {
        /// Tells the values names have here from those they have elsewhere
        id: env::FrameId,
        state: Rc<[Option<Assignment<'a>>]>,
    },
}

impl Before<'_> {
    fn id(&self) -> Option<env::FrameId> {
        match self {
            Self::Stored => None,
            Self::Walked { id, .. } => Some(*id),
        }
    }

    /// The same state for a search of its own, which enumerates no union assigned before it
    fn detached<'b>(&self) -> Before<'b> {
        match self {
            Self::Stored => Before::Stored,
            Self::Walked { id, state } => Before::Walked {
                id: *id,
                state: state.iter().map(detached).collect(),
            },
        }
    }
}

/// The search may build what it reads
fn detached<'b>(slot: &Option<Assignment<'_>>) -> Option<Assignment<'b>> {
    slot.as_ref().map(|x| {
        if let Some(set) = &x.facts.repeats {
            set.built.set(true);
        }
        Assignment {
            held: x.held.clone(),
            facts: Binding {
                form: x.facts.form.clone(),
                repeats: None,
            },
        }
    })
}

#[derive(Clone)]
struct Assignment<'a> {
    held: SlotValue,
    facts: Binding<'a>,
}

/// What TLC holds in a variable a path has assigned
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SlotValue {
    /// A value, which building cannot fail for
    Built(CoreVal),
    /// A value TLC has evaluated and not built, which building may fail for
    Unbuilt(SourceId),
}

impl From<CoreVal> for SlotValue {
    fn from(v: CoreVal) -> Self {
        Self::Built(v)
    }
}

impl SlotValue {
    fn built(&self) -> Option<&CoreVal> {
        match self {
            Self::Built(v) => Some(v),
            Self::Unbuilt(_) => None,
        }
    }
}

/// The place of an [`AssignedFrom`] in [`Spec::sources`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SourceId(usize);

/// The expression a path assigned, with the state it read before the assignment
struct AssignedFrom<'a> {
    value: env::Scoped<'a>,
    before: St<'a>,
}

/// What a path knows of a value it assigned besides the value
#[derive(Clone, Default)]
struct Binding<'a> {
    /// How TLC holds the value, where a witness search assigned it
    form: Option<Rc<analysis::ValueForm>>,
    /// Where the value may be a set that repeats members, how to list it
    repeats: Option<Rc<Repeating<'a>>>,
}

impl<'a> Binding<'a> {
    fn bind(&self, held: impl Into<SlotValue>) -> Assignment<'a> {
        Assignment {
            held: held.into(),
            facts: self.clone(),
        }
    }
}

impl<'a> St<'a> {
    /// `primed` built from the state `mode` names
    fn new(mode: Mode, primed: Vec<Option<Assignment<'a>>>) -> Self {
        Self {
            mode,
            before: Before::Stored,
            entered: false,
            primed,
        }
    }

    /// The same states for a search of its own, which enumerates no union assigned before it
    fn detached<'b>(&self) -> St<'b> {
        St {
            mode: self.mode,
            before: self.before.detached(),
            entered: self.entered,
            primed: self.primed.iter().map(detached).collect(),
        }
    }

    /// Whether an instance's variable read here names the slot of its own that an ENABLED's
    /// witness gives it, rather than its substitution
    fn holds_apart(&self, var: &FreshVar) -> bool {
        let slots = match (self.mode, &self.before) {
            (Mode::Primed | Mode::WitnessPrime, _) => self.primed.len(),
            (_, Before::Walked { state, .. }) => state.len(),
            (_, Before::Stored) => 0,
        };
        (var.slot as usize) < slots
    }

    /// Where `e'` is evaluated from here
    fn successor(&self) -> R<Self> {
        let mode = match self.mode {
            Mode::Next | Mode::Step => Mode::Primed,
            Mode::Collect | Mode::Witness => Mode::WitnessPrime,
            Mode::Edge => Mode::Post,
            Mode::Primed | Mode::WitnessPrime | Mode::Post => {
                return unsupported(
                    DeclineRule::UnsupportedActionEntry,
                    "a doubly primed expression",
                );
            }
            Mode::Candidate => {
                return unsupported(
                    DeclineRule::UnsupportedActionEntry,
                    "a primed expression in a CONSTRAINT",
                );
            }
            Mode::Init | Mode::State | Mode::View | Mode::Atom => {
                return unsupported(
                    DeclineRule::UnsupportedActionEntry,
                    "a primed expression outside an action",
                );
            }
        };
        Ok(St {
            mode,
            before: self.before.clone(),
            entered: self.entered,
            primed: self.primed.clone(),
        })
    }
}

impl Binding<'_> {
    fn witness(form: analysis::ValueForm) -> Self {
        Self {
            form: Some(Rc::new(form)),
            repeats: None,
        }
    }

    /// Whether a value TLC holds in this way is held in the other way too
    fn same(&self, other: &Self) -> bool {
        self.form == other.form && self.repeats.is_none() && other.repeats.is_none()
    }
}

/// An assigned set TLC may have left unbuilt, which it lists as written and with repeats until
/// it builds the set in place
struct Repeating<'a> {
    source: AssignedFrom<'a>,
    class: analysis::SetClass,
    /// The run-time loops around the assignment
    loops: u32,
    /// Whether something on the walk may have built it
    built: Rc<Cell<bool>>,
}

impl analysis::AssignedSorts for St<'_> {
    fn assigned_sort(&self, v: VarId) -> Option<Sort> {
        (self.primed.get(v.index())?.as_ref()?.held.built()).map(sorts::of)
    }
}

impl analysis::AssignedSorts for Before<'_> {
    fn assigned_sort(&self, v: VarId) -> Option<Sort> {
        match self {
            Self::Stored => None,
            Self::Walked { state, .. } => {
                (state.get(v.index())?.as_ref()?.held.built()).map(sorts::of)
            }
        }
    }
}

impl analysis::WitnessForms for St<'_> {
    fn assigned_form(&self, v: VarId) -> Option<analysis::ValueForm> {
        self.primed.get(v.index())?.as_ref()?.form()
    }

    fn assigned_class(&self, v: VarId) -> Option<analysis::SetClass> {
        self.primed.get(v.index())?.as_ref()?.class()
    }
}

impl analysis::WitnessForms for Before<'_> {
    fn assigned_form(&self, v: VarId) -> Option<analysis::ValueForm> {
        match self {
            Self::Stored => None,
            Self::Walked { state, .. } => state.get(v.index())?.as_ref()?.form(),
        }
    }

    fn assigned_class(&self, v: VarId) -> Option<analysis::SetClass> {
        match self {
            Self::Stored => None,
            Self::Walked { state, .. } => state.get(v.index())?.as_ref()?.class(),
        }
    }
}

impl Assignment<'_> {
    /// The form of this value alone, none where the facts of the variable tell of it
    fn form(&self) -> Option<analysis::ValueForm> {
        self.facts.form.as_deref().copied()
    }

    /// How TLC holds the set, where it may repeat members
    fn class(&self) -> Option<analysis::SetClass> {
        self.facts.repeats.as_ref().map(|set| set.class)
    }
}

type RegisterValue = Result<CanonValue, AdmissionError>;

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
    /// The only members each temporary may have, in TLC's order, where a filter with an answer
    /// known for every member left [`MAX_NARROWED`] or fewer of a mask's
    narrowed: HashMap<TempId, Rc<[CanonValue]>>,
    /// The temporaries that hold a value of a fingerprinted state, whose sets TLC has sorted
    fingerprinted: HashSet<TempId>,
    /// The value of each variable no step changes, where the initial states agree on it
    fixed: HashMap<VarId, CanonValue>,
    /// What the walked paths assigned without building it
    sources: Vec<Rc<AssignedFrom<'a>>>,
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
    /// The values of the definitions that read no variable, by what else decides them
    constants: HashMap<OpId, Vec<value::Constant>>,
    /// The recursive definitions being unfolded, innermost last
    levels: Vec<apply::Level>,
    /// What recursive definitions that read no variable gave
    calls: deep::Calls,
    /// The stages of the recursion on known arguments around the current point
    stages: Option<deep::Stages<'a>>,
    /// The innermost recursion being unfolded that a loop may run instead
    unfolded: Option<tail::Unfolded>,
    entries: entries::LazyListings,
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
    /// What is written out of the code a program may write once
    written: expansion::Written,
    /// Whether a conditional copied the rest of a path, or a function its body, that
    /// [`expansion::Written::Once`] might write once
    copies: bool,
    /// Whether the body of a function runs in a loop, which keeps less of each entry than a copy
    /// for each key does
    walks_keys: bool,
    /// Whether a recursion was unfolded past the calls the values of its first one allow
    deepens: bool,
    /// The traps for a result wider than an integer register. Each depends on nothing but the
    /// result, so it stops the run at the same value however the code around it is written
    overflows: Vec<super::core_ir::FaultSiteId>,
    /// The conditionals whose branches do not join
    unjoined: HashSet<ExprId>,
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
    models: Option<Rc<[CanonValue]>>,
    /// Whether TLC may hold a set it has not listed in the member being tested
    unlisted: bool,
    /// Whether TLC may not have listed the set a member is being tested against
    doubted: bool,
    /// Which classes TLC may hold the functions of the values compared now in
    functions: Held,
    /// Whether a set TLC may hold by its parts or its members was tested as either
    /// ([`Self::either_form`], [`Self::agreed_keys`])
    tested_untold: bool,
    /// Whether a set TLC keeps by its parts had no members here, so that no sort shows the kinds
    /// those parts fail on
    parts_lost: bool,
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

impl<'a> Spec<'a> {
    fn definition(&self, e: &'a Expr, entry: Entry) -> R<&'a Expr> {
        Ok(match analysis::application(self.input, e, entry)? {
            analysis::Application::Operator(analysis::OperatorCall::Global(op, [])) => {
                &self.input.program.ops[op].body
            }
            _ => e,
        })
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
            fingerprinted: HashSet::new(),
            narrowed: HashMap::new(),
            fixed: HashMap::new(),
            sources: Vec::new(),
            frames: env::FrameAlloc::default(),
            changes: None,
            primed_reads: Vec::new(),
            names: vec![Vec::new()],
            joined: 0,
            kept_domains: kept_domains(input),
            constants: HashMap::new(),
            levels: Vec::new(),
            calls: deep::Calls::new(),
            stages: None,
            unfolded: None,
            entries: entries::LazyListings::default(),
            guards: 0,
            order: OperandOrder::OnDemand,
            target: FunctionTarget::Reduce,
            effects: input.request.target().effects(),
            b: CoreBuilder::new(),
            stage: FaultStage::Next,
            raising: Raising::Own,
            phase: EffectPhase::Init,
            branching: HashSet::new(),
            written: expansion::Written::Copied,
            copies: false,
            walks_keys: false,
            deepens: false,
            overflows: Vec::new(),
            unjoined: HashSet::new(),
            changing: false,
            in_method: false,
            loops: 0,
            depth: 0,
            unlisted: false,
            doubted: false,
            functions: Held::ANY,
            tested_untold: false,
            parts_lost: false,
            types: ModelTypes::of(
                models.as_deref(),
                input.names.iter().chain(input.made_models),
            ),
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

    /// Whether an unprimed variable of `st` is read from a state TLC fingerprinted whole. A
    /// VIEW fingerprints only its own value, a random walk fingerprints nothing, and an
    /// invariant also runs on the successors a constraint prunes before their fingerprint
    fn reads_fingerprinted(&self, st: &St<'_>) -> bool {
        let plan = &self.input.plan;
        if matches!(st.before, Before::Walked { .. })
            || plan.view.is_some()
            || self.input.config.admission == warpspec_sema::startup::StateAdmission::RandomWalk
        {
            return false;
        }
        match st.mode {
            Mode::Next | Mode::Step | Mode::Edge => true,
            Mode::Collect | Mode::Witness if self.phase == EffectPhase::Successor => true,
            Mode::Collect | Mode::Witness if self.phase != EffectPhase::State => false,
            Mode::State | Mode::Collect | Mode::Witness | Mode::Atom => {
                let checks = &self.input.checks;
                self.raising == Raising::Liveness
                    || (checks.constraints.is_empty() && checks.action_constraints.is_empty())
            }
            Mode::Init
            | Mode::WitnessPrime
            | Mode::View
            | Mode::Candidate
            | Mode::Primed
            | Mode::Post => false,
        }
    }

    /// All form queries read the same witness bindings, including queries in membership
    fn form_scope<'s>(&'s self, st: &'s St<'_>) -> analysis::FormScope<'s> {
        let scope = analysis::FormScope::new(&self.facts.forms, &self.facts.recursion, self.target)
            .fingerprinted(
                self.reads_fingerprinted(st),
                self.input.plan.symmetry.is_some(),
            )
            .sorted(self.plain_sorts(st), self.primed_sorts(st));
        let scope = match st.before {
            Before::Stored => scope,
            Before::Walked { .. } => scope.walked(&st.before),
        };
        match st.mode {
            Mode::WitnessPrime => scope.primed(st),
            Mode::Collect | Mode::Witness => scope.witness(st),
            _ => scope,
        }
    }

    /// [`Self::form_scope`] of a walk over a set, which knows the sets the path assigned
    fn walk_scope<'s>(&'s self, st: &'s St<'_>) -> analysis::FormScope<'s> {
        self.form_scope(st).assigned(st, st.mode == Mode::Init)
    }

    /// What the path assigned in `x`, for a use that may build it in place
    fn read_assignment(&mut self, x: &Assignment<'_>) -> SlotValue {
        if let Some(set) = &x.facts.repeats
            && !set.built.replace(true)
            && let Some(log) = &mut self.changes
        {
            log.built.push(set.built.clone());
        }
        x.held.clone()
    }

    /// The sorts of what [`Self::read_var`] reads
    fn plain_sorts<'s>(&'s self, st: &'s St<'_>) -> analysis::SlotSorts<'s> {
        match st.mode {
            Mode::Next
            | Mode::Collect
            | Mode::Witness
            | Mode::State
            | Mode::View
            | Mode::Step
            | Mode::Atom
            | Mode::Edge
                if matches!(st.before, Before::Walked { .. }) =>
            {
                analysis::SlotSorts::Assigned(&st.before)
            }
            Mode::Init | Mode::Candidate | Mode::Primed | Mode::WitnessPrime => {
                analysis::SlotSorts::Assigned(st)
            }
            Mode::Next
            | Mode::Collect
            | Mode::Post
            | Mode::Witness
            | Mode::State
            | Mode::View
            | Mode::Step
            | Mode::Atom
            | Mode::Edge => analysis::SlotSorts::Stored(&self.layout.schema),
        }
    }

    /// The sorts of what [`Self::read_primed`] reads
    fn primed_sorts<'s>(&'s self, st: &'s St<'_>) -> analysis::SlotSorts<'s> {
        match st.mode {
            Mode::Next | Mode::Collect | Mode::Witness | Mode::Step => {
                analysis::SlotSorts::Assigned(st)
            }
            Mode::Edge => analysis::SlotSorts::Stored(&self.layout.schema),
            Mode::Candidate
            | Mode::Primed
            | Mode::WitnessPrime
            | Mode::Post
            | Mode::Init
            | Mode::State
            | Mode::View
            | Mode::Atom => analysis::SlotSorts::Unknown,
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
            let values = super::core_ir::agreed(init, &frozen, self.tree, self.control)?;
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
        // some operations install conditional traps directly, without returning a decline
        if matches!(result, Ok(_) | Err(Halt::Fails(_))) && self.b.sites()[first..].iter().any(|site| {
            matches!(site.cause, SiteCause::Trap { reason, .. } if order_sensitive(reason))
        }) {
            result = unsupported(DeclineRule::UnprovenOperation, "a Java operand with an unresolved evaluation order");
        }
        result.map_err(|halt| match halt {
            Halt::Decline(decline) if decline.needs_order() => {
                Halt::Decline(decline.for_whole_check())
            }
            halt @ (Halt::Fails(_) | Halt::Decline(_) | Halt::Halted(_)) => halt,
        })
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
    fn environment(&mut self, frames: &[Capture<'a>]) -> R<Env<'a>> {
        self.captured(frames, env::Evaluation::MayShare)
    }

    fn captured(&mut self, frames: &[Capture<'a>], origin: env::Evaluation) -> R<Env<'a>> {
        let mut env = None;
        for frame in frames {
            env = match frame {
                Capture::Slots(slots) => {
                    let mut bound = Vec::with_capacity(slots.len());
                    let mut all_values = true;
                    for slot in slots {
                        match slot {
                            CaptureSlot::Value(v) => {
                                bound.push(env::Bound::value(CoreVal::Static((*v).clone())));
                            }
                            CaptureSlot::Argument(expr, inner) => {
                                all_values = false;
                                if self.facts.effects.at(expr.id()).any() {
                                    return Err(Halt::Decline(
                                        super::admission::Decline::check(
                                            DeclineReason::UnsupportedEffect {
                                                op: None,
                                                why: "a captured argument with effects, which TLC evaluates at each use".into(),
                                            },
                                        ),
                                    ));
                                }
                                let inner_env = self.captured(inner, origin)?;
                                bound.push(env::Bound::Lazy(env::LazyArgument::new(
                                    expr, &inner_env, self.loops,
                                )));
                            }
                            CaptureSlot::Operator(op, inner) => {
                                all_values = false;
                                let inner_env = self.captured(inner, origin)?;
                                let op = match op {
                                    PassedOperator::Written(e) => value::operator(e, &inner_env),
                                    PassedOperator::Definition(d) => {
                                        Some(env::Callable::Let(d, inner_env))
                                    }
                                };
                                let Some(op) = op else {
                                    return unsupported(
                                        DeclineRule::DeferredCapture,
                                        "a captured operator nothing defines",
                                    );
                                };
                                bound.push(env::Bound::Op(op));
                            }
                        }
                    }
                    let source = if all_values {
                        env::Source::Startup
                    } else {
                        env::Source::Unknown
                    };
                    self.push_env_from(&env, bound, source)
                }
                Capture::Definitions { group, walked } => {
                    origin.bind_as(*walked, &mut self.frames, group, &env)
                }
            };
        }
        Ok(env)
    }

    fn bool(&self, b: bool) -> CoreVal {
        CoreVal::Static(self.tree.bool(b))
    }

    fn vector_limit(&self) -> u64 {
        warpspec_value::value_vec_limit(self.input.config.max_set_size)
    }

    /// TLC checks the capacity of each growing ValueVec independently.
    fn lists(&self, entries: Option<u64>, expr: Option<ExprId>) -> R<()> {
        let limit = self.vector_limit();
        match entries {
            Some(n) if n <= limit => Ok(()),
            Some(_) | None => Err(DeclineReason::UnboundedSet {
                expr,
                entries,
                limit,
            }
            .into()),
        }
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

/// The members of a static set, or none for a value that is no set
pub(crate) fn members(v: &CanonValue) -> Option<Vec<CanonValue>> {
    match v.node() {
        Node::Set(xs) => Some(xs.to_vec()),
        _ => None,
    }
}

/// Whether `v` is a set, also one TLC fails to sort
pub(crate) fn is_set(v: &CanonValue) -> bool {
    matches!(v.node(), Node::Set(_) | Node::Unsorted(_))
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

/// The text of a static string, or none for a value that is no string
pub(crate) fn static_str(v: &CanonValue) -> Option<String> {
    match v.node() {
        Node::Str(s) => Some(Reader.str_text(s).to_owned()),
        _ => None,
    }
}
