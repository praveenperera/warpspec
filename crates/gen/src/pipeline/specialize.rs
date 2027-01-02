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
mod entries;
mod env;
mod expansion;
mod folds;
mod guard;
mod json;
mod kinds;
mod lazy;
mod lexical;
mod order;
mod outcome;
mod product;
mod roots;
mod sets;
mod shown;
mod sites;
pub(crate) mod sorts;
mod steps;
mod stored;
mod undo;
mod unlisted;
mod value;
mod varying;

use crate::pipeline::DeclineRule;
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use outcome::{admission, decline, too_large, unsupported};
use product::kept_domains;
use sites::Raising;
use undo::{Changes, Trial};
use varying::ModelTypes;
use warpspec_abi::{FaultStage, RunRegister};
use warpspec_lir::budget::NodeBudget;
use warpspec_sema::evaluation::{Entry, FunctionTarget};
use warpspec_sema::hir::{Expr, ExprId, VarId};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::{AdmissionError, CanonValue, Node, Read, Reader, Tree};

use super::admission::order_sensitive;
use super::analysis;
use super::analysis::{Capture, FrozenVars, ProgramFacts, ShapeId, Shapes};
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

/// How many members a set known at compile time may have for the specializer to list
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
    /// How many run-time loops are around it
    loops: u32,
    facts: Binding<'a>,
    order: order::WalkOrder,
}

#[derive(Clone)]
enum Binding<'a> {
    Stored,
    Witness(Rc<WitnessValue<'a>>),
    /// The value holds a set TLC cannot list, so the assignment's own stands for nothing
    Unlisted(unlisted::Unlisted),
}

impl<'a> Binding<'a> {
    fn bind(&self, value: CoreVal, loops: u32) -> Assignment<'a> {
        Assignment {
            value,
            loops,
            facts: self.clone(),
            order: order::WalkOrder::Unknown,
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
            Binding::Stored | Binding::Unlisted(_) => None,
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
<<<<<<< HEAD
    /// Whether the value is one TLC cannot list
    fn unlisted(&self) -> bool {
        matches!(self.facts, Binding::Unlisted(_))
    }

    /// The value, where it can be read
    fn observe(&self) -> R<&CoreVal> {
        match &self.facts {
            Binding::Witness(w) => {
                if let Some(union) = &w.union {
                    union.order.set(UnionOrder::Observed);
                }
            }
            Binding::Stored => {}
            Binding::Unlisted(_) => {
                return unsupported(DeclineRule::LazyValue, "a read of a set TLC cannot list");
            }
||||||| 3e86a7b80
    fn observe(&self) -> &CoreVal {
        if let Binding::Witness(w) = &self.facts
            && let Some(union) = &w.union
        {
            union.order.set(UnionOrder::Observed);
=======
    fn observe(&self) -> &CoreVal {
        self.order.used();
        if let Binding::Witness(w) = &self.facts
            && let Some(union) = &w.union
        {
            union.order.set(UnionOrder::Observed);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
        Ok(&self.value)
    }
}

type RegisterValue = Result<CanonValue, AdmissionError>;

/// The registers Init's walk reads and writes as it goes
#[derive(Clone, Debug, PartialEq)]
struct InitRegisters {
    values: BTreeMap<RunRegister, RegisterValue>,
    /// Whether Init writes a register, so that a read means another value later in the walk
    change: bool,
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
    /// The only members each temporary may have, in TLC's order, where a filter with an answer
    /// known for every member left [`MAX_NARROWED`] or fewer of a mask's
    narrowed: HashMap<TempId, Rc<[CanonValue]>>,
    /// The value of each variable no step changes, where the initial states agree on it
    fixed: HashMap<VarId, CanonValue>,
    /// Unprimed source while specializing a right operand.
    intermediate: Option<St<'a>>,
    /// The states an action reads the levels of where the walk stands, none in the search for a
    /// witness, which the check evaluates as often as it likes
    action_levels: Option<action::ActionLevels>,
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
    /// The evaluations of names with effects that may come before this point
    evaluations: lazy::Evaluations,
    /// The loops around this point that share the effects written now, as [`super::core_ir::Loops`]
    sharing: u64,
    /// How many register writes the walk has written
    register_writes: u32,
    /// The recursive definitions being unfolded, innermost last
    levels: Vec<apply::Level>,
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
    /// Whether the walk reads `v` in the successor for the `<<A>>_v` of an ENABLED, where TLC
    /// names a variable A left unassigned with an error of its own
    changing: bool,
    /// Whether the walk is inside an operator a module's Java called ([`Self::callback`])
    in_method: bool,
    /// Whether the search may generate a state. Without one, nothing evaluates Next or a check
    reaches_states: bool,
    /// How many conditions known only at run time guard the current point
    guards: u32,
    order: OperandOrder,
    /// TLC leaves constructors in the target of a function application lazy
    target: FunctionTarget,
    /// Operator calls unfolded around the current point
    depth: u32,
    types: ModelTypes,
    /// Every model value a run may name, none where some constant has no canonical form
    models: Option<CanonValue>,
    /// Whether TLC may hold a set it has not listed in the member being tested
    unlisted: bool,
    /// The registers as Init's walk, which runs in TLC's order, has left them; none outside
    /// Init and its constraints, where registers are read at run time
    regs: Option<InitRegisters>,
    /// What Init and startup left in each register they set. The search writes only integers, so
    /// a register they left unset holds one once it is set
    init_left: BTreeMap<RunRegister, LeftByInit>,
    /// Whether Init read a register, which a run replaying Init would have to read from the
    /// registers startup left
    init_reads: bool,
}

/// What a register holds when the search starts
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LeftByInit {
    Integer,
    /// A value the runtime's registers cannot hold
    Other,
}

impl LeftByInit {
    fn of(value: &RegisterValue) -> Self {
        match value {
            Ok(v) if matches!(v.node(), Node::Int(_)) => Self::Integer,
            Ok(_) | Err(_) => Self::Other,
        }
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
            narrowed: HashMap::new(),
            fixed: HashMap::new(),
            intermediate: None,
            action_levels: Some(action::ActionLevels::NEXT),
            frames: env::FrameAlloc::default(),
            changes: None,
            primed_reads: Vec::new(),
            names: vec![Vec::new()],
            evaluations: lazy::Evaluations::default(),
            sharing: 0,
            register_writes: 0,
            joined: 0,
            kept_domains: kept_domains(input),
            levels: Vec::new(),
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
            changing: false,
            in_method: false,
<<<<<<< HEAD
            reaches_states: true,
            loops: 0,
||||||| 3e86a7b80
            loops: 0,
=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            depth: 0,
            unlisted: false,
            types: ModelTypes::of(models.as_ref(), input.names.iter().chain(input.made_models)),
            models,
            regs: None,
            init_left: BTreeMap::new(),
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
            Mode::Next | Mode::Witness | Mode::Step | Mode::Edge if self.intermediate.is_some() => {
                false
            }
            Mode::Next if self.phase != EffectPhase::State => true,
            Mode::Step | Mode::Edge => true,
            Mode::Witness if self.phase == EffectPhase::Successor => true,
            Mode::Witness if matches!(self.phase, EffectPhase::Init | EffectPhase::InitCheck) => {
                false
            }
            Mode::Next | Mode::State | Mode::Witness | Mode::Atom => {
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
        let scope = analysis::FormScope::new(
            &self.facts.forms,
            &self.facts.recursion,
            self.facts.held_functions.kept(),
            self.target,
        )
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

    /// The results of two arms of which a run takes one, so neither follows the other's effects
    fn either<T, U>(
        &mut self,
        first: impl FnOnce(&mut Self) -> R<T>,
        second: impl FnOnce(&mut Self) -> R<U>,
    ) -> R<(T, U)> {
        let before = self.evaluations.clone();
        let first = first(self)?;
        let after = std::mem::replace(&mut self.evaluations, before);
        let second = second(self)?;
        self.evaluations.join(after);
        Ok((first, second))
    }

    /// Runs `f` where a run comes only under a condition known at run time
    fn conditional<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.guards += 1;
        let before = self.collected().copied();
        let r = f(self);
        if let (Some(met), Some(before)) = (self.collected(), before) {
            *met = met.or(before);
        }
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
        self.frames.loops += 1;
        let r = self.conditional(|s| {
            if let Some(met) = s.collected() {
                *met = met.or(action::Met::Yes);
            }
            f(s)
        });
        self.frames.loops -= 1;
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
