//! Region-based Core IR, its builder, and the verifier every program passes before lowering
//!
//! Specialization writes a [`CoreProgram`]: control flow as nested regions, each with ordered
//! statements and one terminator, so the point where a path ends, where it generates a
//! successor and where a constraint prunes it are part of the program rather than predicted by
//! the walk that wrote it.
//!
//! - A value is computed by a [`Block`]: statements, then [`End::Yield`] or [`End::Raise`].
//!   A conditional value is a [`Stmt::If`] whose arms are blocks; each arm that yields assigns
//!   the one join temporary the `If` defines, and an arm that raises never reaches it. Nothing
//!   an arm binds is visible after the `If`.
//! - An action is an [`Action`] tree: ordered statements ([`Action::Do`]), a choice whose
//!   alternatives run in order ([`Action::Choose`]), a run-time loop ([`Action::ForEach`]), a
//!   failure ([`Action::Raise`]), a disabled path, or the generation of one successor
//!   ([`Action::Generate`]). A path generates at most once, as `Generate` ends it.
//! - A generated successor is complete or not ([`Generated`]); a complete one is judged by
//!   the constraints in order ([`Judge`]), the first false one pruning it with no constraint
//!   after it evaluated, an error in one raising on the candidate.
//! - `ENABLED` is a statement ([`Stmt::Witness`]) over an action region whose paths end in
//!   [`Action::Found`] instead of a successor: the first witness ends the search. An action
//!   quantified over a set known only at run time counts the paths of each member's instead.
//! - What the liveness pass reads are Booleans of their own ([`LiveProgram`]): a block over one
//!   state or over a step, whose checks stop the pass at that atom.
//!
//! Every effect carries its phase and, where the runtime counts it, its number in walk order
//! ([`EffectSite`]), so lowering reads the numbering and never recounts it.
//!
//! Common subexpression elimination is exact: a pure node is reused only when an equal node,
//! compared structurally over `(CoreExpr, Sort)`, was bound in the current scope or one
//! enclosing it. Every temporary is defined once and every node is pure, so an
//! earlier equal binding that dominates the use is the same value, computed past the same
//! checks; the verifier proves the dominance. A binding made inside an arm, branch or loop is
//! forgotten when it closes. So that the arms of a check share what they read, a block may
//! lift its cheap total nodes ([`CoreBuilder::lift_block`]): each is bound in the outermost
//! scope of the block that has its operands, and nothing that may stop, loop over a set or have
//! an effect moves.
//!
//! [`verify_core`] is the only way to a [`VerifiedCore`], which is all lowering accepts

#![deny(clippy::wildcard_enum_match_arm)]

pub(crate) mod emission;
mod initial;
mod term;
mod unread;
mod verify;
pub(crate) mod visit;

use crate::pipeline::DeclineRule;
use visit::{Seen, Visit};

use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ops::ControlFlow;
use std::rc::Rc;

use warpspec_abi::RunRegister;
use warpspec_lir::ir::CheckUses;
use warpspec_sema::hir::{ExprId, VarId};
use warpspec_sema::startup::{ActionArgs, CapturedScope, Compound, StartupRegister, TemporalTest};
use warpspec_value::ResourceStop;
use warpspec_value::canon::{CanonValue, Node};

use super::admission::DeclineReason;
use super::control::{ControlledError, Polling};
pub use super::schema::Sort;
pub(super) use initial::registers_set;
pub use initial::{Initial, InitialSource, Opening};
pub use term::{
    ArenaOp, BitOp, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, FaultSite, FaultSiteId,
    SetExpr, SetOp, SetSource, SiteCause, TempId, Trap,
};
pub use verify::{CoreVerifyError, VerifiedCore, VerifiedProgram, verify_core, verify_program};

/// Where an effect runs, which decides how the runtime numbers it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectPhase {
    /// Init's own evaluation, which a run does again by its place in Init's order
    Init,
    /// A CONSTRAINT on an initial state, numbered as `warpspec_abi::InitEffect::Check`
    InitCheck,
    /// An action of Next or a constraint on its successor, done once per state expanded
    Successor,
    /// An invariant on one state, done each time the search checks it. The VIEW, the atoms of
    /// temporal checks and the PROPERTIES of an initial state share it and have no effects, as the
    /// search evaluates them as often as it likes
    State,
    /// A `[][A]_v` PROPERTY on one step, done each time the search checks it
    Step,
}

/// An effect's phase and, for a [`EffectPhase::Successor`] effect, its number: effects are
/// numbered from 1 in walk order across Next's slots. One inside a run-time loop has one number
/// for every iteration, which lowering tells apart by their place in the loop
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EffectSite {
    pub phase: EffectPhase,
    pub number: Option<u64>,
    /// Whether an earlier walk of the same expressions wrote this effect under this number, so
    /// the runtime, which does a number once for each state expanded, does it only where that one
    /// did not run
    pub again: bool,
    pub loops: Loops,
}

/// The run-time loops around an effect
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Loops {
    /// How many there are
    pub around: u32,
    /// Those whose iterations share the effect, by place from the outermost: the loops between a
    /// name and a use of it, where TLC evaluates the name once
    pub shared: u64,
}

impl Loops {
    /// How many tell one occurrence of the effect from another
    pub fn counted(self) -> u32 {
        self.around - self.shared.count_ones()
    }

    /// Whether the iterations of the loop at `place` share the effect
    pub fn shares(self, place: u32) -> bool {
        1u64.checked_shl(place)
            .is_some_and(|bit| self.shared & bit != 0)
    }
}

/// What TLC writes an operand of a print as: the text of its values, and around them the text of
/// what TLC prints by its description, as `Nat`
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Shown<V = CoreVal>(Vec<ShownPart<V>>);

/// A part of a printed operand
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ShownPart<V = CoreVal> {
    Text(String),
    /// A value, written as TLC writes it on one line
    Value(V),
}

impl<V> From<V> for Shown<V> {
    fn from(v: V) -> Self {
        Self(vec![ShownPart::Value(v)])
    }
}

impl<V> Shown<V> {
    /// `text` alone
    pub fn text(text: &str) -> Self {
        Self(vec![ShownPart::Text(text.into())])
    }

    /// `parts` between `open` and `close`, with a comma between each two
    pub fn list(open: &str, parts: Vec<Self>, close: &str) -> Self {
        let mut out = vec![ShownPart::Text(open.into())];
        for (i, part) in parts.into_iter().enumerate() {
            if i > 0 {
                out.push(ShownPart::Text(", ".into()));
            }
            out.extend(part.0);
        }
        out.push(ShownPart::Text(close.into()));
        Self(out)
    }

    pub fn parts(&self) -> &[ShownPart<V>] {
        &self.0
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().filter_map(|part| match part {
            ShownPart::Text(_) => None,
            ShownPart::Value(v) => Some(v),
        })
    }

    /// The operand with `f` of each value
    pub fn try_map<W, E>(&self, mut f: impl FnMut(&V) -> Result<W, E>) -> Result<Shown<W>, E> {
        let parts = self.0.iter().map(|part| {
            Ok(match part {
                ShownPart::Text(text) => ShownPart::Text(text.clone()),
                ShownPart::Value(v) => ShownPart::Value(f(v)?),
            })
        });
        parts.collect::<Result<_, E>>().map(Shown)
    }

    /// The whole text, where `shown` gives the text of every value
    pub fn written(&self, mut shown: impl FnMut(&V) -> Option<String>) -> Option<String> {
        (self.0.iter())
            .map(|part| match part {
                ShownPart::Text(text) => Some(text.clone()),
                ShownPart::Value(v) => shown(v),
            })
            .collect()
    }
}

/// The register startup left under `key`, none for a name or a number no compiled search reads
pub fn run_register(key: &StartupRegister) -> Option<RunRegister> {
    match key {
        StartupRegister::Index(i) => u32::try_from(*i).ok().map(RunRegister::Index),
        StartupRegister::Named(_) => None,
    }
}

/// An ordered effect with no result, over Core operands or their frozen values
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Effect<V = CoreVal> {
    /// `Print(value, label)`: the label's text, then the value's
    Print { label: Shown<V>, value: Shown<V> },
    /// `PrintT(value)`
    PrintT { value: Shown<V> },
    /// `TLCSet(key, value)`
    WriteRegister { key: RunRegister, value: V },
}

/// What a [`Stmt::Let`] binds
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Def {
    /// A pure node over operands already defined; a partial one (`\div`, `%`, application,
    /// `Head`, `Tail`) follows the check that guards it or is total on its operands
    Expr(CoreExpr),
    /// `TLCGet(key)` of an integer register: an effect whose result binds like any other. It
    /// follows a check of [`Def::RegisterSet`] unless every run sets the register before it. A
    /// count of witnesses is 0 until it is set, and needs no check
    ReadRegister { key: RunRegister, site: EffectSite },
    /// Whether register `key` is set, read where the walk stands
    RegisterSet { key: RunRegister, site: EffectSite },
    /// `TLCGet("level")`, which no effect changes during one expansion
    ReadLevel(LevelOf),
}

/// The state whose level an expression reads
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelOf {
    /// The state Next expands
    Expanded,
    /// A successor of that state, or an initial state where the search expands none
    Checked,
    /// A state this many steps past the one Next expands, which the right action of a
    /// composition nested in another starts from
    Composed(u32),
}

/// One ordered statement of a region
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Stmt {
    /// Binds `dst`, defined here and nowhere else
    Let { dst: TempId, sort: Sort, def: Def },
    /// Raises `site` unless `cond` holds: a partial operation's ordered failure edge
    Check { cond: CoreVal, site: FaultSiteId },
    /// An ordered effect
    Effect { effect: Effect, site: EffectSite },
    /// A conditional value: each arm that yields assigns `join`, the only binding of either
    /// arm visible after the `If`
    If {
        cond: CoreVal,
        join: TempId,
        sort: Sort,
        then: Block,
        els: Block,
    },
    /// An ordered loop whose yielding iterations update `acc` and whose faults stop the walk
    Fold {
        acc: TempId,
        plan: FoldPlan,
        body: Block,
    },
    /// Walks the paths of the action region `search` in order, each witness of which ends in
    /// [`Action::Found`], and binds the result of its search
    Witness { dst: TempId, search: WitnessPlan },
}

/// A search for successful paths, with no successor sink or packed multiplicity
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WitnessPlan {
    /// How successful paths contribute to the result
    pub seek: Seek,
    /// Every successful path ends at `Found`
    pub body: Box<Action>,
}

/// What a [`Stmt::Witness`] binds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Seek {
    /// Whether there is a witness, looking no further than the first, as ENABLED does
    Any,
    /// How many there are, as an integer that stays at [`MANY`] from there on
    Count,
}

impl Seek {
    /// The sort of what it binds
    pub fn sort(self) -> Sort {
        match self {
            Seek::Any => Sort::Bool,
            Seek::Count => Sort::Int,
        }
    }
}

/// The most witnesses [`Seek::Count`] tells apart
pub const MANY: i32 = 1 << 15;

impl Stmt {
    /// The temporary visible after the statement that it binds
    fn binds(&self) -> Option<TempId> {
        match self {
            Self::Let { dst, .. } | Self::Witness { dst, .. } => Some(*dst),
            Self::If { join, .. } => Some(*join),
            Self::Fold { acc, .. } => Some(*acc),
            Self::Check { .. } | Self::Effect { .. } => None,
        }
    }

    /// A Boolean fold over run-time domains, stopping on the first decisive result
    pub(crate) fn quantifier(acc: TempId, forall: bool, plan: IterPlan, body: Block) -> Self {
        Self::Fold {
            acc,
            plan: FoldPlan::Quantifier { forall, plan },
            body,
        }
    }
}

/// How the accumulator starts, when it is visible and what stops iteration
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FoldPlan {
    /// The initial Boolean is also the only result that permits another iteration
    Quantifier { forall: bool, plan: IterPlan },
    /// The body reads the seed on the first iteration and the previous yield thereafter
    Value {
        sort: Sort,
        seed: CoreVal,
        source: FoldSource,
    },
}

/// A value fold visits a domain or repeats the body for each copy of one bag key
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FoldSource {
    /// The members in the order of a proven listing
    Members(IterPlan),
    /// Raise at this key if its multiplicity is not positive
    Copies {
        count: CoreVal,
        invalid: FaultSiteId,
    },
}

/// Ordered statements and the one way they end
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub end: End,
}

/// How a block ends: a normal edge with its value, a fault, which has no value, or a
/// conditional whose arms end as the block would
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum End {
    Yield(CoreVal),
    Raise(FaultSiteId),
    If {
        cond: CoreVal,
        then: Box<Block>,
        els: Box<Block>,
    },
}

/// One bound of an [`IterPlan`]: the member it binds and the domain, evaluated before the plan
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bound {
    pub elem: TempId,
    pub sort: Sort,
    pub domain: Domain,
}

/// What a bound ranges over
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Domain {
    /// The members of a set value
    Set(CoreVal),
    /// The integers `lo..hi` upward, none where `hi` is below `lo`, never held as a set
    Interval { lo: CoreVal, hi: CoreVal },
}

impl Domain {
    /// The domain's operands, in the order they were evaluated
    pub fn operands(&self) -> impl Iterator<Item = &CoreVal> {
        let (first, second) = match self {
            Self::Set(set) => (set, None),
            Self::Interval { lo, hi } => (lo, Some(hi)),
        };
        std::iter::once(first).chain(second)
    }
}

/// Iteration over the product of run-time domains in TLC's `ContextEnumerator` order: the
/// first bound varies fastest
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IterPlan {
    pub bounds: Vec<Bound>,
}

/// How an action may use its iteration domains
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LoopPlan {
    /// Visit each context in order
    Enumerate(IterPlan),
    /// A factor of a universal guard product too large to enumerate
    FactoredGuard(IterPlan),
}

impl std::ops::Deref for LoopPlan {
    type Target = IterPlan;

    fn deref(&self) -> &IterPlan {
        match self {
            Self::Enumerate(plan) | Self::FactoredGuard(plan) => plan,
        }
    }
}

impl std::ops::DerefMut for LoopPlan {
    fn deref_mut(&mut self) -> &mut IterPlan {
        match self {
            Self::Enumerate(plan) | Self::FactoredGuard(plan) => plan,
        }
    }
}

/// An action region
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    /// The path generates nothing
    Disabled,
    /// The path stops at a fault before generating
    Raise(FaultSiteId),
    /// Ordered statements, then the rest of the path
    Do(Vec<Stmt>, Box<Action>),
    /// Alternatives in order, each from the same point; each runs unless the run stopped
    Choose(Vec<Action>),
    If {
        cond: CoreVal,
        then: Box<Action>,
        els: Box<Action>,
    },
    /// The body once per context of the plan, in its order
    ForEach { plan: LoopPlan, body: Box<Action> },
    /// One generated successor, which ends the path
    Generate(Generated),
    /// A witness of the [`Stmt::Witness`] this region belongs to
    Found,
}

/// A generated successor
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Generated {
    /// Top-level composition counts an intermediate without checking or emitting it.
    Intermediate,
    /// TLC counts it and stops: a variable is left unassigned. `site` names TLC's error
    Incomplete {
        assigned: Vec<Option<CoreVal>>,
        site: FaultSiteId,
    },
    /// Every variable assigned, judged by the constraints
    Complete { state: Vec<CoreVal>, judge: Judge },
}

/// The constraints on a complete candidate, in order
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Judge {
    /// An initial constraint that can raise, numbered before constant folding
    Constraint {
        index: usize,
        check: Box<Judge>,
    },
    /// Every constraint holds
    Keep,
    /// A constraint is false: the candidate is generated and dropped
    Prune,
    /// A constraint raised on the candidate, which TLC counted
    Raise(FaultSiteId),
    /// Every constraint holds, and TLC fails as it lists the candidate's values to fingerprint
    /// it. The state stands in for one no stored form holds
    Unlisted(FaultSiteId),
    Do(Vec<Stmt>, Box<Judge>),
    If {
        cond: CoreVal,
        then: Box<Judge>,
        els: Box<Judge>,
    },
}

/// An Init effect whose operands all have their frozen values
pub type InitAction = Effect<CanonValue>;

/// One occurrence in the static Init walk. A constraint runs on the candidate
/// that owns it, even when the search has seen the same values before
pub(crate) enum InitEvent {
    Effect(InitAction),
    Generated {
        values: Vec<CanonValue>,
        checks: Vec<InitAction>,
        decision: InitDecision,
    },
    Raise(FaultSiteId),
}

pub(crate) enum InitDecision {
    Keep,
    Prune,
    Raise { index: usize, site: FaultSiteId },
}

type Temps = HashMap<TempId, CanonValue>;
type Step = Result<ControlFlow<FaultSiteId>, DeclineReason>;

fn dynamic_init() -> DeclineReason {
    DeclineRule::RuntimeOperand.with_detail("an Init value known only at run time")
}

fn value(p: &Temps, v: &CoreVal) -> Result<CanonValue, DeclineReason> {
    match v {
        CoreVal::Static(c) => Ok(c.clone()),
        CoreVal::Dynamic(t, _) => p.get(t).cloned().ok_or_else(dynamic_init),
    }
}

fn truth(p: &Temps, v: &CoreVal) -> Result<bool, DeclineReason> {
    let Node::Bool(b) = value(p, v)?.node() else {
        return Err(DeclineRule::OperandSort.with_detail("an Init condition that is no Boolean"));
    };
    Ok(b)
}

fn init_stmts(
    stmts: &[Stmt],
    p: &mut Temps,
    mut emit: impl FnMut(InitAction) -> Result<(), DeclineReason>,
) -> Step {
    for s in stmts {
        match s {
            Stmt::Let {
                dst,
                def: Def::Expr(CoreExpr::Val(v)),
                ..
            } => {
                p.insert(*dst, value(p, v)?);
            }
            Stmt::Let {
                def: Def::Expr(_) | Def::ReadLevel(_),
                ..
            }
            | Stmt::If { .. }
            | Stmt::Fold { .. }
            | Stmt::Witness { .. } => {
                return Err(dynamic_init());
            }
            Stmt::Let {
                def: Def::ReadRegister { .. } | Def::RegisterSet { .. },
                ..
            } => {
                return Err(DeclineReason::UnsupportedEffect {
                    op: None,
                    why: "an Init that reads a register as it runs".into(),
                });
            }
            Stmt::Check { cond, site } => {
                if !truth(p, cond)? {
                    return Ok(ControlFlow::Break(*site));
                }
            }
            Stmt::Effect { effect, .. } => emit(match effect {
                Effect::WriteRegister { key, value: v } => InitAction::WriteRegister {
                    key: *key,
                    value: value(p, v)?,
                },
                Effect::Print { label, value: v } => InitAction::Print {
                    label: label.try_map(|v| value(p, v))?,
                    value: v.try_map(|v| value(p, v))?,
                },
                Effect::PrintT { value: v } => InitAction::PrintT {
                    value: v.try_map(|v| value(p, v))?,
                },
            })?,
        }
    }
    Ok(ControlFlow::Continue(()))
}

fn init_judge(
    mut judge: &Judge,
    p: &mut Temps,
    checks: &mut Vec<InitAction>,
) -> Result<InitDecision, DeclineReason> {
    let mut current = None;
    let raised = |index: Option<usize>, site| InitDecision::Raise {
        index: index.expect("verified initial constraint has a predicate index"),
        site,
    };
    loop {
        judge = match judge {
            Judge::Constraint { index, check } => {
                current = Some(*index);
                check
            }
            Judge::Keep => return Ok(InitDecision::Keep),
            Judge::Prune => return Ok(InitDecision::Prune),
            Judge::Raise(site) => return Ok(raised(current, *site)),
            Judge::Unlisted(_) => unreachable!("verified Init"),
            Judge::Do(stmts, rest) => {
                if let ControlFlow::Break(site) = init_stmts(stmts, p, |e| {
                    checks.push(e);
                    Ok(())
                })? {
                    return Ok(raised(current, site));
                }
                rest
            }
            Judge::If { cond, then, els } => {
                if truth(p, cond)? {
                    then
                } else {
                    els
                }
            }
        };
    }
}

/// Bound every pass over the same occurrences, including the proofs before packing
fn init_events(
    init: &Action,
    control: Polling<'_>,
    mut emit: impl FnMut(InitEvent) -> Result<(), DeclineReason>,
) -> Result<(), ControlledError> {
    const MAX_INIT_STATES: u64 = 1 << 20;
    let mut generated = 0;
    let _ = walk_init(init, HashMap::new(), control, &mut |event| {
        generated += u64::from(matches!(event, InitEvent::Generated { .. }));
        if generated > MAX_INIT_STATES {
            return Err(DeclineReason::ResourceLimit {
                expr: None,
                stop: ResourceStop::TooLarge {
                    what: "the initial states",
                    size: generated,
                },
            });
        }
        emit(event)
    })?;
    Ok(())
}

fn walk_init(
    a: &Action,
    mut p: Temps,
    control: Polling<'_>,
    emit: &mut impl FnMut(InitEvent) -> Result<(), DeclineReason>,
) -> Result<ControlFlow<()>, ControlledError> {
    control.tick()?;
    let event = match a {
        Action::Disabled => return Ok(ControlFlow::Continue(())),
        Action::Generate(Generated::Intermediate) => unreachable!("verified Init"),
        Action::Raise(site) | Action::Generate(Generated::Incomplete { site, .. }) => {
            InitEvent::Raise(*site)
        }
        Action::Do(stmts, rest) => {
            match init_stmts(stmts, &mut p, |e| emit(InitEvent::Effect(e)))? {
                ControlFlow::Continue(()) => return walk_init(rest, p, control, emit),
                ControlFlow::Break(site) => InitEvent::Raise(site),
            }
        }
        Action::Choose(xs) => {
            for x in xs {
                if walk_init(x, p.clone(), control, emit)?.is_break() {
                    return Ok(ControlFlow::Break(()));
                }
            }
            return Ok(ControlFlow::Continue(()));
        }
        Action::If { cond, then, els } => {
            return walk_init(if truth(&p, cond)? { then } else { els }, p, control, emit);
        }
        Action::ForEach { plan, body } => {
            let mut domains = Vec::with_capacity(plan.bounds.len());
            for b in &plan.bounds {
                let Domain::Set(set) = &b.domain else {
                    return Err(dynamic_init().into());
                };
                match value(&p, set)?.node() {
                    Node::Set(xs) => domains.push((b.elem, xs.to_vec())),
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => return Err(dynamic_init().into()),
                }
            }
            return each_context(&domains, &mut p, &mut |p| {
                walk_init(body, p.clone(), control, emit)
            });
        }
        Action::Found => return Err(dynamic_init().into()),
        Action::Generate(Generated::Complete { state, judge }) => {
            let values = state
                .iter()
                .map(|v| value(&p, v))
                .collect::<Result<_, _>>()?;
            let mut checks = Vec::new();
            let decision = init_judge(judge, &mut p, &mut checks)?;
            InitEvent::Generated {
                values,
                checks,
                decision,
            }
        }
    };
    let stop = matches!(
        event,
        InitEvent::Raise(_)
            | InitEvent::Generated {
                decision: InitDecision::Raise { .. },
                ..
            }
    );
    emit(event)?;
    Ok(if stop {
        ControlFlow::Break(())
    } else {
        ControlFlow::Continue(())
    })
}

/// Runs `f` once per member of the product of `domains`, the first of which varies fastest
fn each_context(
    domains: &[(TempId, Vec<CanonValue>)],
    p: &mut Temps,
    f: &mut dyn FnMut(&mut Temps) -> Result<ControlFlow<()>, ControlledError>,
) -> Result<ControlFlow<()>, ControlledError> {
    let Some(((elem, members), inner)) = domains.split_last() else {
        return f(p);
    };
    for m in members {
        p.insert(*elem, m.clone());
        if each_context(inner, p, f)?.is_break() {
            return Ok(ControlFlow::Break(()));
        }
    }
    Ok(ControlFlow::Continue(()))
}

/// What the walk of Init meets first, past its effects
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InitStart {
    /// It ends with neither a state nor an error
    Nothing,
    /// A state, which a CONSTRAINT may prune
    State,
    /// An error
    Error,
}

pub(super) fn init_start(
    init: &Action,
    control: Polling<'_>,
) -> Result<InitStart, ControlledError> {
    let mut first = None;
    init_events(init, control, |event| {
        match event {
            InitEvent::Effect(_) => {}
            InitEvent::Generated { .. } => first = first.or(Some(InitStart::State)),
            InitEvent::Raise(_) => first = first.or(Some(InitStart::Error)),
        }
        Ok(())
    })?;
    Ok(first.unwrap_or(InitStart::Nothing))
}

/// The value every generated initial state gives each of `vars`, none where two differ
pub(super) fn agreed(
    init: &Action,
    vars: &[VarId],
    control: Polling<'_>,
) -> Result<Vec<Option<CanonValue>>, ControlledError> {
    let mut seen: Option<Vec<Option<CanonValue>>> = None;
    init_events(init, control, |event| {
        if let InitEvent::Generated { values, .. } = event {
            let here = vars.iter().map(|v| values.get(v.index()).cloned());
            seen = Some(match seen.take() {
                None => here.collect(),
                Some(old) => (old.into_iter().zip(here))
                    .map(|(a, b)| if a == b { a } else { None })
                    .collect(),
            });
        }
        Ok(())
    })?;
    Ok(seen.unwrap_or_else(|| vec![None; vars.len()]))
}

/// Prove every initial row is discarded before specializing an unreachable VIEW
pub(super) fn all_pruned(init: &Action, control: Polling<'_>) -> Result<bool, ControlledError> {
    let mut pruned = true;
    init_events(init, control, |event| {
        if let InitEvent::Generated {
            decision: InitDecision::Keep,
            ..
        } = event
        {
            pruned = false;
        }
        Ok(())
    })?;
    Ok(pruned)
}

/// One startup action, even when several actions share a name or predicate
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Slot {
    /// The ordered TLC action index used by trace recovery
    pub tlc_action_id: u32,
    /// The original split position before conversion to the ABI's index
    pub split: u64,
    /// The resolved predicate site in the frozen program
    pub source: ExprId,
    /// The action label name as recorded by startup
    pub name: String,
    /// Arguments on the trace label, distinct from local bindings
    pub args: ActionArgs,
    /// The lexical frames in which the predicate was specialized
    pub scope: CapturedScope,
    /// All choices inside this action, in evaluation order
    pub body: Action,
}

/// One occurrence in the ordered list of active state checks
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invariant {
    /// Position in the active invariant set, including duplicates
    pub index: usize,
    /// The original cfg name, also for a promoted PROPERTY
    pub property: String,
    /// The name TLC reports
    pub name: String,
    /// The resolved predicate site
    pub source: ExprId,
    /// The lexical frames of this occurrence
    pub scope: CapturedScope,
    /// The block that yields the check's Boolean on one state
    pub body: Block,
}

/// Where startup states what a liveness atom evaluates
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomSource {
    /// An atom of the prepared temporal checks
    Test(TemporalTest<ExprId>),
    /// A PROPERTY conjunct checked on initial states or on every step
    Property(ExprId),
}

/// One evaluation whose Boolean the liveness pass reads
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AtomEval {
    pub source: AtomSource,
    /// The block that yields the Boolean on one state, or on a step
    pub body: Block,
}

/// How a state atom gets its value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StateValue {
    /// From the state
    Eval(AtomEval),
    /// From two earlier state atoms, the second read only where the first leaves it undecided
    Compound(Compound),
}

/// An atom over one state
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateAtom {
    /// The name an error evaluating it is reported by
    pub name: String,
    pub value: StateValue,
}

/// An atom over a step
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepAtom {
    /// The name an error evaluating it is reported by
    pub name: String,
    pub eval: AtomEval,
    /// The state atom of the step's source without which the atom is false, unevaluated
    pub guard: Option<usize>,
}

/// The PROPERTIES' atoms, numbered as the liveness tables name them
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveProgram {
    /// The temporal checks' state atoms and compounds, then one per initial-state PROPERTY
    pub state: Vec<StateAtom>,
    /// The temporal checks' step atoms, then one per `[][A]_v` PROPERTY, which TLC evaluates
    /// only on the steps Next generates
    pub step: Vec<StepAtom>,
    /// The first initial-state PROPERTY's atom
    pub first_init: usize,
    /// The first `[][A]_v` PROPERTY's atom
    pub first_action: usize,
}

impl LiveProgram {
    /// Every block an atom evaluates, the state atoms' first
    pub fn blocks(&self) -> impl Iterator<Item = &Block> {
        let state = self.state.iter().filter_map(|a| match &a.value {
            StateValue::Eval(e) => Some(&e.body),
            StateValue::Compound(_) => None,
        });
        state.chain(self.step.iter().map(|s| &s.eval.body))
    }

    /// The initial-state PROPERTIES' blocks in cfg order
    pub fn init_properties(&self) -> impl Iterator<Item = &Block> {
        self.state[self.first_init..]
            .iter()
            .filter_map(|a| match &a.value {
                StateValue::Eval(e) => Some(&e.body),
                StateValue::Compound(_) => None,
            })
    }

    /// The `[][A]_v` PROPERTIES' blocks in cfg order
    pub fn action_properties(&self) -> impl Iterator<Item = &Block> + Clone {
        self.step[self.first_action..].iter().map(|s| &s.eval.body)
    }
}

/// The whole specialized check
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreProgram {
    /// How many state variables a candidate holds
    pub vars: usize,
    /// Init, every value known, its constraints judged on each state
    pub init: Action,
    /// Init as a run walks it, or why no run can
    pub initial: Result<Initial, DeclineReason>,
    /// Next's startup actions in TLC's order
    pub next: Vec<Slot>,
    pub invariants: Vec<Invariant>,
    /// The VIEW, yielding one value on a state
    pub view: Option<Block>,
    /// What the PROPERTIES need, none where the check has none
    pub live: Option<LiveProgram>,
    pub sites: Vec<FaultSite>,
    /// The sort of each temporary, by id
    pub temps: Vec<Sort>,
}

impl CoreProgram {
    /// Every point that stops a run without an answer
    pub fn traps(&self) -> Vec<Trap> {
        (self.sites.iter())
            .filter_map(|s| match s.cause {
                SiteCause::Fault(_) | SiteCause::ComposedModule => None,
                SiteCause::Trap { reason, .. } => Some(Trap {
                    reason,
                    label: s.label.clone(),
                    expr: s.expr,
                }),
            })
            .collect()
    }
}

/// A digest of a node's form and operands, used only to find candidate entries; two keys with
/// one digest are still compared for equality
fn digest(expr: &CoreExpr) -> u64 {
    let mut h = DefaultHasher::new();
    std::mem::discriminant(expr).hash(&mut h);
    match expr {
        CoreExpr::ReadVar(v) | CoreExpr::ReadPrime(v) => v.index().hash(&mut h),
        CoreExpr::Unary(op, _) => op.hash(&mut h),
        CoreExpr::Binary(op, ..) => op.hash(&mut h),
        CoreExpr::Insert { key, .. } => key.hash(&mut h),
        CoreExpr::Arena { op, .. } => op.hash(&mut h),
        CoreExpr::Val(_)
        | CoreExpr::Select { .. }
        | CoreExpr::Set(_)
        | CoreExpr::First(_)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. }
        | CoreExpr::Convert { .. } => {}
    }
    each_operand(expr, &mut |v| match v {
        CoreVal::Static(c) => c.hash(&mut h),
        CoreVal::Dynamic(t, _) => t.hash(&mut h),
    });
    h.finish()
}

/// The pure bindings one scope made, keyed by structural digest with exact equality
#[derive(Default)]
struct CseTable {
    entries: HashMap<u64, Vec<(CoreExpr, Sort, TempId)>>,
}

impl CseTable {
    fn find(&self, key: u64, expr: &CoreExpr, sort: &Sort) -> Option<TempId> {
        self.entries
            .get(&key)?
            .iter()
            .find(|(e, s, _)| s == sort && same(e, expr))
            .map(|(_, _, t)| *t)
    }

    fn insert(&mut self, key: u64, expr: CoreExpr, sort: Sort, t: TempId) {
        self.entries.entry(key).or_default().push((expr, sort, t));
    }
}

/// Whether the bound `a` has the value `b` would. A run past a bound operation found it holds
/// its value, so the site a second one would stop at does not matter
fn same(a: &CoreExpr, b: &CoreExpr) -> bool {
    match (a, b) {
        (CoreExpr::Convert { value: x, .. }, CoreExpr::Convert { value: y, .. }) => x == y,
        (
            CoreExpr::Arena { op, args, .. },
            CoreExpr::Arena {
                op: o, args: xs, ..
            },
        ) => op == o && args == xs,
        _ => a == b,
    }
}

/// One block the builder is filling, with the pure bindings it made
#[derive(Default)]
struct Scope {
    stmts: Vec<Stmt>,
    cse: CseTable,
}

impl Scope {
    /// Drops the nodes lifted here that bind temporary `first` or a later one
    fn forget(&mut self, first: usize) {
        while let Some(Stmt::Let {
            dst,
            def: Def::Expr(expr),
            ..
        }) = self.stmts.last()
            && dst.0 as usize >= first
        {
            if let Some(entries) = self.cse.entries.get_mut(&digest(expr)) {
                entries.retain(|(_, _, t)| (t.0 as usize) < first);
            }
            self.stmts.pop();
        }
    }
}

/// Where a temporary was bound and what it was bound to
#[derive(Default)]
struct Binding {
    /// The scope it was bound in, none for one its statement has yet to bind
    home: Option<usize>,
    /// Whether it was bound to a cheap node that always gives a value
    cheap: bool,
    entry: Option<Rc<Entry>>,
    /// The place of the loop whose iterations each give it another value, for the member of one
    varies_in: Option<u32>,
}

/// A function that differs from `base` at `key`, a key of it, where it gives `value`
pub struct Entry {
    pub base: CoreVal,
    pub key: CanonValue,
    pub value: CoreVal,
}

/// Where a block's cheap nodes are lifted to
#[derive(Clone, Copy, Debug)]
pub struct Lift {
    /// The scope of the block
    scope: usize,
    /// How many more nodes than reads of the state may leave the branch they were met in
    spare: usize,
}

/// The most nodes other than reads of the state a block lifts, each of which then runs on paths
/// that had no need of it
const LIFTED: usize = 256;

/// A place in a builder's work ([`CoreBuilder::mark`])
#[derive(Clone, Copy, Debug)]
pub struct Mark {
    temps: usize,
    sites: usize,
    scopes: usize,
    effects: EffectNumbers,
    lift: Option<Lift>,
}

/// Where a walk stands in the numbers of the successor effects
#[derive(Clone, Copy, Debug, Default)]
struct EffectNumbers {
    /// The number of the last effect written
    last: u64,
    /// The highest number any walk gave
    highest: u64,
}

impl Mark {
    /// How many temporaries were made before this place
    pub fn temps(self) -> usize {
        self.temps
    }
}

/// Writes ordered statements into nested scopes, with exact structural CSE over the scopes
/// that dominate the current point, and numbers effects in walk order. A walk made again
/// ([`Self::number_from`]) gives each effect the number the first one gave it
pub struct CoreBuilder {
    temps: Vec<Sort>,
    sites: Vec<FaultSite>,
    scopes: Vec<Scope>,
    effects: EffectNumbers,
    /// How each temporary was bound, by id
    bound: Vec<Binding>,
    /// Where cheap nodes are lifted to, none to bind each where it is met
    lift: Option<Lift>,
}

impl Default for CoreBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl CoreBuilder {
    /// A builder with one open root scope and no temporaries
    pub fn new() -> Self {
        CoreBuilder {
            temps: Vec::new(),
            sites: Vec::new(),
            scopes: vec![Scope::default()],
            effects: EffectNumbers::default(),
            bound: Vec::new(),
            lift: None,
        }
    }

    /// A temporary of `sort` no statement has bound yet
    pub fn fresh_temp(&mut self, sort: Sort) -> TempId {
        let t = TempId(u32::try_from(self.temps.len()).unwrap_or(u32::MAX));
        self.temps.push(sort);
        self.bound.push(Binding::default());
        t
    }

    /// Notes that each iteration of the loop at `place` gives `t` another value
    pub fn varies_in(&mut self, t: TempId, place: u32) {
        if let Some(bound) = self.bound.get_mut(t.0 as usize) {
            bound.varies_in = Some(place);
        }
    }

    /// Whether each iteration of the loop at `place` gives `v` another value
    pub fn varies(&self, v: &CoreVal, place: u32) -> bool {
        match v {
            CoreVal::Static(_) => false,
            CoreVal::Dynamic(t, _) => {
                (self.bound.get(t.0 as usize)).is_some_and(|b| b.varies_in == Some(place))
            }
        }
    }

    /// Lifts the cheap nodes bound from here on to the innermost open scope, and gives what
    /// [`Self::lift_to`] restores
    pub fn lift_block(&mut self) -> Option<Lift> {
        self.lift.replace(Lift {
            scope: self.scopes.len() - 1,
            spare: LIFTED,
        })
    }

    /// Lifts cheap nodes to where `lift` says
    pub fn lift_to(&mut self, lift: Option<Lift>) {
        self.lift = lift;
    }

    /// Whether cheap nodes are lifted
    pub fn lifting(&self) -> bool {
        self.lift.is_some()
    }

    /// The entry the function `f` was made by setting last, where that is how it was made
    pub fn entry(&self, f: &CoreVal) -> Option<Rc<Entry>> {
        match f {
            CoreVal::Static(_) => None,
            CoreVal::Dynamic(t, _) => self.bound.get(t.0 as usize)?.entry.clone(),
        }
    }

    /// Drops the cheap nodes of `b` nothing reads
    pub fn drop_unread(&self, b: &mut Block) {
        unread::drop_unread(b, &|t| {
            self.bound.get(t.0 as usize).is_some_and(|b| b.cheap)
        });
    }

    /// The outermost scope the cheap `expr` may be bound in
    fn home(&mut self, expr: &CoreExpr) -> usize {
        let top = self.scopes.len() - 1;
        let Some(lift) = self.lift else {
            return top;
        };
        let mut home = lift.scope;
        each_operand(expr, &mut |v| {
            if let CoreVal::Dynamic(t, _) = v {
                let at = self.bound.get(t.0 as usize).and_then(|b| b.home);
                home = home.max(at.unwrap_or(top));
            }
        });
        if home >= top {
            return top;
        }
        if !matches!(expr, CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_)) {
            let Some(spare) = lift.spare.checked_sub(1) else {
                return top;
            };
            self.lift = Some(Lift { spare, ..lift });
        }
        home
    }

    /// Records a fault site and gives its id
    pub fn site(
        &mut self,
        cause: SiteCause,
        label: impl Into<String>,
        expr: Option<ExprId>,
    ) -> FaultSiteId {
        let id = FaultSiteId(u32::try_from(self.sites.len()).unwrap_or(u32::MAX));
        self.sites.push(FaultSite {
            id,
            cause,
            label: label.into(),
            expr,
        });
        id
    }

    /// TLC classifies module errors raised while walking either operand specially.
    pub fn composed_since(&mut self, first: usize) {
        for site in &mut self.sites[first..] {
            if matches!(site.cause, SiteCause::Fault(f) if f.cause() == warpspec_abi::FaultCause::ModuleError && f.stage() == warpspec_abi::FaultStage::Next)
            {
                site.cause = SiteCause::ComposedModule;
            }
        }
    }

    /// The fault sites recorded so far
    pub fn sites(&self) -> &[FaultSite] {
        &self.sites
    }

    /// Where the builder stands, to take back what a trial walk writes from here
    pub fn mark(&self) -> Mark {
        Mark {
            temps: self.temps.len(),
            sites: self.sites.len(),
            scopes: self.scopes.len(),
            effects: self.effects,
            lift: self.lift,
        }
    }

    /// Takes back every temporary, site and effect number written since `mark`, whose nested
    /// scopes the caller has closed and dropped
    pub fn rewind(&mut self, mark: Mark) {
        self.scopes.truncate(mark.scopes);
        for scope in &mut self.scopes {
            scope.forget(mark.temps);
        }
        self.temps.truncate(mark.temps);
        self.bound.truncate(mark.temps);
        self.sites.truncate(mark.sites);
        self.effects = mark.effects;
        self.lift = mark.lift;
    }

    /// The site of an effect of `phase`, numbered when the runtime counts it: a successor effect
    pub fn effect_site(&mut self, phase: EffectPhase, loops: Loops) -> EffectSite {
        if phase != EffectPhase::Successor {
            return EffectSite {
                phase,
                number: None,
                again: false,
                loops,
            };
        }
        let EffectNumbers { last, highest } = &mut self.effects;
        *last += 1;
        let again = *last <= *highest;
        *highest = (*highest).max(*last);
        EffectSite {
            phase,
            number: Some(*last),
            again,
            loops,
        }
    }

    /// The number of the last successor effect this walk wrote, 0 before the first
    pub fn last_effect(&self) -> u64 {
        self.effects.last
    }

    /// Numbers the next successor effect right after `last`, one a walk gave. Gives where this
    /// walk stood
    pub fn number_from(&mut self, last: u64) -> u64 {
        std::mem::replace(&mut self.effects.last, last)
    }

    fn top(&mut self) -> &mut Scope {
        self.scopes.last_mut().expect("the root scope stays open")
    }

    /// Appends `stmt` to the innermost open scope
    pub fn push(&mut self, stmt: Stmt) {
        let top = self.scopes.len() - 1;
        self.settle(&stmt, top);
        self.top().stmts.push(stmt);
    }

    /// Notes that what `stmt` binds is in the scope `home`
    fn settle(&mut self, stmt: &Stmt, home: usize) {
        if let Some(b) = (stmt.binds()).and_then(|t| self.bound.get_mut(t.0 as usize)) {
            b.home = Some(home);
        }
    }

    /// Binds the pure node `expr` of `sort`, reusing a dominating binding of an equal node; a
    /// [`CoreExpr::Val`] is returned as its operand with no binding. One that is `cheap` costs
    /// little and gives a value wherever its operands are bound, so it may be lifted past the
    /// condition or check that guards its use
    pub fn bind(&mut self, expr: CoreExpr, sort: Sort, cheap: bool) -> CoreVal {
        if let CoreExpr::Val(v) = expr {
            return v;
        }
        // a comprehension owns a region with checks and possibly effects, not a pure CSE
        if matches!(&expr, CoreExpr::Set(s) if matches!(s.source, SetSource::Comprehension { .. }))
        {
            let dst = self.fresh_temp(sort.clone());
            self.push(Stmt::Let {
                dst,
                sort: sort.clone(),
                def: Def::Expr(expr),
            });
            return CoreVal::Dynamic(dst, sort);
        }
        let key = digest(&expr);
        if let Some(t) = self
            .scopes
            .iter()
            .rev()
            .find_map(|s| s.cse.find(key, &expr, &sort))
        {
            return CoreVal::Dynamic(t, sort);
        }
        let home = match cheap {
            true => self.home(&expr),
            false => self.scopes.len() - 1,
        };
        let entry = match &expr {
            CoreExpr::Insert { base, key, value }
            | CoreExpr::Except {
                base,
                key: CoreVal::Static(key),
                value,
            } => Some(Rc::new(Entry {
                base: base.clone(),
                key: key.clone(),
                value: value.clone(),
            })),
            CoreExpr::Val(_)
            | CoreExpr::ReadVar(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::Set(_)
            | CoreExpr::First(_)
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
            | CoreExpr::Except { .. }
            | CoreExpr::Convert { .. }
            | CoreExpr::Arena { .. } => None,
        };
        let dst = self.fresh_temp(sort.clone());
        if let Some(b) = self.bound.last_mut() {
            (b.cheap, b.entry) = (cheap, entry);
        }
        let stmt = Stmt::Let {
            dst,
            sort: sort.clone(),
            def: Def::Expr(expr.clone()),
        };
        self.settle(&stmt, home);
        let scope = &mut self.scopes[home];
        scope.stmts.push(stmt);
        scope.cse.insert(key, expr, sort.clone(), dst);
        CoreVal::Dynamic(dst, sort)
    }

    /// Binds a read of integer register `key`, never shared with another read
    pub fn read_register(&mut self, key: RunRegister, site: EffectSite) -> CoreVal {
        let dst = self.fresh_temp(Sort::Int);
        self.push(Stmt::Let {
            dst,
            sort: Sort::Int,
            def: Def::ReadRegister { key, site },
        });
        CoreVal::Dynamic(dst, Sort::Int)
    }

    /// Binds whether register `key` is set, never shared with another read
    pub fn register_set(&mut self, key: RunRegister, site: EffectSite) -> CoreVal {
        let dst = self.fresh_temp(Sort::Bool);
        self.push(Stmt::Let {
            dst,
            sort: Sort::Bool,
            def: Def::RegisterSet { key, site },
        });
        CoreVal::Dynamic(dst, Sort::Bool)
    }

    /// Binds the level of `of`
    pub fn read_level(&mut self, of: LevelOf) -> CoreVal {
        let dst = self.fresh_temp(Sort::Int);
        self.push(Stmt::Let {
            dst,
            sort: Sort::Int,
            def: Def::ReadLevel(of),
        });
        CoreVal::Dynamic(dst, Sort::Int)
    }

    /// Appends an ordered check that raises `site` where `cond` is false
    pub fn check(&mut self, cond: CoreVal, site: FaultSiteId) {
        self.push(Stmt::Check { cond, site });
    }

    /// Appends an ordered effect
    pub fn effect(&mut self, effect: Effect, site: EffectSite) {
        self.push(Stmt::Effect { effect, site });
    }

    /// Opens a nested scope: what it binds is visible inside it only
    pub fn open(&mut self) {
        self.scopes.push(Scope::default());
    }

    /// The statements accumulated in the innermost scope so far
    pub fn top_stmts(&self) -> &[Stmt] {
        &self.scopes.last().expect("the root scope stays open").stmts
    }

    /// Closes the innermost nested scope and gives its statements
    ///
    /// # Panics
    ///
    /// Panics when only the root scope is open, which is a builder misuse
    pub fn close(&mut self) -> Vec<Stmt> {
        assert!(self.scopes.len() > 1, "closing the root scope");
        self.scopes.pop().expect("a nested scope").stmts
    }

    /// Commits the innermost nested scope into its parent, keeping both its statements and its
    /// CSE table visible to later code in the parent scope
    ///
    /// # Panics
    ///
    /// Panics when only the root scope is open, which is a builder misuse
    pub fn merge_scope(&mut self) {
        assert!(self.scopes.len() > 1, "merging the root scope");
        let child = self.scopes.pop().expect("a nested scope");
        let home = self.scopes.len() - 1;
        for stmt in &child.stmts {
            self.settle(stmt, home);
        }
        let parent = self.top();
        parent.stmts.extend(child.stmts);
        for (key, entries) in child.cse.entries {
            parent.cse.entries.entry(key).or_default().extend(entries);
        }
    }

    /// Finishes a program from its parts, with the fault sites and temporaries this builder
    /// made
    pub fn finish(self, parts: CoreParts) -> CoreProgram {
        CoreProgram {
            vars: parts.vars,
            init: parts.init,
            initial: parts.initial,
            next: parts.next,
            invariants: parts.invariants,
            view: parts.view,
            live: parts.live,
            sites: self.sites,
            temps: self.temps,
        }
    }
}

/// What a [`CoreProgram`] holds apart from the fault sites and temporaries its builder made
pub struct CoreParts {
    pub vars: usize,
    pub init: Action,
    pub initial: Result<Initial, DeclineReason>,
    pub next: Vec<Slot>,
    pub invariants: Vec<Invariant>,
    pub view: Option<Block>,
    pub live: Option<LiveProgram>,
}

/// Calls `f` on each operand of `expr`, in order
pub fn each_operand<'a>(expr: &'a CoreExpr, f: &mut dyn FnMut(&'a CoreVal)) {
    struct Operands<'f, 'a>(&'f mut dyn FnMut(&'a CoreVal));
    impl<'a> Visit<'a> for Operands<'_, 'a> {
        fn seen(&mut self, event: Seen<'a>) {
            if let Seen::Val(v, _) = event {
                (self.0)(v);
            }
        }

        // A comprehension binds its body in a separate scope.
        fn block(&mut self, _: &'a Block) {}
    }
    Operands(f).expr(expr);
}

struct Statements<'f, 'a>(&'f mut dyn FnMut(&'a Stmt));
impl<'a> Visit<'a> for Statements<'_, 'a> {
    fn stmts(&mut self, stmts: &'a [Stmt]) {
        for s in stmts {
            (self.0)(s);
            self.inside(s);
        }
    }
}

/// Calls `f` on every statement of `stmts`, nested ones included, in order
pub fn each_stmt<'a>(stmts: &'a [Stmt], f: &mut dyn FnMut(&'a Stmt)) {
    Statements(f).stmts(stmts);
}

/// Calls `f` on every statement of a block, those of a conditional end included, in order
pub fn each_block_stmt<'a>(b: &'a Block, f: &mut dyn FnMut(&'a Stmt)) {
    Statements(f).block(b);
}

/// Calls `f` on every statement of an action, its judges included, in walk order
pub fn each_action_stmt<'a>(a: &'a Action, f: &mut dyn FnMut(&'a Stmt)) {
    Statements(f).action(a);
}

/// Calls `f` on every statement of a judge, in walk order
pub fn each_judge_stmt<'a>(j: &'a Judge, f: &mut dyn FnMut(&'a Stmt)) {
    Statements(f).judge(j);
}

/// Whether some path of `a` prunes a candidate
pub fn prunes(a: &Action) -> bool {
    fn judge(j: &Judge) -> bool {
        match j {
            Judge::Constraint { check, .. } => judge(check),
            Judge::Prune => true,
            Judge::Keep | Judge::Raise(_) | Judge::Unlisted(_) => false,
            Judge::Do(_, rest) => judge(rest),
            Judge::If { then, els, .. } => judge(then) || judge(els),
        }
    }
    match a {
        Action::Disabled | Action::Raise(_) | Action::Found => false,
        Action::Do(_, rest) => prunes(rest),
        Action::Choose(xs) => xs.iter().any(prunes),
        Action::If { then, els, .. } => prunes(then) || prunes(els),
        Action::ForEach { body, .. } => prunes(body),
        Action::Generate(Generated::Intermediate | Generated::Incomplete { .. }) => false,
        Action::Generate(Generated::Complete { judge: j, .. }) => judge(j),
    }
}

/// Visit statements executed by search workers, including successor constraints
pub fn each_search_stmt<'a>(p: &'a CoreProgram, f: &mut dyn FnMut(&'a Stmt)) {
    Statements(f).search(p);
}

/// Whether walking an action stops at a check before it generates a candidate
pub(super) fn action_raises(a: &Action) -> bool {
    raises(|v| v.action(a))
}

/// Whether some statement of `stmts` can raise
fn stmts_raise(stmts: &[Stmt]) -> bool {
    raises(|v| v.stmts(stmts))
}

fn raises<'a>(visit: impl FnOnce(&mut dyn Visit<'a>)) -> bool {
    struct Raises(bool);
    impl<'a> Visit<'a> for Raises {
        fn fault(&mut self) {
            self.0 = true;
        }

        // Successor constraints run after generation.
        fn judge(&mut self, _: &'a Judge) {}
    }
    let mut raises = Raises(false);
    visit(&mut raises);
    raises.0
}

fn calls_runtime(stmt: &Stmt) -> bool {
    matches!(
        stmt,
        Stmt::Effect { .. }
            | Stmt::Let {
                def: Def::ReadRegister { .. } | Def::RegisterSet { .. } | Def::ReadLevel(_),
                ..
            }
    )
}

/// Whether running `stmts` calls the checker's runtime
pub(super) fn stmts_need_runtime(stmts: &[Stmt]) -> bool {
    let mut found = false;
    each_stmt(stmts, &mut |s| found |= calls_runtime(s));
    found
}

/// Whether evaluating a state check needs the checker's runtime
pub(super) fn invariant_needs_runtime(inv: &Invariant) -> bool {
    block_needs_runtime(&inv.body)
}

/// Whether evaluating a state check writes a TLC register
pub(super) fn invariant_writes_registers(inv: &Invariant) -> bool {
    let mut found = false;
    each_block_stmt(&inv.body, &mut |s| {
        found |= matches!(
            s,
            Stmt::Effect {
                effect: Effect::WriteRegister { .. },
                ..
            }
        )
    });
    found
}

/// Whether walking an action observes or modifies the runtime
pub(super) fn action_needs_runtime(a: &Action) -> bool {
    let mut found = false;
    each_action_stmt(a, &mut |s| found |= calls_runtime(s));
    found
}

/// Whether judging a state observes or modifies the runtime
pub(super) fn judge_needs_runtime(j: &Judge) -> bool {
    let mut found = false;
    each_judge_stmt(j, &mut |s| found |= calls_runtime(s));
    found
}

/// Whether evaluating a block would observe or modify the runtime
pub(super) fn block_needs_runtime(block: &Block) -> bool {
    let mut found = false;
    each_block_stmt(block, &mut |s| found |= calls_runtime(s));
    found
}

/// Which checks print, or read or write a TLC register. Those of a `[][A]_v` PROPERTY count with
/// the invariants', which the search checks beside them
pub(super) fn checks_with_effects(p: &CoreProgram) -> CheckUses {
    struct Judges<'f>(&'f mut dyn FnMut(&Stmt));
    impl<'a> Visit<'a> for Judges<'_> {
        fn judge(&mut self, j: &'a Judge) {
            each_judge_stmt(j, self.0);
        }
    }
    let shared = |s: &Stmt| {
        matches!(
            s,
            Stmt::Effect { .. }
                | Stmt::Let {
                    def: Def::ReadRegister { .. } | Def::RegisterSet { .. },
                    ..
                }
        )
    };
    let mut found = CheckUses::default();
    for slot in &p.next {
        Judges(&mut |s| found.constraints |= shared(s)).action(&slot.body);
    }
    for inv in &p.invariants {
        each_block_stmt(&inv.body, &mut |s| found.invariants |= shared(s));
    }
    for property in p.live.iter().flat_map(LiveProgram::action_properties) {
        each_block_stmt(property, &mut |s| found.invariants |= shared(s));
    }
    found
}

/// Whether the run must replay an Init effect or call the runtime during search
pub fn needs_runtime(p: &CoreProgram) -> bool {
    let mut found = false;
    let mut any = |s: &Stmt| found |= calls_runtime(s);
    each_search_stmt(p, &mut any);
    each_action_stmt(&p.init, &mut any);
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_excess_initial_state_never_reaches_the_consumer() {
        use crate::pipeline::control::{PollState, Unbounded};
        use crate::pipeline::types::LowerError;
        use warpspec_value::canon::{NameTable, Tree};

        let tree = Tree::new(NameTable::new([]));
        let keys = tree.set((0..1024).map(|i| tree.int(i)).collect()).unwrap();
        let bounds = [TempId(0), TempId(1)].map(|elem| Bound {
            elem,
            sort: Sort::Int,
            domain: Domain::Set(CoreVal::Static(keys.clone())),
        });
        let one = Action::Generate(Generated::Complete {
            state: vec![],
            judge: Judge::Keep,
        });
        let full = Action::ForEach {
            plan: LoopPlan::Enumerate(IterPlan {
                bounds: bounds.into(),
            }),
            body: Box::new(one.clone()),
        };
        let init = Action::Choose(vec![full, one]);
        let mut received = 0;
        let result = init_events(
            &init,
            Polling::new(&Unbounded, &PollState::default()),
            |_| {
                received += 1;
                Ok(())
            },
        );
        assert_eq!(received, 1_048_576);
        assert!(matches!(
            result,
            Err(ControlledError::Lower(LowerError::Declined(
                DeclineReason::ResourceLimit {
                    stop: ResourceStop::TooLarge {
                        size: 1_048_577,
                        ..
                    },
                    ..
                }
            )))
        ));
    }

    #[test]
    fn action_faults_include_nested_witnesses_but_end_before_constraints() {
        let site = FaultSiteId(0);
        let generated = Action::Generate(Generated::Complete {
            state: vec![],
            judge: Judge::Raise(site),
        });
        assert!(!action_raises(&generated));
        let witness = Stmt::Witness {
            dst: TempId(0),
            search: WitnessPlan {
                seek: Seek::Any,
                body: Box::new(Action::Raise(site)),
            },
        };
        assert!(action_raises(&Action::Do(
            vec![witness],
            Box::new(generated)
        )));
    }

    #[test]
    fn direct_operands_stop_at_comprehension_scope_but_statement_walks_enter_it() {
        let set = Sort::Set(Box::new(Sort::Int));
        let source = CoreVal::Dynamic(TempId(0), set.clone());
        let bound = CoreVal::Dynamic(TempId(1), Sort::Int);
        let inner = Stmt::Let {
            dst: TempId(2),
            sort: Sort::Int,
            def: Def::Expr(CoreExpr::Val(bound)),
        };
        let expr = CoreExpr::Set(Box::new(SetExpr {
            capacity: 1,
            source: SetSource::Comprehension {
                kind: Collect::Map,
                plan: IterPlan {
                    bounds: vec![Bound {
                        elem: TempId(1),
                        sort: Sort::Int,
                        domain: Domain::Set(source.clone()),
                    }],
                },
                body: Block {
                    stmts: vec![inner],
                    end: End::Yield(CoreVal::Dynamic(TempId(2), Sort::Int)),
                },
            },
        }));
        let mut reads = vec![];
        each_operand(&expr, &mut |v| reads.push(v));
        assert_eq!(reads, [&source]);
        let outer = Stmt::Let {
            dst: TempId(3),
            sort: set,
            def: Def::Expr(expr),
        };
        let mut ids = vec![];
        each_stmt(&[outer], &mut |s| ids.push(s.binds().unwrap()));
        assert_eq!(ids, [TempId(3), TempId(2)]);
    }

    fn x() -> CoreVal {
        CoreVal::Dynamic(TempId(100), Sort::Int)
    }

    fn root(b: &mut CoreBuilder) -> Vec<Stmt> {
        std::mem::take(&mut b.scopes[0].stmts)
    }

    /// An equal pure node bound twice in one scope is bound once
    #[test]
    fn equal_pure_nodes_share_one_binding() {
        let mut b = CoreBuilder::new();
        let a = b.bind(CoreExpr::Binary(CoreBinOp::Add, x(), x()), Sort::Int, false);
        let c = b.bind(CoreExpr::Binary(CoreBinOp::Add, x(), x()), Sort::Int, false);
        assert_eq!(a, c);
        assert_eq!(root(&mut b).len(), 1);
    }

    /// The same node with a different sort is a different key
    #[test]
    fn sort_is_part_of_the_key() {
        let mut b = CoreBuilder::new();
        let a = b.bind(CoreExpr::ReadVar(VarId::from_index(0)), Sort::Int, false);
        let c = b.bind(CoreExpr::ReadVar(VarId::from_index(0)), Sort::Bool, false);
        assert_ne!(a, c);
    }

    /// A binding made in a scope is not reused after it closes, while one made before it is
    /// reused inside it
    #[test]
    fn scoped_bindings_never_escape() {
        let mut b = CoreBuilder::new();
        let outer = b.bind(CoreExpr::Unary(CoreUnOp::Neg, x()), Sort::Int, false);
        b.open();
        let reused = b.bind(CoreExpr::Unary(CoreUnOp::Neg, x()), Sort::Int, false);
        let local = b.bind(CoreExpr::Binary(CoreBinOp::Mul, x(), x()), Sort::Int, false);
        let stmts = b.close();
        assert_eq!(reused, outer);
        assert_eq!(stmts.len(), 1, "only the new node binds in the scope");
        let again = b.bind(CoreExpr::Binary(CoreBinOp::Mul, x(), x()), Sort::Int, false);
        assert_ne!(again, local, "a scope's binding does not dominate after it");
    }

    /// Register reads are never shared, as each is an effect of its own
    #[test]
    fn register_reads_bind_afresh() {
        let mut b = CoreBuilder::new();
        let site = EffectSite {
            phase: EffectPhase::State,
            number: None,
            again: false,
            loops: Loops::default(),
        };
        let r = RunRegister::Index(0);
        assert_ne!(b.read_register(r, site), b.read_register(r, site));
    }

    /// Successor effects are numbered from 1 in the order they are written
    #[test]
    fn successor_effects_number_in_walk_order() {
        let mut b = CoreBuilder::new();
        let first = b.effect_site(EffectPhase::Successor, Loops::default());
        let init = b.effect_site(EffectPhase::Init, Loops::default());
        let second = b.effect_site(EffectPhase::Successor, Loops::default());
        assert_eq!(
            (first.number, init.number, second.number),
            (Some(1), None, Some(2))
        );
    }

    /// A second walk of the same effects repeats their numbers, and says so, and what follows
    /// both is numbered after them
    #[test]
    fn a_walk_made_again_repeats_its_effect_numbers() {
        let mut b = CoreBuilder::new();
        let sites = |b: &mut CoreBuilder, n: usize| -> Vec<_> {
            (0..n)
                .map(|_| b.effect_site(EffectPhase::Successor, Loops::default()))
                .map(|site| (site.number, site.again))
                .collect()
        };
        assert_eq!(sites(&mut b, 2), [(Some(1), false), (Some(2), false)]);
        assert_eq!(b.number_from(0), 2);
        assert_eq!(
            sites(&mut b, 3),
            [(Some(1), true), (Some(2), true), (Some(3), false)]
        );
    }
}
