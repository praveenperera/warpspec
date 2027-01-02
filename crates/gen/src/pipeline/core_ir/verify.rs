//! The Core verifier: the checks every [`CoreProgram`] passes before lowering
//!
//! A program verifies when every temporary is defined once, by a statement that dominates each
//! use and with the sort each use claims; nothing an arm, branch or loop body binds is read
//! outside it; every partial operation follows the check that guards it or is total on its
//! operands; no Init or constraint reads a state it has no access to, and only an atom over a
//! step reads the successor through a primed read; an ENABLED's search ends in witnesses alone
//! and a successor's walk in none; every fault site exists and belongs to the stage of the
//! region that raises it; every effect carries the phase of its region, and the successor
//! effects are numbered 1, 2, ... in walk order; every candidate has one value per variable;
//! and every code the ABI packs fits its field

#![deny(clippy::wildcard_enum_match_arm)]

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use warpspec_abi::trace_recovery::ALL_NUMBERED_EFFECTS;
use warpspec_abi::{CHECK_EFFECT, FaultStage, RunRegister};
use warpspec_sema::hir::Expr;
use warpspec_sema::startup::{
    ActiveCheck, CompilerInput, Compound, ModelPurpose, TemporalAtom, TemporalTest,
};
use warpspec_value::canon::{CanonValue, Node, Read, Reader, Tree};

use super::{
    Action, AtomSource, Block, Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Def,
    Domain, EffectPhase, EffectSite, End, FaultSiteId, FoldPlan, FoldSource, Generated, IterPlan,
    Judge, LevelOf, SetSource, SiteCause, Sort, StateValue, Stmt, TempId, each_operand,
};
use crate::pipeline::analysis::{has_properties, temporal_plan, uncompiled_checks};
use crate::pipeline::schema::Layout;
use crate::pipeline::specialize::{Registers, Specialized, sorts};
use crate::pipeline::types::VarRepr;

/// The highest invariant count whose codes stay clear of every flag `invariants_hold` and the
/// pruned checks pack beside them
const MAX_INVARIANTS: usize = (warpspec_abi::PRUNED_TRUNCATED as usize) - 1;

/// Why a program fails verification: a defect of the specializer, never a decline
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreVerifyError {
    /// First missing, extra or mismatched action in startup order
    ActionPlan(usize),
    /// First missing, extra or mismatched invariant in startup order
    CheckPlan(usize),
    /// First missing, extra or mismatched liveness atom in startup order
    AtomPlan(usize),
    /// A temporary read where no statement before it, in a scope that encloses the read,
    /// defines it: an undefined one, or one an arm or loop body defined
    NotInScope(TempId),
    /// A temporary defined twice
    Redefined(TempId),
    /// A temporary past the program's temporaries
    UnknownTemp(TempId),
    /// A use claims a sort other than the temporary's own
    SortMismatch {
        temp: TempId,
        declared: Sort,
        used: Sort,
    },
    /// A condition, check, quantifier body or invariant whose value is no Boolean
    NotBoolean(String),
    /// A value yielded to a join of another sort
    YieldSort { want: Sort, found: Sort },
    /// A check whose condition is known to be false, which must be a raise ending its block
    KnownFailure(FaultSiteId),
    /// A partial operation with no check before it and no proof it is total on its operands
    UnguardedPartial(TempId),
    /// A primed read outside an atom over a step: a successor's values are operands, never
    /// read back from a state
    PrimedRead,
    /// A witness outside an ENABLED's search, or a successor generated in one
    Witness,
    /// A factored guard outside a packed successor slot
    FactoredGuard,
    /// A read of the current state where there is none (Init and its constraints)
    StateRead,
    /// A fault site past the program's sites
    UnknownSite(FaultSiteId),
    /// A site that stops a run without an answer and gives no reason
    UnexplainedStop(FaultSiteId),
    /// A stored set's universe whose members are not once each in TLC's order
    Universe(String),
    /// A fault raised in a region of another stage
    WrongStage {
        site: FaultSiteId,
        stage: FaultStage,
    },
    /// An effect or register read of a phase other than its region's
    WrongPhase {
        expected: EffectPhase,
        found: EffectPhase,
    },
    /// A call of the checker's runtime in the VIEW, a liveness atom or an ENABLED, which the
    /// search evaluates as often as it likes
    StateEffect,
    /// A read of the expanded state's level where the search expands none
    NoExpandedState,
    /// A successor effect whose number is not the next in walk order, or a number where the
    /// runtime counts none
    EffectNumber {
        expected: Option<u64>,
        found: Option<u64>,
    },
    /// A walk made again that gives an effect the number of another
    RepeatedEffect(u64),
    /// An effect without a number that the iterations of a loop share
    SharedEffect,
    /// A candidate with another number of values than the state has variables, or an
    /// incomplete one that assigns every variable
    Candidate(String),
    /// A loop plan with no bound, or a domain that is no set
    Plan(String),
    /// A set producer or consumer with an inconsistent result or element type
    InvalidSet(TempId),
    /// A key put into a function whose sort holds no such base, key or value
    InvalidMap(TempId),
    /// A count past what the ABI's fields hold
    AbiRange(String),
}

impl std::fmt::Display for CoreVerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Core verification failed: {self:?}")
    }
}

impl std::error::Error for CoreVerifyError {}

/// A [`CoreProgram`] that passed [`verify_program`], with the facts lowering reads from it
#[derive(Clone, Debug)]
pub struct VerifiedProgram {
    program: CoreProgram,
    effect_cuts: Vec<u64>,
}

impl VerifiedProgram {
    /// The verified program
    pub fn program(&self) -> &CoreProgram {
        &self.program
    }

    /// Visit Init in TLC order after verification has established effect phases,
    /// candidate widths and fault sites for every branch
    pub(crate) fn init_events(
        &self,
        control: super::Polling<'_>,
        emit: impl FnMut(super::InitEvent) -> Result<(), super::DeclineReason>,
    ) -> Result<(), super::ControlledError> {
        super::init_events(&self.program.init, control, emit)
    }

    /// The number of the last successor effect through each slot, in slot order, 0 before
    /// any
    pub fn effect_cuts(&self) -> &[u64] {
        &self.effect_cuts
    }
}

/// Which part of the program a region belongs to, which decides its stage, phase and reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Region {
    InitBody,
    InitJudge(Option<usize>),
    /// The CONSTRAINTs on an initial state read back from its words
    StoredInitJudge(Option<usize>),
    NextBody,
    NextJudge,
    Invariant,
    /// The VIEW or a liveness atom of one state
    State,
    /// A liveness atom over a step, which reads both its states
    Edge,
    /// A `[][A]_v` PROPERTY on a step, which reads both its states
    Property,
}

impl Region {
    fn phase(self) -> EffectPhase {
        match self {
            Region::InitBody => EffectPhase::Init,
            Region::InitJudge(_) | Region::StoredInitJudge(_) => EffectPhase::InitCheck,
            Region::NextBody | Region::NextJudge => EffectPhase::Successor,
            Region::Invariant | Region::State | Region::Edge => EffectPhase::State,
            Region::Property => EffectPhase::Step,
        }
    }

    fn stage_ok(self, stage: FaultStage) -> bool {
        match self {
            Region::InitBody
            | Region::NextBody
            | Region::Invariant
            | Region::State
            | Region::Edge
            | Region::Property => stage == FaultStage::Next,
            Region::InitJudge(index) | Region::StoredInitJudge(index) => {
                index.is_some() && stage == FaultStage::Constraint
            }
            Region::NextJudge => {
                matches!(stage, FaultStage::Constraint | FaultStage::ActionConstraint)
            }
        }
    }

    fn reads_state(self) -> bool {
        match self {
            Region::InitBody | Region::InitJudge(_) => false,
            Region::StoredInitJudge(_)
            | Region::NextBody
            | Region::NextJudge
            | Region::Invariant
            | Region::State
            | Region::Edge
            | Region::Property => true,
        }
    }

    fn judge(self) -> Region {
        match self {
            Region::InitBody | Region::InitJudge(_) => Region::InitJudge(None),
            Region::StoredInitJudge(_) => Region::StoredInitJudge(None),
            Region::NextBody
            | Region::NextJudge
            | Region::Invariant
            | Region::State
            | Region::Edge
            | Region::Property => Region::NextJudge,
        }
    }
}

type V<T = ()> = Result<T, CoreVerifyError>;

/// What a successor effect does, which every walk that gives its number again must do too
#[derive(Clone, Copy, PartialEq, Eq)]
enum NumberedEffect {
    Print,
    PrintT,
    Write(RunRegister),
    Read(RunRegister),
    IsSet(RunRegister),
}

struct Verifier<'p> {
    p: &'p CoreProgram,
    defined: HashSet<TempId>,
    /// The node each pure temporary binds, which a guard is read through
    defs: HashMap<TempId, CoreExpr>,
    scopes: Vec<HashSet<TempId>>,
    /// Each successor effect in walk order, by number from 1, with how many loops tell its
    /// occurrences apart
    effects: Vec<(NumberedEffect, u32)>,
    /// How many of them come before the slot being walked
    slot_effects: usize,
    /// Whether the region is inside the search for a witness, which generates nothing
    searching: bool,
    /// Proves an operation with no check before it total on what its operands may be
    total: Total<'p>,
}

/// Whether a partial operation cannot fail on any value its operands may take, an application's
/// key being in the set given with it
type Total<'p> = &'p mut dyn FnMut(&CoreExpr, Option<&CanonValue>) -> bool;

/// Verifies the region program `p` alone: its regions, temporaries, sites and effects
pub fn verify_program(p: CoreProgram) -> Result<VerifiedProgram, CoreVerifyError> {
    p.verify_order()?;
    verify_regions(p, &mut |_, _| false)
}

fn verify_regions(p: CoreProgram, total: Total<'_>) -> Result<VerifiedProgram, CoreVerifyError> {
    let mut v = Verifier {
        p: &p,
        defined: HashSet::new(),
        defs: HashMap::new(),
        scopes: vec![HashSet::new()],
        effects: Vec::new(),
        slot_effects: 0,
        searching: false,
        total,
    };
    if p.invariants.len() > MAX_INVARIANTS {
        return Err(CoreVerifyError::AbiRange(format!(
            "{} invariants, past the {MAX_INVARIANTS} an invariant code holds",
            p.invariants.len()
        )));
    }
    if u32::try_from(p.sites.len()).is_err() || u32::try_from(p.temps.len()).is_err() {
        return Err(CoreVerifyError::AbiRange(
            "more fault sites or temporaries than a u32 counts".into(),
        ));
    }
    v.scoped(|v| v.action(&p.init, Region::InitBody))?;
    if let Ok(initial) = &p.initial {
        v.scoped(|v| v.action(&initial.walk, Region::InitBody))?;
        v.scoped(|v| v.judge(&initial.judge, Region::StoredInitJudge(None)))?;
    }
    let mut effect_cuts = Vec::with_capacity(p.next.len());
    for slot in &p.next {
        v.slot_effects = v.effects.len();
        v.scoped(|v| v.action(&slot.body, Region::NextBody))?;
        effect_cuts.push(v.effects.len() as u64);
    }
    for inv in &p.invariants {
        v.scoped(|v| v.block(&inv.body, &Sort::Bool, Region::Invariant))?;
    }
    if let Some(view) = &p.view {
        v.scoped(|v| v.block_any(view, Region::State))?;
    }
    if let Some(live) = &p.live {
        // an atom's 1-based number is the code its error returns, and a pruned state's
        // PROPERTY code packs the property's beside its flags
        if live.state.len() + live.step.len() > MAX_INVARIANTS {
            return Err(CoreVerifyError::AbiRange(format!(
                "more than the {MAX_INVARIANTS} liveness atoms an error code holds"
            )));
        }
        for (at, atom) in live.state.iter().enumerate() {
            match &atom.value {
                StateValue::Eval(e) => {
                    v.scoped(|v| v.block(&e.body, &Sort::Bool, Region::State))?;
                }
                // evaluated in one pass over the atoms, so its parts come first
                StateValue::Compound(c) if c.parts.iter().any(|p| (p >> 1) as usize >= at) => {
                    return Err(CoreVerifyError::AtomPlan(at));
                }
                StateValue::Compound(_) => {}
            }
        }
        for (at, step) in live.step.iter().enumerate() {
            let region = match at < live.first_action {
                true => Region::Edge,
                false => Region::Property,
            };
            v.scoped(|v| v.block(&step.eval.body, &Sort::Bool, region))?;
        }
    }
    drop(v);
    super::emission::check_guards(&p).map_err(|_| CoreVerifyError::FactoredGuard)?;
    Ok(VerifiedProgram {
        program: p,
        effect_cuts,
    })
}

/// A specialized check whose program passed [`verify_program`], with the layout it was
/// specialized for: the only form [`lower`](crate::pipeline::lower::lower) accepts
pub struct VerifiedCore<'i, 's> {
    pub(crate) budget: warpspec_lir::budget::NodeBudget,
    layout: Rc<Layout<'i, 's>>,
    program: VerifiedProgram,
    registers: Registers,
}

impl<'i, 's> VerifiedCore<'i, 's> {
    /// The layout the program was specialized for
    pub fn layout(&self) -> &Layout<'i, 's> {
        &self.layout
    }

    /// What the registers of the program hold, as far as the stored forms tell
    pub(crate) fn registers(&self) -> &Registers {
        &self.registers
    }

    /// The verified program and the facts lowering reads from it
    pub fn verified(&self) -> &VerifiedProgram {
        &self.program
    }

    /// The verified program
    pub fn program(&self) -> &CoreProgram {
        self.program.program()
    }
}

impl std::fmt::Debug for VerifiedCore<'_, '_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VerifiedCore")
            .field("layout", &self.layout)
            .field("program", &self.program)
            .finish()
    }
}

impl CoreProgram {
    fn verify_order(&self) -> V {
        for (index, slot) in self.next.iter().enumerate() {
            if slot.tlc_action_id as usize != index || slot.split != u64::from(slot.tlc_action_id) {
                return Err(CoreVerifyError::ActionPlan(index));
            }
        }
        for (index, inv) in self.invariants.iter().enumerate() {
            if inv.index != index {
                return Err(CoreVerifyError::CheckPlan(index));
            }
        }
        Ok(())
    }

    /// Check exact coverage against startup, including repeated labels and predicate sites
    pub fn verify_startup(&self, input: &CompilerInput<'_>) -> V {
        self.verify_order()?;
        let actions = &input.actions;
        for (index, (slot, a)) in self.next.iter().zip(actions).enumerate() {
            if slot.split != a.split
                || slot.source != a.expr.id()
                || slot.name != a.name
                || slot.args != a.args
                || slot.scope != a.scope
            {
                return Err(CoreVerifyError::ActionPlan(index));
            }
        }
        if self.next.len() != actions.len() {
            return Err(CoreVerifyError::ActionPlan(
                self.next.len().min(actions.len()),
            ));
        }
        let checks = &input.checks.invariants;
        for (index, (inv, c)) in self.invariants.iter().zip(checks).enumerate() {
            if inv.name != c.source.name
                || inv.property != c.source.property
                || inv.source != c.expr.id()
                || inv.scope != c.scope
            {
                return Err(CoreVerifyError::CheckPlan(index));
            }
        }
        if self.invariants.len() != checks.len() {
            return Err(CoreVerifyError::CheckPlan(
                self.invariants.len().min(checks.len()),
            ));
        }
        // only a probe may leave out a check, so its program never stands for a verdict
        if input.request.purpose() == ModelPurpose::VerdictReady
            && uncompiled_checks(input).is_err()
        {
            return Err(CoreVerifyError::CheckPlan(checks.len()));
        }
        self.verify_live(input)
    }

    /// Check that every PROPERTY has its atoms, in startup's order and numbering
    fn verify_live(&self, input: &CompilerInput<'_>) -> V {
        let plan = temporal_plan(input);
        let checks = &input.checks;
        let Some(live) = &self.live else {
            return match has_properties(input) {
                true => Err(CoreVerifyError::AtomPlan(0)),
                false => Ok(()),
            };
        };
        /// What startup says one state atom is
        #[derive(PartialEq)]
        enum Atom {
            Eval(AtomSource),
            Compound(Compound),
        }
        let test = |t: &TemporalAtom<'_>| {
            let e = |x: &Expr| x.id();
            AtomSource::Test(match t.test {
                TemporalTest::Pred(p) => TemporalTest::Pred(e(p)),
                TemporalTest::Enabled { act, sub } => TemporalTest::Enabled {
                    act: e(act),
                    sub: e(sub),
                },
                TemporalTest::Angle { act, sub, enabled } => TemporalTest::Angle {
                    act: e(act),
                    sub: e(sub),
                    enabled,
                },
                TemporalTest::Square { act, sub } => TemporalTest::Square {
                    act: e(act),
                    sub: e(sub),
                },
                TemporalTest::Bare(act) => TemporalTest::Bare(e(act)),
                TemporalTest::Implied { act, sub } => TemporalTest::Implied {
                    act: e(act),
                    sub: e(sub),
                },
            })
        };
        let property = |c: &ActiveCheck<'_>| AtomSource::Property(c.expr.id());
        let state_at = |at: usize| -> Option<Atom> {
            let tests = plan.map_or(&[][..], |p| &p.state);
            let compounds = plan.map_or(&[][..], |p| &p.schedule.compounds);
            if let Some(a) = tests.get(at) {
                return Some(Atom::Eval(test(a)));
            }
            let at = at - tests.len();
            if let Some(c) = compounds.get(at) {
                return Some(Atom::Compound(*c));
            }
            let c = checks.init.get(at - compounds.len())?;
            Some(Atom::Eval(property(c)))
        };
        let step_at = |at: usize| -> Option<AtomSource> {
            let tests = plan.map_or(&[][..], |p| &p.step);
            match tests.get(at) {
                Some(a) => Some(test(a)),
                None => checks.action.get(at - tests.len()).map(property),
            }
        };
        for at in 0..=live.state.len() {
            let found = live.state.get(at).map(|a| match &a.value {
                StateValue::Eval(e) => Atom::Eval(e.source),
                StateValue::Compound(c) => Atom::Compound(*c),
            });
            if found != state_at(at) {
                return Err(CoreVerifyError::AtomPlan(at));
            }
        }
        for at in 0..=live.step.len() {
            if live.step.get(at).map(|s| s.eval.source) != step_at(at) {
                return Err(CoreVerifyError::AtomPlan(live.state.len() + at));
            }
        }
        if live.first_init + checks.init.len() != live.state.len()
            || live.first_action + checks.action.len() != live.step.len()
        {
            return Err(CoreVerifyError::AtomPlan(
                live.state.len() + live.step.len(),
            ));
        }
        let guards = plan.iter().flat_map(|p| &p.step).map(|a| match a.test {
            TemporalTest::Angle { enabled, .. } => enabled,
            TemporalTest::Pred(_)
            | TemporalTest::Enabled { .. }
            | TemporalTest::Square { .. }
            | TemporalTest::Bare(_)
            | TemporalTest::Implied { .. } => None,
        });
        let guards = guards.chain(checks.action.iter().map(|_| None));
        match live.step.iter().zip(guards).position(|(s, g)| s.guard != g) {
            Some(at) => Err(CoreVerifyError::AtomPlan(live.state.len() + at)),
            None => Ok(()),
        }
    }
}

/// Whether every listed universe within `repr` is strictly ascending in TLC's order, which a
/// walk over a set's bits relies on
fn ordered_universes(repr: &VarRepr, tree: &Tree) -> bool {
    match repr {
        VarRepr::BitSet { universe, .. } | VarRepr::Map { universe, .. } => universe
            .windows(2)
            .all(|w| tree.cmp(&w[0], &w[1]) == Ok(Ordering::Less)),
        VarRepr::SparseSet { elem, .. }
        | VarRepr::Seq { elem, .. }
        | VarRepr::Function { range: elem, .. } => ordered_universes(elem, tree),
        VarRepr::Tuple(parts) => parts.iter().all(|r| ordered_universes(r, tree)),
        VarRepr::Record(fields) => fields.iter().all(|(_, r)| ordered_universes(r, tree)),
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Enum { .. } | VarRepr::Interned => true,
    }
}

/// Verifies the program `s` was specialized into, keeping the layout it was written for
pub fn verify_core<'i, 's>(
    s: Specialized<'i, 's>,
) -> Result<VerifiedCore<'i, 's>, CoreVerifyError> {
    let (layout, program, budget, mut stored) = s.into_parts();
    program.verify_startup(layout.input())?;
    let tree = &layout.input().startup.tree;
    for v in &layout.plan().schema.vars {
        ordered_universes(&v.repr, tree)
            .then_some(())
            .ok_or_else(|| CoreVerifyError::Universe(v.name.clone()))?;
    }
    let registers = stored.registers(&program.temps);
    Ok(VerifiedCore {
        registers,
        budget,
        layout,
        program: verify_regions(program, &mut |e, keys| stored.total(e, keys))?,
    })
}

impl<'p> Verifier<'p> {
    fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> V<T>) -> V<T> {
        self.scopes.push(HashSet::new());
        let r = f(self);
        self.scopes.pop();
        r
    }

    fn sort_of(&self, t: TempId) -> V<&Sort> {
        self.p
            .temps
            .get(t.0 as usize)
            .ok_or(CoreVerifyError::UnknownTemp(t))
    }

    fn define(&mut self, t: TempId, sort: &Sort) -> V {
        let declared = self.sort_of(t)?;
        if declared != sort {
            return Err(CoreVerifyError::SortMismatch {
                temp: t,
                declared: declared.clone(),
                used: sort.clone(),
            });
        }
        if !self.defined.insert(t) {
            return Err(CoreVerifyError::Redefined(t));
        }
        self.scopes
            .last_mut()
            .expect("a scope stays open")
            .insert(t);
        Ok(())
    }

    fn operand(&self, v: &CoreVal) -> V<Sort> {
        match v {
            CoreVal::Static(c) => Ok(sorts::of_value(c)),
            CoreVal::Dynamic(t, s) => {
                let declared = self.sort_of(*t)?;
                if declared != s {
                    return Err(CoreVerifyError::SortMismatch {
                        temp: *t,
                        declared: declared.clone(),
                        used: s.clone(),
                    });
                }
                if !self.scopes.iter().any(|sc| sc.contains(t)) {
                    return Err(CoreVerifyError::NotInScope(*t));
                }
                Ok(s.clone())
            }
        }
    }

    fn boolean(&self, v: &CoreVal, what: &str) -> V {
        match self.operand(v)? {
            Sort::Bool => Ok(()),
            other @ Sort::Bottom
            | other @ Sort::Int
            | other @ Sort::Str
            | other @ Sort::Symbol
            | other @ Sort::Model
            | other @ Sort::Set(_)
            | other @ Sort::Seq(_)
            | other @ Sort::Tuple(_)
            | other @ Sort::Variants(_)
            | other @ Sort::Record(_)
            | other @ Sort::Function { .. }
            | other @ Sort::Dynamic => Err(CoreVerifyError::NotBoolean(format!(
                "{what} of sort {other:?}"
            ))),
        }
    }

    fn site(&self, site: FaultSiteId, r: Region) -> V {
        let s = self
            .p
            .sites
            .get(site.0 as usize)
            .ok_or(CoreVerifyError::UnknownSite(site))?;
        if s.id != site {
            return Err(CoreVerifyError::UnknownSite(site));
        }
        // every stop without an answer says why
        if matches!(s.cause, SiteCause::Fault(f) if f.is_non_tlc_stop()) {
            return Err(CoreVerifyError::UnexplainedStop(site));
        }
        let stage = s.fault().stage();
        if !r.stage_ok(stage) {
            return Err(CoreVerifyError::WrongStage { site, stage });
        }
        Ok(())
    }

    /// Whether a statement of `r` may call the checker's runtime
    fn calls_runtime(&self, r: Region) -> V {
        match r {
            Region::InitBody
            | Region::InitJudge(_)
            | Region::StoredInitJudge(_)
            | Region::Invariant
                if self.searching =>
            {
                Err(CoreVerifyError::StateEffect)
            }
            Region::InitBody
            | Region::InitJudge(_)
            | Region::StoredInitJudge(_)
            | Region::NextBody
            | Region::NextJudge
            | Region::Invariant
            | Region::Property => Ok(()),
            Region::State | Region::Edge => Err(CoreVerifyError::StateEffect),
        }
    }

    fn effect_site(&mut self, site: EffectSite, effect: NumberedEffect, r: Region) -> V {
        if site.phase != r.phase() {
            return Err(CoreVerifyError::WrongPhase {
                expected: r.phase(),
                found: site.phase,
            });
        }
        if site.number.is_none() && site.loops.shared != 0 {
            return Err(CoreVerifyError::SharedEffect);
        }
        let counted = site.loops.counted();
        if let (true, Some(n)) = (site.again, site.number) {
            // a search that takes one action alone does the numbers of its slots alone
            let first = (usize::try_from(n).ok().and_then(|n| n.checked_sub(1)))
                .filter(|first| *first >= self.slot_effects);
            return match first.and_then(|first| self.effects.get(first)) {
                Some(first) if *first == (effect, counted) => Ok(()),
                Some(_) | None => Err(CoreVerifyError::RepeatedEffect(n)),
            };
        }
        let next = self.effects.len() as u64 + 1;
        let expected = (site.phase == EffectPhase::Successor).then_some(next);
        if site.number != expected || site.again {
            return Err(CoreVerifyError::EffectNumber {
                expected,
                found: site.number,
            });
        }
        if let Some(n) = expected {
            if n >= CHECK_EFFECT || n >= u64::from(ALL_NUMBERED_EFFECTS) {
                return Err(CoreVerifyError::AbiRange(format!(
                    "effect number {n} past the runtime's"
                )));
            }
            self.effects.push((effect, counted));
        }
        Ok(())
    }

    fn stmts(&mut self, stmts: &'p [Stmt], r: Region) -> V {
        for (i, s) in stmts.iter().enumerate() {
            match s {
                Stmt::Let { dst, sort, def } => {
                    match def {
                        Def::Expr(e) => {
                            self.expr(e, r)?;
                            self.set_expr(*dst, sort, e, r)?;
                            // the check just before must prove the operation's own condition
                            // on its own operands
                            let cond = match i.checked_sub(1).map(|j| &stmts[j]) {
                                Some(Stmt::Check { cond, .. }) => Some(cond),
                                _ => None,
                            };
                            let guarded = cond.is_some_and(|cond| self.proves(cond, e));
                            let keys = cond.and_then(|cond| self.tested_keys(cond, e));
                            if partial(e)
                                && !guarded
                                && !total_on(e)
                                && !(self.total)(e, keys.as_ref())
                            {
                                return Err(CoreVerifyError::UnguardedPartial(*dst));
                            }
                            self.defs.insert(*dst, e.clone());
                        }
                        Def::ReadRegister { key, site } => {
                            self.calls_runtime(r)?;
                            self.effect_site(*site, NumberedEffect::Read(*key), r)?;
                            runtime_sort(*dst, sort, Sort::Int)?;
                        }
                        Def::RegisterSet { key, site } => {
                            self.calls_runtime(r)?;
                            self.effect_site(*site, NumberedEffect::IsSet(*key), r)?;
                            runtime_sort(*dst, sort, Sort::Bool)?;
                        }
                        Def::ReadLevel(of) => {
                            self.calls_runtime(r)?;
                            let expands =
                                matches!(r.phase(), EffectPhase::Successor | EffectPhase::Step);
                            if *of != LevelOf::Checked && !expands {
                                return Err(CoreVerifyError::NoExpandedState);
                            }
                            runtime_sort(*dst, sort, Sort::Int)?;
                        }
                    }
                    self.define(*dst, sort)?;
                }
                Stmt::Check { cond, site } => {
                    self.boolean(cond, "a check")?;
                    self.site(*site, r)?;
                    if known_bool(cond) == Some(false) {
                        return Err(CoreVerifyError::KnownFailure(*site));
                    }
                }
                Stmt::Effect { effect, site } => {
                    self.calls_runtime(r)?;
                    let numbered = match effect {
                        super::Effect::Print { label, value } => {
                            for v in label.values() {
                                self.operand(v)?;
                            }
                            for v in value.values() {
                                self.operand(v)?;
                            }
                            NumberedEffect::Print
                        }
                        super::Effect::PrintT { value } => {
                            for v in value.values() {
                                self.operand(v)?;
                            }
                            NumberedEffect::PrintT
                        }
                        super::Effect::WriteRegister { key, value } => {
                            self.operand(value)?;
                            NumberedEffect::Write(*key)
                        }
                    };
                    self.effect_site(*site, numbered, r)?;
                }
                Stmt::If {
                    cond,
                    join,
                    sort,
                    then,
                    els,
                } => {
                    self.boolean(cond, "a conditional")?;
                    self.scoped(|v| v.block(then, sort, r))?;
                    self.scoped(|v| v.block(els, sort, r))?;
                    self.define(*join, sort)?;
                }
                Stmt::Fold { acc, plan, body } => {
                    let sort = self.scoped(|v| {
                        let sort = match plan {
                            FoldPlan::Quantifier { plan, .. } => {
                                v.plan(plan)?;
                                &Sort::Bool
                            }
                            FoldPlan::Value { sort, seed, source } => {
                                let found = v.operand(seed)?;
                                if !fits(seed, sort) {
                                    return Err(CoreVerifyError::YieldSort {
                                        want: sort.clone(),
                                        found,
                                    });
                                }
                                match source {
                                    FoldSource::Members(plan) => v.plan(plan)?,
                                    FoldSource::Copies { count, invalid } => {
                                        if v.operand(count)? != Sort::Int {
                                            return Err(CoreVerifyError::Plan(
                                                "non-integer multiplicity".into(),
                                            ));
                                        }
                                        v.site(*invalid, r)?;
                                    }
                                }
                                // only the body can read the current value before the fold
                                // defines the final result in the enclosing scope
                                v.scopes.last_mut().expect("fold scope").insert(*acc);
                                sort
                            }
                        };
                        v.block(body, sort, r)?;
                        Ok(sort)
                    })?;
                    self.define(*acc, sort)?;
                }
                Stmt::Witness { dst, search } => {
                    let around = std::mem::replace(&mut self.searching, true);
                    self.scoped(|v| v.action(&search.body, r))?;
                    self.searching = around;
                    self.define(*dst, &search.seek.sort())?;
                }
            }
        }
        Ok(())
    }

    /// Whether `cond` holding proves the partial `e` cannot fail: `q # 0` before `p \div q`,
    /// `q > 0` before `p % q`, `Len(s) > 0` before `Head(s)` or `Tail(s)`,
    /// `Cardinality(s) > 0` before the first member of `s`, and `k \in DOMAIN f` before
    /// `f[k]`, each on the operation's own operands
    fn proves(&self, cond: &CoreVal, e: &CoreExpr) -> bool {
        let CoreVal::Dynamic(t, _) = cond else {
            return false;
        };
        let Some(CoreExpr::Binary(op, a, b)) = self.defs.get(t) else {
            return false;
        };
        let zero = |v: &CoreVal| static_int(v) == Some(0);
        match e {
            CoreExpr::Binary(CoreBinOp::Div, _, q) => {
                *op == CoreBinOp::Ne && ((a == q && zero(b)) || (b == q && zero(a)))
            }
            CoreExpr::Binary(CoreBinOp::Mod, _, q) => {
                (*op == CoreBinOp::Gt && a == q && zero(b))
                    || (*op == CoreBinOp::Lt && b == q && zero(a))
            }
            CoreExpr::Unary(CoreUnOp::Head | CoreUnOp::Tail, s) => {
                (*op == CoreBinOp::Gt && zero(b) && self.is_len(a, s))
                    || (*op == CoreBinOp::Lt && zero(a) && self.is_len(b, s))
            }
            CoreExpr::First(s) => {
                (*op == CoreBinOp::Gt && zero(b) && self.is_card(a, s))
                    || (*op == CoreBinOp::Lt && zero(a) && self.is_card(b, s))
            }
            CoreExpr::Binary(CoreBinOp::Apply, f, k) => {
                *op == CoreBinOp::In && a == k && self.within_domain(b, f)
            }
            CoreExpr::Val(_)
            | CoreExpr::ReadVar(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::Set(_)
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
            | CoreExpr::Except { .. }
            | CoreExpr::Insert { .. }
            | CoreExpr::Convert { .. }
            | CoreExpr::Arena { .. } => false,
        }
    }

    /// The known set `cond` finds the key of the application `e` in
    fn tested_keys(&self, cond: &CoreVal, e: &CoreExpr) -> Option<CanonValue> {
        let (CoreVal::Dynamic(t, _), CoreExpr::Binary(CoreBinOp::Apply, _, k)) = (cond, e) else {
            return None;
        };
        let Some(CoreExpr::Binary(CoreBinOp::In, x, CoreVal::Static(keys))) = self.defs.get(t)
        else {
            return None;
        };
        (x == k).then(|| keys.clone())
    }

    /// Whether `c` is `Cardinality(s)`
    fn is_card(&self, c: &CoreVal, s: &CoreVal) -> bool {
        match c {
            CoreVal::Dynamic(t, _) => {
                matches!(self.defs.get(t), Some(CoreExpr::Unary(CoreUnOp::Card, x)) if x == s)
            }
            CoreVal::Static(_) => false,
        }
    }

    /// Whether `l` is `Len(s)`
    fn is_len(&self, l: &CoreVal, s: &CoreVal) -> bool {
        match l {
            CoreVal::Dynamic(t, _) => {
                matches!(self.defs.get(t), Some(CoreExpr::Unary(CoreUnOp::Len, x)) if x == s)
            }
            CoreVal::Static(_) => false,
        }
    }

    /// Whether every member of the set `d` is in `DOMAIN f`: `d` is `DOMAIN f` itself, a
    /// static subset of a constant function's domain, or the static domain a tuple's or
    /// record's sort fixes
    fn within_domain(&self, d: &CoreVal, f: &CoreVal) -> bool {
        match d {
            CoreVal::Dynamic(t, _) => {
                matches!(self.defs.get(t), Some(CoreExpr::Unary(CoreUnOp::Domain, x)) if x == f)
            }
            CoreVal::Static(c) => {
                let Node::Set(ks) = c.node() else {
                    return false;
                };
                if let CoreVal::Static(fc) = f {
                    return match fc.node() {
                        Node::Seq(xs) => ks.iter().all(|k| {
                            matches!(k.node(), Node::Int(i) if i >= 1 && (i as usize) <= xs.len())
                        }),
                        Node::Rec(fs) => ks.iter().all(|k| {
                            matches!(k.node(), Node::Str(s) if fs.iter().any(|(n, _)| Reader.str_text(n) == Reader.str_text(s)))
                        }),
                        Node::Fun(ps) => ks.iter().all(|k| ps.iter().any(|(pk, _)| pk == k)),
                        Node::Bool(_)
                        | Node::Int(_)
                        | Node::Str(_)
                        | Node::Model(_)
                        | Node::Set(_) => false,
                    };
                }
                match sorts::of(f) {
                    Sort::Tuple(xs) => ks.iter().all(
                        |k| matches!(k.node(), Node::Int(i) if i >= 1 && (i as usize) <= xs.len()),
                    ),
                    Sort::Record(fs) => ks.iter().all(
                        |k| matches!(k.node(), Node::Str(s) if fs.contains_key(Reader.str_text(s))),
                    ),
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Str
                    | Sort::Symbol
                    | Sort::Model
                    | Sort::Set(_)
                    | Sort::Seq(_)
                    | Sort::Function { .. }
                    | Sort::Variants(_)
                    | Sort::Dynamic => false,
                }
            }
        }
    }

    fn set_expr(&mut self, dst: TempId, sort: &Sort, e: &'p CoreExpr, r: Region) -> V {
        let bad = || CoreVerifyError::InvalidSet(dst);
        let elem = |v: &CoreVal| {
            let Sort::Set(x) = sorts::of(v) else {
                return Err(bad());
            };
            Ok(*x)
        };
        let valid = match e {
            CoreExpr::Set(set) => {
                let whole = Sort::Dynamic;
                let member = match sort {
                    Sort::Set(member) if !sorts::has_dynamic(member) => &**member,
                    // only its members, each whole, make a set of varying shape
                    Sort::Dynamic
                        if matches!(
                            set.source,
                            SetSource::Listed(_) | SetSource::Comprehension { .. }
                        ) =>
                    {
                        &whole
                    }
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Str
                    | Sort::Symbol
                    | Sort::Model
                    | Sort::Set(_)
                    | Sort::Seq(_)
                    | Sort::Tuple(_)
                    | Sort::Record(_)
                    | Sort::Variants(_)
                    | Sort::Function { .. }
                    | Sort::Dynamic => return Err(bad()),
                };
                if set.capacity > i32::MAX as u32 {
                    return Err(bad());
                }
                match &set.source {
                    SetSource::Listed(xs) => {
                        xs.iter().all(|v| fits(v, member)) && xs.len() <= set.capacity as usize
                    }
                    SetSource::Combine(_, a, b) => sorts::join(&elem(a)?, &elem(b)?) == *member,
                    SetSource::Power(x) => {
                        sorts::of(x) == *member
                            && matches!(member, Sort::Set(_))
                            && set.capacity > 0
                    }
                    SetSource::Flatten(x) => elem(x)? == *sort,
                    SetSource::Image { base, graph } => {
                        let of = elem(base)?;
                        let known: HashSet<&CanonValue> = graph.iter().map(|(x, _)| x).collect();
                        known.len() == graph.len()
                            && graph.iter().all(|(x, y)| {
                                fits(&CoreVal::Static(x.clone()), &of)
                                    && fits(&CoreVal::Static(y.clone()), member)
                            })
                    }
                    SetSource::Comprehension { kind, plan, body } => {
                        let want = match kind {
                            Collect::Map => member,
                            Collect::Filter => {
                                if !matches!(plan.bounds.as_slice(), [b] if b.sort == *member) {
                                    return Err(bad());
                                }
                                &Sort::Bool
                            }
                        };
                        self.scoped(|v| {
                            v.plan(plan)?;
                            v.block(body, want, r)
                        })?;
                        true
                    }
                }
            }
            CoreExpr::First(x) => elem(x)? == *sort,
            CoreExpr::Unary(CoreUnOp::Card, x) => {
                matches!(sorts::of(x), Sort::Set(_)) && *sort == Sort::Int
            }
            CoreExpr::Binary(CoreBinOp::In, x, y) => {
                let m = elem(y)?;
                *sort == Sort::Bool && !sorts::has_dynamic(&sorts::join(&sorts::of(x), &m))
            }
            CoreExpr::Binary(CoreBinOp::SubsetEq, x, y) => {
                *sort == Sort::Bool && !sorts::has_dynamic(&sorts::join(&elem(x)?, &elem(y)?))
            }
            CoreExpr::Insert { base, key, value } => {
                let entry = Sort::Function {
                    dom: Box::new(sorts::of_value(key)),
                    range: Box::new(sorts::of(value)),
                };
                let Sort::Function { range, .. } = sort else {
                    return Err(CoreVerifyError::InvalidMap(dst));
                };
                if sorts::join(&entry, sort) != *sort || !fits(base, sort) || !fits(value, range) {
                    return Err(CoreVerifyError::InvalidMap(dst));
                }
                true
            }
            CoreExpr::Val(_)
            | CoreExpr::ReadVar(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
            | CoreExpr::Except { .. } => true,
            CoreExpr::Convert { value, site } => {
                self.site(*site, r)?;
                sorts::has_dynamic(sort) || sorts::has_dynamic(&sorts::of(value))
            }
            CoreExpr::Arena { op, args, site } => {
                self.site(*site, r)?;
                let (want, result) = op.sorts();
                *sort == result
                    && want.len() == args.len()
                    && want.iter().zip(args).all(|(want, v)| fits(v, want))
            }
        };
        valid.then_some(()).ok_or_else(bad)
    }

    fn expr(&self, e: &CoreExpr, r: Region) -> V {
        match e {
            CoreExpr::ReadPrime(_) if !matches!(r, Region::Edge | Region::Property) => {
                return Err(CoreVerifyError::PrimedRead);
            }
            CoreExpr::ReadVar(_) if !r.reads_state() => return Err(CoreVerifyError::StateRead),
            CoreExpr::Val(_)
            | CoreExpr::ReadVar(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(..)
            | CoreExpr::Binary(..)
            | CoreExpr::Select { .. }
            | CoreExpr::Set(_)
            | CoreExpr::First(..)
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
            | CoreExpr::Except { .. }
            | CoreExpr::Insert { .. }
            | CoreExpr::Convert { .. }
            | CoreExpr::Arena { .. } => {}
        }
        let mut res = Ok(());
        each_operand(e, &mut |v| {
            if res.is_ok() {
                res = self.operand(v).map(|_| ());
            }
        });
        res
    }

    /// A block yielding a value of `want`
    fn block(&mut self, b: &'p Block, want: &Sort, r: Region) -> V {
        self.stmts(&b.stmts, r)?;
        match &b.end {
            End::Yield(v) => {
                let found = self.operand(v)?;
                if !fits(v, want) {
                    return Err(CoreVerifyError::YieldSort {
                        want: want.clone(),
                        found,
                    });
                }
                Ok(())
            }
            End::Raise(site) => self.site(*site, r),
            End::If { cond, then, els } => {
                self.boolean(cond, "a conditional end")?;
                self.scoped(|v| v.block(then, want, r))?;
                self.scoped(|v| v.block(els, want, r))
            }
        }
    }

    /// A block yielding a value of any one sort (the VIEW)
    fn block_any(&mut self, b: &'p Block, r: Region) -> V {
        let want = yielded_sort(b);
        self.block(b, &want, r)
    }

    fn plan(&mut self, plan: &IterPlan) -> V {
        if plan.bounds.is_empty() {
            return Err(CoreVerifyError::Plan("a loop with no bound".into()));
        }
        for b in &plan.bounds {
            let set = match &b.domain {
                Domain::Set(set) => set,
                Domain::Interval { lo, hi } => {
                    let ends = [self.operand(lo)?, self.operand(hi)?];
                    if b.sort != Sort::Int || ends.iter().any(|s| *s != Sort::Int) {
                        return Err(CoreVerifyError::Plan(format!(
                            "a bound of sort {:?} over an interval from {:?} to {:?}",
                            b.sort, ends[0], ends[1]
                        )));
                    }
                    continue;
                }
            };
            match self.operand(set)? {
                Sort::Set(e) if *e == b.sort || *e == Sort::Bottom => {}
                Sort::Dynamic if b.sort == Sort::Dynamic => {}
                other @ Sort::Bottom
                | other @ Sort::Bool
                | other @ Sort::Int
                | other @ Sort::Str
                | other @ Sort::Symbol
                | other @ Sort::Model
                | other @ Sort::Set(_)
                | other @ Sort::Seq(_)
                | other @ Sort::Tuple(_)
                | other @ Sort::Variants(_)
                | other @ Sort::Record(_)
                | other @ Sort::Function { .. }
                | other @ Sort::Dynamic => {
                    return Err(CoreVerifyError::Plan(format!(
                        "a bound of sort {:?} over a domain of sort {other:?}",
                        b.sort
                    )));
                }
            }
        }
        for b in &plan.bounds {
            self.define(b.elem, &b.sort)?;
        }
        Ok(())
    }

    fn action(&mut self, a: &'p Action, r: Region) -> V {
        match a {
            Action::Disabled => Ok(()),
            Action::Found if self.searching => Ok(()),
            Action::Generate(_) if self.searching => Err(CoreVerifyError::Witness),
            Action::Found => Err(CoreVerifyError::Witness),
            Action::Raise(site) => self.site(*site, r),
            Action::Do(stmts, rest) => {
                self.stmts(stmts, r)?;
                self.action(rest, r)
            }
            Action::Choose(xs) => {
                for x in xs {
                    self.scoped(|v| v.action(x, r))?;
                }
                Ok(())
            }
            Action::If { cond, then, els } => {
                self.boolean(cond, "an action's condition")?;
                self.scoped(|v| v.action(then, r))?;
                self.scoped(|v| v.action(els, r))
            }
            Action::ForEach { plan, body } => self.scoped(|v| {
                if matches!(plan, super::LoopPlan::FactoredGuard(_)) && r != Region::NextBody {
                    return Err(CoreVerifyError::FactoredGuard);
                }
                v.plan(plan)?;
                v.action(body, r)
            }),
            Action::Generate(Generated::Intermediate) if r == Region::NextBody => Ok(()),
            Action::Generate(Generated::Intermediate) => Err(CoreVerifyError::Candidate(
                "intermediate outside Next".into(),
            )),
            Action::Generate(Generated::Incomplete { assigned, site }) => {
                if assigned.len() != self.p.vars || assigned.iter().all(Option::is_some) {
                    return Err(CoreVerifyError::Candidate(format!(
                        "an incomplete candidate of {} values, {} assigned, for {} variables",
                        assigned.len(),
                        assigned.iter().flatten().count(),
                        self.p.vars
                    )));
                }
                for x in assigned.iter().flatten() {
                    self.operand(x)?;
                }
                self.site(*site, r)
            }
            Action::Generate(Generated::Complete { state, judge }) => {
                if state.len() != self.p.vars {
                    return Err(CoreVerifyError::Candidate(format!(
                        "a candidate of {} values for {} variables",
                        state.len(),
                        self.p.vars
                    )));
                }
                for x in state {
                    self.operand(x)?;
                }
                self.judge(judge, r.judge())
            }
        }
    }

    fn judge(&mut self, j: &'p Judge, r: Region) -> V {
        match j {
            Judge::Constraint { index, check } => {
                let inner = match r {
                    Region::InitJudge(before) if before.is_none_or(|p| p < *index) => {
                        Region::InitJudge(Some(*index))
                    }
                    Region::StoredInitJudge(before) if before.is_none_or(|p| p < *index) => {
                        Region::StoredInitJudge(Some(*index))
                    }
                    Region::InitBody
                    | Region::InitJudge(_)
                    | Region::StoredInitJudge(_)
                    | Region::NextBody
                    | Region::NextJudge
                    | Region::Invariant
                    | Region::State
                    | Region::Edge
                    | Region::Property => return Err(CoreVerifyError::CheckPlan(*index)),
                };
                self.judge(check, inner)
            }
            Judge::Keep | Judge::Prune => Ok(()),
            Judge::Raise(site) => self.site(*site, r),
            // it is no constraint's error
            Judge::Unlisted(site) if r == Region::NextJudge => self.site(*site, Region::NextBody),
            Judge::Unlisted(_) => Err(CoreVerifyError::Candidate(
                "an unlisted value outside Next".into(),
            )),
            Judge::Do(stmts, rest) => {
                self.stmts(stmts, r)?;
                self.judge(rest, r)
            }
            Judge::If { cond, then, els } => {
                self.boolean(cond, "a constraint")?;
                self.scoped(|v| v.judge(then, r))?;
                self.scoped(|v| v.judge(els, r))
            }
        }
    }
}

/// Whether a register of sort `want` holds `v` as it is: a value of varying shape is put in one
/// only by a conversion, which a run stops at where it fails
fn fits(v: &CoreVal, want: &Sort) -> bool {
    let found = sorts::of(v);
    let known = matches!(v, CoreVal::Static(_));
    found == *want
        || (sorts::join(&found, want) == *want
            && (known || !sorts::has_dynamic(want) && !sorts::has_dynamic(&found)))
}

/// The sort the yields of `b` join to
fn yielded_sort(b: &Block) -> Sort {
    match &b.end {
        End::Yield(v) => sorts::of(v),
        End::Raise(_) => Sort::Bottom,
        End::If { then, els, .. } => sorts::join(&yielded_sort(then), &yielded_sort(els)),
    }
}

fn known_bool(v: &CoreVal) -> Option<bool> {
    match v {
        CoreVal::Static(c) => match c.node() {
            Node::Bool(b) => Some(b),
            Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        },
        CoreVal::Dynamic(..) => None,
    }
}

/// Whether `e` can fail on some operands of its sorts
fn partial(e: &CoreExpr) -> bool {
    match e {
        CoreExpr::Binary(op, ..) => {
            matches!(op, CoreBinOp::Div | CoreBinOp::Mod | CoreBinOp::Apply)
        }
        CoreExpr::Unary(op, _) => matches!(op, CoreUnOp::Head | CoreUnOp::Tail),
        CoreExpr::First(_) => true,
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Select { .. }
        | CoreExpr::Set(_)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. }
        | CoreExpr::Insert { .. }
        | CoreExpr::Convert { .. }
        | CoreExpr::Arena { .. } => false,
    }
}

/// The integer `v` is, when known
fn static_int(v: &CoreVal) -> Option<i32> {
    match v {
        CoreVal::Static(c) => match c.node() {
            Node::Int(i) => Some(i),
            Node::Bool(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        },
        CoreVal::Dynamic(..) => None,
    }
}

/// Whether a partial `e` is total on its operands, as their sorts and known values show
fn total_on(e: &CoreExpr) -> bool {
    let int = static_int;
    match e {
        CoreExpr::Binary(CoreBinOp::Div, _, q) => int(q).is_some_and(|q| q != 0 && q != -1),
        CoreExpr::Binary(CoreBinOp::Mod, _, q) => int(q).is_some_and(|q| q > 0),
        CoreExpr::Binary(CoreBinOp::Apply, f, k) => match (sorts::of(f), k) {
            (Sort::Tuple(xs), _) => int(k).is_some_and(|i| i >= 1 && (i as usize) <= xs.len()),
            (Sort::Record(fs), CoreVal::Static(c)) => match c.node() {
                Node::Str(s) => fs.contains_key(Reader.str_text(s)),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => false,
            },
            _ => false,
        },
        CoreExpr::Unary(CoreUnOp::Head | CoreUnOp::Tail, s) => {
            matches!(sorts::of(s), Sort::Tuple(xs) if !xs.is_empty())
        }
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::Set(_)
        | CoreExpr::First(..)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. }
        | CoreExpr::Insert { .. }
        | CoreExpr::Convert { .. }
        | CoreExpr::Arena { .. } => false,
    }
}

fn runtime_sort(temp: TempId, declared: &Sort, used: Sort) -> Result<(), CoreVerifyError> {
    if *declared == used {
        return Ok(());
    }
    Err(CoreVerifyError::SortMismatch {
        temp,
        declared: declared.clone(),
        used,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::DeclineRule;
    use crate::pipeline::core_ir::{
        AtomEval, Bound, Effect, LiveProgram, LoopPlan, Loops, Seek, StateAtom, StepAtom,
        WitnessPlan,
    };
    use warpspec_value::canon::NameTable;

    #[test]
    fn a_factored_guard_needs_one_repeated_successor() {
        use crate::pipeline::core_ir::Slot;
        use warpspec_sema::startup::ActionArgs;

        let tree = Tree::new(NameTable::new([]));
        let domain = tree.set(vec![tree.int(0), tree.int(1)]).unwrap();
        let program = |value| CoreProgram {
            vars: 1,
            init: Action::Disabled,
            initial: Err(DeclineRule::MissingInit.into_reason()),
            next: vec![Slot {
                tlc_action_id: 0,
                split: 0,
                source: Expr::bool(true).id(),
                name: "Next".into(),
                args: ActionArgs::None,
                scope: Default::default(),
                body: Action::ForEach {
                    plan: LoopPlan::FactoredGuard(IterPlan {
                        bounds: vec![Bound {
                            elem: TempId(0),
                            sort: Sort::Int,
                            domain: Domain::Set(CoreVal::Static(domain.clone())),
                        }],
                    }),
                    body: Box::new(Action::Generate(Generated::Complete {
                        state: vec![value],
                        judge: Judge::Keep,
                    })),
                },
            }],
            invariants: vec![],
            view: None,
            live: None,
            sites: vec![],
            temps: vec![Sort::Int],
        };
        let repeated = program(CoreVal::Static(tree.int(1)));
        assert_eq!(
            verify_program(repeated.clone()).unwrap().program(),
            &repeated
        );
        assert_eq!(
            verify_program(program(CoreVal::Dynamic(TempId(0), Sort::Int))).err(),
            Some(CoreVerifyError::FactoredGuard)
        );
    }

    /// The search evaluates a VIEW and a liveness atom as often as it likes, where a `[][A]_v`
    /// PROPERTY is evaluated once for each step
    #[test]
    fn an_effect_is_refused_where_the_search_evaluates_again() {
        let tree = Tree::new(NameTable::new([]));
        let block = |phase| Block {
            stmts: vec![Stmt::Effect {
                effect: Effect::PrintT {
                    value: CoreVal::Static(tree.int(1)).into(),
                },
                site: EffectSite {
                    phase,
                    number: None,
                    again: false,
                    loops: Loops::default(),
                },
            }],
            end: End::Yield(CoreVal::Static(tree.bool(true))),
        };
        let program = |view, live| CoreProgram {
            vars: 1,
            init: Action::Disabled,
            initial: Err(DeclineRule::MissingInit.into_reason()),
            next: vec![],
            invariants: vec![],
            view,
            live,
            sites: vec![],
            temps: vec![],
        };
        let eval = |phase| AtomEval {
            source: AtomSource::Property(Expr::bool(true).id()),
            body: block(phase),
        };
        let state = LiveProgram {
            state: vec![StateAtom {
                name: "P".into(),
                value: StateValue::Eval(eval(EffectPhase::State)),
            }],
            step: vec![],
            first_init: 1,
            first_action: 0,
        };
        let step = |phase, first_action| LiveProgram {
            state: vec![],
            step: vec![StepAtom {
                name: "P".into(),
                eval: eval(phase),
                guard: None,
            }],
            first_init: 0,
            first_action,
        };
        for refused in [
            program(Some(block(EffectPhase::State)), None),
            program(None, Some(state)),
            program(None, Some(step(EffectPhase::State, 1))),
        ] {
            let verified = verify_program(refused).err();
            assert_eq!(verified, Some(CoreVerifyError::StateEffect));
        }
        let property = program(None, Some(step(EffectPhase::Step, 0)));
        assert_eq!(
            verify_program(property.clone()).unwrap().program(),
            &property
        );
    }

    #[test]
    fn a_witness_cannot_consume_a_factored_guard() {
        let tree = Tree::new(NameTable::new([]));
        let domain = tree.set(vec![tree.int(0), tree.int(1)]).unwrap();
        let iter = IterPlan {
            bounds: vec![Bound {
                elem: TempId(0),
                sort: Sort::Int,
                domain: Domain::Set(CoreVal::Static(domain)),
            }],
        };
        let program = |plan| CoreProgram {
            vars: 1,
            init: Action::Disabled,
            initial: Err(DeclineRule::MissingInit.into_reason()),
            next: vec![],
            invariants: vec![],
            view: Some(Block {
                stmts: vec![Stmt::Witness {
                    dst: TempId(1),
                    search: WitnessPlan {
                        seek: Seek::Any,
                        body: Box::new(Action::ForEach {
                            plan,
                            body: Box::new(Action::Found),
                        }),
                    },
                }],
                end: End::Yield(CoreVal::Dynamic(TempId(1), Sort::Bool)),
            }),
            live: None,
            sites: vec![],
            temps: vec![Sort::Int, Sort::Bool],
        };
        let ordinary = program(LoopPlan::Enumerate(iter.clone()));
        assert_eq!(
            verify_program(ordinary.clone()).unwrap().program(),
            &ordinary
        );
        assert_eq!(
            verify_program(program(LoopPlan::FactoredGuard(iter))).err(),
            Some(CoreVerifyError::FactoredGuard)
        );
    }
}
