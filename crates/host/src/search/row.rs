//! What one worker makes of one state: its successors built, admitted and checked in TLC's
//! order. The only code that decides a failure of an expansion, and in what order two of them
//! come

use color_eyre::eyre::Result;
use warpspec_abi::check_order::{CheckMode, Fate, InitPropCheck};
use warpspec_abi::packed::{DecodedInvCode, DecodedPrunedCode, InvFailureKind, decode_inv_code, decode_pruned_code};
use warpspec_abi::walk::EmissionCounter;
use warpspec_abi::wire::graph::StepsEnd;
use warpspec_abi::wire::claim::{
    Admission, Candidate, Check, ConstraintKind, Emission, Event, ExpansionFault, Fault as ClaimFault, InitialCheck,
    Occurrence, Predicate, Stop, SuccessorCheck, TrapStage, Visit,
};
use warpspec_abi::{FaultKind, RaisedKind, SiteRef, TrapClass, TrapReason, classify_site};

use super::Discoveries;
use super::lineage::Lineage;
use super::visited::{Admitted, IndexStop, Visited};
use crate::check_order::{
    ActionFail, AtomRaised, PredicateFault, atom_name, eval_action_props, eval_init_props, scan_invariants,
};
use crate::generated::{BuildOutcome, Fault, LiveMeta, OrderedBuild, OrderedWalk, Spec};
use crate::liveness::claim::{Next, Recorder};

/// The discovery a repeat stands for, in a search whose index numbers them
pub(crate) fn numbered(discovery: Option<u64>) -> Result<u64> {
    discovery.ok_or_else(|| color_eyre::eyre::eyre!("an index of keys alone has no discovery numbers"))
}

/// How a claim that lists every row holds a state the constraints kept
fn listed_admission(admitted: Admitted) -> Result<Admission> {
    Ok(match admitted {
        Admitted::New => Admission::New,
        Admitted::Repeat(discovery) => Admission::Seen { discovery: numbered(discovery)? },
    })
}

/// How a [`StopPath`] row holds one, where repeats carry no discovery ID
fn stop_admission(admitted: Admitted) -> Admission {
    match admitted {
        Admitted::New => Admission::New,
        Admitted::Repeat(_) => Admission::Visited,
    }
}

pub(crate) fn occurrence<St>(
    action: u32,
    emission: u64,
    build: &OrderedBuild<'_, St>,
    copy: u32,
) -> Occurrence {
    Occurrence { action, emission, slot: build.slot, cursor: build.cursor.to_vec(), copy }
}

/// The occurrences of the row being expanded: counted and listed. Few rows end up in a claim,
/// so it keeps its memory from one row to the next and makes the claim's [`Emission`]s only
/// for a row that does
#[derive(Default)]
pub(crate) struct RowLog {
    pub(super) intermediates: u64,
    pub(super) emitted: u64,
    /// Those the constraints kept
    pub(super) kept: u64,
    noted: Vec<Noted>,
    /// The cursor and then the state of each of `noted`
    words: Vec<u64>,
}

/// An occurrence without its words
struct Noted {
    action: u32,
    emission: u64,
    slot: u32,
    copy: u32,
    cursor: usize,
    state: usize,
    admission: Admission,
}

impl RowLog {
    fn clear(&mut self) {
        (self.intermediates, self.emitted, self.kept) = (0, 0, 0);
        self.noted.clear();
        self.words.clear();
    }

    /// Counts copy `copy` of `build`, the `emission`th of `action`, `kept` where the constraints
    /// kept its `state`
    #[allow(clippy::too_many_arguments)]
    fn push<St>(
        &mut self,
        kept: bool,
        action: u32,
        emission: u64,
        build: &OrderedBuild<'_, St>,
        copy: u32,
        state: &[u64],
        admission: Admission,
    ) {
        self.emitted += 1;
        self.kept += u64::from(kept);
        // most are of a word or two, which a loop copies faster than a call
        self.words.extend(build.cursor.iter().chain(state).copied());
        let (cursor, state) = (build.cursor.len(), state.len());
        self.noted.push(Noted { action, emission, slot: build.slot, copy, cursor, state, admission });
    }

    /// Counts the emission a raising VIEW ends the row with
    fn push_ending(&mut self, Emission { occurrence, candidate }: Emission) {
        let Occurrence { action, emission, slot, cursor, copy } = occurrence;
        self.emitted += 1;
        self.kept += 1;
        self.words.extend_from_slice(&cursor);
        self.words.extend_from_slice(&candidate.state);
        let (cursor, state) = (cursor.len(), candidate.state.len());
        self.noted.push(Noted { action, emission, slot, copy, cursor, state, admission: candidate.admission });
    }

    /// What the row that ends a search adds to its [`StopPath`]: the intermediate states and the
    /// occurrences
    pub(super) fn ending(&self) -> (u64, Vec<Emission>) {
        (self.intermediates, self.emissions())
    }

    /// The occurrences as a claim lists them
    pub(super) fn emissions(&self) -> Vec<Emission> {
        let mut words = self.words.as_slice();
        let mut take = |n| {
            let (taken, rest) = words.split_at(n);
            words = rest;
            taken.to_vec()
        };
        self.noted
            .iter()
            .map(|n| Emission {
                occurrence: Occurrence { action: n.action, emission: n.emission, slot: n.slot, cursor: take(n.cursor), copy: n.copy },
                candidate: Candidate { state: take(n.state), admission: n.admission.clone() },
            })
            .collect()
    }
}

/// How an invariant failed. An encoding limit is a predicate the claim can carry, while any other
/// trap stops the row with its own reason and stage
fn invariant_predicate(decoded: DecodedInvCode) -> Result<Predicate, RowStop> {
    match decoded.kind {
        InvFailureKind::Violated => Ok(Predicate::Violated {}),
        InvFailureKind::EvalError => Ok(Predicate::Unclassified {}),
        InvFailureKind::Overflow => match decoded.trap {
            None => Ok(Predicate::EncodingOverflow { reason: None }),
            Some(trap) => match trap.class() {
                TrapClass::Encoding => Ok(Predicate::EncodingOverflow { reason: Some(trap) }),
                TrapClass::Unsupported | TrapClass::Unsettled => Err(RowStop::invariant_trap(trap)),
            },
        },
    }
}

/// The invariants `state` fails, in the order the mode checks them
pub(crate) fn violations<P: Spec>(mode: CheckMode, initial: bool, state: &P::St) -> Result<Vec<(Check, Predicate)>, RowStop> {
    let mut checks: Result<Vec<_>, RowStop> = Ok(Vec::new());
    scan_invariants::<P>(state, mode.invariant_scan(initial), |code, _| {
        let Ok(found) = &mut checks else { return };
        let decoded = decode_inv_code(code).ok_or(RowStop::Damaged("invalid invariant code"));
        match decoded.and_then(|decoded| {
            let predicate = invariant_predicate(decoded)?;
            let name = P::meta().invariant_names.get(decoded.index).ok_or(RowStop::Damaged("missing invariant"))?;
            let which = named_check(decoded.index, name).ok_or(RowStop::Damaged("empty invariant name"))?;
            Ok((which, predicate))
        }) {
            Ok(check) => found.push(check),
            Err(stop) => checks = Err(stop),
        }
    });
    checks
}

/// A successor's failed invariant, as a claim states it
pub(crate) fn invariant_check(
    which: Check,
    fate: Fate,
    predicate: Predicate,
) -> SuccessorCheck {
    match predicate {
        Predicate::Unclassified {} => SuccessorCheck::Unclassified { which, fate, later: Vec::new() },
        Predicate::Violated {}
        | Predicate::EncodingOverflow { .. }
        | Predicate::Raised { .. } => SuccessorCheck::Invariant { which, fate, predicate },
    }
}

pub(crate) const ACTIONS_OUT_OF_ORDER: &str = "TLC actions out of order";

/// Which part of the model left the compiled encoding
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EncodingOrigin {
    /// Generating or building a successor in Next
    Next,
    /// Evaluating a PROPERTY predicate or temporal atom
    Property,
}

impl From<TrapStage> for EncodingOrigin {
    fn from(stage: TrapStage) -> Self {
        match stage {
            TrapStage::Property => Self::Property,
            TrapStage::Next | TrapStage::Constraint | TrapStage::ActionConstraint | TrapStage::Invariant => Self::Next,
        }
    }
}

/// What stops a claim's expansion row at an ordered build
pub(crate) enum RowStop {
    Storage(IndexStop),
    /// A failure the claim states as TLC's answer
    Fault(ExpansionFault),
    /// A value outside the state encoding, at its site and stage
    Encoding {
        site: std::num::NonZeroU64,
        stage: TrapStage,
        reason: Option<TrapReason>,
    },
    /// A new kept successor whose invariant left the encoding in a continued search, which
    /// has no exit that ends at it
    Unchecked,
    /// Invalid evidence from the runner
    Damaged(&'static str),
    /// Evidence the claim cannot carry, or an unsupported compiled construct
    Refusal(&'static str),
    Trap(Stop),
}

impl RowStop {
    pub(crate) fn encoding(site: u64, origin: EncodingOrigin, reason: Option<TrapReason>) -> Self {
        let stage = match origin {
            EncodingOrigin::Next => TrapStage::Next,
            EncodingOrigin::Property => TrapStage::Property,
        };
        Self::trap(site, stage, reason)
    }

    fn invariant_trap(trap: TrapReason) -> Self {
        Self::trap(warpspec_abi::NO_SITE, TrapStage::Invariant, Some(trap))
    }

    fn trap(site: u64, stage: TrapStage, reason: Option<TrapReason>) -> Self {
        let Some(site) = std::num::NonZeroU64::new(site) else {
            return Self::Damaged("invalid encoding site");
        };
        if reason.is_none_or(TrapReason::is_encoding_limit) {
            Self::Encoding { site, stage, reason }
        } else {
            Self::Trap(Stop::from_trap_at(site, reason, Some(stage)))
        }
    }
}

fn claim_fault(fault: PredicateFault) -> Result<ClaimFault, RowStop> {
    match fault {
        PredicateFault::Raised(Some(raised)) if raised != RaisedKind::Unknown => Ok(ClaimFault { site: 0, raised }),
        PredicateFault::Raised(_) => Err(RowStop::Refusal("missing property fault evidence")),
        PredicateFault::Trap(reason) => Err(RowStop::trap(warpspec_abi::NO_SITE, TrapStage::Property, reason)),
    }
}

/// The check a claim names by its place in a model's list
pub(crate) fn named_check(index: usize, name: &str) -> Option<Check> {
    Some(Check {
        index: u32::try_from(index).ok()?,
        name: name.to_owned().try_into().ok()?,
    })
}

/// The stop a step makes that fails a PROPERTY's `[][A]_v` conjunct, to a successor of `fate`
fn failed_step<P: Spec>(
    fail: ActionFail,
    fate: Fate,
    fault: impl FnOnce() -> Option<Fault>,
) -> RowStop {
    let (k, predicate) = match fail {
        ActionFail::Violated(k) => (k, Predicate::Violated {}),
        ActionFail::Error(k) => match claim_fault(fault().into()) {
            Ok(fault) => (k, Predicate::Raised { fault }),
            Err(stop) => return stop,
        },
    };
    let which = P::meta().live.action.get(k).and_then(|(name, _)| named_check(k, name));
    match which {
        Some(which) => RowStop::Fault(ExpansionFault::Check(SuccessorCheck::ActionProperty { which, fate, predicate })),
        None => RowStop::Damaged("missing action property"),
    }
}

/// The initial-state PROPERTY of `live` an initial state fails first, `None` where they all hold
pub(crate) fn initial_property<P: Spec>(
    live: &'static LiveMeta,
    state: &P::St,
    fate: Fate,
    bits: &mut [u64],
) -> Result<Option<InitialCheck>, RowStop> {
    if live.init.is_empty() {
        return Ok(None);
    }
    let (k, predicate) = match eval_init_props::<P>(state, bits) {
        InitPropCheck::Holds => return Ok(None),
        InitPropCheck::Violated(k) => (k, Predicate::Violated {}),
        InitPropCheck::Error(code) => {
            let Some(k) = live.init.iter().position(|&(_, a)| a + 1 == code) else {
                return Err(RowStop::Damaged("invalid initial property code"));
            };
            let fault = claim_fault(PredicateFault::initial::<P>(state, code))?;
            (k, Predicate::Raised { fault })
        }
    };
    let which = named_check(k, live.init[k].0).ok_or(RowStop::Damaged("missing initial property"))?;
    Ok(Some(InitialCheck::Property { which, fate, predicate }))
}

/// The temporal atom that raised and how, as a claim states them
pub(crate) fn raised_atom<P: Spec>(
    raised: &AtomRaised<P::St>,
) -> Result<(Check, ClaimFault), RowStop> {
    let index = raised.base::<P>() + raised.code as usize - 1;
    let which = named_check(index, atom_name::<P>(raised.base::<P>(), raised.code))
        .ok_or(RowStop::Damaged("missing temporal atom"))?;
    Ok((which, claim_fault(raised.fault::<P>().into())?))
}

pub(crate) fn pruned_failure<P: Spec>(mode: CheckMode, code: u32) -> RowStop {
    match decode_pruned_code(code) {
        Some(check) => pruned_stop::<P>(mode, check),
        None => RowStop::Damaged("invalid pruned check code"),
    }
}

fn pruned_stop<P: Spec>(mode: CheckMode, check: DecodedPrunedCode) -> RowStop {
    let decoded = match check {
        DecodedPrunedCode::Truncated => return RowStop::trap(warpspec_abi::TRUNCATED_SITE, TrapStage::Next, None),
        DecodedPrunedCode::Property { index, error } => {
            let fail = if error.is_some() { ActionFail::Error(index) } else { ActionFail::Violated(index) };
            return failed_step::<P>(fail, Fate::Pruned, || error.map(Fault::from));
        }
        DecodedPrunedCode::Invariant(decoded) => decoded,
    };
    let predicate = match invariant_predicate(decoded) {
        Err(stop) => return stop,
        Ok(Predicate::EncodingOverflow { .. }) if mode == CheckMode::Continue => {
            return RowStop::Refusal("missing continued pruned invariant evidence");
        }
        Ok(predicate) => predicate,
    };
    let Some(which) = P::meta().invariant_names.get(decoded.index).and_then(|name| named_check(decoded.index, name)) else {
        return RowStop::Damaged("missing invariant");
    };
    // the simulator has not run the constraint when it checks the invariant
    let fate = if matches!(mode, CheckMode::Simulate | CheckMode::Generate) { Fate::Kept } else { Fate::Pruned };
    RowStop::Fault(ExpansionFault::Check(invariant_check(which, fate, predicate)))
}

/// The stop a failed build makes, by the rules the GPU ordered records follow: an encoding
/// limit names a site table entry or none, an error Next raises names its own sentinel or
/// table entry, one a constraint raises may also name the successor it was evaluated on, and a
/// successor left unassigned, an unknown fault or a site its fault never carries is evidence
/// the claim does not carry
pub(crate) fn failed_build(fault: u32, site: u64, occurrence: Occurrence) -> RowStop {
    let Some(kind) = FaultKind::from_code(fault) else {
        return RowStop::Damaged("unknown build fault");
    };
    let stop = build_stop(kind, site, occurrence);
    if matches!(stop, RowStop::Fault(ExpansionFault::Fingerprint { .. })) {
        return RowStop::Refusal("a successor TLC's simulator does not fingerprint");
    }
    stop
}

/// Whether a build past the one that fails a depth-first row is a member of TLC's vector, which
/// it is once generated, whether or not its own fingerprint would fail
fn completes_vector(outcome: BuildOutcome) -> bool {
    match outcome {
        BuildOutcome::Kept | BuildOutcome::Pruned { .. } => true,
        BuildOutcome::Failed { fault, site } => {
            matches!(classify_site(site), SiteRef::Generated)
                && FaultKind::from_code(fault)
                    .is_some_and(|kind| kind.raised().is_some() && !kind.is_pruning())
        }
        BuildOutcome::Intermediate | BuildOutcome::Fork => false,
    }
}

fn build_stop(kind: FaultKind, site: u64, occurrence: Occurrence) -> RowStop {
    let constraint = ConstraintKind::of(kind.stage());
    let classified = classify_site(site);
    match (kind.raised(), classified) {
        (_, SiteRef::Incomplete) => RowStop::Refusal("missing unassigned successor evidence"),
        (None, SiteRef::Table(_) | SiteRef::None) => {
            let stage = match kind.stage() {
                warpspec_abi::FaultStage::Next => TrapStage::Next,
                warpspec_abi::FaultStage::Constraint => TrapStage::Constraint,
                warpspec_abi::FaultStage::ActionConstraint => TrapStage::ActionConstraint,
            };
            RowStop::trap(site, stage, kind.trap_reason())
        }
        (None, SiteRef::EvalError | SiteRef::Composed | SiteRef::Generated | SiteRef::Fork | SiteRef::Truncated) => {
            RowStop::Damaged("invalid encoding limit site")
        }
        (Some(RaisedKind::Unknown), _) => RowStop::Refusal("missing raised fault evidence"),
        (Some(raised @ (RaisedKind::Assert | RaisedKind::Core | RaisedKind::Module | RaisedKind::Undefined)), site_ref) => {
            match site_ref {
                SiteRef::EvalError | SiteRef::Table(_) | SiteRef::Composed => {}
                SiteRef::Generated if constraint.is_some() => {}
                SiteRef::Generated => {
                    let fault = ClaimFault { site, raised };
                    return RowStop::Fault(ExpansionFault::Fingerprint { occurrence, fault });
                }
                SiteRef::None | SiteRef::Fork | SiteRef::Truncated => {
                    return RowStop::Damaged("invalid raised fault site");
                }
                SiteRef::Incomplete => unreachable!("unassigned successor"),
            }
            let fault = ClaimFault { site, raised };
            RowStop::Fault(match constraint {
                Some(constraint) => ExpansionFault::Constraint { occurrence, constraint, fault },
                None => ExpansionFault::Next { occurrence, fault },
            })
        }
    }
}

/// TLC's liveness step on discovery `source`, a state `from`, over `kept`, the successors the
/// constraints kept, of which `found` are new
pub(crate) fn liveness_step<P: Spec>(
    recorder: &mut Recorder<P>,
    found: &[P::St],
    source: usize,
    from: &P::St,
    initial: bool,
    kept: &[(u32, P::St)],
) -> Result<Next<P::St>> {
    for state in found {
        // a raised atom of a later state waits for TLC's step on the state that found it
        recorder.admit(state, false)?;
    }
    for (id, t) in kept {
        recorder.alias(*id, t)?;
    }
    recorder.expanded(u32::try_from(source)?, from, initial, kept)
}

/// What a search checks on every row, and what it noted of the rows before
pub(super) struct Rows {
    pub(super) mode: CheckMode,
    pub(super) deadlock: bool,
    /// The PROPERTIES it checks
    pub(super) properties: &'static LiveMeta,
    /// Whether a liveness graph records the successors
    pub(super) liveness: bool,
    /// The most successors of one action a depth-first search may make
    pub(super) max_set_size: Option<u64>,
    /// Whether the claim lists every row
    pub(super) listed: bool,
    /// Violations a continued search went on from
    pub(super) events: Vec<Event>,
    /// Scratch words for the atoms of properties
    pub(super) bits: Vec<u64>,
    /// The occurrences of the row expanded last
    pub(super) log: RowLog,
}

/// One state expanded
pub(super) struct Row<St> {
    pub(super) visit: Visit,
    /// States it discovered
    pub(super) inserted: u64,
    /// Its kept successors with their discoveries, and the new ones among them, for the
    /// liveness graph
    pub(super) kept: Vec<(u32, St)>,
    pub(super) found: Vec<St>,
    /// What ends the search at it
    pub(super) stop: Option<RowStop>,
}

/// Takes the builds of a state in order until it is told to stop
pub(super) type Visitor<'a, St> = &'a mut dyn FnMut(OrderedBuild<'_, St>) -> bool;

/// Expands `state`, discovery `index`, against what the search discovered so far. `walk` hands
/// on its builds, in TLC's order
#[allow(clippy::too_many_arguments)]
pub(super) fn ordered_row<P: Spec>(
    rows: &mut Rows,
    seen: &mut Discoveries<P>,
    table: &mut Visited,
    lineage: Option<&mut Lineage>,
    index: usize,
    state: &P::St,
    visit: Visit,
    walk: impl FnOnce(Visitor<'_, P::St>) -> OrderedWalk,
) -> Row<P::St> {
    let before = seen.states.len();
    table.start_row(before);
    rows.log.clear();
    let mut expansion = Expansion::<P> {
        rows, seen, table, lineage, index, state,
        built: 0,
        action_size: None,
        replay: EmissionCounter::default(),
        tail: None,
        row: Row { visit, inserted: 0, kept: Vec::new(), found: Vec::new(), stop: None },
    };
    let walked = walk(&mut |build| match expansion.build(build) {
        Ok(()) => false,
        Err(stop) => {
            expansion.row.stop = Some(stop);
            true
        }
    });
    expansion.finish(walked, before)
}

struct Expansion<'a, P: Spec> {
    rows: &'a mut Rows,
    seen: &'a mut Discoveries<P>,
    table: &'a mut Visited,
    lineage: Option<&'a mut Lineage>,
    index: usize,
    state: &'a P::St,
    built: u64,
    action_size: Option<(u32, u64)>,
    replay: EmissionCounter,
    /// DFID builds the rest of a failed action before checking its first element.
    tail: Option<(u32, RowStop)>,
    row: Row<P::St>,
}

#[derive(Clone, Copy)]
enum Successor {
    Kept,
    Pruned(Result<Option<DecodedPrunedCode>, &'static str>),
}

impl<P: Spec> Expansion<'_, P> {
    fn finish(mut self, walked: OrderedWalk, before: usize) -> Row<P::St> {
        self.row.inserted = (self.seen.states.len() - before) as u64;
        if let Err(why) = check_ordered_walk(walked, self.built) {
            self.row.stop = Some(RowStop::Damaged(why));
        } else if self.row.stop.is_none() {
            self.row.stop = self.tail.map(|(_, stop)| stop);
            if self.row.stop.is_none() && self.rows.log.emitted == 0 && self.rows.log.intermediates == 0 && self.rows.deadlock {
                self.row.stop = Some(RowStop::Fault(ExpansionFault::Deadlock));
            }
        }
        if let Some(graph) = &mut self.seen.graph {
            graph.end(self.rows.log.intermediates, match &self.row.stop {
                None => StepsEnd::Settled,
                Some(RowStop::Fault(
                    ExpansionFault::Constraint { .. } | ExpansionFault::Check(SuccessorCheck::View { .. }),
                )) => StepsEnd::Raised,
                Some(
                    RowStop::Fault(_)
                    | RowStop::Storage(_)
                    | RowStop::Encoding { .. }
                    | RowStop::Unchecked
                    | RowStop::Damaged(_)
                    | RowStop::Refusal(_)
                    | RowStop::Trap(_),
                ) => StepsEnd::Stopped,
            });
        }
        self.row
    }

    fn action(&mut self, b: &OrderedBuild<'_, P::St>) -> Result<u32, RowStop> {
        if b.copies == 0 {
            return Err(RowStop::Damaged("malformed original build evidence"));
        }
        self.built = self.built.saturating_add(u64::from(b.copies));
        if self.built >= u64::from(u32::MAX) {
            return Err(RowStop::Damaged("missing original build evidence"));
        }
        let action = P::meta().tlc_action_ids.get(b.slot as usize).copied()
            .filter(|a| *a != warpspec_abi::NO_SLOT)
            .ok_or(RowStop::Damaged("missing TLC action evidence"))?;
        if let Some(limit) = self.rows.max_set_size
            && matches!(b.outcome, BuildOutcome::Kept | BuildOutcome::Pruned { .. })
        {
            let previous = self.action_size.filter(|(id, _)| *id == action).map_or(0, |(_, n)| n);
            let count = previous + u64::from(b.copies);
            if count > limit {
                return Err(RowStop::Refusal("depth-first action exceeds max-set-size"));
            }
            self.action_size = Some((action, count));
        }
        Ok(action)
    }

    fn build(&mut self, b: OrderedBuild<'_, P::St>) -> Result<(), RowStop> {
        let action = self.action(&b)?;
        if b.outcome == BuildOutcome::Intermediate {
            if self.rows.max_set_size.is_none() {
                self.rows.log.intermediates += u64::from(b.copies);
            }
            return Ok(());
        }
        if let Some((failed, stop)) = self.tail.take() {
            if failed != action {
                return Err(stop);
            }
            if !completes_vector(b.outcome) {
                return Err(RowStop::Refusal("incomplete depth-first action vector"));
            }
            if let Visit::Iteration { unchecked, .. } = &mut self.row.visit {
                *unchecked += u64::from(b.copies);
            }
            self.tail = Some((failed, stop));
            return Ok(());
        }
        match b.outcome {
            BuildOutcome::Intermediate => unreachable!("counted above"),
            BuildOutcome::Failed { fault, site } => {
                let stop = self.failed(action, &b, fault, site);
                if let Visit::Iteration { unchecked, .. } = &mut self.row.visit
                    && matches!(stop, RowStop::Fault(ExpansionFault::Fingerprint { .. }))
                {
                    // TLC has the action's whole vector before it fingerprints the first member
                    *unchecked = u64::from(b.copies - 1);
                    self.tail = Some((action, stop));
                    return Ok(());
                }
                Err(stop)
            }
            BuildOutcome::Fork => Err(self.fork(action, &b)),
            BuildOutcome::Kept => self.copies(action, &b, Successor::Kept),
            BuildOutcome::Pruned { code } => {
                let check = match decode_pruned_code(code) {
                    None if code == 0 => Ok(None),
                    None => Err("invalid pruned check code"),
                    Some(DecodedPrunedCode::Property { .. }) if self.rows.properties.action.is_empty() => Ok(None),
                    Some(check) => Ok(Some(check)),
                };
                self.copies(action, &b, Successor::Pruned(check))
            }
        }
    }

    fn copies(&mut self, action: u32, b: &OrderedBuild<'_, P::St>, successor: Successor) -> Result<(), RowStop> {
        for copy in 0..b.copies {
            let number = self.replay.number(action).ok_or(RowStop::Damaged(ACTIONS_OUT_OF_ORDER))?;
            let emission = self.rows.log.emitted;
            let stop = match successor {
                Successor::Kept => {
                    let new = self.admit(b, action, number, copy)? == Admitted::New;
                    let Some(stop) = self.check_kept(b.state, new, emission)? else { continue };
                    stop
                }
                Successor::Pruned(check) => {
                    self.rows.log.push(false, action, number, b, copy, &b.state.as_ref()[..P::words()], Admission::Pruned);
                    if let Some(graph) = &mut self.seen.graph {
                        graph.pruned(action);
                    }
                    let Some(check) = check.map_err(RowStop::Damaged)? else { continue };
                    let stop = pruned_stop::<P>(self.rows.mode, check);
                    if self.rows.mode == CheckMode::Continue
                        && let RowStop::Fault(ExpansionFault::Check(
                            failure @ SuccessorCheck::Invariant { predicate: Predicate::Violated {}, .. },
                        )) = stop
                    {
                        self.record(emission, failure);
                        continue;
                    }
                    stop
                }
            };
            match &mut self.row.visit {
                Visit::Dequeue => return Err(stop),
                Visit::Iteration { unchecked, .. } => {
                    *unchecked = u64::from(b.copies - copy - 1);
                    self.tail = Some((action, stop));
                    break;
                }
            }
        }
        Ok(())
    }

    fn admit(&mut self, b: &OrderedBuild<'_, P::St>, action: u32, number: u64, copy: u32) -> Result<Admitted, RowStop> {
        let admitted = self.seen.admit(self.table, self.rows.mode, *b.state).map_err(RowStop::Storage)?;
        if admitted == Admitted::New && let Some(lineage) = self.lineage.as_deref_mut() {
            lineage.push(self.index as u64, self.rows.log.kept).map_err(|e| RowStop::Storage(e.into()))?;
        }
        let admission = if self.rows.listed {
            listed_admission(admitted).map_err(|e| RowStop::Storage(e.into()))?
        } else {
            stop_admission(admitted)
        };
        let words = &b.state.as_ref()[..P::words()];
        self.rows.log.push(true, action, number, b, copy, words, admission);
        if let Some(graph) = &mut self.seen.graph {
            match admitted {
                Admitted::New => graph.new_state(action, words),
                Admitted::Repeat(discovery) => {
                    if !graph.seen(action, discovery) {
                        return Err(RowStop::Damaged("a repeated state the search never found"));
                    }
                }
            }
        }
        if self.rows.liveness {
            let discovery = match admitted {
                Admitted::New => Some(self.seen.states.len() as u64 - 1),
                Admitted::Repeat(discovery) => discovery,
            };
            let id = discovery.and_then(|id| u32::try_from(id).ok())
                .ok_or(RowStop::Refusal("a liveness graph of over 2^32 states"))?;
            self.row.kept.push((id, *b.state));
            if admitted == Admitted::New {
                self.row.found.push(*b.state);
            }
        }
        Ok(admitted)
    }

    fn record(&mut self, emission: u64, failure: SuccessorCheck) {
        self.rows.events.push(Event::Successor { row: self.index as u64, emission, failure });
    }

    fn check_kept(&mut self, state: &P::St, new: bool, emission: u64) -> Result<Option<RowStop>, RowStop> {
        let mode = self.rows.mode;
        if new {
            for (which, predicate) in violations::<P>(mode, false, state)? {
                if mode == CheckMode::Continue && matches!(predicate, Predicate::EncodingOverflow { .. }) {
                    return Err(RowStop::Unchecked);
                }
                let failure = invariant_check(which, Fate::Kept, predicate);
                if mode == CheckMode::Continue && predicate == (Predicate::Violated {}) {
                    self.record(emission, failure);
                } else {
                    return Ok(Some(RowStop::Fault(ExpansionFault::Check(failure))));
                }
            }
        }
        Ok(self.action_failure(state, new))
    }

    fn action_failure(&mut self, state: &P::St, new: bool) -> Option<RowStop> {
        if self.rows.properties.action.is_empty() {
            return None;
        }
        let fail = eval_action_props::<P>(self.state, state, &mut self.rows.bits)?;
        Some(failed_step::<P>(fail, if new { Fate::Kept } else { Fate::Seen }, || {
            Fault::from_code(P::step_fault(self.state, state))
        }))
    }

    fn failed(&mut self, action: u32, b: &OrderedBuild<'_, P::St>, fault: u32, site: u64) -> RowStop {
        let Some(at) = self.replay.next(action, b.slot, b.cursor, 0) else {
            return RowStop::Damaged(ACTIONS_OUT_OF_ORDER);
        };
        let Some(kind) = FaultKind::from_code(fault) else {
            return RowStop::Damaged("unknown build fault");
        };
        if P::meta().view && site == warpspec_abi::GENERATED_SITE && !kind.is_pruning()
            && let Some(raised) = kind.raised().filter(|r| *r != RaisedKind::Unknown)
        {
            let (ending, failure) = ExpansionFault::view(
                at, b.state.as_ref()[..P::words()].to_vec(), ClaimFault { site, raised },
            );
            self.rows.log.push_ending(ending);
            return RowStop::Fault(failure);
        }
        let stop = build_stop(kind, site, at);
        if self.rows.max_set_size.is_some() && matches!(stop, RowStop::Fault(ExpansionFault::Constraint { .. })) {
            return RowStop::Refusal("incomplete depth-first action vector");
        }
        stop
    }

    /// A fork supplies copy zero. Only a known kept copy with a self-contained failure
    /// can settle the row before the unrepresentable multiplicity.
    fn fork(&mut self, action: u32, b: &OrderedBuild<'_, P::St>) -> RowStop {
        let overflow = || RowStop::trap(warpspec_abi::FORK_SITE, TrapStage::Next, None);
        if self.rows.mode != CheckMode::Bfs || P::meta().pruned_checks {
            return overflow();
        }
        let new = match self.table.contains(self.table.key::<P>(b.state)) {
            Ok(seen) => !seen,
            Err(e) => return RowStop::Storage(e.into()),
        };
        let checks = if new {
            match violations::<P>(self.rows.mode, false, b.state) {
                Ok(checks) => checks,
                Err(stop) => return stop,
            }
        } else {
            Vec::new()
        };
        let stop = match checks.into_iter().next() {
            Some((which, predicate @ (Predicate::Violated {} | Predicate::EncodingOverflow { .. }))) => {
                RowStop::Fault(ExpansionFault::Check(invariant_check(which, Fate::Kept, predicate)))
            }
            Some((_, Predicate::Unclassified {} | Predicate::Raised { .. })) => return overflow(),
            None => match self.action_failure(b.state, new) {
                Some(stop) => stop,
                None => return overflow(),
            },
        };
        let Some(number) = self.replay.number(action) else {
            return RowStop::Damaged(ACTIONS_OUT_OF_ORDER);
        };
        match self.admit(b, action, number, 0) {
            Ok(_) => stop,
            Err(error) => error,
        }
    }
}

/// Validates the [`OrderedWalk`] returned by `ordered_builds` against `built`, the total copies
/// passed to the visitor, rejecting missing, malformed, saturated (`u32::MAX`), or truncated walks
pub(super) fn check_ordered_walk(walked: OrderedWalk, built: u64) -> std::result::Result<(), &'static str> {
    match walked {
        OrderedWalk::Missing => Err("missing original build evidence"),
        OrderedWalk::Malformed => Err("malformed original build evidence"),
        // a saturated count can hide builds the walk never reported
        OrderedWalk::Walked(count) if count == u32::MAX || u64::from(count) != built => {
            Err("missing original build evidence")
        }
        OrderedWalk::Walked(_) => Ok(()),
    }
}
