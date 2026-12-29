//! What one worker makes of one state: its successors built, admitted and checked in TLC's
//! order. The only code that decides a failure of an expansion, and in what order two of them
//! come

use color_eyre::eyre::Result;
use warpspec_abi::check_order::{CheckMode, Fate, InitPropCheck, PrunedCheck};
use warpspec_abi::packed::{InvFailureKind, decode_inv_code};
use warpspec_abi::walk::EmissionCounter;
use warpspec_abi::wire::claim::{
    Admission, Candidate, Check, ConstraintKind, Emission, Event, ExpansionFault, Fault as ClaimFault, InitialCheck,
    Occurrence, Predicate, SuccessorCheck, Visit,
};
use warpspec_abi::{FaultKind, RaisedKind, SiteRef, TrapClass, TrapReason, classify_site};

use super::Discoveries;
use super::lineage::Lineage;
use super::visited::{Admitted, IndexStop, Visited};
use crate::check_order::{
    ActionFail, AtomRaised, atom_name, eval_action_props, eval_init_props, raised_name, scan_invariants,
};
use crate::generated::{BuildOutcome, Fault, LiveMeta, OrderedBuild, OrderedWalk, Spec};
use crate::liveness::claim::{Next, Recorder};

/// The discovery a repeat stands for, in a search whose index numbers them
pub(crate) fn numbered(discovery: Option<u64>) -> Result<u64> {
    discovery.ok_or_else(|| color_eyre::eyre::eyre!("an index of keys alone has no discovery numbers"))
}

/// A state the constraints kept, as a claim that lists every row holds it
pub(crate) fn kept_candidate<P: Spec>(state: &P::St, admitted: Admitted) -> Result<Candidate> {
    let admission = match admitted {
        Admitted::New => Admission::New,
        Admitted::Repeat(discovery) => Admission::Seen { discovery: numbered(discovery)? },
    };
    Ok(Candidate { state: state.as_ref()[..P::words()].to_vec(), admission })
}

/// A state the constraints kept, as a [`StopPath`] row holds it (repeats carry no discovery ID)
pub(crate) fn stop_candidate<P: Spec>(state: &P::St, admitted: Admitted) -> Candidate {
    let admission = match admitted {
        Admitted::New => Admission::New,
        Admitted::Repeat(_) => Admission::Visited,
    };
    Candidate { state: state.as_ref()[..P::words()].to_vec(), admission }
}

pub(crate) fn occurrence<St>(
    action: u32,
    emission: u64,
    build: &OrderedBuild<'_, St>,
    copy: u32,
) -> Occurrence {
    Occurrence { action, emission, slot: build.slot, cursor: build.cursor.to_vec(), copy }
}

/// The occurrences of the row being expanded: counted and listed
pub(crate) struct RowLog {
    pub(super) emitted: u64,
    pub(super) intermediates: u64,
    /// Those the constraints kept
    pub(super) kept: u64,
    pub(super) emissions: Vec<Emission>,
}

impl RowLog {
    fn new() -> Self {
        Self { emitted: 0, intermediates: 0, kept: 0, emissions: Vec::new() }
    }

    pub(super) fn generated(&self) -> u64 {
        self.emitted.saturating_add(self.intermediates)
    }

    /// Counts an occurrence, `kept` where the constraints kept its state
    fn push(&mut self, kept: bool, emission: Emission) {
        self.emitted += 1;
        self.kept += u64::from(kept);
        self.emissions.push(emission);
    }
}

pub(crate) fn violations<P: Spec>(
    mode: CheckMode,
    initial: bool,
    state: &P::St,
) -> std::result::Result<Vec<(Check, Predicate)>, RowStop> {
    let mut codes = Vec::new();
    scan_invariants::<P>(state, mode.invariant_scan(initial), |code, _| {
        codes.push(code)
    });
    codes
        .into_iter()
        .map(|code| {
            let decoded =
                decode_inv_code(code).ok_or(RowStop::Damaged("invalid invariant code"))?;
            let predicate = match decoded.kind {
                InvFailureKind::Violated => Predicate::Violated {},
                // a value past the compiled encoding is no verdict of TLC's: the run stops on it,
                // while non-encoding traps report their typed refusal or unsettled stop
                InvFailureKind::Overflow => match decoded.trap {
                    None => Predicate::EncodingOverflow { reason: None },
                    Some(trap) => match trap.class() {
                        TrapClass::Encoding => Predicate::EncodingOverflow { reason: Some(trap) },
                        TrapClass::Unsupported => return Err(RowStop::Refusal(trap.description())),
                        TrapClass::Unsettled => return Err(RowStop::Unsettled(trap.description())),
                    },
                },
                // the code of a raised invariant keeps no exception class
                InvFailureKind::EvalError => Predicate::Unclassified {},
            };
            let name = P::meta()
                .invariant_names
                .get(decoded.index)
                .ok_or(RowStop::Damaged("missing invariant"))?;
            let which = Check {
                index: u32::try_from(decoded.index)
                    .map_err(|_| RowStop::Damaged("invalid invariant index"))?,
                name: (*name)
                    .to_owned()
                    .try_into()
                    .map_err(|_| RowStop::Damaged("empty invariant name"))?,
            };
            Ok((which, predicate))
        })
        .collect()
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

/// What stops a claim's expansion row at an ordered build
pub(crate) enum RowStop {
    Storage(IndexStop),
    /// A failure the claim states as TLC's answer
    Fault(ExpansionFault),
    /// A value outside the state encoding, at its site and stage
    Encoding {
        site: std::num::NonZeroU64,
        origin: EncodingOrigin,
        reason: Option<TrapReason>,
    },
    /// A new kept successor whose invariant left the encoding in a continued search, which
    /// has no exit that ends at it
    Unchecked,
    /// Invalid evidence from the runner
    Damaged(&'static str),
    /// Evidence the claim cannot carry, or an unsupported compiled construct
    Refusal(&'static str),
    /// A compiled trap whose TLC answer depends on implementation-specific order or charge
    Unsettled(&'static str),
}

impl RowStop {
    pub(crate) fn encoding(
        site: u64,
        origin: EncodingOrigin,
        reason: Option<TrapReason>,
    ) -> Self {
        std::num::NonZeroU64::new(site).map_or(
            Self::Damaged("invalid encoding site"),
            |site| Self::Encoding { site, origin, reason },
        )
    }

    /// Maps an encoding limit or typed compiled trap to the matching [`RowStop`]
    pub(crate) fn trap(site: u64, origin: EncodingOrigin, reason: Option<TrapReason>) -> Self {
        match reason {
            None => Self::encoding(site, origin, None),
            Some(r) => match r.class() {
                TrapClass::Encoding => Self::encoding(site, origin, Some(r)),
                TrapClass::Unsupported => Self::Refusal(r.description()),
                TrapClass::Unsettled => Self::Unsettled(r.description()),
            },
        }
    }
}

/// How evaluating a PROPERTY's predicate failed
pub(crate) enum PredicateOutcome {
    /// A TLC error the claim can report
    Raised(Predicate),
    /// A compiled encoding limit or typed trap, which is no answer of TLC's
    Trap(Option<TrapReason>),
}

/// How evaluating a PROPERTY's predicate failed, as a claim states it
pub(crate) fn raised_predicate(fault: Option<Fault>) -> Result<PredicateOutcome, &'static str> {
    match fault {
        Some(Fault::Overflow) => Ok(PredicateOutcome::Trap(None)),
        Some(Fault::Trap(reason)) => Ok(PredicateOutcome::Trap(Some(reason))),
        fault => match raised_name(fault) {
            Some(raised) if raised != RaisedKind::Unknown => Ok(PredicateOutcome::Raised(
                Predicate::Raised { fault: ClaimFault { site: 0, raised } },
            )),
            _ => Err("missing property fault evidence"),
        },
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
pub(crate) fn failed_step<P: Spec>(
    fail: ActionFail,
    fate: Fate,
    fault: impl FnOnce() -> Option<Fault>,
) -> RowStop {
    let (k, predicate) = match fail {
        ActionFail::Violated(k) => (k, Predicate::Violated {}),
        ActionFail::Error(k) => match raised_predicate(fault()) {
            Ok(PredicateOutcome::Raised(p)) => (k, p),
            Ok(PredicateOutcome::Trap(reason)) => {
                return RowStop::trap(warpspec_abi::NO_SITE, EncodingOrigin::Property, reason);
            }
            Err(why) => return RowStop::Refusal(why),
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
            match raised_predicate(Fault::from_code(P::atom_fault(state, state, code - 1))) {
                Ok(PredicateOutcome::Raised(p)) => (k, p),
                Ok(PredicateOutcome::Trap(reason)) => {
                    return Err(RowStop::trap(warpspec_abi::NO_SITE, EncodingOrigin::Property, reason));
                }
                Err(why) => return Err(RowStop::Refusal(why)),
            }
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
    match raised_predicate(raised.fault::<P>()) {
        Ok(PredicateOutcome::Raised(Predicate::Raised { fault })) => Ok((which, fault)),
        Ok(PredicateOutcome::Trap(reason)) => {
            Err(RowStop::trap(warpspec_abi::NO_SITE, EncodingOrigin::Property, reason))
        }
        Ok(PredicateOutcome::Raised(_)) => Err(RowStop::Damaged("invalid temporal atom fault")),
        Err(why) => Err(RowStop::Refusal(why)),
    }
}

/// The stop a pruned successor's failing check `code` makes, as the device boundary settles
/// it: a violated invariant is TLC's answer, a sequence cut short or an invariant outside the
/// encoding an encoding limit, and anything else evidence the claim does not carry
pub(crate) fn pruned_failure<P: Spec>(mode: CheckMode, code: u32) -> RowStop {
    let Some(check) = PrunedCheck::from_code(code) else {
        return RowStop::Damaged("invalid pruned check code");
    };
    let code = match check {
        PrunedCheck::Truncated => {
            return RowStop::encoding(warpspec_abi::TRUNCATED_SITE, EncodingOrigin::Next, None);
        }
        PrunedCheck::Property { index, error } => {
            let fail = if error.is_some() { ActionFail::Error(index) } else { ActionFail::Violated(index) };
            return failed_step::<P>(fail, Fate::Pruned, || error.map(Fault::from));
        }
        PrunedCheck::Invariant { code, .. } => code,
    };
    let Some(decoded) = decode_inv_code(code) else {
        return RowStop::Damaged("invalid pruned check code");
    };
    let predicate = match decoded.kind {
        InvFailureKind::Overflow => match decoded.trap {
            Some(trap) => match trap.class() {
                TrapClass::Unsupported => return RowStop::Refusal(trap.description()),
                TrapClass::Unsettled => return RowStop::Unsettled(trap.description()),
                TrapClass::Encoding if mode == CheckMode::Continue => {
                    return RowStop::Refusal("missing continued pruned invariant evidence");
                }
                TrapClass::Encoding => Predicate::EncodingOverflow { reason: Some(trap) },
            },
            None if mode == CheckMode::Continue => {
                return RowStop::Refusal("missing continued pruned invariant evidence");
            }
            None => Predicate::EncodingOverflow { reason: None },
        },
        InvFailureKind::Violated => Predicate::Violated {},
        InvFailureKind::EvalError => Predicate::Unclassified {},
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
    let constraint = ConstraintKind::of(kind.stage());
    let classified = classify_site(site);
    match (kind.raised(), classified) {
        (_, SiteRef::Incomplete) => RowStop::Refusal("missing unassigned successor evidence"),
        (None, SiteRef::Table(_) | SiteRef::None) => {
            RowStop::trap(site, EncodingOrigin::Next, kind.trap_reason())
        }
        (
            None,
            SiteRef::EvalError
            | SiteRef::Composed
            | SiteRef::Generated
            | SiteRef::Fork
            | SiteRef::Truncated,
        ) => RowStop::Damaged("invalid encoding limit site"),
        (Some(RaisedKind::Unknown), _) => RowStop::Refusal("missing raised fault evidence"),
        (
            Some(raised @ (RaisedKind::Assert | RaisedKind::Core | RaisedKind::Module | RaisedKind::Undefined)),
            SiteRef::EvalError | SiteRef::Table(_) | SiteRef::Composed | SiteRef::Generated,
        ) if constraint.is_some() || classified != SiteRef::Generated => {
            let fault = ClaimFault { site, raised };
            RowStop::Fault(match constraint {
                Some(constraint) => ExpansionFault::Constraint { occurrence, constraint, fault },
                None => ExpansionFault::Next { occurrence, fault },
            })
        }
        // an error on a successor already generated counts it, which a fault before
        // generation does not; NO_SITE, fork and truncated belong to other records
        (
            Some(RaisedKind::Assert | RaisedKind::Core | RaisedKind::Module | RaisedKind::Undefined),
            _,
        ) => RowStop::Damaged("invalid raised fault site"),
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
}

/// One state expanded
pub(super) struct Row<St> {
    pub(super) log: RowLog,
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
    mut lineage: Option<&mut Lineage>,
    index: usize,
    state: &P::St,
    mut visit: Visit,
    walk: impl FnOnce(Visitor<'_, P::St>) -> OrderedWalk,
) -> Row<P::St> {
    let meta = P::meta();
    let mode = rows.mode;
    let before = seen.states.len();
    table.start_row(before);
    let mut log = RowLog::new();
    let mut stop = None;
    let mut built = 0u64;
    let mut failed_action = None;
    let mut action_state: Option<(u32, u64)> = None;
    let mut replay = EmissionCounter::default();
    let mut kept: Vec<(u32, P::St)> = Vec::new();
    let mut found: Vec<P::St> = Vec::new();
    let walked = walk(&mut |b| {
        if b.copies == 0 {
            stop = Some(RowStop::Damaged("malformed original build evidence"));
            return true;
        }
        built = built.saturating_add(u64::from(b.copies));
        if built >= u64::from(u32::MAX) {
            stop = Some(RowStop::Damaged("missing original build evidence"));
            return true;
        }
        if b.outcome == BuildOutcome::Intermediate {
            // TLC's DFID StateVec does not credit the worker's intermediate count.
            if mode != CheckMode::Dfid {
                log.intermediates += u64::from(b.copies);
            }
            return false;
        }
        let Some(action) = meta
            .tlc_action_ids
            .get(b.slot as usize)
            .copied()
            .filter(|a| *a != warpspec_abi::NO_SLOT)
        else {
            stop = Some(RowStop::Damaged("missing TLC action evidence"));
            return true;
        };
        if let Some(limit) = rows.max_set_size
            && matches!(b.outcome, BuildOutcome::Kept | BuildOutcome::Pruned { .. })
        {
            let count = match &mut action_state {
                Some((prev, n)) if *prev == action => {
                    *n = n.saturating_add(u64::from(b.copies));
                    *n
                }
                slot => {
                    *slot = Some((action, u64::from(b.copies)));
                    u64::from(b.copies)
                }
            };
            if count > limit {
                stop = Some(RowStop::Refusal(
                    "depth-first action exceeds max-set-size",
                ));
                return true;
            }
        }
        // DFID builds the entire action vector before checking its first element
        if let Some(failed) = failed_action {
            if action != failed {
                return true;
            }
            // a slot's walk ends at a build that raised, so its later successors are unknown
            if !matches!(b.outcome, BuildOutcome::Kept | BuildOutcome::Pruned { .. }) {
                stop = Some(RowStop::Refusal("incomplete depth-first action vector"));
                return true;
            }
            if let Visit::Iteration { unchecked, .. } = &mut visit {
                *unchecked += u64::from(b.copies);
            }
            return false;
        }
        match b.outcome {
            BuildOutcome::Intermediate => unreachable!("counted before visiting successors"),
            BuildOutcome::Kept => {
                for copy in 0..b.copies {
                    let Some(number) = replay.number(action) else {
                        stop = Some(RowStop::Damaged(ACTIONS_OUT_OF_ORDER));
                        return true;
                    };
                    let kept_ord = log.kept;
                    let pending = match seen.admit_for_check(table, mode, *b.state) {
                        Ok(pending) => pending,
                        Err(error) => {
                            stop = Some(RowStop::Storage(error));
                            return true;
                        }
                    };
                    let admitted = pending.admission();
                    let new = admitted == Admitted::New;
                    if new && let Some(lineage) = lineage.as_deref_mut()
                        && let Err(e) = lineage.push(index as u64, kept_ord)
                    {
                        stop = Some(RowStop::Storage(e.into()));
                        return true;
                    }
                    let emission = log.emitted;
                    let candidate = if rows.listed {
                        match kept_candidate::<P>(b.state, admitted) {
                            Ok(candidate) => candidate,
                            Err(e) => {
                                stop = Some(RowStop::Storage(e.into()));
                                return true;
                            }
                        }
                    } else {
                        stop_candidate::<P>(b.state, admitted)
                    };
                    log.push(true, Emission { occurrence: occurrence(action, number, &b, copy), candidate });
                    if rows.liveness {
                        let discovery = match admitted {
                            Admitted::New => Some(seen.states.len() as u64 - 1),
                            Admitted::Repeat(discovery) => discovery,
                        };
                        let Some(id) = discovery.and_then(|id| u32::try_from(id).ok()) else {
                            stop = Some(RowStop::Refusal("a liveness graph of over 2^32 states"));
                            return true;
                        };
                        kept.push((id, *b.state));
                        if new { found.push(*b.state); }
                    }
                    let checks = if new {
                        match violations::<P>(mode, false, b.state) {
                            Ok(checks) => checks,
                            Err(err) => {
                                stop = Some(err);
                                return true;
                            }
                        }
                    } else {
                        vec![]
                    };
                    for (which, predicate) in checks {
                        let overflow = matches!(predicate, Predicate::EncodingOverflow { .. });
                        if overflow && mode == CheckMode::Continue {
                            // a continued search records no stop that ends it
                            stop = Some(RowStop::Unchecked);
                            return true;
                        }
                        let failure = invariant_check(which, Fate::Kept, predicate);
                        if mode == CheckMode::Continue && predicate == (Predicate::Violated {}) {
                            rows.events.push(Event::Successor {
                                row: index as u64,
                                emission,
                                failure,
                            });
                        } else {
                            stop = Some(RowStop::Fault(ExpansionFault::Check(failure)));
                            if let Visit::Iteration { unchecked, .. } = &mut visit {
                                *unchecked = u64::from(b.copies - copy - 1);
                                failed_action = Some(action);
                                return false;
                            }
                            return true;
                        }
                    }
                    // TLC checks a `[][A]_v` PROPERTY on every step, to a new state after
                    // its invariants
                    if !rows.properties.action.is_empty()
                        && let Some(fail) = eval_action_props::<P>(state, b.state, &mut rows.bits)
                    {
                        stop = Some(failed_step::<P>(fail, if new { Fate::Kept } else { Fate::Seen }, || {
                            Fault::from_code(P::step_fault(state, b.state))
                        }));
                        if let Visit::Iteration { unchecked, .. } = &mut visit {
                            *unchecked = u64::from(b.copies - copy - 1);
                            failed_action = Some(action);
                            return false;
                        }
                        return true;
                    }
                    if let Err(error) = pending.finish() {
                        stop = Some(RowStop::Storage(error));
                        return true;
                    }
                }
                false
            }
            BuildOutcome::Pruned { code } => {
                for copy in 0..b.copies {
                    let Some(number) = replay.number(action) else {
                        stop = Some(RowStop::Damaged(ACTIONS_OUT_OF_ORDER));
                        return true;
                    };
                    log.push(
                        false,
                        Emission {
                            occurrence: occurrence(action, number, &b, copy),
                            candidate: Candidate {
                                state: b.state.as_ref()[..P::words()].to_vec(),
                                admission: Admission::Pruned,
                            },
                        },
                    );
                    // every pruned copy is checked, even when the preceding one failed. The
                    // model checks a PROPERTY last, so one not asked for hides no invariant
                    let skipped = rows.properties.action.is_empty()
                        && matches!(PrunedCheck::from_code(code), Some(PrunedCheck::Property { .. }));
                    if code != 0 && !skipped {
                        let failure = pruned_failure::<P>(mode, code);
                        match failure {
                            RowStop::Fault(ExpansionFault::Check(
                                failure @ SuccessorCheck::Invariant { predicate: Predicate::Violated {}, .. },
                            )) if mode == CheckMode::Continue => {
                                rows.events.push(Event::Successor {
                                    row: index as u64,
                                    emission: log.emitted - 1,
                                    failure,
                                });
                                continue;
                            }
                            failure => stop = Some(failure),
                        }
                        if let Visit::Iteration { unchecked, .. } = &mut visit {
                            *unchecked = u64::from(b.copies - copy - 1);
                            failed_action = Some(action);
                            return false;
                        }
                        return true;
                    }
                }
                false
            }
            BuildOutcome::Failed { fault, site } => {
                stop = Some(match replay.next(action, b.slot, b.cursor, 0) {
                    Some(occurrence) => {
                        let raised = FaultKind::from_code(fault)
                            .filter(|kind| !kind.is_pruning())
                            .and_then(|kind| kind.raised())
                            .filter(|r| *r != RaisedKind::Unknown);
                        if meta.view && site == warpspec_abi::GENERATED_SITE
                            && let Some(raised) = raised
                        {
                            log.push(
                                true,
                                Emission {
                                    occurrence,
                                    candidate: Candidate {
                                        state: b.state.as_ref()[..P::words()].to_vec(),
                                        admission: Admission::BeforeInsertion,
                                    },
                                },
                            );
                            RowStop::Fault(ExpansionFault::Check(SuccessorCheck::View {
                                fault: ClaimFault { site, raised },
                            }))
                        } else {
                            failed_build(fault, site, occurrence)
                        }
                    }
                    None => RowStop::Damaged(ACTIONS_OUT_OF_ORDER),
                });
                // DFID checks a constraint once the action's vector is complete, and the
                // slot's walk ends at the build that raised
                if rows.max_set_size.is_some()
                    && matches!(stop, Some(RowStop::Fault(ExpansionFault::Constraint { .. })))
                {
                    stop = Some(RowStop::Refusal("incomplete depth-first action vector"));
                }
                true
            }
            BuildOutcome::Fork => {
                // a multiplicity past `MULT_MAX` emits copy 0 with `b.state` holding the
                // successor; when the model has no pruned checks, copy 0 is kept, so a
                // violating invariant or action property settles in BFS before copy 1 runs
                if mode == CheckMode::Bfs && !meta.pruned_checks {
                    let is_new = match table.contains(table.key::<P>(b.state)) {
                        Ok(seen_before) => !seen_before,
                        Err(e) => {
                            stop = Some(RowStop::Storage(e.into()));
                            return true;
                        }
                    };
                    let inv_fail = if is_new {
                        match violations::<P>(mode, false, b.state) {
                            Ok(checks) => match checks.into_iter().next() {
                                Some((
                                    which,
                                    predicate @ (Predicate::Violated {}
                                    | Predicate::EncodingOverflow { .. }),
                                )) => Some((which, predicate)),
                                Some(_) => {
                                    // `Unclassified` needs `later_successors` for replay, which a
                                    // wide fork cannot enumerate past copy 0
                                    stop = Some(RowStop::encoding(
                                        warpspec_abi::FORK_SITE,
                                        EncodingOrigin::Next,
                                        None,
                                    ));
                                    return true;
                                }
                                None => None,
                            },
                            Err(err) => {
                                stop = Some(err);
                                return true;
                            }
                        }
                    } else {
                        None
                    };
                    let action_fail = if inv_fail.is_none() && !rows.properties.action.is_empty() {
                        eval_action_props::<P>(state, b.state, &mut rows.bits)
                    } else {
                        None
                    };
                    if inv_fail.is_some() || action_fail.is_some() {
                        let Some(number) = replay.number(action) else {
                            stop = Some(RowStop::Damaged(ACTIONS_OUT_OF_ORDER));
                            return true;
                        };
                        let kept_ord = log.kept;
                        let admitted = match seen.admit_for_check(table, mode, *b.state) {
                            Ok(pending) => pending.into_failed_admission(),
                            Err(error) => {
                                stop = Some(RowStop::Storage(error));
                                return true;
                            }
                        };
                        let new = admitted == Admitted::New;
                        if new
                            && let Some(lineage) = lineage.as_deref_mut()
                            && let Err(e) = lineage.push(index as u64, kept_ord)
                        {
                            stop = Some(RowStop::Storage(e.into()));
                            return true;
                        }
                        let candidate = if rows.listed {
                            match kept_candidate::<P>(b.state, admitted) {
                                Ok(candidate) => candidate,
                                Err(e) => {
                                    stop = Some(RowStop::Storage(e.into()));
                                    return true;
                                }
                            }
                        } else {
                            stop_candidate::<P>(b.state, admitted)
                        };
                        log.push(
                            true,
                            Emission {
                                occurrence: occurrence(action, number, &b, 0),
                                candidate,
                            },
                        );
                        if rows.liveness {
                            let discovery = match admitted {
                                Admitted::New => Some(seen.states.len() as u64 - 1),
                                Admitted::Repeat(discovery) => discovery,
                            };
                            let Some(id) = discovery.and_then(|id| u32::try_from(id).ok()) else {
                                stop = Some(RowStop::Refusal(
                                    "a liveness graph of over 2^32 states",
                                ));
                                return true;
                            };
                            kept.push((id, *b.state));
                            if new {
                                found.push(*b.state);
                            }
                        }
                        stop = Some(if let Some((which, predicate)) = inv_fail {
                            RowStop::Fault(ExpansionFault::Check(invariant_check(
                                which,
                                Fate::Kept,
                                predicate,
                            )))
                        } else {
                            let fail = action_fail.expect("checked above");
                            failed_step::<P>(
                                fail,
                                if new { Fate::Kept } else { Fate::Seen },
                                || Fault::from_code(P::step_fault(state, b.state)),
                            )
                        });
                        return true;
                    }
                }
                stop = Some(RowStop::encoding(warpspec_abi::FORK_SITE, EncodingOrigin::Next, None));
                true
            }
        }
    });
    if let Err(why) = check_ordered_walk(walked, built) {
        stop = Some(RowStop::Damaged(why));
    }
    // Intermediate and pruned states count toward the deadlock test.
    if stop.is_none() && log.generated() == 0 && rows.deadlock {
        stop = Some(RowStop::Fault(ExpansionFault::Deadlock));
    }
    Row { log, visit, inserted: (seen.states.len() - before) as u64, kept, found, stop }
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
