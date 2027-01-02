//! The CPU search drivers' side of TLC's check order, over a generated model `P: Spec`
//!
//! TLC's order itself, for every search mode, lives in [`warpspec_abi::check_order`], which
//! every engine shares: the steps on an initial state and on a successor, the steps once per
//! expanded state, the invariant scan, error latching and the decoding of a pruned state's
//! failure code. This module re-exports it and builds the drivers' walks over Init, their
//! stop precedence within a level and the ordered replay of a level on top of it, so the
//! exact, `--compact`, `--spill`, `--dfid`, `--simulate` and `--conform` runs
//! and the liveness passes settle every stop the same way.

pub(crate) mod walk;

use std::collections::HashSet;

use color_eyre::eyre::{Report, Result};
use serde_json::{Value, json};
pub use warpspec_abi::check_order::{
    CheckMode, ContinueExitPolicy, ErrorLatch, InitPropCheck, InitStep, InvariantScan,
    KeepCallStack, ParentStep, PrunedCheck, ReplayCheck, SuccStep,
    ViolatedCheck, check_init_props, is_fatal_invariant,
};
use warpspec_abi::RaisedKind;

use crate::generated::{
    ATOM_OVERFLOW_PREFIX, AtomAt, Cause, ExpandFrom, Fault, FpKey, GenSink, INIT_SUFFIX,
    InitError, InitStop, InvFailure, OverflowAction, Raised, Spec, check,
    counted_build, exploring_again, first_failure, node_reaches, overflow_build,
    parse_inv_failure,
};
use crate::init_order::replay as replay_init;
use crate::trace::PrunedChecks;
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};

// ---------------------------------------------------------------------------
// Invariant scanning and pruned-check folding
// ---------------------------------------------------------------------------

/// Evaluates `P`'s invariants on `s` according to `scan`, invoking `on_fail(code, fatal)` for
/// each failing invariant code in cfg order. Returns `true` if a fatal failure stopped
/// evaluation.
#[inline(always)]
pub fn scan_invariants<P: Spec>(
    s: &P::St,
    scan: InvariantScan,
    mut on_fail: impl FnMut(u32, bool),
) -> bool {
    match scan {
        InvariantScan::FirstFailure => {
            let code = P::invariants_hold(s);
            if code != 0 {
                let fatal = is_fatal_invariant(code);
                on_fail(code, fatal);
                fatal
            } else {
                false
            }
        }
        InvariantScan::AllUntilFatal => {
            let mut stopped = false;
            P::invariant_failures(s, &mut |code| {
                let fatal = is_fatal_invariant(code);
                stopped |= fatal;
                on_fail(code, fatal);
            });
            stopped
        }
    }
}

/// The host's folds of a [`PrunedCheck`] into a safety search's error bits
pub trait PrunedSafety {
    /// Folds the failure into a safety sink's error bits and lowest invariant code; a
    /// `PROPERTY` conjunct belongs to the liveness pass and is skipped by safety searches
    fn fold_safety(self, err: &mut u64, inv: &mut u32);

    /// The initial-state safety failure this pruned failure is, if it is one
    fn to_safety(self) -> Option<Safety>;
}

impl PrunedSafety for PrunedCheck {
    #[inline(always)]
    fn fold_safety(self, err: &mut u64, inv: &mut u32) {
        match self {
            Self::Invariant { code, .. } => {
                *err |= ERR_INVARIANT;
                *inv = first_failure(*inv, code);
            }
            Self::Truncated => *err |= ERR_ENCODING,
            Self::Property { .. } => {}
        }
    }

    #[inline(always)]
    fn to_safety(self) -> Option<Safety> {
        match self {
            Self::Invariant { code, .. } => Some(Safety {
                err: ERR_INVARIANT,
                inv: code,
            }),
            Self::Truncated => Some(Safety {
                err: ERR_ENCODING,
                inv: 0,
            }),
            Self::Property { .. } => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Initial-state, action-property, and temporal atom check order
// ---------------------------------------------------------------------------

/// Evaluates the `PROPERTIES`' initial predicates on `s`, as TLC checks them after invariants:
/// in `live.init` order, stopping at the first that is false or raises.
pub fn eval_init_props<P: Spec>(s: &P::St, bits: &mut [u64]) -> InitPropCheck {
    let live = &P::meta().live;
    bits.fill(0);
    match P::live_init(s, bits) {
        Some(err) => {
            for (k, &(_, a)) in live.init.iter().enumerate() {
                if err == a + 1 {
                    return InitPropCheck::Error(err);
                }
                if (bits[a as usize / 64] >> (a % 64)) & 1 == 0 {
                    return InitPropCheck::Violated(k);
                }
            }
            InitPropCheck::Holds
        }
        None => {
            bits.fill(0);
            let err = P::live_state(s, true, bits);
            check_init_props(live.init, bits, err)
        }
    }
}

/// The `live_state` code of the first ordinary temporal atom that raises on initial state `s`
/// where TLC evaluates it as it adds the state to its liveness graph, in an initial tableau
/// node, filling `bits` with the atoms that hold.
pub fn temporal_init_error<P: Spec>(s: &P::St, bits: &mut [u64]) -> Option<u32> {
    if P::meta().live.state_atoms == 0 {
        return None;
    }
    bits.fill(0);
    let code = P::live_state(s, true, bits);
    let bit = |a: u32| (bits[a as usize / 64] >> (a % 64)) & 1 == 1;
    (P::meta().live.atom_at(code, true, bit) == Some(AtomAt::Found)).then_some(code)
}

/// The first check an initial state fails, as TLC's `DoInitFunctor` makes them: its tableaux'
/// atoms as it adds the state to the liveness graph, its invariants, then each `PROPERTY`'s
/// initial predicate in turn, stopping at the first that is false or raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitFailure {
    /// The tableau atom whose state atom has this 1-based code raised an error before
    /// invariants were checked.
    Found(u32),
    /// The invariants fail with this `invariants_hold` code.
    Invariant(u32),
    /// The initial predicate whose state atom has this 1-based code raised an error.
    PropertyError(u32),
    /// The initial predicate of `live.init[k]` is false.
    Property(usize),
}

impl InitFailure {
    /// The first failure of an initial state whose `live_state(_, true, _)` gave `atom`, with
    /// `bit` reading the atoms it set, and whose invariants `inv` checks; `inv` runs only when
    /// no tableau atom raised, as TLC checks invariants only then.
    pub(crate) fn of<P: Spec>(
        atom: u32,
        inv: impl FnOnce() -> u32,
        bit: impl Fn(u32) -> bool,
    ) -> Option<Self> {
        let at = P::meta().live.atom_at(atom, true, &bit);
        if at == Some(AtomAt::Found) {
            return Some(Self::Found(atom));
        }
        let inv = inv();
        if inv != 0 {
            return Some(Self::Invariant(inv));
        }
        for (k, &(_, a)) in P::meta().live.init.iter().enumerate() {
            if at == Some(AtomAt::Initial) && atom == a + 1 {
                return Some(Self::PropertyError(atom));
            }
            if !bit(a) {
                return Some(Self::Property(k));
            }
        }
        None
    }
}

/// How a step failed a `PROPERTY`'s `[][A]_v` conjunct, by index into `LIVE_ACTION`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ActionFail {
    Violated(usize),
    Error(usize),
}

impl ActionFail {
    /// The first `[][A]_v` conjunct a step fails, from the code and step atom `bits` that
    /// `live_step` returned: the model evaluates the conjuncts in cfg order and stops at an
    /// error, so this is the one TLC reports.
    #[inline]
    pub(crate) fn first<P: Spec>(e: u32, bits: &[u64]) -> Option<Self> {
        P::meta().live.action.iter().enumerate().find_map(|(k, &(_, a))| {
            if e == a + 1 {
                Some(Self::Error(k))
            } else if (bits[a as usize / 64] >> (a % 64)) & 1 == 0 {
                Some(Self::Violated(k))
            } else {
                None
            }
        })
    }

    /// The failure of a step to a pruned successor whose check failed with `code`, when that
    /// check is a `[][A]_v` conjunct's.
    #[inline]
    pub(crate) fn pruned<P: Spec>(code: u32) -> Option<(Self, StepTo<P::St>)> {
        match PrunedCheck::parse(code) {
            PrunedCheck::Property { index, error } => {
                let fail = if error.is_some() {
                    Self::Error(index)
                } else {
                    Self::Violated(index)
                };
                Some((fail, StepTo::Pruned { code, error: error.map(Fault::from) }))
            }
            PrunedCheck::Invariant { .. } | PrunedCheck::Truncated => None,
        }
    }

    /// The conjunct's `PROPERTY` name.
    pub(crate) fn property<P: Spec>(self) -> &'static str {
        match self {
            Self::Violated(k) | Self::Error(k) => P::meta().live.action[k].0,
        }
    }

    /// TLC's verdict on the step as the run's status fields, and the head of the message its
    /// trace follows; `fault` gives how evaluating the conjunct failed, read only for an error.
    pub(crate) fn verdict<P: Spec>(
        self,
        fault: impl FnOnce() -> Option<Fault>,
    ) -> Result<(Value, String)> {
        use warpspec_abi::wire::{Property, PropertyError, PropertyStatus};
        let property = self.property::<P>();
        match self {
            Self::Violated(_) => Ok((
                PropertyStatus::PropertyViolated { kind: Property::Action, property: property.into() }.record(),
                format!("Error: Action property {property} is violated."),
            )),
            Self::Error(k) => {
                let fault = fault();
                let raised = match fault {
                    Some(f @ (Fault::Assert | Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown)) => crate::generated::Raised::of(Some(f)).expect("evaluation fault").kind(),
                    Some(Fault::Overflow) => {
                        return Err(atom_trap_stop::<P>(
                            P::meta().live.state_atoms,
                            P::meta().live.action[k].1 + 1,
                            None,
                        ));
                    }
                    Some(Fault::Trap(reason)) => {
                        return Err(atom_trap_stop::<P>(
                            P::meta().live.state_atoms,
                            P::meta().live.action[k].1 + 1,
                            Some(reason),
                        ));
                    }
                    None => {
                        atom_error::<P>(
                            P::meta().live.state_atoms,
                            P::meta().live.action[k].1 + 1,
                            false,
                        )?;
                        unreachable!("a nonzero code is an error")
                    }
                };
                let mut head = format!("Error: Evaluating action property {property} failed.");
                if fault == Some(Fault::Assert) {
                    head.push_str("\nThe first argument of Assert evaluated to FALSE.");
                }
                Ok((
                    PropertyStatus::PropertyError { kind: PropertyError::Action, property: property.into(), raised }.record(),
                    head,
                ))
            }
        }
    }
}

/// The successor a step that failed a `[][A]_v` conjunct leads to.
#[derive(Clone, Copy, Debug)]
pub(crate) enum StepTo<St> {
    /// A successor the search keeps.
    Kept(St),
    /// A successor `CONSTRAINT` or `ACTION_CONSTRAINT` prunes, which the graph does not hold:
    /// its pruned-check `code`, and how evaluating the conjunct failed when it did.
    Pruned { code: u32, error: Option<Fault> },
}

/// Evaluates the `[][A]_v` action properties on the kept transition `from -> to` in cfg order.
#[inline]
pub(crate) fn eval_action_props<P: Spec>(
    from: &P::St,
    to: &P::St,
    bits: &mut [u64],
) -> Option<ActionFail> {
    if P::meta().live.action.is_empty() {
        return None;
    }
    bits.fill(0);
    let e = P::live_step(from, to, true, bits);
    ActionFail::first::<P>(e, bits)
}

/// What a liveness atom that raised an error was evaluated on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AtomOn<St> {
    /// A state atom, on this state.
    State(St),
    /// A step atom, on the step from the first state to the second.
    Step(St, St),
}

/// A liveness atom whose evaluation raised an error while TLC expanded a state: its 1-based
/// code among the state atoms or step atoms, as `on` says which.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AtomRaised<St> {
    pub code: u32,
    pub on: AtomOn<St>,
}

impl<St> AtomRaised<St> {
    /// The atoms before the atom's kind in `LiveMeta::atom_names`.
    pub(crate) fn base<P: Spec<St = St>>(&self) -> usize {
        match self.on {
            AtomOn::State(_) => 0,
            AtomOn::Step(..) => P::meta().live.state_atoms,
        }
    }

    /// What the atom raised, as the model tells its checks apart: `None` where it cannot.
    pub(crate) fn fault<P: Spec<St = St>>(&self) -> Option<Fault> {
        let k = u32::try_from(self.base::<P>())
            .ok()?
            .checked_add(self.code.checked_sub(1)?)?;
        let code = match &self.on {
            AtomOn::State(s) => P::atom_fault(s, s, k),
            AtomOn::Step(s, t) => P::atom_fault(s, t, k),
        };
        Fault::from_code(code)
    }
}

/// The `raised` string of a run's `property_error` for an error TLC raises evaluating a
/// `PROPERTY`, or `None` for an encoding check.
pub(crate) fn raised_name(fault: Option<Fault>) -> Option<RaisedKind> {
    crate::generated::Raised::of(fault).map(crate::generated::Raised::kind)
}

pub(crate) enum PredicateFault {
    Raised(Option<RaisedKind>),
    Trap(Option<warpspec_abi::TrapReason>),
}

impl From<Option<Fault>> for PredicateFault {
    fn from(fault: Option<Fault>) -> Self {
        match fault {
            Some(Fault::Overflow) => Self::Trap(None),
            Some(Fault::Trap(reason)) => Self::Trap(Some(reason)),
            other => Self::Raised(raised_name(other)),
        }
    }
}

impl PredicateFault {
    pub(crate) fn initial<P: Spec>(s: &P::St, code: u32) -> Self {
        AtomRaised { on: AtomOn::State(*s), code }.fault::<P>().into()
    }

    pub(crate) fn raised<P: Spec>(self, base: usize, code: u32) -> Result<Option<RaisedKind>> {
        match self {
            Self::Raised(raised) => Ok(raised),
            Self::Trap(reason) => Err(atom_trap_stop::<P>(base, code, reason)),
        }
    }
}

/// The name of the liveness atom `code` (1-based) past the first `base` atoms.
pub(crate) fn atom_name<P: Spec>(base: usize, code: u32) -> &'static str {
    P::meta()
        .live
        .atom_names
        .get(base + code as usize - 1)
        .copied()
        .unwrap_or("?")
}

/// Stops the run where evaluating the liveness atom `code` failed (`initial` where an initial
/// state raised it).
pub(crate) fn atom_error<P: Spec>(base: usize, code: u32, initial: bool) -> Result<()> {
    if code != 0 {
        let name = atom_name::<P>(base, code);
        let init_pred = P::meta()
            .live
            .init
            .iter()
            .any(|&(_, a)| base == 0 && u64::from(a) + 1 == u64::from(code));
        let is_init = initial && init_pred;
        let on = if is_init { INIT_SUFFIX } else { "" };
        return Err(Report::new(crate::HostStop::liveness_atom_error(
            name,
            is_init,
            format!("checker error: error evaluating liveness atom {name}{on}"),
        )));
    }
    Ok(())
}

/// The error that stops a run when evaluating liveness atom `code` past `base` hit an encoding
/// limit so a wider layout can rerun it.
pub(crate) fn atom_overflow<P: Spec>(base: usize, code: u32) -> Report {
    let name = atom_name::<P>(base, code);
    Report::new(crate::HostStop::liveness_atom_overflow(
        name,
        format!("checker error: {ATOM_OVERFLOW_PREFIX}{name}"),
    ))
}

/// The error that stops a run when evaluating liveness atom `code` past `base` hit an encoding
/// limit or typed compiled trap
pub(crate) fn atom_trap_stop<P: Spec>(
    base: usize,
    code: u32,
    reason: Option<warpspec_abi::TrapReason>,
) -> Report {
    match reason {
        None => atom_overflow::<P>(base, code),
        Some(trap) => match trap.class() {
            warpspec_abi::TrapClass::Encoding => atom_overflow::<P>(base, code),
            warpspec_abi::TrapClass::Unsupported => {
                let name = atom_name::<P>(base, code);
                Report::new(crate::HostStop::unsupported(format!(
                    "liveness atom {name} stopped: {trap}"
                )))
            }
            warpspec_abi::TrapClass::Unsettled => {
                let name = atom_name::<P>(base, code);
                Report::new(crate::HostStop::unsettled(format!(
                    "liveness atom {name} stopped: {trap}"
                )))
            }
        },
    }
}

/// A hash of a state's own words, distinguishing concrete states within one orbit or view
pub(crate) fn state_fp(words: &[u64]) -> u64 {
    let fmix = |mut x: u64| {
        x ^= x >> 30;
        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    };
    words
        .iter()
        .fold(0x243f_6a88_85a3_08d3, |h, &w| fmix(h ^ w))
        .max(1)
}

/// A second hash of a state's own words, with its own seed and MurmurHash3's finalizer, which
/// a 128-bit key holds beside [`state_fp`]
pub(crate) fn state_fp_hi(words: &[u64]) -> u64 {
    let fmix = |mut x: u64| {
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        x ^ (x >> 33)
    };
    words
        .iter()
        .fold(0x6a09_e667_f3bc_c909, |h, &w| fmix(h ^ w))
        .max(1)
}

/// [`state_fp`] as a key of width `K`, so a run keyed on 128 bits tells concrete states apart
/// on 128 bits too: [`state_fp_hi`] fills the high word
pub(crate) fn state_key<K: FpKey>(words: &[u64]) -> K {
    if K::WORDS == 1 {
        K::get(&[state_fp(words)])
    } else {
        K::get(&[state_fp(words), state_fp_hi(words)])
    }
}

/// Outcome of walking `LiveCheck.addNextState` across `live.solutions` in order.
pub(crate) enum NextStateOutcome<St, T> {
    Ok,
    Atom(AtomRaised<St>),
    Early(T),
}

/// Walks TLC's `LiveCheck.addNextState` solution loop (`for i in 0..checker.length`) for
/// parent `s0` and `next_states` (its distinct kept successors in generation order, plus `s0`
/// if not already among them): for each solution `si`, checks `checkAction`, `checkState`, and
/// tableau node consistency, then invokes `after_solution(si)` before advancing to `si + 1`.
pub(crate) fn walk_next_state_solutions<P: Spec, T>(
    s0: &P::St,
    s0_init: bool,
    next_states: &[P::St],
    mut after_solution: impl FnMut(usize) -> Result<Option<T>>,
) -> Result<NextStateOutcome<P::St, T>> {
    let live = &P::meta().live;
    if live.solutions.is_empty() {
        return Ok(NextStateOutcome::Ok);
    }
    let sw = live.state_atoms.div_ceil(64).max(1);
    let ew = live.step_atoms.div_ceil(64).max(1);
    let mut s0_bits = vec![0u64; sw];
    let s0_err = P::live_state(s0, s0_init, &mut s0_bits);
    let mut step_errs = Vec::with_capacity(next_states.len());
    let mut ebits = vec![0u64; ew];
    for s1 in next_states {
        ebits.fill(0);
        step_errs.push(P::live_step(s0, s1, false, &mut ebits));
    }
    let mut st_evals: Vec<Option<(u32, Vec<u64>)>> = vec![None; next_states.len()];

    for (si, &(action, state, _, nodes)) in live.solutions.iter().enumerate() {
        // 1. oos.checkAction across each s1 in next_states
        if !action.is_empty() {
            for (s1, &step_err) in next_states.iter().zip(&step_errs) {
                for &entry in action {
                    let atom = entry >> 1;
                    if entry & 1 == 0 {
                        if s0_err == atom + 1 {
                            return Ok(NextStateOutcome::Atom(AtomRaised {
                                code: s0_err,
                                on: AtomOn::State(*s0),
                            }));
                        }
                    } else if step_err == atom + 1 {
                        return Ok(NextStateOutcome::Atom(AtomRaised {
                            code: step_err,
                            on: AtomOn::Step(*s0, *s1),
                        }));
                    }
                }
            }
        }
        // 2. oos.checkState on s0
        for &atom in state {
            if s0_err == atom + 1 {
                return Ok(NextStateOutcome::Atom(AtomRaised {
                    code: s0_err,
                    on: AtomOn::State(*s0),
                }));
            }
        }
        // 3. TableauLiveChecker.addNextState: every tableau node across every s1 in
        // next_states, short-circuiting each node at its first false literal
        for &node in nodes {
            for sidx in 0..next_states.len() {
                let (e, bits) = st_evals[sidx].get_or_insert_with(|| {
                    let mut bits = vec![0u64; sw];
                    let e = if P::meta().view && live.tableau.is_some() {
                        P::live_tableau(&next_states[sidx], &mut bits)
                    } else {
                        P::live_state(&next_states[sidx], false, &mut bits)
                    };
                    (e, bits)
                });
                if *e != 0 {
                    let bit = |a: u32| (bits[a as usize / 64] >> (a % 64)) & 1 != 0;
                    if node_reaches(node, *e - 1, &bit) {
                        return Ok(NextStateOutcome::Atom(AtomRaised {
                            code: *e,
                            on: AtomOn::State(next_states[sidx]),
                        }));
                    }
                }
            }
        }
        if let Some(early) = after_solution(si)? {
            return Ok(NextStateOutcome::Early(early));
        }
    }
    Ok(NextStateOutcome::Ok)
}

/// The first liveness atom error TLC's `LiveCheck.addNextState` raises while expanding `s0`
/// into `next_states` (its distinct kept successors in generation order, then `s0` if not
/// already among them): each solution's `checkAction` across `next_states`, its `checkState`
/// on `s0`, and its tableau's nodes across `next_states`, before moving on to the next
/// solution.
pub(crate) fn first_next_state_atom_err<P: Spec>(
    s0: &P::St,
    s0_init: bool,
    next_states: &[P::St],
) -> Option<AtomRaised<P::St>> {
    match walk_next_state_solutions::<P, ()>(s0, s0_init, next_states, |_| Ok(None)) {
        Ok(NextStateOutcome::Atom(err)) => Some(err),
        _ => None,
    }
}

/// What TLC's liveness step on `s0` does to `keepCallStack` once an error that kept it set
/// stopped the expansion of `s0` ([`KeepCallStack`]): `LiveCheck.addNextState` over
/// `next_states`, the successors TLC put in its `SetOfStates` before the stop in generation
/// order, then `s0`. An atom that leaves the state encoding there stops the run as the pass
/// stops on one anywhere else, as warpspec cannot tell whether TLC raises
pub(crate) fn keep_call_stack_after<P: Spec>(
    s0: &P::St,
    s0_init: bool,
    next_states: &[P::St],
) -> Result<KeepCallStack> {
    let Some(raised) = first_next_state_atom_err::<P>(s0, s0_init, next_states) else {
        return Ok(KeepCallStack::Kept);
    };
    let fault = raised.fault::<P>();
    match Raised::of(fault) {
        Some(_) => Ok(KeepCallStack::Cleared),
        None => Err(atom_trap_stop::<P>(
            raised.base::<P>(),
            raised.code,
            fault.and_then(Fault::trap_reason),
        )),
    }
}

/// Failure found checking an initial state in `conform` in TLC's order: temporal tableau atoms
/// -> invariants -> initial-state `PROPERTY` conjuncts -> remaining state atom errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitialConformFail {
    /// A temporal tableau atom raised (0-based atom index).
    TemporalAtom(u32),
    /// The raw ABI code from `invariants_hold`, including any trap reason.
    Invariant(u32),
    /// Evaluating an initial-state property or remaining state atom raised (0-based atom index).
    PropertyError(u32),
    /// An initial-state `PROPERTY` conjunct evaluated to false.
    Property(&'static str),
}

/// Checks an initial state in TLC's order for conformance checking:
/// 1. Initial tableau temporal atoms (`AtomAt::Found`),
/// 2. Invariants (`invariants_hold`),
/// 3. Initial-state `PROPERTY` conjuncts in cfg order and any remaining state atom error.
pub(crate) fn check_initial_conformance<P: Spec>(
    state: &P::St,
    check_invariants: bool,
    check_state_atoms: bool,
    init_props: &[(&'static str, u32)],
    state_bits: &mut [u64],
) -> Option<InitialConformFail> {
    if check_state_atoms {
        crate::rt::set_thread_level(Some(0));
        if let Some(failed) = temporal_init_error::<P>(state, state_bits) {
            return Some(InitialConformFail::TemporalAtom(failed - 1));
        }
    }
    if check_invariants {
        crate::rt::set_thread_level(Some(0));
        let code = P::invariants_hold(state);
        if code != 0 {
            return Some(InitialConformFail::Invariant(code));
        }
    }
    if check_state_atoms {
        state_bits.fill(0);
        crate::rt::set_thread_level(Some(0));
        let failed = P::live_state(state, true, state_bits);
        for &(p, a) in init_props {
            if failed == a + 1 {
                return Some(InitialConformFail::PropertyError(a));
            }
            if (state_bits[a as usize / 64] >> (a % 64)) & 1 == 0 {
                return Some(InitialConformFail::Property(p));
            }
        }
        if failed != 0 {
            return Some(InitialConformFail::PropertyError(failed - 1));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Init check-order state machine
// ---------------------------------------------------------------------------

/// One of Init's states, as the generated model lists it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    /// `init()[i]`, a state the search keeps.
    Kept(usize),
    /// `init_pruned[j]`, a state the `CONSTRAINT` prunes that fails a check TLC makes on it.
    Pruned(usize),
}

/// Init's kept states and pruned failures in Init's order, each with its place there: how many
/// initial states Init generated before it. A model that gives no places lists its kept
/// states first.
pub fn init_items<P: Spec>() -> Vec<(u32, Item)> {
    let mut v = listed_init_items::<P>().collect::<Vec<_>>();
    // stable, so a kept state repeating an earlier one's place keeps its order
    v.sort_by_key(|&(at, _)| at);
    v
}

/// [`init_items`] one at a time, held in a list only where the model lists them out of order
pub(crate) fn init_items_in_turn<P: Spec>() -> impl Iterator<Item = (u32, Item)> {
    let in_order = listed_init_items::<P>().is_sorted_by_key(|(at, _)| at);
    let sorted = if in_order { Vec::new() } else { init_items::<P>() };
    in_order.then(listed_init_items::<P>).into_iter().flatten().chain(sorted)
}

/// The kept states and then the pruned failures, each with its place in Init's order
fn listed_init_items<P: Spec>() -> impl Iterator<Item = (u32, Item)> {
    let (kept, pruned) = (P::init().len(), P::meta().init_pruned.len());
    let replay = P::meta().init_replay;
    debug_assert!(match replay {
        crate::generated::InitReplay::Indexed(at) => at.is_empty() || at.len() == kept + pruned,
        crate::generated::InitReplay::AllBeforeFirstCheck => true,
    });
    (0..kept)
        .map(move |i| (replay.place(i), Item::Kept(i)))
        .chain((0..pruned).map(move |j| (replay.place(kept + j), Item::Pruned(j))))
}

/// Number of distinct fingerprints among `P::init()`.
pub fn distinct_init<P: Spec>() -> u64 {
    let init = P::init();
    let mut seen = HashSet::with_capacity(init.len());
    for s in init {
        seen.insert(P::fp(s));
    }
    seen.len() as u64
}

/// The first failure a search that stops at it meets in Init, `F` saying how it failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop<F> {
    /// Its place in Init's order.
    pub at: u32,
    /// The state that failed.
    pub item: Item,
    /// How it failed.
    pub fail: F,
}

/// What TLC has counted when it stops inside Init at a failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cutoff {
    /// Init's states generated up to and including the failing one, pruned ones too.
    pub generated: u64,
    /// The distinct kept states among them, the failing one too when the search keeps it, all
    /// still on the queue.
    pub distinct: u64,
}

impl Cutoff {
    /// Replaces the model-wide Init counts with the prefix the search actually reached
    pub(crate) fn write_initial_counts(self, summary: &mut Value) {
        summary["init_generated"] = json!(self.generated);
        summary["init"] = json!(self.distinct);
        summary["queue"] = json!(self.distinct);
    }

    /// The runner's `stopped_bfs`: TLC's totals after an error inside Init, at depth 1 with
    /// the distinct states on the queue and no count of initial states, as Init never finished.
    pub fn stopped_bfs(self) -> Value {
        serde_json::to_value(warpspec_abi::wire::StoppedBfs { depth: 1, generated: self.generated, distinct: self.distinct, queue: self.distinct, init: None, init_generated: None }).expect("serializable cutoff")
    }
}

impl<F> Stop<F> {
    /// What TLC has counted when it stops at this failure, as an exhaustive search keeps one
    /// state of each fingerprint class.
    pub fn cutoff<P: Spec>(&self) -> Cutoff {
        let init = P::init();
        let mut seen = HashSet::with_capacity(init.len());
        for (_, item) in init_items::<P>() {
            if let Item::Kept(i) = item {
                seen.insert(P::fp(&init[i]));
            }
            if item == self.item {
                break;
            }
        }
        Cutoff {
            generated: (u64::from(self.at) + 1).min(P::meta().init_generated),
            distinct: seen.len() as u64,
        }
    }

    /// The error evaluating the `PROPERTY`'s initial predicate whose atom `live_state` names
    /// by its 1-based `code` raised on this state, with what TLC had counted when it stopped.
    pub fn property_error<P: Spec>(&self, code: u32) -> PropertyError {
        PropertyError::at::<P>(code, self.cutoff::<P>())
    }
}

/// An error evaluating a `PROPERTY`'s initial predicate on an initial state, which stops TLC
/// inside Init, as an error evaluating an invariant there does.
#[derive(Debug)]
pub struct PropertyError {
    /// The predicate's atom, as the model labels it.
    pub atom: &'static str,
    /// What TLC had counted when it stopped.
    pub cutoff: Cutoff,
}

impl PropertyError {
    pub fn at<P: Spec>(code: u32, cutoff: Cutoff) -> Self {
        let atom = code
            .checked_sub(1)
            .and_then(|a| P::meta().live.atom_names.get(a as usize))
            .copied()
            .unwrap_or("?");
        Self { atom, cutoff }
    }
}

impl std::fmt::Display for PropertyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "checker error: error evaluating liveness atom {}{}",
            self.atom, INIT_SUFFIX
        )
    }
}

impl std::error::Error for PropertyError {}

/// Which of Init's kept states a walk checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Candidates {
    /// The first state of each fingerprint class, as an exhaustive search keeps one state of
    /// a `SYMMETRY` or `VIEW` class and TLC checks only that one.
    Distinct,
    /// Every kept state Init generates, as the simulator may start a behavior from any of
    /// them and TLC's simulator checks each.
    Every,
}

/// How an initial state fails a safety check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Safety {
    /// The error bit it sets: `ERR_INVARIANT`, or `ERR_ENCODING` for a sequence the
    /// `CONSTRAINT`'s state cut short.
    pub err: u64,
    /// Its `invariants_hold` code, 0 for an encoding error.
    pub inv: u32,
}

/// How an initial state fails the checks a run with a liveness pass makes on it once its
/// temporal atoms are evaluated: its invariants, then each `PROPERTY`'s state-predicate
/// conjuncts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Live {
    Safety(Safety),
    /// The `PROPERTY`'s conjunct at this index of `live.init` is false.
    Property(usize),
    /// Evaluating a `PROPERTY`'s initial-state conjunct failed: the code `live_state` gives,
    /// 1 + its atom.
    Error(u32),
}

/// How TLC's pass over Init with a liveness pass stops at an initial state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveFail {
    /// A check failed or raised.
    Check(Live),
    /// Evaluating an ordinary temporal state atom raised: the code `live_state` gives,
    /// 1 + its atom.
    Temporal(u32),
}

/// How a run with a liveness pass ends inside Init, as TLC's passes over it decide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveInit {
    /// Every state passes.
    Passed,
    /// A check fails or raises on this state, before any temporal atom raised.
    Failed(Stop<Live>),
    /// A temporal atom raised on the kept state at `atom`'s place; TLC prints it and replays
    /// Init with every state checked while retaining first-pass fingerprints.
    Raised {
        atom: Stop<u32>,
        replay: Option<Stop<LiveFail>>,
        cutoff: Cutoff,
    },
}

impl LiveInit {
    /// The place in Init's order where TLC's first pass over Init stops, past which it does
    /// none of Init's effects; `None` where every state passes.
    pub fn stop_at(&self) -> Option<u32> {
        match self {
            Self::Passed => None,
            Self::Failed(stop) => Some(stop.at),
            Self::Raised { atom, .. } => Some(atom.at),
        }
    }
}

/// Outcome of admitting a kept initial state into a table during Init's ordered walk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Admit {
    /// Fingerprint was already present (duplicate orbit or view): skip safety checks.
    Duplicate,
    /// State was newly admitted into the table: run its safety checks.
    New,
    /// Fixed table had no slot for this state: stop immediately before checking or emitting
    /// later states.
    Full,
}

/// Outcome of Init's ordered walk when admitting initial states into a fixed table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checked {
    /// Every initial state was admitted and passed its checks.
    Passed,
    /// An initial state failed a safety check in Init's order.
    Failed(Stop<Safety>),
    /// The fixed table ran out of slots before every initial state could be admitted.
    Full,
}

/// How a search that does not check Init's states in TLC's order (compact, spill, GPU) walks
/// them in that order before seeding its own set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    /// Init's effects wait for the walk, which does each once the states before it are checked
    /// and the rest once all of them pass, checking pruned states too.
    Effects,
    /// Init's effects are done; the walk runs muted and checks pruned states when the search
    /// does.
    Muted(PrunedChecks),
}


fn kept_safety<P: Spec>(s: &P::St) -> Option<Safety> {
    match P::invariants_hold(s) {
        0 => None,
        inv => Some(Safety {
            err: ERR_INVARIANT,
            inv,
        }),
    }
}

fn pruned_safety(code: u32) -> Option<Safety> {
    PrunedCheck::parse(code).to_safety()
}

fn muted<T>(f: impl FnOnce() -> T) -> T {
    crate::rt::rehearse(f)
}

fn walk_init<P: Spec, F>(
    checks: PrunedChecks,
    candidates: Candidates,
    mode: CheckMode,
    mut kept: impl FnMut(&P::St) -> Option<F>,
    mut pruned: impl FnMut(u32) -> Option<F>,
) -> Option<Stop<F>> {
    let init = P::init();
    let mut seen = HashSet::with_capacity(init.len());
    for (at, item) in replay_init::<P>(mode) {
        let fail = match item {
            Item::Kept(i)
                if candidates == Candidates::Distinct && !seen.insert(P::fp(&init[i])) =>
            {
                None
            }
            Item::Kept(i) => kept(&init[i]),
            Item::Pruned(_) if checks == PrunedChecks::Unchecked => None,
            Item::Pruned(j) => pruned(P::meta().init_pruned[j]),
        };
        if let Some(fail) = fail {
            return Some(Stop { at, item, fail });
        }
    }
    None
}

/// Pre-walk Init stop check for modes that evaluate all of Init before checking any initial
/// state (`-dfid` and `-simulate`): stops on `InitStop::Eval`, while `Constraint` and `View`
/// errors let earlier initial states be checked first.
pub fn check_pre_init_eval<P: Spec>() -> Result<()> {
    match P::meta().init_error {
        Some(InitStop::Generation { message: m, .. } | InitStop::Eval(m)) => Err(Report::new(crate::HostStop::init_eval_error(
            m,
            format!("checker error: {m}"),
        ))),
        Some(InitStop::View | InitStop::Constraint(_)) | None => Ok(()),
    }
}

/// Post-walk Init stop check for a search that checks initial states in Init order: stops on
/// `InitStop::Eval`, `InitStop::Constraint`, or `InitStop::View` carrying TLC's Init cutoff.
pub fn check_post_init_stop<P: Spec>() -> Result<()> {
    let Some(stop) = P::meta().init_error else {
        return Ok(());
    };
    let cutoff = Cutoff {
        generated: P::meta().init_generated,
        distinct: distinct_init::<P>(),
    };
    Err(Report::new(InitError { stop, cutoff }))
}

/// Checks and admits Init's states in TLC's order, calling `admit` for each kept state between
/// Init's effects. Stops at the first failure or `Admit::Full`, halting runtime effects on a
/// stop, else finishes remaining Init effects and records starting registers.
pub fn check_and_admit_init<P: Spec>(mut admit: impl FnMut(&P::St) -> Admit) -> Checked {
    let init = P::init();
    let mut outcome = Checked::Passed;
    for (at, item) in replay_init::<P>(CheckMode::Bfs) {
        match item {
            Item::Kept(i) => {
                let s = &init[i];
                match admit(s) {
                    Admit::Duplicate => continue,
                    Admit::New => {
                        if let Some(fail) = kept_safety::<P>(s) {
                            outcome = Checked::Failed(Stop { at, item, fail });
                            break;
                        }
                    }
                    Admit::Full => {
                        outcome = Checked::Full;
                        break;
                    }
                }
            }
            Item::Pruned(j) => {
                if let Some(fail) = pruned_safety(P::meta().init_pruned[j]) {
                    outcome = Checked::Failed(Stop { at, item, fail });
                    break;
                }
            }
        }
    }
    match outcome {
        Checked::Passed => {
            crate::rt::start_rest();
            crate::rt::started();
        }
        Checked::Failed(_) | Checked::Full => {
            if P::meta().runtime.is_some() {
                crate::rt::halt();
            }
        }
    }
    outcome
}

/// Checks Init's states in TLC's order with effects active, deduplicating by fingerprint.
pub fn check_init_safety<P: Spec>() -> Option<Stop<Safety>> {
    let mut seen = HashSet::with_capacity(P::init().len());
    match check_and_admit_init::<P>(|s| {
        if seen.insert(P::fp(s)) {
            Admit::New
        } else {
            Admit::Duplicate
        }
    }) {
        Checked::Passed => None,
        Checked::Failed(stop) => Some(stop),
        Checked::Full => unreachable!("unbounded HashSet never reports full"),
    }
}

/// Checks Init's states in TLC's simulator order: invariants before `CONSTRAINT` effects,
/// checking every kept state (even duplicates under `SYMMETRY`).
pub fn simulator_init_safety<P: Spec>(
    mode: CheckMode,
    checks: PrunedChecks,
) -> Option<Stop<Safety>> {
    walk_init::<P, _>(checks, Candidates::Every, mode, kept_safety::<P>, pruned_safety)
}

/// First retained state and initial predicate it violates, after all Init effects.
pub fn simulator_init_property<P: Spec>(mode: CheckMode) -> Result<Option<(P::St, usize)>> {
    let live = &P::meta().live;
    if !mode.retained_init_properties() || live.init.is_empty() {
        return Ok(None);
    }
    let mut bits = vec![0u64; crate::fair::words(live.state_atoms)];
    crate::rt::rehearse(|| {
        for s in P::init() {
            match eval_init_props::<P>(s, &mut bits) {
                InitPropCheck::Holds => {}
                InitPropCheck::Violated(k) => return Ok(Some((*s, k))),
                InitPropCheck::Error(code) => {
                    PredicateFault::initial::<P>(s, code).raised::<P>(0, code)?;
                    atom_error::<P>(0, code, true)?;
                }
            }
        }
        Ok(None)
    })
}

/// Checks Init's states in TLC's order with effects rehearsed (no lasting side effects).
pub fn first_init_safety_failure<P: Spec>(
    checks: PrunedChecks,
    candidates: Candidates,
) -> Option<Stop<Safety>> {
    muted(|| {
        walk_init::<P, _>(
            checks,
            candidates,
            CheckMode::Bfs,
            kept_safety::<P>,
            pruned_safety,
        )
    })
}

/// Stops an out-of-order search (compact, spill, GPU) at the first failure in Init's order
/// before seeding its own set.
pub fn stop_init_first<P: Spec>(gate: Gate) -> Result<()> {
    let stop = match gate {
        Gate::Effects => check_init_safety::<P>(),
        Gate::Muted(checks) => first_init_safety_failure::<P>(checks, Candidates::Distinct),
    };
    stop.map_or(Ok(()), crate::generated::check_init::<P>)
}

/// First initial state in Init's order whose `PROPERTY` initial predicates fail or raise.
pub fn first_init_property_failure<P: Spec>(
    checks: PrunedChecks,
    candidates: Candidates,
) -> Option<Stop<Live>> {
    let live = &P::meta().live;
    if live.init.is_empty() {
        return None;
    }
    let mut bits = vec![0u64; crate::fair::words(live.state_atoms)];
    let kept = |s: &P::St| match eval_init_props::<P>(s, &mut bits) {
        InitPropCheck::Holds => None,
        InitPropCheck::Violated(k) => Some(Live::Property(k)),
        InitPropCheck::Error(code) => Some(Live::Error(code)),
    };
    let pruned = |code: u32| match PrunedCheck::parse(code) {
        PrunedCheck::Property { index, error: None } => Some(Live::Property(index)),
        PrunedCheck::Property {
            index,
            error: Some(_),
        } => Some(Live::Error(live.init[index].1 + 1)),
        PrunedCheck::Invariant { .. } | PrunedCheck::Truncated => None,
    };
    muted(|| walk_init::<P, _>(checks, candidates, CheckMode::Bfs, kept, pruned))
}

/// Two-pass TLC `DoInitFunctor` walk over Init for liveness runs:
/// pass 1 checks temporal tableau atoms -> invariants -> initial `PROPERTY` conjuncts;
/// if a temporal atom raises, pass 2 replays Init with `Candidates::Every` while keeping the
/// first pass's fingerprint set.
pub fn live_init<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> LiveInit {
    let mut eval = LiveEval::<P>::new();
    let first = muted(|| {
        walk_init::<P, _>(
            checks,
            candidates,
            CheckMode::Bfs,
            |s| eval.first(s),
            LiveEval::<P>::pruned,
        )
    });
    let Some(stop) = first else {
        return LiveInit::Passed;
    };
    let atom = match stop.fail {
        LiveFail::Check(fail) => {
            return LiveInit::Failed(Stop {
                at: stop.at,
                item: stop.item,
                fail,
            });
        }
        LiveFail::Temporal(code) => Stop {
            at: stop.at,
            item: stop.item,
            fail: code,
        },
    };
    let init = P::init();
    let mut set = HashSet::with_capacity(init.len());
    for (_, item) in init_items::<P>() {
        if let Item::Kept(i) = item {
            set.insert(P::fp(&init[i]));
        }
        if item == atom.item {
            break;
        }
    }
    let replay = muted(|| {
        walk_init::<P, _>(
            checks,
            Candidates::Every,
            CheckMode::Bfs,
            |s| {
                if set.insert(P::fp(s))
                    && let Some(code) = eval.temporal(s)
                {
                    return Some(LiveFail::Temporal(code));
                }
                eval.checks(s).map(LiveFail::Check)
            },
            LiveEval::<P>::pruned,
        )
    });
    let cutoff = Cutoff {
        generated: replay.map_or(P::meta().init_generated, |r| {
            (u64::from(r.at) + 1).min(P::meta().init_generated)
        }),
        distinct: set.len() as u64,
    };
    LiveInit::Raised {
        atom,
        replay,
        cutoff,
    }
}

struct LiveEval<P: Spec> {
    bits: Vec<u64>,
    _p: std::marker::PhantomData<P>,
}

impl<P: Spec> LiveEval<P> {
    fn new() -> Self {
        Self {
            bits: vec![0u64; crate::fair::words(P::meta().live.state_atoms)],
            _p: std::marker::PhantomData,
        }
    }

    fn first(&mut self, s: &P::St) -> Option<LiveFail> {
        match self.temporal(s) {
            Some(code) => Some(LiveFail::Temporal(code)),
            None => self.checks(s).map(LiveFail::Check),
        }
    }

    fn temporal(&mut self, s: &P::St) -> Option<u32> {
        temporal_init_error::<P>(s, &mut self.bits)
    }

    fn checks(&mut self, s: &P::St) -> Option<Live> {
        if let Some(f) = kept_safety::<P>(s) {
            return Some(Live::Safety(f));
        }
        if P::meta().live.init.is_empty() {
            return None;
        }
        match eval_init_props::<P>(s, &mut self.bits) {
            InitPropCheck::Holds => None,
            InitPropCheck::Violated(k) => Some(Live::Property(k)),
            InitPropCheck::Error(code) => Some(Live::Error(code)),
        }
    }

    fn pruned(code: u32) -> Option<LiveFail> {
        let live = &P::meta().live;
        let fail = match PrunedCheck::parse(code) {
            PrunedCheck::Property { index, error: None } => Live::Property(index),
            PrunedCheck::Property {
                index,
                error: Some(_),
            } => Live::Error(live.init[index].1 + 1),
            PrunedCheck::Invariant { .. } | PrunedCheck::Truncated => {
                Live::Safety(pruned_safety(code)?)
            }
        };
        Some(LiveFail::Check(fail))
    }
}

/// First invariant code failing in Init's order, with pruned codes filtered by `checked`.
pub(crate) fn first_init_invariant_code<P: Spec>(checked: impl Fn(u32) -> bool) -> Option<u32> {
    let mut seen = HashSet::with_capacity(P::init().len());
    for (_, item) in replay_init::<P>(CheckMode::Bfs) {
        let code = match item {
            Item::Kept(i) => {
                let s = &P::init()[i];
                if !seen.insert(P::fp(s)) {
                    continue;
                }
                P::invariants_hold(s)
            }
            Item::Pruned(j) => {
                let code = P::meta().init_pruned[j];
                if checked(code) { code } else { 0 }
            }
        };
        if code != 0 {
            return Some(code);
        }
    }
    None
}

/// Whether any initial state, kept or pruned, fails the invariant with `code`.
pub(crate) fn init_fails_code<P: Spec>(threads: usize, code: u32) -> bool {
    exploring_again::<P, _>(threads, |_| {
        crate::rt::set_thread_level(None);
        crate::rt::set_level(0);
        let mut seen = HashSet::with_capacity(P::init().len());
        for (_, item) in replay_init::<P>(CheckMode::Continue) {
            match item {
                Item::Kept(i) => {
                    let s = &P::init()[i];
                    if !seen.insert(P::fp(s)) {
                        continue;
                    }
                    let mut hit = false;
                    scan_invariants::<P>(s, InvariantScan::AllUntilFatal, |c, _| {
                        hit |= c == code;
                    });
                    if hit {
                        return true;
                    }
                }
                Item::Pruned(j) => {
                    if P::meta().init_pruned[j] == code {
                        return true;
                    }
                }
            }
        }
        false
    })
}

/// Failure during DFID's Init walk.
pub(crate) enum DfidInitStop<St> {
    Invariant { code: u32, state: St },
    PrunedInit { code: u32, index: usize },
    InitStop(Report),
}

/// What DFID's walk over Init gives: its roots, or the stop Init met
pub(crate) type DfidInit<St> = std::result::Result<Vec<St>, DfidInitStop<St>>;

/// Walks Init in TLC's order for DFID (`InitFirst` effects, distinct states via `discover`,
/// invariants on kept and pruned states, then remaining effects and post-Init stop check).
pub(crate) fn walk_init_dfid<P: Spec>(
    mut discover: impl FnMut(P::Fp) -> bool,
    mut on_kept: impl FnMut(),
) -> DfidInit<P::St> {
    let mut roots = Vec::new();
    for (_, item) in replay_init::<P>(CheckMode::Dfid) {
        match item {
            Item::Kept(i) => {
                let s = &P::init()[i];
                on_kept();
                let fp = P::fp(s);
                if discover(fp) {
                    let code = P::invariants_hold(s);
                    if code != 0 {
                        return Err(DfidInitStop::Invariant { code, state: *s });
                    }
                    roots.push(*s);
                }
            }
            Item::Pruned(j) => {
                if let PrunedCheck::Invariant { code, .. } =
                    PrunedCheck::parse(P::meta().init_pruned[j])
                {
                    return Err(DfidInitStop::PrunedInit { code, index: j });
                }
            }
        }
    }
    crate::rt::start_rest();
    crate::rt::started();
    if let Err(e) = check_post_init_stop::<P>() {
        return Err(DfidInitStop::InitStop(e));
    }
    Ok(roots)
}

// ---------------------------------------------------------------------------
// Parallel / unordered level stop-precedence and fixed-table deferral
// ---------------------------------------------------------------------------

/// The spec errors a level can raise (`Deadlock`, `Invariant`, `Encoding`).
pub(crate) const SPEC_ERRORS: u64 = ERR_DEADLOCK | ERR_INVARIANT | ERR_ENCODING;

/// Authoritative unordered level precedence: `Deadlock` > `Invariant` > `Overflow`.
#[inline]
pub(crate) fn rank_safety_cause<P: Spec>(err: u64, inv: u32) -> Result<Option<Cause>> {
    use warpspec_abi::CheckerCauseKind;
    Ok(match warpspec_abi::check_order::level_cause(err) {
        Some(CheckerCauseKind::Deadlock) => Some(Cause::Deadlock),
        Some(CheckerCauseKind::Invariant) => Some(Cause::Invariant { code: inv, failure: parse_inv_failure::<P>(inv)? }),
        Some(CheckerCauseKind::EncodingOverflow) => Some(Cause::Overflow),
        None => None,
    })
}

/// The safety failure a one-worker search meets first in a level, where TLC stops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SafetyStop {
    /// A new state, or a pruned successor, fails the invariant with this code.
    Invariant(u32),
    /// A state has no successor and deadlock checking is enabled.
    Deadlock,
    /// A successor left the encoding or failed in a way the model does not name; a wider
    /// layout may settle it.
    Overflow,
    /// A successor raised an error TLC raises too, winning over everything after it.
    Raised,
}

impl SafetyStop {
    /// Applies TLC's ordered stop precedence over the level's accumulated `(err, inv)`.
    pub(crate) fn check<P: Spec>(self, err: u64, inv: u32) -> Result<()> {
        let capacity = err & !SPEC_ERRORS;
        match self {
            Self::Invariant(code) => check::<P>(ERR_INVARIANT | capacity, code),
            Self::Deadlock => check::<P>(ERR_DEADLOCK | capacity, 0),
            Self::Overflow => check::<P>(err & !ERR_DEADLOCK, inv),
            Self::Raised => check::<P>(ERR_ENCODING | capacity, 0),
        }
    }

    /// Resolves an overflow met while expanding `s` from registers `from` into `Raised` vs
    /// `Overflow`, and whether TLC counted the failing build as generated.
    pub(crate) fn of_overflow<P: Spec>(s: &P::St, from: &ExpandFrom) -> (Self, bool) {
        let action = overflow_build::<P>(s, from);
        let raised = matches!(
            action,
            Some(OverflowAction::Slot { fault, .. }) if Raised::of(Some(fault)).is_some()
        );
        (
            if raised {
                Self::Raised
            } else {
                Self::Overflow
            },
            counted_build(action),
        )
    }
}

/// The first failure a one-worker search meets in a level, with TLC's totals there.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct LevelStop {
    pub stop: SafetyStop,
    pub at: crate::progress::Stop,
    /// What TLC's replay of the state the search stopped expanding met, where TLC replays it
    pub replay: Option<ReplaySeen>,
}

/// Result of searching from Init on one worker in TLC's BFS order.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum StopReplay {
    /// Replaying met this first failure and its TLC totals.
    Found(LevelStop),
    /// Replaying from Init exceeded the recount state limit before reaching the failing level.
    TooLarge,
    /// Replaying met no failure.
    NoFailure,
}

/// `e`, a stop the one-worker search placed, carrying what TLC's liveness step on the state
/// it stopped expanding did to `keepCallStack`
pub(crate) fn with_keep_call_stack(mut e: Report, keep: KeepCallStack) -> Report {
    if let Some(s) = e.downcast_mut::<crate::generated::Stopped>() {
        s.keep_call_stack = keep;
    }
    e
}

// ---------------------------------------------------------------------------
// Step-level precedence helpers (DFID, simulate, explore, continue)
// ---------------------------------------------------------------------------

/// Where TLC's `keepCallStack` replay of the state the search stopped expanding stands: once an
/// invariant raises on a new successor, TLC expands that state again against its fingerprint
/// set ([`warpspec_abi::check_order::ReplayRule`]), and the first error it throws decides the
/// exit
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Replay<St> {
    /// The level has not stopped, or stopped where TLC does not replay
    Off,
    /// Checking the successors after the one that stopped the search
    Running,
    /// Something ended the replay; a later error computing a successor, which TLC's replay
    /// meets first when it is in the same action ([`Self::next_after`]), is noted
    Ended { by: ReplayEnd<St>, next_after: bool },
}

/// What ended TLC's replay in a one-worker search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReplayEnd<St> {
    /// A false invariant or `[][A]_v` conjunct
    False(ViolatedCheck),
    /// An invariant raised on a successor not yet seen that the constraints keep, with its code
    Invariant { code: u32, to: St },
    /// An invariant raised on a successor the constraints prune, with its pruned-check code
    PrunedInvariant { code: u32 },
    /// A `[][A]_v` conjunct raised, as `fault` says when the model names it
    ActionProperty { index: usize, fault: Option<Fault> },
    /// Computing a successor raised or left the encoding
    Next,
    /// Computing a successor raised after the replay kept a new state, which TLC keeps only
    /// where that state's action came first, as it computes an action's successors before it
    /// checks them
    NextAfterNew,
    /// A pruned successor was cut short at a sequence's capacity, a limit of warpspec's
    Overflow,
}

impl<St> Replay<St> {
    /// Whether stopping on invariant code `code` of a new successor starts TLC's replay
    pub(crate) fn after<P: Spec>(code: u32) -> Self {
        match parse_inv_failure::<P>(code) {
            Ok(InvFailure::EvalError(_)) => Self::Running,
            Ok(InvFailure::Violated(_) | InvFailure::Overflow(_)) | Err(_) => Self::Off,
        }
    }

    const fn running(&self) -> bool {
        matches!(self, Self::Running)
    }
}

/// What TLC's replay met, as the one-worker search saw it, for the runner's JSON. The class of
/// an invariant's error is not in its code, so the CLI classifies it over `state` with the
/// generator; a `[][A]_v` conjunct's or Next's the model names
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ReplaySeen {
    /// The replay ran through every successor and no check failed
    Quiet,
    /// TLC ran no replay: a depth-first search stopped in its last level
    Skipped,
    /// The replay ended at a check that was false
    Violated(ViolatedCheck),
    /// The replay threw at `check`, on a successor at TLC `level`
    Raised {
        check: ReplayCheck,
        /// The class, when the model names it
        kind: Option<RaisedKind>,
        /// The invariant's or `PROPERTY`'s name; none for Next
        name: Option<&'static str>,
        /// The successor's TLA+ values and TLC level (`{"tla": ..., "level": ...}`), for an
        /// invariant whose class the CLI classifies
        state: Option<Value>,
    },
    /// What the replay throws cannot be told, for the reason given
    Unknown(&'static str),
}

impl ReplaySeen {
    /// The runner's JSON for it, under the stop's `replay` key
    pub(crate) fn wire(&self) -> warpspec_abi::wire::Replay {
        use warpspec_abi::wire::Replay;
        match self {
            Self::Quiet => Replay::Quiet {},
            Self::Skipped => Replay::Skipped {},
            Self::Violated(check) => Replay::Violated { check: *check },
            Self::Raised { check, kind, name, state } => Replay::Raised {
                check: *check, kind: *kind, name: name.map(str::to_owned),
                state: state.as_ref().map(|v| v.as_object().expect("replay state").clone()),
            },
            Self::Unknown(why) => Replay::Unknown { why: (*why).to_owned().try_into().expect("replay reason") },
        }
    }

    pub(crate) fn json(&self) -> Value {
        serde_json::to_value(self.wire()).expect("serializable replay")
    }
}

/// Why a replay's outcome is unknown when an error computing a later successor follows what
/// ended it
const NEXT_AFTER_END: &str = "computing a later successor raised an error, which TLC's replay meets first when Next's split into actions puts it in the same action, and the model does not say";

/// Why a replay's outcome is unknown when an error computing a successor follows a state it
/// kept
const NEXT_AFTER_NEW: &str = "computing a successor in TLC's replay raised an error after the replay kept a new state, which TLC keeps only where Next's split into actions puts that state's action first, and the model does not say";

/// Why a replay's outcome is unknown when a successor left the state encoding there
pub(crate) const REPLAY_OVERFLOW: &str = "a successor in TLC's replay left warpspec's state encoding, which TLC has no error for";

/// Why a replay's outcome is unknown when a `[][A]_v` conjunct on a pruned successor raised
const PRUNED_PROPERTY: &str = "a PROPERTY's [][A]_v conjunct raised in TLC's replay, and the model does not name its error class";

/// Stop on traps that a wider encoding cannot resolve, for both builds and checks
pub(crate) fn classify_trap(trap: Option<warpspec_abi::TrapReason>) -> Result<()> {
    let Some(trap) = trap else { return Ok(()) };
    match trap.class() {
        warpspec_abi::TrapClass::Unsupported => Err(crate::HostStop::unsupported(trap.description()).into()),
        warpspec_abi::TrapClass::Unsettled => Err(crate::HostStop::unsettled(trap.description()).into()),
        warpspec_abi::TrapClass::Encoding => Ok(()),
    }
}

/// Generated-state count TLC reports when stopping at a build failure whose `generated()`
/// counter was `at_gen`: a failure during `Next` never generated the state (`at_gen - 1`),
/// while one during `CONSTRAINT` or `ACTION_CONSTRAINT` (or an incomplete/generated site)
/// already counted it (`at_gen`).
#[inline(always)]
pub(crate) const fn overflow_generated_at(at_gen: u64, counts_as_generated: bool) -> u64 {
    if counts_as_generated {
        at_gen
    } else {
        at_gen.saturating_sub(1)
    }
}

/// First failing copy's generated ordinal when a multi-copy constrained branch emits `burst`
/// pruned failure events at the same `at_gen`.
#[inline(always)]
pub(crate) const fn pruned_burst_first_gen(at_gen: u64, burst: usize) -> u64 {
    at_gen.saturating_sub((burst as u64).saturating_sub(1))
}

/// Deadlock check after expanding a state in exhaustive / DFID search: an overflow or
/// evaluation error in `Next` outranks deadlock.
#[inline(always)]
pub(crate) const fn deadlock_on_expansion(n: u32, deadlock: bool, overflow: bool) -> bool {
    n == 0 && deadlock && !overflow
}

/// Deadlock check after checking all successor events in simulation: TLC's simulator reports
/// deadlock when `Next` produces no successor or `CONSTRAINT` prunes every successor.
#[inline(always)]
pub(crate) const fn deadlock_on_simulation(n: u32, kept_empty: bool, deadlock: bool) -> bool {
    (n == 0 || kept_empty) && deadlock
}

// ---------------------------------------------------------------------------
// Unified TLC stop-totals accounting
// ---------------------------------------------------------------------------

/// TLC's exact BFS totals when stopping partway through expanding a level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LevelTotals {
    pub depth: u64,
    pub generated: u64,
    pub distinct: u64,
    pub queue: u64,
}

impl LevelTotals {
    /// Computes TLC's totals at a stop inside level `level_depth`, which started with
    /// `gen_before` generated and `distinct_before` distinct states, has `remaining_in_level`
    /// unexpanded states remaining after the failing source state, and so far generated
    /// `gen_added` successors, found `distinct_added` new states, of which `unqueued` failed
    /// before being queued.
    #[inline(always)]
    pub(crate) const fn at_stop(
        level_depth: u64,
        gen_before: u64,
        distinct_before: u64,
        remaining_in_level: u64,
        gen_added: u64,
        distinct_added: u64,
        unqueued: u64,
    ) -> Self {
        Self {
            depth: level_depth + if distinct_added > 0 { 1 } else { 0 },
            generated: gen_before.saturating_add(gen_added),
            distinct: distinct_before.saturating_add(distinct_added),
            queue: remaining_in_level
                .saturating_add(distinct_added)
                .saturating_sub(unqueued),
        }
    }

    #[inline(always)]
    pub(crate) const fn into_progress_stop(
        self,
        start: (u64, u64, u64),
    ) -> crate::progress::Stop {
        crate::progress::Stop {
            start,
            depth: self.depth,
            generated: self.generated,
            distinct: self.distinct,
            queue: self.queue,
        }
    }
}

// ---------------------------------------------------------------------------
// Unified sequential one-worker TLC step-checking state machine
// ---------------------------------------------------------------------------

use crate::trace::FpSet;

/// Policy configuring [`OrderedStep`] for each sequential CPU mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct StepConfig {
    pub deadlock: bool,
    pub pruned_checks: PrunedChecks,
    pub action_props: bool,
    pub keep_next: bool,
    pub collect_cur_next: bool,
}

impl StepConfig {
    /// Sequential one-worker safety level replay (`generated::run_level`).
    pub(crate) const fn safety_replay(deadlock: bool, keep_next: bool) -> Self {
        Self {
            deadlock,
            pruned_checks: PrunedChecks::Checked,
            action_props: false,
            keep_next,
            collect_cur_next: false,
        }
    }

    /// Sequential one-worker Tarjan liveness level replay (`liveness::replay_level`).
    pub(crate) const fn tarjan_replay(deadlock: bool) -> Self {
        Self {
            deadlock,
            pruned_checks: PrunedChecks::Checked,
            action_props: true,
            keep_next: false,
            collect_cur_next: true,
        }
    }

    /// Sequential one-worker Coloring liveness replay (`fair::firsts`).
    pub(crate) const fn coloring_replay(deadlock: bool, pruned_checks: PrunedChecks) -> Self {
        Self {
            deadlock,
            pruned_checks,
            action_props: true,
            keep_next: true,
            collect_cur_next: true,
        }
    }
}

/// The first stopping event encountered by [`OrderedStep`].
#[derive(Clone, Copy, Debug)]
pub(crate) enum OrderedStop<St> {
    Safety(SafetyStop),
    Action {
        fail: ActionFail,
        src_id: u32,
        to: StepTo<St>,
        fault: Option<Fault>,
    },
    Atom {
        raised: AtomRaised<St>,
        src_id: u32,
    },
}

/// Authoritative sequential one-worker TLC step-checking state machine.
///
/// Implements [`GenSink`] directly and handles:
/// - `generated()` / `overflow()` rollback & `overflow_counts` reconciliation,
/// - `emit()` deduplication, invariant check, `keepCallStack` replay, and `[][A]_v` action
///   property check in exact TLC order,
/// - `pruned()` invariant, property, and truncation classification,
/// - post-expansion deadlock check (after overflow/invariant/action checks),
/// - optional `LiveCheck.addNextState` temporal atom evaluation (`check_next_state_atoms`).
pub(crate) struct OrderedStep<P: Spec, FNew, FFp, FNextFp> {
    pub cfg: StepConfig,
    cur: P::St,
    cur_id: u32,
    is_new: FNew,
    fp_of: FFp,
    next_fp_of: FNextFp,
    step_bits: Vec<u64>,
    pub next: Vec<P::St>,
    pub cur_next: Vec<P::St>,
    cur_next_fps: FpSet<P::Fp>,
    pub gen_all: u64,
    pub gen_in: u64,
    pub added: u64,
    pub unqueued: u64,
    building: bool,
    uncounted: bool,
    overflowed: bool,
    replay: Replay<P::St>,
    pub stop: Option<OrderedStop<P::St>>,
    /// Whether TLC's replay kept a new state
    replay_kept: bool,
    /// The new states counted and those never queued when TLC's replay began, which its
    /// totals keep where its liveness step leaves no replay to run
    pre_replay: Option<(u64, u64)>,
}

impl<P: Spec, FNew, FFp, FNextFp> OrderedStep<P, FNew, FFp, FNextFp>
where
    FNew: FnMut(P::Fp) -> bool,
    FFp: Fn(&P::St) -> P::Fp,
    FNextFp: Fn(&P::St, P::Fp) -> P::Fp,
{
    pub(crate) fn new(
        cfg: StepConfig,
        cur: P::St,
        is_new: FNew,
        fp_of: FFp,
        next_fp_of: FNextFp,
    ) -> Self {
        let step_bits = if cfg.action_props {
            vec![0u64; P::meta().live.step_atoms.div_ceil(64).max(1)]
        } else {
            Vec::new()
        };
        Self {
            cfg,
            cur,
            cur_id: 0,
            is_new,
            fp_of,
            next_fp_of,
            step_bits,
            next: Vec::new(),
            cur_next: Vec::new(),
            cur_next_fps: FpSet::default(),
            gen_all: 0,
            gen_in: 0,
            added: 0,
            unqueued: 0,
            building: false,
            uncounted: false,
            overflowed: false,
            replay: Replay::Off,
            stop: None,
            replay_kept: false,
            pre_replay: None,
        }
    }

    /// Readies the machine to expand `cur` (identified by `cur_id`).
    #[inline]
    pub(crate) fn begin_state(&mut self, cur: P::St, cur_id: u32) {
        self.cur = cur;
        self.cur_id = cur_id;
        if self.cfg.collect_cur_next {
            self.cur_next.clear();
            self.cur_next_fps.clear();
        }
    }

    #[inline(always)]
    pub(crate) fn stopped(&self) -> bool {
        self.stop.is_some()
    }

    #[inline(always)]
    fn counting(&self) -> bool {
        self.stop.is_none() || self.replay.running()
    }

    #[inline]
    fn record_stop(&mut self, stop: OrderedStop<P::St>) {
        if self.stop.is_none() {
            self.stop = Some(stop);
        }
    }

    /// Ends TLC's replay at `by`
    #[inline]
    fn end_replay(&mut self, by: ReplayEnd<P::St>) {
        self.replay = Replay::Ended {
            by,
            next_after: false,
        };
    }

    /// The first check TLC's replay makes past the successors that passed theirs: the step to
    /// successor `t`, whose invariant raised. The replay finds `t` seen and skips its
    /// invariants, but checks every step's `[][A]_v`
    fn replay_failing_step(&mut self, t: &P::St) {
        if !self.replay.running() || !self.cfg.action_props {
            return;
        }
        let Some(fail) = eval_action_props::<P>(&self.cur, t, &mut self.step_bits) else {
            return;
        };
        match fail {
            ActionFail::Error(index) => {
                let fault = Fault::from_code(P::step_fault(&self.cur, t));
                self.end_replay(ReplayEnd::ActionProperty { index, fault });
            }
            ActionFail::Violated(_) => {
                self.end_replay(ReplayEnd::False(ViolatedCheck::ActionProperty));
            }
        }
    }

    /// What TLC's replay met, once the expansion of `s` from registers `from` that stopped
    /// at an invariant's error on a successor at TLC `level` has run; none when no replay ran
    pub(crate) fn replay_seen(&self, s: &P::St, from: &ExpandFrom, level: u64) -> Option<ReplaySeen> {
        let (by, next_after) = match self.replay {
            Replay::Off => return None,
            Replay::Running => return Some(ReplaySeen::Quiet),
            Replay::Ended { by, next_after } => (by, next_after),
        };
        if next_after && !matches!(by, ReplayEnd::Next) {
            return Some(ReplaySeen::Unknown(NEXT_AFTER_END));
        }
        let inv_name = |code: u32| {
            let decoded = warpspec_abi::decode_inv_code(code)?;
            P::meta().invariant_names.get(decoded.index).copied()
        };
        Some(match by {
            ReplayEnd::False(check) => ReplaySeen::Violated(check),
            ReplayEnd::Overflow => ReplaySeen::Unknown(REPLAY_OVERFLOW),
            ReplayEnd::NextAfterNew => ReplaySeen::Unknown(NEXT_AFTER_NEW),
            ReplayEnd::Invariant { code, to } => match parse_inv_failure::<P>(code) {
                Ok(InvFailure::EvalError(_)) => ReplaySeen::Raised {
                    check: ReplayCheck::Invariant,
                    kind: None,
                    name: inv_name(code),
                    state: crate::trace::kept_state_tla::<P>(&to, level),
                },
                _ => ReplaySeen::Unknown(REPLAY_OVERFLOW),
            },
            ReplayEnd::PrunedInvariant { code } => match parse_inv_failure::<P>(code) {
                Ok(InvFailure::EvalError(_)) => ReplaySeen::Raised {
                    check: ReplayCheck::PrunedInvariant,
                    kind: None,
                    name: inv_name(code),
                    state: crate::trace::pruned_state_tla::<P>(s, code, level),
                },
                _ => ReplaySeen::Unknown(REPLAY_OVERFLOW),
            },
            ReplayEnd::ActionProperty { index, fault } => match Raised::of(fault) {
                Some(raised) => ReplaySeen::Raised {
                    check: ReplayCheck::ActionProperty,
                    kind: Some(raised.kind()),
                    name: P::meta().live.action.get(index).map(|a| a.0),
                    state: None,
                },
                None if fault.is_none() => ReplaySeen::Unknown(PRUNED_PROPERTY),
                None => ReplaySeen::Unknown(REPLAY_OVERFLOW),
            },
            ReplayEnd::Next => match overflow_build::<P>(s, from) {
                Some(OverflowAction::Slot { fault, .. }) => match Raised::of(Some(fault)) {
                    Some(raised) => ReplaySeen::Raised {
                        check: ReplayCheck::Next,
                        kind: Some(raised.kind()),
                        name: None,
                        state: None,
                    },
                    None => ReplaySeen::Unknown(REPLAY_OVERFLOW),
                },
                _ => ReplaySeen::Unknown(REPLAY_OVERFLOW),
            },
        })
    }

    /// Runs post-`P::successors` stop-precedence checks for `s` (deadlock after overflow /
    /// invariant / action checks, and overflow resolution into `Raised` vs `Overflow` with
    /// `gen_all` reconciliation).
    pub(crate) fn finish_state(&mut self, s: &P::St, n: u32, from: &ExpandFrom) {
        if n == 0 && self.cfg.deadlock && self.stop.is_none() {
            self.stop = Some(OrderedStop::Safety(SafetyStop::Deadlock));
        }
        // a build TLC counted before it failed (an incomplete successor, or a CONSTRAINT or
        // ACTION_CONSTRAINT error) counts
        if std::mem::take(&mut self.overflowed) {
            let (stop, counts) = SafetyStop::of_overflow::<P>(s, from);
            self.stop = Some(OrderedStop::Safety(stop));
            if std::mem::take(&mut self.uncounted) && counts {
                self.gen_all += 1;
            }
        }
    }

    /// Distinct kept successors of the current parent in generation order, with stuttering
    /// `s` appended if not already present.
    pub(crate) fn next_states_with_stutter(&mut self, s: &P::St) -> &[P::St] {
        let fp0 = (self.fp_of)(s);
        let nfp0 = (self.next_fp_of)(s, fp0);
        if self.cur_next_fps.insert(nfp0) {
            self.cur_next.push(*s);
        }
        &self.cur_next
    }

    /// Runs TLC's `LiveCheck.addNextState` temporal atom evaluation after expanding `s` (only
    /// if no safety or action failure stopped the state).
    pub(crate) fn check_next_state_atoms(&mut self, s: &P::St, s_is_init: bool) {
        if self.stop.is_some() {
            return;
        }
        self.next_states_with_stutter(s);
        if let Some(raised) = first_next_state_atom_err::<P>(s, s_is_init, &self.cur_next) {
            self.stop = Some(OrderedStop::Atom {
                raised,
                src_id: self.cur_id,
            });
        }
    }

    /// What TLC's liveness step on `s`, whose expansion stopped, does to `keepCallStack`
    /// ([`keep_call_stack_after`]). Only an error TLC records with the flag set has a replay
    /// for the step to skip: one computing a successor or in a constraint, an invariant's, or a
    /// `[][A]_v` conjunct's; a violation or a deadlock keeps it as it stands
    pub(crate) fn keep_call_stack(&mut self, s: &P::St, s_is_init: bool) -> Result<KeepCallStack> {
        let replayed = match self.stop {
            Some(OrderedStop::Safety(SafetyStop::Raised)) => true,
            Some(OrderedStop::Safety(SafetyStop::Invariant(code))) => is_fatal_invariant(code),
            Some(OrderedStop::Action { fail: ActionFail::Error(_), .. }) => true,
            Some(
                OrderedStop::Safety(SafetyStop::Deadlock | SafetyStop::Overflow)
                | OrderedStop::Action { fail: ActionFail::Violated(_), .. }
                | OrderedStop::Atom { .. },
            )
            | None => false,
        };
        if !replayed {
            return Ok(KeepCallStack::Kept);
        }
        self.next_states_with_stutter(s);
        let keep = keep_call_stack_after::<P>(s, s_is_init, &self.cur_next)?;
        // TLC never runs the replay this machine ran past the stop, so its totals are the
        // stop's
        if keep == KeepCallStack::Cleared
            && let Some((added, unqueued)) = self.pre_replay.take()
        {
            self.added = added;
            self.unqueued = unqueued;
            self.replay = Replay::Off;
        }
        Ok(keep)
    }

    /// Computes TLC's exact BFS totals at this stop.
    #[inline]
    pub(crate) fn totals_at_stop(
        &self,
        level_depth: u64,
        gen_before: u64,
        distinct_before: u64,
        remaining_in_level: u64,
    ) -> LevelTotals {
        LevelTotals::at_stop(
            level_depth,
            gen_before,
            distinct_before,
            remaining_in_level,
            self.gen_all,
            self.added,
            self.unqueued,
        )
    }
}

impl<P: Spec, FNew, FFp, FNextFp> GenSink<P::St> for OrderedStep<P, FNew, FFp, FNextFp>
where
    FNew: FnMut(P::Fp) -> bool,
    FFp: Fn(&P::St) -> P::Fp,
    FNextFp: Fn(&P::St, P::Fp) -> P::Fp,
{
    fn generated(&mut self) {
        if self.stop.is_none() {
            self.gen_all += 1;
            self.building = true;
        }
    }

    fn emit(&mut self, t: &P::St) {
        self.building = false;
        if !self.counting() {
            return;
        }
        let replaying = self.stop.is_some();
        if !replaying {
            self.gen_in += 1;
        }
        let fp = (self.fp_of)(t);
        let added = (self.is_new)(fp);
        // TLC puts every successor both constraints keep in the state's `SetOfStates` as it
        // finds it seen or not (`Worker.isSeenState`), before its invariants and `[][A]_v`
        // conjuncts, so one that fails them is among the steps its liveness step reads
        if !replaying && self.cfg.collect_cur_next {
            let nfp = (self.next_fp_of)(t, fp);
            if self.cur_next_fps.insert(nfp) {
                self.cur_next.push(*t);
            }
        }
        if added {
            self.added += 1;
            let c = P::invariants_hold(t);
            if c != 0 {
                self.unqueued += 1;
                if replaying {
                    self.end_replay(if is_fatal_invariant(c) {
                        ReplayEnd::Invariant { code: c, to: *t }
                    } else {
                        ReplayEnd::False(ViolatedCheck::Invariant)
                    });
                } else {
                    self.stop = Some(OrderedStop::Safety(SafetyStop::Invariant(c)));
                    self.pre_replay = Some((self.added, self.unqueued));
                    self.replay = Replay::after::<P>(c);
                    self.replay_failing_step(t);
                }
                return;
            }
        }
        if self.cfg.action_props
            && let Some(fail) = eval_action_props::<P>(&self.cur, t, &mut self.step_bits)
        {
            let fault = matches!(fail, ActionFail::Error(_))
                .then(|| Fault::from_code(P::step_fault(&self.cur, t)))
                .flatten();
            self.unqueued += u64::from(added);
            match (replaying, fail) {
                (false, _) => self.record_stop(OrderedStop::Action {
                    fail,
                    src_id: self.cur_id,
                    to: StepTo::Kept(*t),
                    fault,
                }),
                (true, ActionFail::Error(index)) => {
                    self.end_replay(ReplayEnd::ActionProperty { index, fault });
                }
                (true, ActionFail::Violated(_)) => {
                    self.end_replay(ReplayEnd::False(ViolatedCheck::ActionProperty));
                }
            }
            return;
        }
        if replaying && added {
            self.replay_kept = true;
        }
        if !replaying && added && self.cfg.keep_next {
            self.next.push(*t);
        }
    }

    fn overflow(&mut self) {
        if self.stop.is_none() {
            self.overflowed = true;
            if std::mem::take(&mut self.building) {
                self.gen_all -= 1;
                self.uncounted = true;
            }
            self.stop = Some(OrderedStop::Safety(SafetyStop::Overflow));
            return;
        }
        // TLC's replay computes an action's successors before it checks them, so an error
        // computing one decides the replay where nothing before it ended it, and makes what
        // did end it unknown otherwise
        match &mut self.replay {
            Replay::Running if self.replay_kept => self.end_replay(ReplayEnd::NextAfterNew),
            Replay::Running => self.end_replay(ReplayEnd::Next),
            Replay::Ended { next_after, .. } => *next_after = true,
            Replay::Off => {}
        }
    }

    fn pruned(&mut self, code: u32) {
        self.building = false;
        if self.cfg.pruned_checks == PrunedChecks::Unchecked || !self.counting() {
            return;
        }
        let replaying = self.stop.is_some();
        match PrunedCheck::parse(code) {
            PrunedCheck::Property { index, error } => {
                if !self.cfg.action_props {
                    return;
                }
                let fail = if error.is_some() {
                    ActionFail::Error(index)
                } else {
                    ActionFail::Violated(index)
                };
                match (replaying, error) {
                    (false, _) => {
                        let error = error.map(Fault::from);
                        self.record_stop(OrderedStop::Action {
                            fail,
                            src_id: self.cur_id,
                            to: StepTo::Pruned { code, error },
                            fault: error,
                        });
                    }
                    (true, Some(raise)) => self.end_replay(ReplayEnd::ActionProperty {
                        index,
                        fault: Some(raise.into()),
                    }),
                    (true, None) => {
                        self.end_replay(ReplayEnd::False(ViolatedCheck::ActionProperty));
                    }
                }
            }
            PrunedCheck::Invariant { code, fatal } => match (replaying, fatal) {
                (true, true) => self.end_replay(ReplayEnd::PrunedInvariant { code }),
                (true, false) => self.end_replay(ReplayEnd::False(ViolatedCheck::Invariant)),
                (false, _) => {
                    self.record_stop(OrderedStop::Safety(SafetyStop::Invariant(code)));
                }
            },
            PrunedCheck::Truncated => {
                if replaying {
                    self.end_replay(ReplayEnd::Overflow);
                } else {
                    self.record_stop(OrderedStop::Safety(SafetyStop::Overflow));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Comprehensive unit tests covering every TLC check-order & stop-precedence edge case
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::{self, Discoveries};
    use crate::generated::{
        FAULT_ACTION_CONSTRAINT, FAULT_CONSTRAINT, InitReplay, LiveMeta, ModelCode, SpecMeta,
    };

    // Synthetic Spec harness for deterministic, self-contained tests of every TLC precedence rule
    // without requiring compiled-in repository fixtures.
    const INV_EVAL: u32 = warpspec_abi::INV_EVAL_ERROR;
    const INV_OVF: u32 = warpspec_abi::INV_OVERFLOW;
    const PRUNED_PROP: u32 = warpspec_abi::PRUNED_PROPERTY;
    const PRUNED_TRUNC: u32 = warpspec_abi::PRUNED_TRUNCATED;

    struct MockModel;

    impl Spec for MockModel {
        const W: usize = 1;
        type St = [u64; 1];

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "mock_check_order",
                code: ModelCode::Generated(b"mock"),
                check_deadlock: true,
                symmetry: true,
                init_generated: 4,
                init_error: None,
                view: false,
                invariant_names: &["InvA", "InvB", "InvC"],
                inv_one_code: false,
                dense_key_bits: 0,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[],
                // pruned initial state at place 0 fails InvB (code 2)
                init_pruned: &[2],
                // init()[0] at place 1, init()[1] at place 2 (same orbit as 0), init()[2] at place 3,
                // init_pruned[0] at place 0
                init_replay: InitReplay::Indexed(&[1, 2, 3, 0]),
                pruned_checks: true,
                live: LiveMeta {
                    on: true,
                    state_atoms: 2,
                    step_atoms: 2,
                    atom_names: &["InitP", "InitQ", "ActP", "ActQ"],
                    fair: &[],
                    init: &[("InitP", 0), ("InitQ", 1)],
                    action: &[("ActP", 0), ("ActQ", 1)],
                    checks: &[("EventuallyP", &[], &[]), ("EventuallyQ", &[], &[])],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> &'static [Self::St] {
            // [10] -> fp 10 (passes InvA/B/C)
            // [11] -> fp 10 (same SYMMETRY orbit as [10], fails InvA!)
            // [20] -> fp 20 (fails InvA and InvC)
            static INIT: [[u64; 1]; 3] = [[10], [11], [20]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                // Deadlocking state (0 generated)
                100 => 0,
                // Overflowing Next state (0 kept, 1 overflow — overflow outranks deadlock)
                101 => {
                    sink.generated();
                    sink.overflow();
                    0
                }
                // Pruned invariant failure BEFORE overflow
                102 => {
                    sink.generated();
                    sink.pruned(2);
                    sink.generated();
                    sink.overflow();
                    2
                }
                // Kept invariant failure BEFORE action property failure on same state
                103 => {
                    sink.generated();
                    sink.emit(&[20]); // fails InvA (code 1) AND ActP
                    1
                }
                // Kept state passes invariants, fails ActQ (index 1) while ActP holds
                104 => {
                    sink.generated();
                    sink.emit(&[30]);
                    1
                }
                // All successors pruned by CONSTRAINT (n > 0, kept empty)
                105 => {
                    sink.generated();
                    1
                }
                // EvalError on new successor 21, followed by new valid successor 31 (keepCallStack replay)
                106 => {
                    sink.generated();
                    sink.emit(&[21]);
                    sink.generated();
                    sink.emit(&[31]);
                    2
                }
                // Non-fatal false InvA on 20, then fatal EvalError InvB on 21
                107 => {
                    sink.generated();
                    sink.emit(&[20]);
                    sink.generated();
                    sink.emit(&[21]);
                    2
                }
                _ => 0,
            }
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            match s[0] {
                11 | 20 => 1,         // InvA violated
                21 => 2 | INV_EVAL,   // InvB eval error
                22 => 3 | INV_OVF,    // InvC encoding overflow
                _ => 0,
            }
        }

        fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
            match s[0] {
                // violates both InvA (1) and InvC (3)
                20 => {
                    f(1);
                    f(3);
                }
                // violates InvA (1), then InvB raises eval error (stops before InvC)
                21 => {
                    f(1);
                    f(2 | INV_EVAL);
                }
                _ => {
                    let c = Self::invariants_hold(s);
                    if c != 0 {
                        f(c);
                    }
                }
            }
        }

        fn fingerprint(s: &Self::St) -> u64 {
            // [10] and [11] share SYMMETRY orbit fingerprint 11
            if s[0] == 11 { 11 } else { s[0] + 1 }
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        type Fp = u64;

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(s: &Self::St, _: bool, out: &mut [u64]) -> u32 {
            match s[0] {
                // InitP holds, InitQ false
                10 => {
                    out[0] = 0b01;
                    0
                }
                // InitP raises error (atom 0 -> code 1)
                20 => 1,
                _ => {
                    out[0] = 0b11;
                    0
                }
            }
        }

        fn live_step(s: &Self::St, t: &Self::St, _: bool, out: &mut [u64]) -> u32 {
            match (s[0], t[0]) {
                // ActP false on 103 -> 20
                (103, 20) => {
                    out[0] = 0b10;
                    0
                }
                // ActP holds, ActQ false on 104 -> 30
                (104, 30) => {
                    out[0] = 0b01;
                    0
                }
                // ActP raises error (code 1)
                (104, 31) => 1,
                _ => {
                    out[0] = 0b11;
                    0
                }
            }
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(s: &Self::St, out: &mut [u64]) -> Option<u32> {
            Some(Self::live_state(s, true, out))
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            Fault::Eval.code()
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(_: &Self::St, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}
        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(s: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            match s[0] {
                101 => Some(OverflowAction::Slot {
                    slot: 0,
                    fault: Fault::Eval,
                    site: Some(0),
                    stage: crate::generated::Stage::Next,
                }),
                _ => None,
            }
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn an_unknown_pruned_error_cannot_claim_a_core_error() {
        use crate::search::row::{RowStop, pruned_failure};
        let code = warpspec_abi::FaultCause::UnknownError.check_code(PRUNED_PROP | 1);
        assert!(matches!(pruned_failure::<MockModel>(CheckMode::Bfs, code), RowStop::Refusal(_)));
    }

    #[test]
    fn simulation_reports_init_failure_before_multiple_temporal_properties() {
        use crate::generated::{Simulate, Stopped, WithModel};
        let _runtime = crate::rt::test_support::runtime_alone();
        let mut args = crate::bfs::test_support::args("mock_check_order");
        args.trace.no_trace = true;
        let sim = crate::simulate::SimArgs { num_traces: 1, depth: 1, seed: Some(1), replay: None, refuse_draws: false };
        let err = Simulate { args: &args, threads: 1, sim: &sim }.run::<MockModel>().unwrap_err();
        let stop = err.downcast::<Stopped>().expect("initial invariant failure");
        assert!(matches!(stop.cause, Cause::Invariant { code: 2, failure: InvFailure::Violated("InvB") }));
        let summary = stop.summary.unwrap();
        assert_eq!(summary["simulation"]["states_generated"], 4);
        assert_eq!(summary["simulation"]["traces_completed"], 0);
    }

    #[test]
    fn init_order_interleaves_pruned_and_kept_and_respects_symmetry_candidates() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Place 0 is Pruned(0) failing InvB (code 2), which precedes Kept(0) at place 1.
        let stop = first_init_safety_failure::<MockModel>(PrunedChecks::Checked, Candidates::Distinct)
            .expect("pruned init fails first");
        assert_eq!(stop.at, 0);
        assert_eq!(stop.item, Item::Pruned(0));
        assert_eq!(stop.fail, Safety { err: ERR_INVARIANT, inv: 2 });
        assert_eq!(stop.cutoff::<MockModel>(), Cutoff { generated: 1, distinct: 0 });

        // With pruned checks skipped under SYMMETRY:
        // - Candidates::Distinct skips Kept(1) ([11], same orbit as [10]) and stops on Kept(2) ([20], place 3).
        let distinct_stop =
            first_init_safety_failure::<MockModel>(PrunedChecks::Unchecked, Candidates::Distinct)
                .expect("kept[2] fails");
        assert_eq!(distinct_stop.at, 3);
        assert_eq!(distinct_stop.item, Item::Kept(2));
        assert_eq!(distinct_stop.fail.inv, 1);

        // - Candidates::Every (simulator) checks Kept(1) ([11], place 2) even though its orbit
        //   matches Kept(0), so it fails earlier at place 2!
        let every_stop =
            simulator_init_safety::<MockModel>(CheckMode::Simulate, PrunedChecks::Unchecked)
                .expect("simulator checks every initial state");
        assert_eq!(every_stop.at, 2);
        assert_eq!(every_stop.item, Item::Kept(1));
        assert_eq!(every_stop.fail.inv, 1);
    }

    #[test]
    fn initial_property_runs_after_invariants_and_in_cfg_order() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Kept(0) ([10]) passes invariants, then InitP holds and InitQ (index 1) fails before
        // Kept(2) ([20]) is even reached.
        let stop =
            first_init_property_failure::<MockModel>(PrunedChecks::Unchecked, Candidates::Distinct)
                .expect("InitQ fails on kept[0]");
        assert_eq!(stop.at, 1);
        assert_eq!(stop.item, Item::Kept(0));
        assert_eq!(stop.fail, Live::Property(1));

        // On [10], live_init checks InitQ -> Violated(1); on [20], InitP errors -> Error(1).
        let mut bits = [0u64; 1];
        assert_eq!(eval_init_props::<MockModel>(&[10], &mut bits), InitPropCheck::Violated(1));
        assert_eq!(eval_init_props::<MockModel>(&[20], &mut bits), InitPropCheck::Error(1));

        // InitFailure::of enforces Found -> Invariant -> PropertyError / Property order.
        let f_inv = InitFailure::of::<MockModel>(0, || 1, |a| a == 0);
        assert_eq!(f_inv, Some(InitFailure::Invariant(1)));
        let f_prop = InitFailure::of::<MockModel>(0, || 0, |a| a == 0);
        assert_eq!(f_prop, Some(InitFailure::Property(1)));
    }

    #[test]
    fn invariant_scan_hook_supports_first_failure_and_all_until_fatal() {
        let _runtime = crate::rt::test_support::runtime_alone();
        assert_eq!(CheckMode::Continue.invariant_scan(true), InvariantScan::AllUntilFatal);
        assert_eq!(CheckMode::Continue.invariant_scan(false), InvariantScan::FirstFailure);

        let mut first_only = Vec::new();
        let fatal = scan_invariants::<MockModel>(&[20], InvariantScan::FirstFailure, |c, f| {
            first_only.push((c, f));
        });
        assert!(!fatal);
        assert_eq!(first_only, vec![(1, false)]);

        let mut all_nonfatal = Vec::new();
        let fatal = scan_invariants::<MockModel>(&[20], InvariantScan::AllUntilFatal, |c, f| {
            all_nonfatal.push((c, f));
        });
        assert!(!fatal);
        assert_eq!(all_nonfatal, vec![(1, false), (3, false)]);

        let mut until_fatal = Vec::new();
        let fatal = scan_invariants::<MockModel>(&[21], InvariantScan::AllUntilFatal, |c, f| {
            until_fatal.push((c, f));
        });
        assert!(fatal);
        assert_eq!(until_fatal, vec![(1, false), (2 | INV_EVAL, true)]);
    }

    #[test]
    fn pruned_checks_fold_into_a_safety_search_and_name_the_hosts_faults() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let (mut err, mut inv) = (0, 0);
        PrunedCheck::parse(2 | INV_EVAL).fold_safety(&mut err, &mut inv);
        assert_eq!((err, inv), (ERR_INVARIANT, 2 | INV_EVAL));
        // the lower invariant code is the first failure of the level
        PrunedCheck::parse(1).fold_safety(&mut err, &mut inv);
        assert_eq!((err, inv), (ERR_INVARIANT, 1));
        PrunedCheck::parse(PRUNED_TRUNC).fold_safety(&mut err, &mut inv);
        assert_eq!((err, inv), (ERR_INVARIANT | ERR_ENCODING, 1));
        // a PROPERTY conjunct is the liveness pass's, not the safety search's
        PrunedCheck::parse(PRUNED_PROP | 1).fold_safety(&mut err, &mut inv);
        assert_eq!((err, inv), (ERR_INVARIANT | ERR_ENCODING, 1));
        assert_eq!(PrunedCheck::parse(PRUNED_PROP | INV_EVAL | 1).to_safety(), None);
        assert_eq!(
            PrunedCheck::parse(PRUNED_TRUNC).to_safety(),
            Some(Safety { err: ERR_ENCODING, inv: 0 })
        );
        use warpspec_abi::{FaultCause, TrapReason};
        for (cause, fault) in [
            (FaultCause::EvalError, Fault::Eval),
            (FaultCause::AssertFalse, Fault::Assert),
            (FaultCause::ModuleError, Fault::Module),
            (FaultCause::UndefinedIdent, Fault::Undefined),
            (FaultCause::UnknownError, Fault::Unknown),
            (FaultCause::EncodingLimit, Fault::Overflow),
            (FaultCause::Trap(TrapReason::SetCharge), Fault::Trap(TrapReason::SetCharge)),
        ] {
            let code = cause.check_code(PRUNED_PROP | 1);
            let (fail, to) = ActionFail::pruned::<MockModel>(code).expect("a PROPERTY conjunct's failure");
            assert_eq!(fail, ActionFail::Error(0));
            assert!(matches!(to, StepTo::Pruned { error: Some(f), .. } if f == fault));
        }
    }

    #[test]
    fn ordered_step_enforces_overflow_vs_deadlock_and_pruned_vs_overflow() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // 1. State 101: Next raises Eval error with 0 successors -> Raised outranks Deadlock,
        //    and Next-stage failure decrements generated back to 0.
        let mut seen = FpSet::default();
        let mut step = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::safety_replay(true, true),
            [101],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[101], false, &mut step);
        step.finish_state(&[101], n, &from);
        assert!(matches!(step.stop, Some(OrderedStop::Safety(SafetyStop::Raised))));
        assert_eq!(step.gen_all, 0);

        // 2. State 100: 0 successors, no overflow -> Deadlock.
        let mut seen = FpSet::default();
        let mut step = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::safety_replay(true, true),
            [100],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        step.begin_state([100], 0);
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[100], false, &mut step);
        step.finish_state(&[100], n, &from);
        assert!(matches!(step.stop, Some(OrderedStop::Safety(SafetyStop::Deadlock))));

        // 3. State 102: pruned invariant (code 2) emitted BEFORE overflow -> Invariant(2) wins.
        let mut seen = FpSet::default();
        let mut step = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::safety_replay(true, true),
            [102],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        step.begin_state([102], 0);
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[102], false, &mut step);
        step.finish_state(&[102], n, &from);
        assert!(matches!(step.stop, Some(OrderedStop::Safety(SafetyStop::Invariant(2)))));
        assert_eq!(step.gen_all, 1);
    }

    #[test]
    fn ordered_step_checks_invariant_before_action_property_and_replays_eval_error() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // State 103 emits kept [20], which fails BOTH InvA and ActP -> InvA wins!
        let mut seen = FpSet::default();
        let mut step = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::tarjan_replay(true),
            [103],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[103], false, &mut step);
        step.finish_state(&[103], n, &from);
        assert!(matches!(step.stop, Some(OrderedStop::Safety(SafetyStop::Invariant(1)))));
        assert_eq!((step.added, step.unqueued), (1, 1));

        // State 104 emits kept [30], which passes invariants and fails ActQ (index 1).
        let mut seen = FpSet::default();
        let mut step = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::tarjan_replay(true),
            [104],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        step.begin_state([104], 7);
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[104], false, &mut step);
        step.finish_state(&[104], n, &from);
        assert!(matches!(
            step.stop,
            Some(OrderedStop::Action {
                fail: ActionFail::Violated(1),
                src_id: 7,
                to: StepTo::Kept([30]),
                fault: None,
            })
        ));
        assert_eq!((step.added, step.unqueued), (1, 1));

        // State 106 emits [21] (EvalError on InvB) then [31] (valid new state):
        // TLC's keepCallStack replay discovers [31] without incrementing gen_all!
        let mut seen = FpSet::default();
        let mut step = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::tarjan_replay(true),
            [106],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        step.begin_state([106], 0);
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[106], false, &mut step);
        step.finish_state(&[106], n, &from);
        assert!(matches!(
            step.stop,
            Some(OrderedStop::Safety(SafetyStop::Invariant(c))) if c == (2 | INV_EVAL)
        ));
        assert_eq!(step.gen_all, 1);
        assert_eq!(step.added, 2);
        assert_eq!(step.unqueued, 1);
        let totals = step.totals_at_stop(1, 4, 3, 2);
        assert_eq!(
            totals,
            LevelTotals {
                depth: 2,
                generated: 5,
                distinct: 5,
                queue: 3, // remaining(2) + added(2) - unqueued(1)
            }
        );

        // Coloring liveness replay must agree with Tarjan on keepCallStack replay totals.
        let mut seen = FpSet::default();
        let mut coloring = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::coloring_replay(true, PrunedChecks::Checked),
            [106],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        coloring.begin_state([106], 0);
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[106], false, &mut coloring);
        coloring.finish_state(&[106], n, &from);
        assert!(matches!(
            coloring.stop,
            Some(OrderedStop::Safety(SafetyStop::Invariant(c))) if c == (2 | INV_EVAL)
        ));
        assert_eq!(
            (coloring.gen_all, coloring.added, coloring.unqueued),
            (step.gen_all, step.added, step.unqueued)
        );
        assert_eq!(coloring.totals_at_stop(1, 4, 3, 2), totals);
    }

    #[test]
    fn deadlock_and_overflow_precedence_helpers() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Exhaustive / DFID: overflow outranks deadlock; all-pruned (n > 0) is NOT deadlock.
        assert!(deadlock_on_expansion(0, true, false));
        assert!(!deadlock_on_expansion(0, true, true));
        assert!(!deadlock_on_expansion(0, false, false));
        assert!(!deadlock_on_expansion(1, true, false));

        // Simulator: all-pruned (n > 0, kept_empty = true) IS deadlock after all events pass.
        assert!(deadlock_on_simulation(1, true, true));
        assert!(deadlock_on_simulation(0, true, true));
        assert!(!deadlock_on_simulation(1, false, true));
        assert!(!deadlock_on_simulation(1, true, false));

        // Next failure does not count as generated; CONSTRAINT/ACTION_CONSTRAINT failure does.
        assert_eq!(overflow_generated_at(5, false), 4);
        assert_eq!(overflow_generated_at(5, true), 5);
        assert!(crate::generated::Stage::of_code(FAULT_CONSTRAINT).is_pruning());
        assert!(crate::generated::Stage::of_code(FAULT_ACTION_CONSTRAINT).is_pruning());

        // Unordered level precedence: Deadlock > Invariant > Overflow.
        assert_eq!(
            rank_safety_cause::<MockModel>(ERR_DEADLOCK | ERR_INVARIANT | ERR_ENCODING, 1).unwrap(),
            Some(Cause::Deadlock)
        );
        assert_eq!(
            rank_safety_cause::<MockModel>(ERR_INVARIANT | ERR_ENCODING, 2).unwrap(),
            Some(Cause::Invariant {
                code: 2,
                failure: InvFailure::Violated("InvB")
            })
        );
        assert_eq!(
            rank_safety_cause::<MockModel>(ERR_ENCODING, 0).unwrap(),
            Some(Cause::Overflow)
        );
    }

    struct MockInitStop<const KIND: u8>;

    impl<const KIND: u8> Spec for MockInitStop<KIND> {
        const W: usize = 1;
        type St = [u64; 1];

        fn meta() -> &'static SpecMeta {
            const fn make(init_error: Option<InitStop>) -> SpecMeta {
                SpecMeta {
                    name: "mock_init_stop",
                    code: ModelCode::Generated(b"mock_init_stop"),
                    check_deadlock: true,
                    symmetry: false,
                    init_generated: 2,
                    init_error,
                    view: false,
                    invariant_names: &["InvA"],
                    inv_one_code: true,
                    dense_key_bits: 0,
                    var_names: &["x"],
                    slot_names: &[],
                tlc_action_ids: &[],
                    init_pruned: &[],
                    init_replay: InitReplay::Indexed(&[]),
                    pruned_checks: false,
                    live: LiveMeta {
                        on: false,
                        state_atoms: 0,
                        step_atoms: 0,
                        atom_names: &[],
                        fair: &[],
                        init: &[],
                        action: &[],
                        checks: &[],
                        tableau: None,
                        solutions: &[],
                        safety_sinks: &[],
                    },
                    intern: None,
                    runtime: None,
                    labels_each_copy: true,
                }
            }
            static META_EVAL: SpecMeta = make(Some(InitStop::Eval("Evaluating Init failed: div0")));
            static META_CONSTRAINT: SpecMeta =
                make(Some(InitStop::Constraint("Evaluating Init failed: constraint")));
            static META_VIEW: SpecMeta = make(Some(InitStop::View));
            match KIND {
                0 => &META_EVAL,
                1 => &META_CONSTRAINT,
                _ => &META_VIEW,
            }
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 1]; 1] = [[1]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(_: &Self::St, _: bool, _: &mut K) -> u32 {
            0
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            s[0] + 1
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            s[0] + 1
        }

        type Fp = u64;

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(_: &Self::St, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}
        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    #[test]
    fn init_stop_precedence_distinguishes_eval_constraint_and_view() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Pre-walk check (DFID / simulator): only Eval stops before checking earlier Init states;
        // Constraint and View errors wait until after earlier Init states are checked.
        assert!(check_pre_init_eval::<MockInitStop<0>>().is_err());
        assert!(check_pre_init_eval::<MockInitStop<1>>().is_ok());
        assert!(check_pre_init_eval::<MockInitStop<2>>().is_ok());

        // Post-walk check (BFS / DFID / simulator): all three stop with TLC's Init cutoff.
        for err in [
            check_post_init_stop::<MockInitStop<0>>().unwrap_err(),
            check_post_init_stop::<MockInitStop<1>>().unwrap_err(),
            check_post_init_stop::<MockInitStop<2>>().unwrap_err(),
        ] {
            let init_err = err.downcast_ref::<InitError>().expect("InitError");
            assert_eq!(init_err.cutoff, Cutoff { generated: 2, distinct: 1 });
        }
    }

    /// The claim search over ordered builds a test scripts: x = 0 is the one initial state,
    /// and `ordered_builds` reports the scripted builds from it, none from any other state
    mod ordered_claims {
        use super::*;
        use crate::generated::{BuildOutcome, OrderedBuild, OrderedWalk};
        use warpspec_abi::check_order::Fate;
        use std::cell::RefCell;
        use warpspec_abi::wire::claim::{
            Admission, BfsExit, Candidate, Check, ConstraintKind, Emission, EngineStop, ExpansionFault, Fault as ClaimFault,
            Occurrence, Predicate, Request, Search, SearchExit, Stop, SuccessorCheck,
        };
        use warpspec_abi::{FAULT_ACTION_CONSTRAINT, FAULT_ASSERT, FAULT_EVAL, FAULT_MODULE, FAULT_OVERFLOW};

        /// How the scripted walk's returned count relates to the builds it reported
        #[derive(Clone, Copy)]
        enum Count {
            Exact,
            Saturated,
            OneShort,
            Missing,
        }

        struct Script {
            builds: Vec<(u32, u32, BuildOutcome, u64)>,
            count: Count,
            malformed: bool,
        }

        thread_local! {
            static SCRIPT: RefCell<Script> = const { RefCell::new(Script { builds: Vec::new(), count: Count::Exact, malformed: false }) };
        }

        struct Scripted<const DENSE: bool = false, const PRUNED: bool = true>;

        impl<const DENSE: bool, const PRUNED: bool> Spec for Scripted<DENSE, PRUNED> {
            const W: usize = 1;
            type St = [u64; 1];

            fn meta() -> &'static SpecMeta {
                const META: SpecMeta = SpecMeta {
                    name: "scripted",
                    code: ModelCode::Generated(b"scripted"),
                    check_deadlock: true,
                    symmetry: false,
                    init_generated: 1,
                    init_error: None,
                    view: false,
                    invariant_names: &["Inv"],
                    inv_one_code: false,
                    dense_key_bits: 0,
                    var_names: &["x"],
                    slot_names: &["A", "B", "Hidden"],
                    // slot 2 names no TLC action
                    tlc_action_ids: &[0, 1, warpspec_abi::NO_SLOT],
                    init_pruned: &[],
                    init_replay: InitReplay::Indexed(&[0]),
                    pruned_checks: true,
                    live: LiveMeta {
                        on: false,
                        state_atoms: 0,
                        step_atoms: 0,
                        atom_names: &[],
                        fair: &[],
                        init: &[],
                        action: &[],
                        checks: &[],
                        tableau: None,
                        solutions: &[],
                        safety_sinks: &[],
                    },
                    intern: None,
                    runtime: None,
                    labels_each_copy: true,
                };
                static DENSE_META: SpecMeta = SpecMeta { dense_key_bits: 8, ..META };
                static UNPRUNED_META: SpecMeta = SpecMeta { pruned_checks: false, ..META };
                static DENSE_UNPRUNED_META: SpecMeta =
                    SpecMeta { dense_key_bits: 8, pruned_checks: false, ..META };
                match (DENSE, PRUNED) {
                    (false, true) => &META,
                    (true, true) => &DENSE_META,
                    (false, false) => &UNPRUNED_META,
                    (true, false) => &DENSE_UNPRUNED_META,
                }
            }

            fn init() -> &'static [Self::St] {
                static INIT: [[u64; 1]; 1] = [[0]];
                &INIT
            }

            fn load(w: &[u64]) -> Self::St {
                [w[0]]
            }

            fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, k: &mut K) -> u32 {
                // only the first state has successors, and the search walks those in order
                if s[0] == 0 {
                    k.overflow();
                }
                0
            }

            // x = 9 violates Inv, whose value at x = 8 leaves its encoding
            fn invariants_hold(s: &Self::St) -> u32 {
                match s[0] {
                    9 => 1,
                    8 => 1 | INV_OVF,
                    _ => 0,
                }
            }

            fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
                let c = Self::invariants_hold(s);
                if c != 0 {
                    f(c);
                }
            }

            fn fingerprint(s: &Self::St) -> u64 {
                if DENSE { warpspec_store::dense::DenseKey::fingerprint(s[0] & 255) } else { s[0] + 1 }
            }

            fn fingerprint_hi(s: &Self::St) -> u64 {
                s[0] + 1
            }

            type Fp = u64;

            fn fp(s: &Self::St) -> u64 {
                Self::fingerprint(s)
            }

            fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
                Some(v.run())
            }

            fn slot_of(fp: u64, cap: u64) -> u64 {
                fp % cap
            }

            fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }

            fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }

            fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
                0
            }

            fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
                None
            }

            fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
                0
            }

            fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
                0
            }

            fn decode_var(_: &Self::St, _: usize) -> Result<crate::trace::Val> {
                unreachable!()
            }

            fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }

            fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

            fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
                if s[0] != 0 {
                    return OrderedWalk::Walked(0);
                }
                SCRIPT.with_borrow(|script| {
                    if script.malformed {
                        return OrderedWalk::Malformed;
                    }
                    let mut n = 0u32;
                    let mut cursors = std::collections::HashMap::<u32, u64>::new();
                    for &(slot, copies, outcome, word) in &script.builds {
                        n = n.saturating_add(copies);
                        let at = cursors.entry(slot).or_default();
                        let (cursor, state) = ([*at], [word]);
                        *at += 1;
                        if visit(OrderedBuild { slot, copies, cursor: &cursor, outcome, state: &state }) {
                            break;
                        }
                    }
                    OrderedWalk::Walked(match script.count {
                        Count::Exact => n,
                        Count::Saturated => u32::MAX,
                        Count::OneShort => n - 1,
                        Count::Missing => return OrderedWalk::Missing,
                    })
                })
            }

            fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

            fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
                unreachable!()
            }

            fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
                unreachable!()
            }

            fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }

            fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }

            fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
                None
            }

            fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
                unreachable!()
            }
        }

        /// The claim search's exit over `builds` from x = 0, its count as `count` says
        fn settle_for<P: Spec>(builds: Vec<(u32, u32, BuildOutcome, u64)>, count: Count, search: Search, deadlock: bool) -> SearchExit {
            SCRIPT.with_borrow_mut(|s| *s = Script { builds, count, malformed: false });
            let request = Request {
                startup: warpspec_abi::wire::claim::StartupId::fresh(),
                execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
                encoding: warpspec_abi::wire::claim::Encoding::Scalar,
                model: "scripted".to_owned().try_into().unwrap(),
                words: 1.try_into().unwrap(),
                deadlock,
                liveness: false,
                seen_states: false,
                search,
            };
            let storage = crate::Storage::default().resolve().unwrap();
            search::run::<P>(&mut Discoveries::new(&storage).unwrap(), &request, &storage).unwrap()
        }

        fn settle_with(builds: Vec<(u32, u32, BuildOutcome, u64)>, count: Count, search: Search, deadlock: bool) -> SearchExit {
            settle_for::<Scripted>(builds, count, search, deadlock)
        }

        fn settle(builds: Vec<(u32, u32, BuildOutcome, u64)>) -> SearchExit {
            settle_with(builds, Count::Exact, Search::Bfs, false)
        }

        fn damage(exit: &SearchExit) -> &str {
            match exit {
                SearchExit::Stopped(EngineStop { reason: Stop::Internal { message }, .. }) => message.as_str(),
                other => panic!("{other:?}"),
            }
        }

        fn refusal(exit: &SearchExit) -> &str {
            match exit {
                SearchExit::Stopped(EngineStop { reason: Stop::Refusal { reason, .. }, .. }) => reason.as_str(),
                other => panic!("{other:?}"),
            }
        }

        fn encoding(exit: &SearchExit) -> u64 {
            match exit {
                SearchExit::Stopped(EngineStop { reason: Stop::Encoding { site, .. }, .. }) => site.get(),
                SearchExit::Stopped(EngineStop { reason: Stop::Fork { .. }, .. }) => warpspec_abi::FORK_SITE,
                other => panic!("{other:?}"),
            }
        }

        fn expansion(exit: &SearchExit) -> &warpspec_abi::wire::claim::ExpansionStop {
            match exit {
                SearchExit::Bfs(BfsExit::ExpansionStop(e)) => e,
                other => panic!("{other:?}"),
            }
        }

        fn at(slot: u32, n: u64) -> Occurrence {
            Occurrence { action: slot, emission: n, slot, cursor: vec![n], copy: 0 }
        }

        const KEPT: BuildOutcome = BuildOutcome::Kept;

        #[test]
        fn conform_counts_copies_without_repeating_edges() {
            use crate::conform::{Match, MatchOptions, observe::RawLog, test_support::expansion};
            use crate::generated::WithModel;
            use warpspec_abi::MULT_MAX;

            SCRIPT.with_borrow_mut(|s| *s = Script {
                builds: vec![(0, MULT_MAX, KEPT, 1)], count: Count::Exact, malformed: false,
            });
            assert_eq!(expansion::<Scripted>().unwrap(), (MULT_MAX, vec![(0, [1])]));
            let log = RawLog::parse("[{},{}]").unwrap();
            let options = MatchOptions { hidden: 0, no_stutter: true, no_invariants: false, max_frontier: 1, nearest: 1, behavior: false };
            let report = Match { log: &log, options: &options, skip_liveness: false }.run::<Scripted>().unwrap();
            let answer = &report["conform"];
            assert_eq!(answer["verdict"], "conforms");
            assert_eq!(answer["explored"], MULT_MAX);
            assert_eq!(answer["matched"], 2);
            assert_eq!(answer["frontier"], 1);
        }

        #[test]
        fn conform_refuses_unfinished_walks() {
            use crate::conform::test_support::expansion;
            use warpspec_abi::{FAULT_OVERFLOW, MULT_MAX};

            for (copies, outcome, count, malformed) in [
                (1, KEPT, Count::Exact, true),
                (1, KEPT, Count::Saturated, false),
                (1, KEPT, Count::OneShort, false),
                (0, KEPT, Count::Exact, false),
                (MULT_MAX + 1, KEPT, Count::Exact, false),
                (1, BuildOutcome::Fork, Count::Exact, false),
                (1, BuildOutcome::Failed { fault: FAULT_OVERFLOW, site: 0 }, Count::Exact, false),
                (1, BuildOutcome::Pruned { code: u32::MAX }, Count::Exact, false),
            ] {
                SCRIPT.with_borrow_mut(|s| *s = Script { builds: vec![(0, copies, outcome, 1)], count, malformed });
                assert!(expansion::<Scripted>().is_err(), "{copies} {outcome:?}");
            }
        }

        /// No behavior a log follows passes through a pruned successor, so matching goes past one
        /// its slot cut short or whose check raised, whether or not it checks anything itself
        #[test]
        fn conform_passes_over_the_checks_of_pruned_successors() {
            use crate::conform::{Match, MatchOptions, observe::RawLog, reply};
            use crate::generated::WithModel;
            use warpspec_abi::{INV_EVAL_ERROR, PRUNED_TRUNCATED};

            let log = RawLog::parse("[{},{}]").unwrap();
            for (code, no_invariants) in [
                (PRUNED_TRUNCATED, true),
                (PRUNED_TRUNCATED, false),
                (INV_EVAL_ERROR | 1, true),
                (INV_EVAL_ERROR | 1, false),
            ] {
                SCRIPT.with_borrow_mut(|s| *s = Script {
                    builds: vec![(0, 1, BuildOutcome::Pruned { code }, 2), (0, 1, KEPT, 1)],
                    count: Count::Exact,
                    malformed: false,
                });
                let options = MatchOptions { hidden: 0, no_stutter: true, no_invariants, max_frontier: 1, nearest: 1, behavior: false };
                let report = reply(Match { log: &log, options: &options, skip_liveness: false }.run::<Scripted>()).unwrap();
                assert_eq!(report["status"], "ok", "{report}");
                let answer = &report["conform"];
                assert_eq!(answer["verdict"], "conforms");
                assert_eq!(answer["explored"], 2);
                assert_eq!(answer["matched"], 2);
                assert_eq!(answer["frontier"], 1);
            }
        }

        /// A successor Next raises on leaves the others, which can show that a log conforms. A
        /// mismatch might only be the missing step, so it is no answer
        #[test]
        fn conform_answers_past_a_raised_successor_only_where_the_log_conforms() {
            use crate::conform::{Match, MatchOptions, observe::RawLog, reply};
            use crate::generated::WithModel;

            let log = RawLog::parse("[{},{}]").unwrap();
            let raised = BuildOutcome::Failed { fault: FAULT_EVAL, site: 0 };
            for (builds, conforms) in [
                (vec![(0, 1, raised, 2), (0, 1, KEPT, 1)], true),
                (vec![(0, 1, KEPT, 1), (0, 1, raised, 2)], true),
                (vec![(0, 1, raised, 2)], false),
            ] {
                SCRIPT.with_borrow_mut(|s| *s = Script { builds, count: Count::Exact, malformed: false });
                let options = MatchOptions { hidden: 0, no_stutter: true, no_invariants: false, max_frontier: 1, nearest: 1, behavior: false };
                let report = reply(Match { log: &log, options: &options, skip_liveness: false }.run::<Scripted>()).unwrap();
                if conforms {
                    assert_eq!(report["status"], "ok", "{report}");
                    let answer = &report["conform"];
                    assert_eq!(answer["verdict"], "conforms");
                    assert_eq!(answer["explored"], 1);
                    assert!(answer["notes"][0].as_str().unwrap().contains("the log conforms without"), "{report}");
                } else {
                    assert_eq!(report["status"], "incomplete", "{report}");
                    assert!(report.get("conform").is_none(), "{report}");
                }
            }
        }

        #[test]
        fn intermediates_count_without_advancing_the_action_cursor() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let mid = (0, 2, BuildOutcome::Intermediate, 9);
            let exit = settle_with(vec![mid], Count::Exact, Search::Bfs, true);
            let SearchExit::Bfs(BfsExit::Finished { totals, roots: 1 }) = exit else { panic!("{exit:?}") };
            assert_eq!((totals.generated, totals.distinct), (3, 1));
            let exit = settle(vec![mid, (0, 1, KEPT, 9)]);
            let row = &expansion(&exit).path.last;
            assert_eq!(row.intermediates, 2);
            assert_eq!(row.emissions.len(), 1);
            assert_eq!(row.emissions[0].occurrence.emission, 0);
        }

        #[test]
        fn replay_coordinates_count_each_tlc_action_and_every_copy() {
            let _runtime = crate::rt::test_support::runtime_alone();
            // A twice (the second build with 2 copies), B once: TLC actions 0, 0, 0, 1
            let exit = settle_with(vec![(0, 1, KEPT, 1), (0, 2, KEPT, 2), (1, 1, KEPT, 9)], Count::Exact, Search::Bfs, false);
            let e = expansion(&exit);
            let row: Vec<_> = e.path.last.emissions.iter().map(|e| (e.occurrence.clone(), e.candidate.admission.clone())).collect();
            assert_eq!(
                row,
                [
                    (at(0, 0), Admission::New),
                    (at(0, 1), Admission::New),
                    (Occurrence { emission: 2, copy: 1, ..at(0, 1) }, Admission::Visited),
                    (at(1, 0), Admission::New),
                ]
            );
            assert!(matches!(&e.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, fate: Fate::Kept, .. }) if which.name.as_str() == "Inv"));
            // actions out of order, or a slot naming none, cannot be replayed
            assert_eq!(damage(&settle(vec![(1, 1, KEPT, 1), (0, 1, KEPT, 2)])), search::row::ACTIONS_OUT_OF_ORDER);
            assert_eq!(damage(&settle(vec![(2, 1, KEPT, 1)])), "missing TLC action evidence");
            assert_eq!(damage(&settle(vec![(3, 1, KEPT, 1)])), "missing TLC action evidence");
        }

        fn indexed_claim(storage: &crate::ResolvedStorage, word: u64) -> SearchExit {
            SCRIPT.with_borrow_mut(|s| *s = Script {
                builds: vec![(0, 2, KEPT, word), (1, 1, KEPT, 9)], count: Count::Exact, malformed: false,
            });
            let request = Request {
                startup: warpspec_abi::wire::claim::StartupId::fresh(),
                execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
                encoding: warpspec_abi::wire::claim::Encoding::Scalar,
                model: "scripted".to_owned().try_into().unwrap(),
                words: 1.try_into().unwrap(),
                deadlock: false,
                liveness: false,
                seen_states: false,
                search: Search::Bfs,
            };
            search::run::<Scripted<true>>(&mut Discoveries::new(storage).unwrap(), &request, storage).unwrap()
        }

        #[test]
        fn bitmap_returns_the_original_discovery() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let exit = indexed_claim(&crate::Storage::default().resolve().unwrap(), 255);
            let row = &expansion(&exit).path.last;
            assert_eq!(row.emissions[0].candidate.admission, Admission::New);
            assert_eq!(row.emissions[1].candidate.admission, Admission::Visited);
            assert_eq!(row.emissions[2].candidate.state, [9]);
        }

        #[test]
        fn wide_claims_keep_colliding_low_words_after_the_index_moves_to_disk() {
            let _runtime = crate::rt::test_support::runtime_alone();
            use crate::{Memory, Storage, StorageTable};
            let dir = std::env::temp_dir().join(format!("warpspec-wide-{}", std::process::id()));
            // x = 256 has the same low hash as the root but a different high word
            for memory in [Memory::Automatic, Memory::Spill { dir: dir.clone(), ram: Some(32) }] {
                let storage = Storage { table: StorageTable::Wide, memory, ..Default::default() }.resolve().unwrap();
                let exit = indexed_claim(&storage, 256);
                let row = &expansion(&exit).path.last;
                assert_eq!(row.emissions[0].candidate.admission, Admission::New);
                assert_eq!(row.emissions[1].candidate.admission, Admission::Visited);
                assert_eq!(row.emissions[2].candidate.state, [9]);
            }
            assert_eq!(dir.read_dir().unwrap().count(), 0);
            std::fs::remove_dir(dir).unwrap();
        }

        #[test]
        fn a_pass_counts_pruned_successors_as_generated() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let exit = settle(vec![(0, 1, KEPT, 1), (0, 2, BuildOutcome::Pruned { code: 0 }, 5)]);
            let SearchExit::Bfs(BfsExit::Finished { totals, roots: 1 }) = exit else { panic!("{exit:?}") };
            assert_eq!((totals.initial, totals.generated, totals.distinct, totals.queue), (1, 4, 2, 0));
        }

        #[test]
        fn a_pruned_failure_settles_by_its_code() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let pruned = |code| settle(vec![(0, 1, KEPT, 1), (1, 1, BuildOutcome::Pruned { code }, 5)]);
            let exit = pruned(1);
            let e = expansion(&exit);
            assert!(matches!(&e.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, fate: Fate::Pruned, .. }) if which.index == 0));
            assert_eq!(
                e.path.last.emissions[1],
                Emission { occurrence: at(1, 0), candidate: Candidate { state: vec![5], admission: Admission::Pruned } }
            );
            assert_eq!(encoding(&pruned(PRUNED_TRUNC)), warpspec_abi::TRUNCATED_SITE);
            // an invariant past the encoding ends the search at the pruned successor, with its path
            let exit = pruned(1 | INV_OVF);
            let e = expansion(&exit);
            assert_eq!(
                e.failure,
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    which: Check { index: 0, name: "Inv".to_owned().try_into().unwrap() },
                    fate: Fate::Pruned,
                    predicate: Predicate::EncodingOverflow { reason: None },
                })
            );
            let exit = pruned(1 | INV_OVF | warpspec_abi::TrapReason::Capacity.to_inv_bits());
            let e = expansion(&exit);
            assert_eq!(
                e.failure,
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    which: Check { index: 0, name: "Inv".to_owned().try_into().unwrap() },
                    fate: Fate::Pruned,
                    predicate: Predicate::EncodingOverflow {
                        reason: Some(warpspec_abi::TrapReason::Capacity),
                    },
                })
            );
            assert_eq!(e.path.last.emissions[1].candidate, Candidate { state: vec![5], admission: Admission::Pruned });
            // the code of a raised invariant keeps no class, which the claim says
            for (search, mode) in [(Search::Bfs, CheckMode::Bfs), (Search::Continue, CheckMode::Continue)] {
                let exit = settle_with(
                    vec![(0, 1, KEPT, 1), (1, 1, BuildOutcome::Pruned { code: 1 | INV_EVAL }, 5)],
                    Count::Exact,
                    search,
                    false,
                );
                let failure = match (&exit, mode) {
                    (SearchExit::Continue(warpspec_abi::wire::claim::ContinueExit::Interrupted { earlier, terminal }), CheckMode::Continue) => {
                        assert!(earlier.is_empty());
                        let warpspec_abi::wire::claim::FatalEvent::Expansion(e) = &**terminal else { panic!("{exit:?}") };
                        &e.failure
                    }
                    _ => &expansion(&exit).failure,
                };
                assert_eq!(
                    *failure,
                    ExpansionFault::Check(SuccessorCheck::Unclassified {
                        which: Check { index: 0, name: "Inv".to_owned().try_into().unwrap() },
                        fate: Fate::Pruned,
                        later: vec![],
                    })
                );
            }
            // the search asks for no PROPERTY, so one that a pruned step fails stops nothing
            assert!(matches!(pruned(PRUNED_PROP | 1), SearchExit::Bfs(BfsExit::Finished { .. })));
            assert_eq!(damage(&pruned(PRUNED_PROP)), "invalid pruned check code");
            assert_eq!(damage(&pruned(2)), "missing invariant");
            // a pruned successor reports its first violation for every copy
            let exit = settle_with(vec![(1, 2, BuildOutcome::Pruned { code: 1 }, 5)], Count::Exact, Search::Continue, false);
            use warpspec_abi::wire::claim::{ContinueExit, Event};
            let SearchExit::Continue(ContinueExit::Finished { violations, .. }) = exit else { panic!("{exit:?}") };
            assert!(matches!(violations.as_slice(), [
                Event::Successor { row: 0, emission: 0, .. },
                Event::Successor { row: 0, emission: 1, .. }
            ]));
        }

        /// An invariant whose value leaves its encoding is no violation a continued search can
        /// list and go on from: the search stops there with no answer, whether TLC keeps the
        /// successor or prunes it and whatever violations came before
        #[test]
        fn a_continued_search_stops_where_an_invariant_leaves_its_encoding() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let continued = |overflow| settle_with(vec![(0, 1, KEPT, 9), overflow], Count::Exact, Search::Continue, false);
            assert_eq!(
                refusal(&continued((0, 1, BuildOutcome::Pruned { code: 1 | INV_OVF }, 5))),
                "missing continued pruned invariant evidence"
            );
            assert_eq!(refusal(&continued((0, 1, KEPT, 8))), "missing successor invariant evidence");
            // without the overflow the same search ends with the violation alone
            use warpspec_abi::wire::claim::ContinueExit;
            let SearchExit::Continue(ContinueExit::Finished { violations, .. }) = continued((0, 1, KEPT, 1)) else {
                panic!("the search finishes")
            };
            assert_eq!(violations.len(), 1);
        }

        #[test]
        fn a_failed_build_settles_as_the_gpu_records_do() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let failed = |fault, site| settle(vec![(0, 1, KEPT, 1), (0, 1, BuildOutcome::Failed { fault, site }, 0)]);
            // an error Next raises, at the occurrence after the kept one
            for site in [0, 3, warpspec_abi::COMPOSED_SITE] {
                let exit = failed(FAULT_EVAL | FAULT_MODULE, site);
                let e = expansion(&exit);
                assert_eq!(e.failure, ExpansionFault::Next { occurrence: at(0, 1), fault: ClaimFault { site, raised: RaisedKind::Module } });
                assert_eq!(e.path.last.emissions.len(), 1);
            }
            let exit = failed(FAULT_ASSERT, 0);
            assert!(matches!(expansion(&exit).failure, ExpansionFault::Next { fault: ClaimFault { raised: RaisedKind::Assert, .. }, .. }));
            // encoding limits name a site table entry or none
            assert_eq!(encoding(&failed(FAULT_OVERFLOW, 4)), 4);
            assert_eq!(encoding(&failed(FAULT_OVERFLOW, warpspec_abi::NO_SITE)), warpspec_abi::NO_SITE);
            for site in [0, warpspec_abi::COMPOSED_SITE, warpspec_abi::GENERATED_SITE, warpspec_abi::FORK_SITE, warpspec_abi::TRUNCATED_SITE] {
                assert_eq!(damage(&failed(FAULT_OVERFLOW, site)), "invalid encoding limit site");
            }
            // a state TLC counted and failed to fingerprint, which no emission lists
            let site = warpspec_abi::GENERATED_SITE;
            let exit = failed(FAULT_EVAL, site);
            let e = expansion(&exit);
            let fault = ClaimFault { site, raised: RaisedKind::Core };
            assert_eq!(e.failure, ExpansionFault::Fingerprint { occurrence: at(0, 1), fault });
            assert_eq!(e.path.last.emissions.len(), 1);
            for site in [warpspec_abi::NO_SITE, warpspec_abi::FORK_SITE, warpspec_abi::TRUNCATED_SITE] {
                assert_eq!(damage(&failed(FAULT_EVAL, site)), "invalid raised fault site");
            }
            assert_eq!(refusal(&failed(FAULT_EVAL, warpspec_abi::INCOMPLETE_SITE)), "missing unassigned successor evidence");
            assert_eq!(refusal(&failed(FAULT_OVERFLOW, warpspec_abi::INCOMPLETE_SITE)), "missing unassigned successor evidence");
            // a constraint raises on a successor TLC counted, which no emission lists
            for (stage, constraint) in [(FAULT_CONSTRAINT, ConstraintKind::State), (FAULT_ACTION_CONSTRAINT, ConstraintKind::Action)] {
                for site in [0, 3, warpspec_abi::GENERATED_SITE] {
                    let exit = failed(FAULT_ASSERT | stage, site);
                    let e = expansion(&exit);
                    let fault = ClaimFault { site, raised: RaisedKind::Assert };
                    assert_eq!(e.failure, ExpansionFault::Constraint { occurrence: at(0, 1), constraint, fault });
                    assert_eq!(e.path.last.emissions.len(), 1);
                }
                assert_eq!(encoding(&failed(FAULT_OVERFLOW | stage, 4)), 4);
                assert_eq!(damage(&failed(FAULT_EVAL | stage, warpspec_abi::NO_SITE)), "invalid raised fault site");
            }
            assert_eq!(damage(&failed(0, 0)), "unknown build fault");
            assert_eq!(damage(&failed(1 << 20, 0)), "unknown build fault");
            assert_eq!(refusal(&failed(FAULT_EVAL | warpspec_abi::FAULT_UNKNOWN, 0)), "missing raised fault evidence");
        }

        #[test]
        fn a_fork_is_an_encoding_limit_and_a_fault_is_no_deadlock() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let exit = settle(vec![(0, 1, KEPT, 1), (1, 1, BuildOutcome::Fork, 0)]);
            assert_eq!(encoding(&exit), warpspec_abi::FORK_SITE);
            let SearchExit::Stopped(EngineStop { progress, .. }) = &exit else { panic!() };
            assert_eq!(
                *progress,
                warpspec_abi::search_counts::Progress::WorkerStop(warpspec_abi::search_counts::WorkerStop { initial: 1, generated: 2, distinct: 2, queue: 1, diameter: 2 })
            );
            // an error in Next on a state with no other build outranks its deadlock
            let exit = settle_with(vec![(0, 1, BuildOutcome::Failed { fault: FAULT_EVAL, site: 0 }, 0)], Count::Exact, Search::Bfs, true);
            assert!(matches!(expansion(&exit).failure, ExpansionFault::Next { .. }));
            let exit = settle_with(vec![], Count::Exact, Search::Bfs, true);
            assert_eq!(expansion(&exit).failure, ExpansionFault::Deadlock);
        }

        #[test]
        fn a_wide_fork_violating_an_invariant_reports_the_violation() {
            let _runtime = crate::rt::test_support::runtime_alone();
            type Unpruned = Scripted<false, false>;
            // copy 0 of a wide fork violating Inv (`x = 9`) stops BFS with the violation
            let exit = settle_for::<Unpruned>(vec![(0, 1, BuildOutcome::Fork, 9)], Count::Exact, Search::Bfs, false);
            let e = expansion(&exit);
            assert_eq!(
                e.failure,
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    which: Check { index: 0, name: "Inv".to_owned().try_into().unwrap() },
                    fate: Fate::Kept,
                    predicate: Predicate::Violated {},
                })
            );
            assert_eq!(
                e.path.last.emissions,
                vec![Emission {
                    occurrence: at(0, 0),
                    candidate: Candidate { state: vec![9], admission: Admission::New },
                }]
            );
            // a wide fork after a kept successor preserves the earlier emission and occurrence index
            let exit = settle_for::<Unpruned>(
                vec![(0, 1, KEPT, 1), (1, 1, BuildOutcome::Fork, 9)],
                Count::Exact,
                Search::Bfs,
                false,
            );
            let e = expansion(&exit);
            assert!(matches!(
                e.failure,
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    fate: Fate::Kept,
                    predicate: Predicate::Violated {},
                    ..
                })
            ));
            assert_eq!(e.path.last.emissions.len(), 2);
            assert_eq!(e.path.last.emissions[1].occurrence, at(1, 0));
            assert_eq!(
                e.path.last.emissions[1].candidate,
                Candidate { state: vec![9], admission: Admission::New }
            );
            // a wide fork whose copy 0 passes invariants stops at FORK_SITE without mutating counts
            let exit = settle_for::<Unpruned>(vec![(0, 1, BuildOutcome::Fork, 1)], Count::Exact, Search::Bfs, false);
            assert_eq!(encoding(&exit), warpspec_abi::FORK_SITE);
            let SearchExit::Stopped(EngineStop { progress, .. }) = &exit else { panic!() };
            assert_eq!(
                *progress,
                warpspec_abi::search_counts::Progress::WorkerStop(warpspec_abi::search_counts::WorkerStop {
                    initial: 1,
                    generated: 1,
                    distinct: 1,
                    queue: 0,
                    diameter: 1,
                })
            );
            // continued search cannot stop on copy 0 or count past MULT_MAX
            let exit =
                settle_for::<Unpruned>(vec![(0, 1, BuildOutcome::Fork, 9)], Count::Exact, Search::Continue, false);
            assert_eq!(encoding(&exit), warpspec_abi::FORK_SITE);
            // when constraints may prune states, Fork does not distinguish kept from pruned
            let exit = settle(vec![(0, 1, BuildOutcome::Fork, 9)]);
            assert_eq!(encoding(&exit), warpspec_abi::FORK_SITE);
        }

        #[test]
        fn damaged_walks_are_internal_faults() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let builds = || vec![(0, 1, KEPT, 1), (0, 1, KEPT, 2)];
            assert!(matches!(settle_with(builds(), Count::Exact, Search::Bfs, false), SearchExit::Bfs(BfsExit::Finished { .. })));
            for count in [Count::Saturated, Count::OneShort, Count::Missing] {
                assert_eq!(damage(&settle_with(builds(), count, Search::Bfs, false)), "missing original build evidence");
            }
            SCRIPT.with_borrow_mut(|s| s.malformed = true);
            let request = Request {
                startup: warpspec_abi::wire::claim::StartupId::fresh(),
                execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
                encoding: warpspec_abi::wire::claim::Encoding::Scalar,
                model: "scripted".to_owned().try_into().unwrap(),
                words: 1.try_into().unwrap(),
                deadlock: false,
                liveness: false,
                seen_states: false,
                search: Search::Bfs,
            };
            let storage = crate::Storage::default().resolve().unwrap();
            let exit = search::run::<Scripted>(&mut Discoveries::new(&storage).unwrap(), &request, &storage).unwrap();
            assert_eq!(damage(&exit), "malformed original build evidence");
        }

        #[test]
        fn typed_trap_reasons_preserve_stop_class_and_reason() {
            use warpspec_abi::{FaultKind, TrapClass, TrapReason};

            let _runtime = crate::rt::test_support::runtime_alone();
            let bare = settle(vec![(
                0,
                1,
                BuildOutcome::Failed {
                    fault: FaultKind::EncodingLimit.to_code(),
                    site: warpspec_abi::NO_SITE,
                },
                0,
            )]);
            assert!(matches!(
                bare,
                SearchExit::Stopped(EngineStop {
                    reason: Stop::Encoding { site, reason: None, .. },
                    ..
                }) if site.get() == warpspec_abi::NO_SITE
            ));
            for trap in TrapReason::ALL {
                let exit = settle(vec![(
                    0,
                    1,
                    BuildOutcome::Failed {
                        fault: FaultKind::Trap(trap).to_code(),
                        site: warpspec_abi::NO_SITE,
                    },
                    0,
                )]);
                match trap.class() {
                    TrapClass::Encoding => assert!(
                        matches!(
                            exit,
                            SearchExit::Stopped(EngineStop {
                                reason: Stop::Encoding { site, reason: Some(r), .. },
                                ..
                            }) if site.get() == warpspec_abi::NO_SITE && r == trap
                        ),
                        "{trap:?}: {exit:?}"
                    ),
                    TrapClass::Unsupported => assert_eq!(refusal(&exit), trap.description(), "{trap:?}"),
                    TrapClass::Unsettled => assert!(
                        matches!(
                            &exit,
                            SearchExit::Stopped(EngineStop {
                                reason: Stop::Unsettled { reason, .. },
                                ..
                            }) if reason.as_str() == trap.description()
                        ),
                        "{trap:?}: {exit:?}"
                    ),
                }
            }
        }

        #[test]
        fn concrete_state_fingerprints_are_nonzero_and_deduplicate() {
            use crate::generated::{Fp128, FpTable, Inserted};

            let zero_lo_1 = [0x243f_6a88_85a3_08d3];
            let zero_hi_1 = [0x6a09_e667_f3bc_c909];
            let zero_lo_2 = [0, 0xe9e0_033e_3bad_af36];
            let zero_hi_2 = [0, 0xc25a_bb1c_bd5e_0221];

            assert_ne!(state_fp(&zero_lo_1), 0);
            assert_ne!(state_fp_hi(&zero_hi_1), 0);
            assert_ne!(state_fp(&zero_lo_2), 0);
            assert_ne!(state_fp_hi(&zero_hi_2), 0);

            for words in [&zero_lo_1[..], &zero_hi_1[..], &zero_lo_2[..], &zero_hi_2[..]] {
                let narrow = FpTable::<u64>::new(16, None).unwrap();
                let key = state_key::<u64>(words);
                assert_ne!(key, 0);
                let slot = match narrow.insert(key) {
                    Inserted::Added(slot) => slot,
                    other => panic!("expected first insert to add {key:#x}, got {other:?}"),
                };
                assert_eq!(narrow.insert(key), Inserted::Present(slot));
                assert_eq!(narrow.key_at(slot), Some(key));
            }

            let wide = FpTable::<Fp128>::new(16, None).unwrap();
            for words in [&zero_lo_1[..], &zero_hi_1[..], &zero_lo_2[..], &zero_hi_2[..]] {
                let key = state_key::<Fp128>(words);
                assert_ne!(key.lo, 0);
                assert_ne!(key.hi, 0);
                let slot = match wide.insert(key) {
                    Inserted::Added(slot) => slot,
                    other => panic!("expected first insert to add {key:?}, got {other:?}"),
                };
                assert_eq!(wide.insert(key), Inserted::Present(slot));
                assert_eq!(wide.key_at(slot), Some(key));
            }
        }

    }
}
