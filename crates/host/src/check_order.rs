//! The CPU search drivers' side of TLC's check order, over a generated model `P: Spec`
//!
//! TLC's order itself, for every search mode, lives in [`warpspec_abi::check_order`], which
//! every engine shares: the steps on an initial state and on a successor, the steps once per
//! expanded state, the invariant scan, error latching and the decoding of a pruned state's
//! failure code. This module re-exports it and builds the drivers' walks over Init, their
//! stop precedence within a level and the ordered replay of a level on top of it, so the
//! exact, `--compact`, `--spill`, `--continue`, `--dfid`, `--simulate` and `--conform` runs
//! and the liveness passes settle every stop the same way.

mod states;
mod trail;
mod walk;

pub(crate) use states::States;

use std::cell::{Cell, OnceCell};
use std::collections::HashSet;

use color_eyre::eyre::{Report, Result};
use serde_json::{Value, json};
pub use warpspec_abi::check_order::{
    CheckMode, ContinueExitPolicy, ErrorLatch, InitPropCheck, InitStep, InvariantScan,
    KeepCallStack, ParentStep, PrunedCheck, PrunedRaise, ReplayCheck, ReplayFalse, SuccStep,
    ViolatedCheck, check_init_props, is_fatal_invariant,
};
use warpspec_abi::RaisedKind;
use warpspec_abi::walk::EmissionCounter;

use crate::explore::{Admitted, Numbering};
use crate::generated::{
    ATOM_OVERFLOW_PREFIX, AtomAt, Cause, ExpandFrom, Fault, FpKey, FpTable, GenSink, INIT_SUFFIX,
    InitError, InitStop, InvFailure, OverflowAction, Raised, RecountLimit, Spec, check,
    counted_build, exploring_again, first_failure, mask_deadlock, node_reaches, overflow_build,
    parse_inv_failure, recount_stop,
};
use crate::init_order::replay as replay_init;
use crate::spill::{Faults, SeedChecks};
use crate::trace::PrunedChecks;
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, ERR_TABLE_FULL, check_err};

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

/// The host's fault for how a pruned check raised
#[inline(always)]
pub(crate) const fn pruned_fault(raise: PrunedRaise) -> Fault {
    match raise {
        PrunedRaise::Eval => Fault::Eval,
        PrunedRaise::Assert => Fault::Assert,
        PrunedRaise::Overflow => Fault::Overflow,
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

/// Whether initial state `s` fails a `PROPERTY`'s state-predicate conjunct or raises an error
/// evaluating any state atom on `s`.
pub fn initial_props_fail<P: Spec>(s: &P::St, bits: &mut [u64]) -> bool {
    bits.fill(0);
    let e = P::live_state(s, true, bits);
    e != 0
        || P::meta()
            .live
            .init
            .iter()
            .any(|&(_, a)| (bits[a as usize / 64] >> (a % 64)) & 1 == 0)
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
                Some((fail, StepTo::Pruned { code, error: error.map(pruned_fault) }))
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
                        return Err(atom_overflow::<P>(
                            P::meta().live.state_atoms,
                            P::meta().live.action[k].1 + 1,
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

/// A hash of a state's own words, distinguishing concrete states within one orbit or view.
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
    words.iter().fold(0x6a09_e667_f3bc_c909, |h, &w| fmix(h ^ w))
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
    match Raised::of(raised.fault::<P>()) {
        Some(_) => Ok(KeepCallStack::Cleared),
        None => Err(atom_overflow::<P>(raised.base::<P>(), raised.code)),
    }
}

/// Failure found checking an initial state in `conform` in TLC's order: temporal tableau atoms
/// -> invariants -> initial-state `PROPERTY` conjuncts -> remaining state atom errors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitialConformFail {
    /// A temporal tableau atom raised (0-based atom index).
    TemporalAtom(u32),
    /// An invariant failed.
    Invariant(InvFailure),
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
) -> Result<Option<InitialConformFail>> {
    if check_state_atoms {
        crate::rt::set_thread_level(Some(0));
        if let Some(failed) = temporal_init_error::<P>(state, state_bits) {
            return Ok(Some(InitialConformFail::TemporalAtom(failed - 1)));
        }
    }
    if check_invariants {
        crate::rt::set_thread_level(Some(0));
        let code = P::invariants_hold(state);
        if code != 0 {
            return Ok(Some(InitialConformFail::Invariant(parse_inv_failure::<P>(
                code,
            )?)));
        }
    }
    if check_state_atoms {
        state_bits.fill(0);
        crate::rt::set_thread_level(Some(0));
        let failed = P::live_state(state, true, state_bits);
        for &(p, a) in init_props {
            if failed == a + 1 {
                return Ok(Some(InitialConformFail::PropertyError(a)));
            }
            if (state_bits[a as usize / 64] >> (a % 64)) & 1 == 0 {
                return Ok(Some(InitialConformFail::Property(p)));
            }
        }
        if failed != 0 {
            return Ok(Some(InitialConformFail::PropertyError(failed - 1)));
        }
    }
    Ok(None)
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
    let (kept, pruned) = (P::init().len(), P::meta().init_pruned.len());
    let replay = P::meta().init_replay;
    debug_assert!(match replay {
        crate::generated::InitReplay::Indexed(at) => at.is_empty() || at.len() == kept + pruned,
        crate::generated::InitReplay::AllBeforeFirstCheck => true,
    });
    let place = |k: usize| replay.place(k);
    let mut v: Vec<(u32, Item)> = (0..kept)
        .map(|i| (place(i), Item::Kept(i)))
        .chain((0..pruned).map(|j| (place(kept + j), Item::Pruned(j))))
        .collect();
    // stable, so a kept state repeating an earlier one's place keeps its order
    v.sort_by_key(|&(at, _)| at);
    v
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
        Some(InitStop::Eval(m)) => Err(Report::new(crate::HostStop::init_eval_error(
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

/// Post-walk Init error for `--continue`, which stops on a later Init or `CONSTRAINT` error
/// once every earlier state has been checked (VIEW is refused under `--continue`).
pub fn post_init_continue_error<P: Spec>() -> Option<&'static str> {
    match P::meta().init_error {
        Some(InitStop::Eval(m) | InitStop::Constraint(m)) => Some(m),
        Some(InitStop::View) | None => None,
    }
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
    checks: PrunedChecks,
    candidates: Candidates,
) -> Option<Stop<Safety>> {
    walk_init::<P, _>(
        checks,
        candidates,
        CheckMode::Simulate,
        kept_safety::<P>,
        pruned_safety,
    )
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
/// before seeding its own set, returning whether the seed still needs to check invariants.
pub fn stop_init_first<P: Spec>(gate: Gate) -> Result<SeedChecks> {
    let (stop, seed) = match gate {
        Gate::Effects => (check_init_safety::<P>(), SeedChecks::Checked),
        Gate::Muted(checks) => (
            first_init_safety_failure::<P>(checks, Candidates::Distinct),
            SeedChecks::Check,
        ),
    };
    match stop {
        Some(stop) => crate::generated::check_init::<P>(stop).map(|()| seed),
        None => Ok(seed),
    }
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

/// How the walk over Init ends under `--continue`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ContinueInitEnd {
    /// Every initial state was generated and checked.
    Done,
    /// A fatal invariant error or overflow on the state at this place stopped Init there.
    Fatal(u32),
    /// Every initial state passed without a fatal error, then a later branch of Init raised.
    Raised(&'static str),
    /// The fixed table ran out of slots at this place in Init's order.
    Full(u32),
}

/// Result of walking Init under `--continue`.
pub(crate) struct ContinueInitWalk<St> {
    pub end: ContinueInitEnd,
    pub kept: Vec<St>,
    pub gen_in: u64,
}

/// Walks Init in TLC's order under `--continue`: checks every invariant on each kept initial
/// state (`InvariantScan::AllUntilFatal`) and each pruned initial state, stopping immediately
/// only on a fatal invariant failure (`INV_EVAL_ERROR | INV_OVERFLOW`) or a full fixed table.
pub(crate) fn walk_init_continue<P: Spec>(
    table: Option<&FpTable<P::Fp>>,
    mut on_failure: impl FnMut(u32, u32),
) -> ContinueInitWalk<P::St> {
    let mut seen = FpSet::default();
    let mut end = ContinueInitEnd::Done;
    let mut kept = Vec::new();
    let mut gen_in = 0u64;
    for (at, item) in replay_init::<P>(CheckMode::Continue) {
        let stops = match item {
            Item::Kept(i) => {
                let s = &P::init()[i];
                gen_in += 1;
                let fp = P::fp(s);
                let new = match table {
                    None => seen.insert(fp),
                    Some(t) => match t.insert::<P>(fp) {
                        0 => false,
                        1 => true,
                        _ => {
                            end = ContinueInitEnd::Full(at);
                            break;
                        }
                    },
                };
                if !new {
                    continue;
                }
                kept.push(*s);
                scan_invariants::<P>(s, CheckMode::Continue.invariant_scan(true), |code, _| {
                    on_failure(at, code);
                })
            }
            Item::Pruned(j) => match PrunedCheck::parse(P::meta().init_pruned[j]) {
                PrunedCheck::Invariant { code, fatal } => {
                    on_failure(at, code);
                    fatal
                }
                PrunedCheck::Truncated | PrunedCheck::Property { .. } => false,
            },
        };
        if stops {
            end = ContinueInitEnd::Fatal(at);
            break;
        }
    }
    if end == ContinueInitEnd::Done
        && let Some(m) = post_init_continue_error::<P>()
    {
        end = ContinueInitEnd::Raised(m);
    }
    match end {
        ContinueInitEnd::Fatal(_) | ContinueInitEnd::Full(_) if P::meta().runtime.is_some() => {
            crate::rt::halt();
        }
        ContinueInitEnd::Fatal(_) | ContinueInitEnd::Full(_) => {}
        ContinueInitEnd::Done | ContinueInitEnd::Raised(_) => {
            crate::rt::start_rest();
            crate::rt::started();
        }
    }
    ContinueInitWalk { end, kept, gen_in }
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

/// Whether a full table stops a sink's later checks: runtime operators (out-of-order effects),
/// `SYMMETRY`, or `VIEW` (a state with no slot might alias one dropped earlier).
#[inline(always)]
pub(crate) fn full_stops<P: Spec>(err: u64) -> bool {
    let meta = P::meta();
    err & ERR_TABLE_FULL != 0 && (meta.runtime.is_some() || meta.symmetry || meta.view)
}

/// Where a sink stands with failures once a fixed table may have filled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Late {
    /// Table has room: failures belong to the level directly.
    Open,
    /// Table is full and no failure has occurred past it yet.
    First,
    /// Nothing more counts: the first late failure is settled, or the model stops on full.
    Settled,
}

impl Late {
    #[inline(always)]
    pub(crate) fn of<P: Spec>(err: u64, late: Faults) -> Self {
        if err & ERR_TABLE_FULL == 0 {
            Self::Open
        } else if full_stops::<P>(err) || late.err & SPEC_ERRORS != 0 {
            Self::Settled
        } else {
            Self::First
        }
    }
}

/// Weighs failures before a full table ahead of any late failure met past it.
#[inline(always)]
pub(crate) fn weigh(err: u64, inv: u32, late: Faults) -> (u64, u32) {
    if err & SPEC_ERRORS != 0 {
        (err, inv)
    } else {
        (err | late.err, first_failure(inv, late.inv))
    }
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

/// Result of replaying a failing level on one worker in TLC's BFS order.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum StopReplay {
    /// Replaying met this first failure and its TLC totals.
    Found(LevelStop),
    /// Replaying from Init exceeded the recount state limit before reaching the failing level.
    TooLarge,
    /// Replaying met no failure.
    NoFailure,
}

/// Settles a failing level past Init using one-worker TLC replay `find`.
pub(crate) fn settle_level_stop<P: Spec>(
    err: u64,
    inv: u32,
    multi_inv: bool,
    find: impl FnOnce() -> StopReplay,
) -> Result<()> {
    if rank_safety_cause::<P>(err, inv)?.is_none() {
        return check_err(err);
    }
    match find() {
        StopReplay::Found(found) => {
            crate::progress::stopped(Some(found.at));
            found.stop.check::<P>(err, inv).map_err(|e| with_replay(e, found.stop, found.replay))
        }
        StopReplay::TooLarge => {
            Err(RecountLimit::new(warpspec_abi::check_order::recount_ambiguous(err, multi_inv)).into())
        }
        StopReplay::NoFailure => {
            crate::progress::stopped(None);
            check::<P>(err, inv)
        }
    }
}

/// `e`, a stop the one-worker search placed at `stop`, carrying what TLC's replay met there
pub(crate) fn with_replay(mut e: Report, stop: SafetyStop, replay: Option<ReplaySeen>) -> Report {
    if let (SafetyStop::Invariant(code), Some(r)) = (stop, replay)
        && let Some(s) = e.downcast_mut::<crate::generated::Stopped>()
    {
        s.replay = Some((code, r));
    }
    e
}

/// `e`, a stop the one-worker search placed, carrying what TLC's liveness step on the state
/// it stopped expanding did to `keepCallStack`
pub(crate) fn with_keep_call_stack(mut e: Report, keep: KeepCallStack) -> Report {
    if let Some(s) = e.downcast_mut::<crate::generated::Stopped>() {
        s.keep_call_stack = keep;
    }
    e
}

/// Shared level-boundary stop gate for the spill tier (`spill::search` and `spill::resume`):
/// enforces Init check -> post-Init `init_error` on the seed level, then caches one-worker
/// `recount_stop` across repeated checks of a later failing level.
pub(crate) struct SpillLevelGate {
    at_init: Cell<bool>,
    found: OnceCell<StopReplay>,
    deadlock: bool,
}

impl SpillLevelGate {
    pub(crate) fn new(at_init: bool, deadlock: bool) -> Self {
        Self {
            at_init: Cell::new(at_init),
            found: OnceCell::new(),
            deadlock,
        }
    }

    pub(crate) fn check_level<P: Spec>(&self, err: u64, inv: u32) -> Result<()> {
        let err = mask_deadlock(err, self.deadlock);
        if !self.at_init.get() {
            return settle_level_stop::<P>(err, inv, P::meta().invariant_names.len() > 1, || {
                self.found.get_or_init(|| recount_stop::<P>(self.deadlock)).clone()
            });
        }
        check::<P>(err, inv)?;
        check_post_init_stop::<P>()?;
        self.at_init.set(false);
        Ok(())
    }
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
    /// A false invariant or `[][A]_v` conjunct, where that ends it (`ReplayFalse::Ends`)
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

/// Where an expansion's first overflow falls beside a successor that failed an invariant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Beside {
    /// None failed before it.
    No,
    /// One failed before it, which TLC meets first.
    Before,
    /// One failed at the same kept-successor index as a pruned successor, so either may come
    /// first.
    Tied,
}

impl Beside {
    #[inline(always)]
    pub(crate) fn of(overflow_at: Option<usize>, at: usize, pruned: bool) -> Self {
        match overflow_at {
            Some(o) if o < at || (o == at && !pruned) => Self::Before,
            Some(o) if o == at => Self::Tied,
            _ => Self::No,
        }
    }
}

/// Whether an earlier overflow outranks a later invariant failure: an error TLC raises too
/// (`Eval`, `Module`, `Assert`) wins over the invariant, whereas an encoding limit lets the
/// invariant stand (with `ERR_ENCODING` alongside so a wider layout can settle it).
#[inline(always)]
pub(crate) fn overflow_beats_invariant(fault: Option<Fault>) -> bool {
    Raised::of(fault).is_some()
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

pub(crate) use warpspec_abi::check_order::{ContinueFailure, is_continue_fatal, rank_continue};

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

/// Items in the order a search first met them, each once, as TLC reports the failures it
/// goes on past
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FirstMet<T>(Vec<(T, bool)>);

impl<T> Default for FirstMet<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T: PartialEq> FirstMet<T> {
    /// Adds `t` unless it was met before, and says whether it was new
    pub(crate) fn insert(&mut self, t: T) -> bool {
        if let Some((_, repeated)) = self.0.iter_mut().find(|(x, _)| *x == t) {
            *repeated = true;
            return false;
        }
        self.0.push((t, false));
        true
    }

    pub(crate) fn contains(&self, t: &T) -> bool {
        self.position(t).is_some()
    }

    pub(crate) fn repeated(&self, t: &T) -> bool {
        self.0.iter().any(|(x, repeated)| x == t && *repeated)
    }

    /// Where `t` was first met among the others, if it was
    pub(crate) fn position(&self, t: &T) -> Option<usize> {
        self.iter().position(|x| x == t)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter().map(|(x, _)| x)
    }

    /// Preserve repeats within a level as well as across levels
    pub(crate) fn merge<U: PartialEq>(&mut self, level: &FirstMet<U>, map: impl Fn(&U) -> T) {
        for (value, repeated) in &level.0 {
            if self.insert(map(value)) && *repeated {
                self.insert(map(value));
            }
        }
    }
}

impl<T: PartialEq> Extend<T> for FirstMet<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        for t in items {
            self.insert(t);
        }
    }
}

/// Policy configuring [`OrderedStep`] for each sequential CPU mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct StepConfig {
    pub deadlock: bool,
    pub pruned_checks: PrunedChecks,
    pub action_props: bool,
    pub replay_on_inv_eval_error: bool,
    /// What a false check does to the replay: it ends it, or under `--continue` the replay
    /// goes past it
    pub replay_false: ReplayFalse,
    pub stop_on_false_invariant: bool,
    pub track_uncounted_fork: bool,
    pub resolve_overflow: bool,
    pub keep_next: bool,
    pub collect_cur_next: bool,
    /// TLC's `-continue` checks a state for a deadlock even after an error computing its
    /// successors, as `Worker.run` does once `doNextFailed` returns, where it stops at the
    /// deadlock if Next generated no successor first
    pub deadlock_after_raise: bool,
}

impl StepConfig {
    /// Sequential one-worker safety level replay (`generated::run_level`).
    pub(crate) const fn safety_replay(deadlock: bool, keep_next: bool) -> Self {
        Self {
            deadlock,
            pruned_checks: PrunedChecks::Checked,
            action_props: false,
            replay_on_inv_eval_error: true,
            replay_false: ReplayFalse::Ends,
            stop_on_false_invariant: true,
            track_uncounted_fork: false,
            resolve_overflow: true,
            keep_next,
            collect_cur_next: false,
            deadlock_after_raise: false,
        }
    }

    /// Sequential one-worker Tarjan liveness level replay (`liveness::replay_level`).
    pub(crate) const fn tarjan_replay(deadlock: bool) -> Self {
        Self {
            deadlock,
            pruned_checks: PrunedChecks::Checked,
            action_props: true,
            replay_on_inv_eval_error: true,
            replay_false: ReplayFalse::Ends,
            stop_on_false_invariant: true,
            track_uncounted_fork: false,
            resolve_overflow: true,
            keep_next: false,
            collect_cur_next: true,
            deadlock_after_raise: false,
        }
    }

    /// Sequential one-worker Coloring liveness replay (`fair::firsts`).
    pub(crate) const fn coloring_replay(deadlock: bool, pruned_checks: PrunedChecks) -> Self {
        Self {
            deadlock,
            pruned_checks,
            action_props: true,
            replay_on_inv_eval_error: true,
            replay_false: ReplayFalse::Ends,
            stop_on_false_invariant: true,
            track_uncounted_fork: false,
            resolve_overflow: true,
            keep_next: true,
            collect_cur_next: true,
            deadlock_after_raise: false,
        }
    }

    /// Sequential one-worker `--continue` fatal-stop counter (`continue_check::stopping_totals`).
    pub(crate) const fn continue_fatal(deadlock: bool) -> Self {
        Self {
            deadlock,
            pruned_checks: PrunedChecks::Checked,
            action_props: false,
            replay_on_inv_eval_error: true,
            replay_false: ReplayFalse::PassesOver,
            stop_on_false_invariant: false,
            track_uncounted_fork: true,
            resolve_overflow: false,
            keep_next: true,
            collect_cur_next: false,
            deadlock_after_raise: deadlock,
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
    pub uncounted_fork: bool,
    overflowed: bool,
    replay: Replay<P::St>,
    pub stop: Option<OrderedStop<P::St>>,
    /// Non-fatal false invariant codes seen before stopping, in the order the search met
    /// them (used when `!cfg.stop_on_false_invariant`, i.e. `--continue`)
    pub nonfatal_invs: FirstMet<u32>,
    /// Each of `nonfatal_invs` first met on a kept successor, with that successor, in the
    /// order met, so a trace to it can be checked against the state TLC's trace ends at
    pub nonfatal_kept: Vec<(u32, P::St)>,
    /// The kept successor whose invariant stopped the search, which `-continue` classifies its
    /// own error on
    pub stop_state: Option<P::St>,
    /// Whether TLC's replay kept a new state
    replay_kept: bool,
    /// The new states counted and those never queued when TLC's replay began, which its
    /// totals keep where its liveness step leaves no replay to run
    pre_replay: Option<(u64, u64)>,
    /// `gen_all` as the current state's expansion began
    state_gen_start: u64,
    /// The current state's expansion stopped at a failed build before Next generated any
    /// successor, with deadlock checking, which TLC's `-continue` then also finds deadlocked
    /// (`cfg.deadlock_after_raise`) where the build raised one of its own errors
    pub deadlock_after_raise: bool,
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
            uncounted_fork: false,
            overflowed: false,
            replay: Replay::Off,
            stop: None,
            nonfatal_invs: FirstMet::default(),
            nonfatal_kept: Vec::new(),
            stop_state: None,
            replay_kept: false,
            pre_replay: None,
            state_gen_start: 0,
            deadlock_after_raise: false,
        }
    }

    /// Readies the machine to expand `cur` (identified by `cur_id`).
    #[inline]
    pub(crate) fn begin_state(&mut self, cur: P::St, cur_id: u32) {
        self.cur = cur;
        self.cur_id = cur_id;
        self.state_gen_start = self.gen_all;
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
        match (fail, self.cfg.replay_false) {
            (ActionFail::Error(index), _) => {
                let fault = Fault::from_code(P::step_fault(&self.cur, t));
                self.end_replay(ReplayEnd::ActionProperty { index, fault });
            }
            (ActionFail::Violated(_), ReplayFalse::Ends) => {
                self.end_replay(ReplayEnd::False(ViolatedCheck::ActionProperty));
            }
            (ActionFail::Violated(_), ReplayFalse::PassesOver) => {}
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
            let index = (code & warpspec_abi::INV_CODE_MASK).checked_sub(1)? as usize;
            P::meta().invariant_names.get(index).copied()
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

    /// The failure in the ordered continue replay, before `finish_state` clears the flag.
    /// A pruned truncation stops before any later failed build in this expansion
    pub(crate) fn continue_build(&self, s: &P::St, from: &ExpandFrom) -> Option<OverflowAction> {
        if self.cfg.resolve_overflow || !matches!(self.stop, Some(OrderedStop::Safety(SafetyStop::Overflow))) {
            return None;
        }
        if !self.overflowed {
            return Some(OverflowAction::Slot {
                slot: warpspec_abi::NO_SLOT,
                fault: Fault::Overflow,
                site: Some(warpspec_abi::TRUNCATED_SITE),
                stage: crate::generated::Stage::Next,
            });
        }
        overflow_build::<P>(s, from)
    }

    /// Runs post-`P::successors` stop-precedence checks for `s` (deadlock after overflow /
    /// invariant / action checks, and overflow resolution into `Raised` vs `Overflow` with
    /// `gen_all` reconciliation).
    pub(crate) fn finish_state(&mut self, s: &P::St, n: u32, from: &ExpandFrom) {
        if n == 0 && self.cfg.deadlock && self.stop.is_none() {
            self.stop = Some(OrderedStop::Safety(SafetyStop::Deadlock));
        }
        // a failed build undoes its own count, so an unchanged count means none came first,
        // though `n` counts the build; whether TLC raised it before generating the successor
        // is the build's to tell
        if self.cfg.deadlock_after_raise
            && self.gen_all == self.state_gen_start
            && matches!(self.stop, Some(OrderedStop::Safety(SafetyStop::Overflow)))
        {
            self.deadlock_after_raise = true;
        }
        // a build TLC counted before it failed (an incomplete successor, or a CONSTRAINT or
        // ACTION_CONSTRAINT error) counts in every mode, though only some resolve the stop
        if std::mem::take(&mut self.overflowed) {
            let (stop, counts) = SafetyStop::of_overflow::<P>(s, from);
            if self.cfg.resolve_overflow {
                self.stop = Some(OrderedStop::Safety(stop));
            }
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
                let fatal = is_fatal_invariant(c);
                if replaying {
                    match (fatal, self.cfg.replay_false) {
                        (true, _) => {
                            self.unqueued += 1;
                            self.end_replay(ReplayEnd::Invariant { code: c, to: *t });
                            return;
                        }
                        (false, ReplayFalse::Ends) => {
                            self.unqueued += 1;
                            self.end_replay(ReplayEnd::False(ViolatedCheck::Invariant));
                            return;
                        }
                        // `-continue` reports it and queues the state as it goes on
                        (false, ReplayFalse::PassesOver) => {
                            self.nonfatal_invs.insert(c);
                        }
                    }
                } else if self.cfg.stop_on_false_invariant || fatal {
                    self.unqueued += 1;
                    self.stop = Some(OrderedStop::Safety(SafetyStop::Invariant(c)));
                    self.stop_state = Some(*t);
                    if self.cfg.replay_on_inv_eval_error {
                        self.pre_replay = Some((self.added, self.unqueued));
                        self.replay = Replay::after::<P>(c);
                        self.replay_failing_step(t);
                    }
                    return;
                } else if self.nonfatal_invs.insert(c) {
                    self.nonfatal_kept.push((c, *t));
                }
            }
        }
        if self.cfg.action_props
            && let Some(fail) = eval_action_props::<P>(&self.cur, t, &mut self.step_bits)
        {
            let fault = matches!(fail, ActionFail::Error(_))
                .then(|| Fault::from_code(P::step_fault(&self.cur, t)))
                .flatten();
            match (replaying, fail, self.cfg.replay_false) {
                (false, _, _) => {
                    self.unqueued += u64::from(added);
                    self.record_stop(OrderedStop::Action {
                        fail,
                        src_id: self.cur_id,
                        to: StepTo::Kept(*t),
                        fault,
                    });
                    return;
                }
                (true, ActionFail::Error(index), _) => {
                    self.unqueued += u64::from(added);
                    self.end_replay(ReplayEnd::ActionProperty { index, fault });
                    return;
                }
                (true, ActionFail::Violated(_), ReplayFalse::Ends) => {
                    self.unqueued += u64::from(added);
                    self.end_replay(ReplayEnd::False(ViolatedCheck::ActionProperty));
                    return;
                }
                (true, ActionFail::Violated(_), ReplayFalse::PassesOver) => {}
            }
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
            } else if self.cfg.track_uncounted_fork {
                self.uncounted_fork = true;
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
                match (replaying, error, self.cfg.replay_false) {
                    (false, _, _) => {
                        let error = error.map(pruned_fault);
                        self.record_stop(OrderedStop::Action {
                            fail,
                            src_id: self.cur_id,
                            to: StepTo::Pruned { code, error },
                            fault: error,
                        });
                    }
                    // a pruned check's code tells a false Assert apart, but no standard module's
                    // error from TLC's own
                    (true, Some(raise), _) => self.end_replay(ReplayEnd::ActionProperty {
                        index,
                        fault: match raise {
                            PrunedRaise::Eval => None,
                            PrunedRaise::Assert | PrunedRaise::Overflow => Some(pruned_fault(raise)),
                        },
                    }),
                    (true, None, ReplayFalse::Ends) => {
                        self.end_replay(ReplayEnd::False(ViolatedCheck::ActionProperty));
                    }
                    (true, None, ReplayFalse::PassesOver) => {}
                }
            }
            PrunedCheck::Invariant { code, fatal } => match (replaying, fatal) {
                (true, true) => self.end_replay(ReplayEnd::PrunedInvariant { code }),
                (true, false) => match self.cfg.replay_false {
                    ReplayFalse::Ends => self.end_replay(ReplayEnd::False(ViolatedCheck::Invariant)),
                    // a state the constraint drops is still checked, so `-continue` reports it
                    ReplayFalse::PassesOver => {
                        self.nonfatal_invs.insert(code);
                    }
                },
                (false, _) if self.cfg.stop_on_false_invariant || fatal => {
                    self.record_stop(OrderedStop::Safety(SafetyStop::Invariant(code)));
                }
                (false, _) => {
                    self.nonfatal_invs.insert(code);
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

/// Record admissions in generation order, not in fingerprint table order
pub(crate) struct Discoveries<P: Spec> {
    pub(crate) index: Option<warpspec_abi::wire::VisitedIndex>,
    /// What the liveness pass used, where the search recorded a graph for one
    pub(crate) liveness: Option<warpspec_abi::wire::LivenessStats>,
    states: States<P>,
    pub(crate) checkpoint: Option<crate::checkpoint::Session>,
}

impl<P: Spec> Discoveries<P> {
    pub(crate) fn new(storage: &crate::Storage) -> Result<Self> {
        Ok(Self {
            states: States::new(storage.state_spill().as_ref())?,
            index: None,
            liveness: None,
            checkpoint: None,
        })
    }

    pub(crate) fn into_words(self) -> Result<Vec<Vec<u64>>> {
        (0..self.states.len()).map(|id| self.states.words(id)).collect()
    }

    fn admit(&mut self, index: &mut crate::explore::ClaimIndex, mode: CheckMode, state: P::St)
        -> Result<Admitted, crate::explore::IndexStop>
    {
        let admitted = index.admit::<P>(&self.states, &state)?;
        match admitted {
            // TLC's random depth-first order picks which state stands for a merged class,
            // so no verdict of this search's own representative is TLC's
            Admitted::Repeat(discovery) if mode == CheckMode::Dfid && P::meta().view => {
                let discovery = numbered(discovery)?;
                if self.states.words(discovery as usize)? != state.as_ref()[..P::words()] {
                    return Err(crate::explore::IndexStop::MergedView);
                }
            }
            Admitted::Repeat(_) => {}
            Admitted::New => self.states.push(&state)?,
        }
        Ok(admitted)
    }
}

/// The discovery a repeat stands for, in a search whose index numbers them
fn numbered(discovery: Option<u64>) -> Result<u64> {
    discovery.ok_or_else(|| color_eyre::eyre::eyre!("an index of keys alone has no discovery numbers"))
}

/// A state the constraints kept, as a claim that lists every row holds it
fn kept_candidate<P: Spec>(state: &P::St, admitted: Admitted) -> Result<warpspec_abi::wire::claim::Candidate> {
    use warpspec_abi::wire::claim::{Admission, Candidate};
    let admission = match admitted {
        Admitted::New => Admission::New,
        Admitted::Repeat(discovery) => Admission::Seen { discovery: numbered(discovery)? },
    };
    Ok(Candidate { state: state.as_ref()[..P::words()].to_vec(), admission })
}

fn occurrence<St>(
    action: u32,
    emission: u64,
    build: &crate::generated::OrderedBuild<'_, St>,
    copy: u32,
) -> warpspec_abi::wire::claim::Occurrence {
    warpspec_abi::wire::claim::Occurrence { action, emission, slot: build.slot, cursor: build.cursor.to_vec(), copy }
}

/// The occurrences of the row being expanded: counted, and listed where the claim holds
/// every row
struct RowLog {
    emitted: u64,
    /// Those the constraints kept
    kept: u64,
    listed: Option<Vec<warpspec_abi::wire::claim::Emission>>,
}

impl RowLog {
    fn new(listed: bool) -> Self {
        Self { emitted: 0, kept: 0, listed: listed.then(Vec::new) }
    }

    /// Counts an occurrence, `kept` where the constraints kept its state
    fn push(
        &mut self,
        kept: bool,
        emission: impl FnOnce() -> Result<warpspec_abi::wire::claim::Emission>,
    ) -> Result<()> {
        self.emitted += 1;
        self.kept += u64::from(kept);
        if let Some(listed) = &mut self.listed {
            listed.push(emission()?);
        }
        Ok(())
    }
}

fn violations<P: Spec>(
    mode: CheckMode,
    initial: bool,
    state: &P::St,
) -> Result<Vec<(warpspec_abi::wire::claim::Check, warpspec_abi::wire::claim::Predicate)>> {
    use warpspec_abi::packed::{InvFailureKind, decode_inv_code};
    use warpspec_abi::wire::claim::{Check, Predicate};
    let mut codes = Vec::new();
    scan_invariants::<P>(state, mode.invariant_scan(initial), |code, _| {
        codes.push(code)
    });
    codes
        .into_iter()
        .map(|code| {
            let decoded = decode_inv_code(code)
                .ok_or_else(|| color_eyre::eyre::eyre!("invalid invariant code"))?;
            let predicate = match decoded.kind {
                InvFailureKind::Violated => Predicate::Violated {},
                // a value past the compiled encoding is no verdict of TLC's: the run stops on it
                InvFailureKind::Overflow => Predicate::EncodingOverflow {},
                // the code of a raised invariant keeps no exception class
                InvFailureKind::EvalError => Predicate::Unclassified {},
            };
            let name = P::meta()
                .invariant_names
                .get(decoded.index)
                .ok_or_else(|| color_eyre::eyre::eyre!("missing invariant"))?;
            let which = Check {
                index: u32::try_from(decoded.index)?,
                name: (*name)
                    .to_owned()
                    .try_into()
                    .map_err(|e: &'static str| color_eyre::eyre::eyre!(e))?,
            };
            Ok((which, predicate))
        })
        .collect()
}

/// A successor's failed invariant, as a claim states it
fn invariant_check(
    which: warpspec_abi::wire::claim::Check,
    fate: warpspec_abi::check_order::Fate,
    predicate: warpspec_abi::wire::claim::Predicate,
) -> warpspec_abi::wire::claim::SuccessorCheck {
    use warpspec_abi::wire::claim::{Predicate, SuccessorCheck};
    match predicate {
        Predicate::Unclassified {} => SuccessorCheck::Unclassified { which, fate, later: Vec::new() },
        Predicate::Violated {} | Predicate::EncodingOverflow {} | Predicate::Raised { .. } => {
            SuccessorCheck::Invariant { which, fate, predicate }
        }
    }
}

/// The successors `parent` generates after its first `listed`, up to a build that raises, with
/// what the search made of each. None from a model whose effects a second expansion repeats
fn later_successors<P: Spec>(
    states: &States<P>,
    table: &crate::explore::ClaimIndex,
    parent: &P::St,
    listed: u64,
) -> Result<Vec<warpspec_abi::wire::claim::Later>> {
    use std::collections::HashMap;
    use crate::generated::BuildOutcome;
    use warpspec_abi::wire::claim::{Later, Standing};
    if P::meta().runtime.is_some_and(|rt| rt.one_worker || rt.prints) {
        return Ok(Vec::new());
    }
    if P::meta().runtime.is_some() {
        crate::rt::expand_begin();
    }
    let mut met = 0u64;
    let mut later: Vec<(P::St, bool)> = Vec::new();
    P::ordered_builds(parent, &mut |b| {
        let kept = match b.outcome {
            BuildOutcome::Kept => true,
            BuildOutcome::Pruned { .. } => false,
            BuildOutcome::Failed { .. } | BuildOutcome::Fork => return true,
        };
        for _ in 0..b.copies {
            met += 1;
            if met > listed {
                later.push((*b.state, kept));
            }
        }
        false
    });
    let mut known: HashMap<_, Option<u64>> =
        later.iter().filter(|l| l.1).map(|(state, _)| (table.key::<P>(state), None)).collect();
    // the index of a passing search need not say which discovery holds a key
    if !known.is_empty() {
        for (id, state) in states.range(0..states.len()).enumerate() {
            if let Some(found) = known.get_mut(&table.key::<P>(&state?)) {
                *found = Some(id as u64);
            }
        }
    }
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    later
        .iter()
        .map(|(state, kept)| {
            let standing = match known.get(&table.key::<P>(state)).copied().flatten() {
                _ if !kept => Standing::Pruned {},
                None => Standing::New {},
                Some(discovery) => Standing::Repeats { discovery, representative: states.words(discovery as usize)? },
            };
            Ok(Later { state: words(state), standing })
        })
        .collect()
}

const ACTIONS_OUT_OF_ORDER: &str = "TLC actions out of order";

/// What stops a claim's expansion row at an ordered build
enum RowStop {
    Storage(crate::explore::IndexStop),
    /// A failure the claim states as TLC's answer
    Fault(warpspec_abi::wire::claim::ExpansionFault),
    /// A value outside the state encoding, at its site
    Encoding(std::num::NonZeroU64),
    /// A new kept successor whose invariant left the encoding in a continued search, which
    /// has no exit that ends at it
    Unchecked,
    /// Invalid evidence from the runner
    Damaged(&'static str),
    /// Evidence the claim cannot carry
    Refusal(&'static str),
}

impl RowStop {
    fn encoding(site: u64) -> Self {
        std::num::NonZeroU64::new(site).map_or(Self::Damaged("invalid encoding site"), Self::Encoding)
    }
}

/// How evaluating a PROPERTY's predicate failed, as a claim states it: `None` where the value
/// left the compiled encoding, which is no answer of TLC's
fn raised_predicate(fault: Option<Fault>) -> Result<Option<warpspec_abi::wire::claim::Predicate>, &'static str> {
    use warpspec_abi::wire::claim::{Fault as ClaimFault, Predicate};
    match fault {
        Some(Fault::Overflow) => Ok(None),
        fault => match raised_name(fault) {
            Some(raised) if raised != RaisedKind::Unknown => {
                Ok(Some(Predicate::Raised { fault: ClaimFault { site: 0, raised } }))
            }
            _ => Err("missing property fault evidence"),
        },
    }
}

/// The check a claim names by its place in a model's list
fn named_check(index: usize, name: &str) -> Option<warpspec_abi::wire::claim::Check> {
    Some(warpspec_abi::wire::claim::Check {
        index: u32::try_from(index).ok()?,
        name: name.to_owned().try_into().ok()?,
    })
}

/// The stop a step makes that fails a PROPERTY's `[][A]_v` conjunct, to a successor of `fate`
fn failed_step<P: Spec>(
    fail: ActionFail,
    fate: warpspec_abi::check_order::Fate,
    fault: impl FnOnce() -> Option<Fault>,
) -> RowStop {
    use warpspec_abi::wire::claim::{ExpansionFault, Predicate, SuccessorCheck};
    let (k, predicate) = match fail {
        ActionFail::Violated(k) => (k, Predicate::Violated {}),
        ActionFail::Error(k) => match raised_predicate(fault()) {
            Ok(Some(p)) => (k, p),
            Ok(None) => return RowStop::encoding(warpspec_abi::NO_SITE),
            Err(why) => return RowStop::Refusal(why),
        },
    };
    let which = P::meta().live.action.get(k).and_then(|(name, _)| named_check(k, name));
    match which {
        Some(which) => RowStop::Fault(ExpansionFault::Check(SuccessorCheck::ActionProperty { which, fate, predicate })),
        None => RowStop::Damaged("missing action property"),
    }
}

/// The initial-state PROPERTY an initial state fails first, `None` where they all hold
fn initial_property<P: Spec>(
    state: &P::St,
    fate: warpspec_abi::check_order::Fate,
    bits: &mut [u64],
) -> Result<Option<warpspec_abi::wire::claim::InitialCheck>, RowStop> {
    use warpspec_abi::wire::claim::{InitialCheck, Predicate};
    let live = &P::meta().live;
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
                Ok(Some(p)) => (k, p),
                Ok(None) => return Err(RowStop::encoding(warpspec_abi::NO_SITE)),
                Err(why) => return Err(RowStop::Refusal(why)),
            }
        }
    };
    let which = named_check(k, live.init[k].0).ok_or(RowStop::Damaged("missing initial property"))?;
    Ok(Some(InitialCheck::Property { which, fate, predicate }))
}

/// The temporal atom that raised and how, as a claim states them
fn raised_atom<P: Spec>(
    raised: &AtomRaised<P::St>,
) -> Result<(warpspec_abi::wire::claim::Check, warpspec_abi::wire::claim::Fault), RowStop> {
    use warpspec_abi::wire::claim::Predicate;
    let index = raised.base::<P>() + raised.code as usize - 1;
    let which = named_check(index, atom_name::<P>(raised.base::<P>(), raised.code))
        .ok_or(RowStop::Damaged("missing temporal atom"))?;
    match raised_predicate(raised.fault::<P>()) {
        Ok(Some(Predicate::Raised { fault })) => Ok((which, fault)),
        Ok(None) => Err(RowStop::encoding(warpspec_abi::NO_SITE)),
        Ok(Some(_)) => Err(RowStop::Damaged("invalid temporal atom fault")),
        Err(why) => Err(RowStop::Refusal(why)),
    }
}

/// The temporal step from discovery `source` to a state of `words`: the first successor
/// generated with them, else the stuttering step. `None` where neither reaches them
fn edge_to(
    history: &warpspec_abi::wire::claim::History,
    source: usize,
    from: &[u64],
    words: &[u64],
) -> Option<warpspec_abi::wire::claim::Edge> {
    use warpspec_abi::wire::claim::Edge;
    let row = history.row_of(source as u64)?;
    let real = row.emissions.iter().find(|e| e.candidate.admission.kept() && e.candidate.state == words);
    match real {
        Some(e) => Some(Edge::Real { occurrence: e.occurrence.clone() }),
        None => (from == words).then_some(Edge::Stutter {}),
    }
}

/// The Init occurrence that found discovery `id`, an initial state
fn root_of(history: &warpspec_abi::wire::claim::History, id: usize) -> Option<u64> {
    use warpspec_abi::wire::claim::Admission;
    let mut found = history.roots.iter().enumerate().filter(|(_, r)| r.admission == Admission::New);
    found.nth(id).map(|(at, _)| at as u64)
}

/// A stop the host itself makes on a model it cannot check, as the claim's refusal; any
/// other error stays one
fn refused(e: Report) -> Result<warpspec_abi::wire::claim::SearchExit> {
    use warpspec_abi::StopReason;
    match e.downcast::<crate::HostStop>() {
        Ok(stop) => match stop.reason {
            StopReason::Unsupported | StopReason::NeedSkipLiveness => Ok(crate::generated::claim_refusal(
                stop.message,
                warpspec_abi::wire::claim::Progress::Unavailable,
            )),
            _ => Err(stop.into()),
        },
        Err(e) => Err(e),
    }
}

/// The stop a pruned successor's failing check `code` makes, as the device boundary settles
/// it: a violated invariant is TLC's answer, a sequence cut short or an invariant outside the
/// encoding an encoding limit, and anything else evidence the claim does not carry
fn pruned_failure<P: Spec>(mode: CheckMode, code: u32) -> RowStop {
    use warpspec_abi::packed::{InvFailureKind, decode_inv_code};
    use warpspec_abi::check_order::Fate;
    use warpspec_abi::wire::claim::{Check, ExpansionFault, Predicate};
    let Some(check) = PrunedCheck::from_code(code) else {
        return RowStop::Damaged("invalid pruned check code");
    };
    let code = match check {
        PrunedCheck::Truncated => return RowStop::encoding(warpspec_abi::TRUNCATED_SITE),
        PrunedCheck::Property { index, error } => {
            let fail = if error.is_some() { ActionFail::Error(index) } else { ActionFail::Violated(index) };
            return failed_step::<P>(fail, Fate::Pruned, || error.map(pruned_fault));
        }
        PrunedCheck::Invariant { code, .. } => code,
    };
    let Some(decoded) = decode_inv_code(code) else {
        return RowStop::Damaged("invalid pruned check code");
    };
    let predicate = match decoded.kind {
        InvFailureKind::Overflow if mode == CheckMode::Continue => {
            return RowStop::Refusal("missing continued pruned invariant evidence");
        }
        InvFailureKind::Violated => Predicate::Violated {},
        // a value past the compiled encoding is no verdict of TLC's: the run stops on it
        InvFailureKind::Overflow => Predicate::EncodingOverflow {},
        InvFailureKind::EvalError => Predicate::Unclassified {},
    };
    {
            let which = P::meta()
                .invariant_names
                .get(decoded.index)
                .and_then(|name| {
                    Some(Check {
                        index: u32::try_from(decoded.index).ok()?,
                        name: (*name).to_owned().try_into().ok()?,
                    })
                });
            match which {
                Some(which) => {
                    // the simulator has not run the constraint when it checks the invariant
                    let fate = if matches!(mode, CheckMode::Simulate | CheckMode::Generate) {
                        Fate::Kept
                    } else {
                        Fate::Pruned
                    };
                    RowStop::Fault(ExpansionFault::Check(invariant_check(which, fate, predicate)))
                }
                None => RowStop::Damaged("missing invariant"),
            }
    }
}

/// The stop a failed build makes, by the rules the GPU ordered records follow: an encoding
/// limit names a site table entry or none, an error Next raises names its own sentinel or
/// table entry, one a constraint raises may also name the successor it was evaluated on, and a
/// successor left unassigned, an unknown fault or a site its fault never carries is evidence
/// the claim does not carry
fn failed_build(fault: u32, site: u64, occurrence: warpspec_abi::wire::claim::Occurrence) -> RowStop {
    use warpspec_abi::wire::claim::{ConstraintKind, ExpansionFault, Fault as ClaimFault};
    use warpspec_abi::{FaultKind, SiteRef, classify_site};
    let Some(kind) = FaultKind::from_code(fault) else {
        return RowStop::Damaged("unknown build fault");
    };
    let constraint = ConstraintKind::of(kind.stage());
    let classified = classify_site(site);
    match (kind.raised(), classified) {
        (_, SiteRef::Incomplete) => RowStop::Refusal("missing unassigned successor evidence"),
        (None, SiteRef::Table(_) | SiteRef::None) => RowStop::encoding(site),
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

/// Where TLC's liveness step on discovery `source`, a state `from`, raised, as a claim states it
fn raised_step<P: Spec>(
    history: &warpspec_abi::wire::claim::History,
    source: usize,
    from: &P::St,
    raised: &AtomRaised<P::St>,
) -> Result<warpspec_abi::wire::claim::RaisedStep, RowStop> {
    let (atom, fault) = raised_atom::<P>(raised)?;
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    let on = match raised.on {
        AtomOn::State(t) | AtomOn::Step(_, t) => words(&t),
    };
    let edge = edge_to(history, source, &words(from), &on)
        .ok_or(RowStop::Damaged("a temporal atom raised on no successor"))?;
    Ok(warpspec_abi::wire::claim::RaisedStep { edge, atom, fault })
}

/// TLC's liveness step on discovery `source`, a state `from`, over `kept`, the successors the
/// constraints kept, of which `found` are new
fn liveness_step<P: Spec>(
    recorder: &mut crate::liveness::claim::Recorder<P>,
    found: &[P::St],
    source: usize,
    from: &P::St,
    initial: bool,
    kept: &[(u32, P::St)],
) -> Result<crate::liveness::claim::Next<P::St>> {
    for state in found {
        // a raised atom of a later state waits for TLC's step on the state that found it
        recorder.admit(state, false)?;
    }
    for (id, t) in kept {
        recorder.alias(*id, t)?;
    }
    recorder.expanded(u32::try_from(source)?, from, initial, kept)
}

/// The path through discoveries `ids`, whose words are `states`, from an initial state, by the
/// first successors that reach them
fn finite_path(
    history: &warpspec_abi::wire::claim::History,
    ids: &[u32],
    states: &[Vec<u64>],
) -> Option<warpspec_abi::wire::claim::Path> {
    use warpspec_abi::wire::claim::{Edge, Initial, Path, Step};
    let first = *ids.first()? as usize;
    let mut steps = Vec::with_capacity(ids.len() - 1);
    for (source, step) in ids.iter().zip(states.windows(2)) {
        let Edge::Real { occurrence } = edge_to(history, *source as usize, &step[0], &step[1])? else {
            return None;
        };
        steps.push(Step { occurrence, state: step[1].clone() });
    }
    Some(Path { initial: Initial { ordinal: root_of(history, first)?, state: states.first()?.clone() }, steps })
}

/// The product walk of a fair accepting cycle, whose nodes' states are `states`. A step from
/// a state to itself is claimed as stuttering, which every behavior may do whether or not
/// Next makes it
fn lasso_claim(
    history: &warpspec_abi::wire::claim::History,
    property: &str,
    cycle: &crate::liveness::claim::Cycle,
    states: &[Vec<u64>],
) -> Option<warpspec_abi::wire::claim::Lasso> {
    use warpspec_abi::wire::claim::{Acceptance, Edge, Lasso, Node};
    let next = |i: usize| if i + 1 == cycle.nodes.len() { cycle.close } else { i + 1 };
    let mut nodes = Vec::with_capacity(cycle.nodes.len());
    for (i, &(id, tableau)) in cycle.nodes.iter().enumerate() {
        let (state, to) = (states.get(i)?, next(i));
        let edge = if cycle.nodes[to].0 == id { Edge::Stutter {} } else { edge_to(history, id as usize, state, states.get(to)?)? };
        nodes.push(Node { state: state.clone(), tableau, edge });
    }
    let witnesses: Vec<u64> = cycle.witnesses.iter().map(|&i| i as u64).collect();
    Some(Lasso {
        property: named_check(cycle.check, property)?,
        initial: root_of(history, cycle.nodes.first()?.0 as usize)?,
        nodes,
        close_to: cycle.close as u64,
        acceptance: if witnesses.is_empty() { Acceptance::Unconditional {} } else { Acceptance::Sets { witnesses } },
    })
}

/// The history a stopped search claims: the rows it listed, or where it kept a `trail`, its
/// `last` row and the rows that expanded and discovered `sources`, made again
fn search_evidence<P: Spec>(
    seen: &Discoveries<P>,
    table: &mut crate::explore::ClaimIndex,
    trail: Option<&trail::Trail>,
    last: trail::Last,
    listed: warpspec_abi::wire::claim::History,
    sources: impl IntoIterator<Item = u64>,
) -> Result<warpspec_abi::wire::claim::History> {
    match trail {
        None => Ok(listed),
        Some(trail) => trail::Evidence::new(trail, &seen.states, table, last).history(listed.roots, sources),
    }
}

/// Rows an ordered search expands between two progress counts
const PROGRESS_ROWS: usize = 256;

/// Whether the search's claim lists every row it expands. Another breadth-first search makes
/// the rows its stop needs again, which takes a model that answers alike when asked again
fn whole_history<P: Spec>(request: &warpspec_abi::wire::claim::Request, storage: &crate::Storage) -> bool {
    use warpspec_abi::wire::claim::Search;
    let effects = P::meta().runtime.is_some_and(|rt| rt.one_worker || rt.prints);
    match request.search {
        Search::Bfs => storage.graph || storage.checkpoint.active() || effects,
        // every event of a continued search names its row, and a depth-first one expands a
        // state at several depths
        Search::Continue | Search::Dfid { .. } => true,
        Search::Simulate(_) | Search::Generate(_) => false,
    }
}

pub(crate) fn original_search<P: Spec>(
    seen: &mut Discoveries<P>,
    request: &warpspec_abi::wire::claim::Request,
    storage: &crate::Storage,
) -> Result<warpspec_abi::wire::claim::SearchExit> {
    let numbering = if whole_history::<P>(request, storage) || request.liveness {
        Numbering::Numbered
    } else {
        Numbering::KeysAlone
    };
    let mut table = crate::explore::ClaimIndex::new::<P>(storage, numbering)?;
    let result = search_indexed(seen, request, storage, &mut table)?;
    seen.index = Some(table.summary());
    Ok(result)
}

fn search_indexed<P: Spec>(
    seen: &mut Discoveries<P>,
    request: &warpspec_abi::wire::claim::Request,
    storage: &crate::Storage,
    table: &mut crate::explore::ClaimIndex,
) -> Result<warpspec_abi::wire::claim::SearchExit> {
    use crate::generated::{InitEffects, rt_begin};
    use color_eyre::eyre::eyre;
    use warpspec_abi::check_order::{Fate, InitBatch};
    use warpspec_abi::search_counts::{
        BfsFrontier, BreadthFirst, ExpansionDelta, InitPrefix, VisitEnd, WalkStats,
    };
    use warpspec_abi::wire::claim::{
        Admission, BfsExit, Candidate, ContinueExit, DfidExit, Emission, EngineStop, Event,
        Expansion, ExpansionExit, ExpansionFault, FatalEvent, FinishedCounts, History, InitExit,
        InitFault, InitTail, Initial, InitialCheck, Predicate, Progress, Search, SearchExit,
        FiniteTemporalExit, LassoExit, SimulationExit, Stop, StoppedStep, SuccessorCheck, TemporalNextExit,
        TemporalStatus, Visit, WalkEnd, WalkInit,
    };
    use crate::generated::{BuildOutcome, OrderedWalk};
    use crate::liveness::claim::{Generated, Next, Recorder};
    let mode = request.search.mode();
    let meta = P::meta();
    seen.checkpoint = crate::checkpoint::Session::claim::<P>(&storage.checkpoint, request)?;
    let resume = seen.checkpoint.as_mut().and_then(|ck| ck.take_resume());
    // recovery installs the saved arena first. A fresh run seeds here, before Init
    if let Some(why) = meta.intern.and_then(|h| (h.unanswered)()) {
        return Err(eyre!("cannot initialize the model arena: {why}"));
    }
    let capacity = |stop| match stop {
        crate::explore::IndexStop::Error(e) => Err(e),
        crate::explore::IndexStop::Full(limit) => Ok(SearchExit::Stopped(EngineStop {
            reason: Stop::Capacity { limit }, progress: Progress::Unavailable,
        })),
        crate::explore::IndexStop::MergedView => Ok(crate::generated::claim_refusal(
            "--dfid under the cfg's VIEW merged distinct states, whose representative depends on TLC's discovery order",
            Progress::Unavailable,
        )),
    };
    let damaged = |why: &'static str| SearchExit::Stopped(EngineStop {
        reason: Stop::Internal { message: why.to_owned().try_into().expect("nonempty fault") },
        progress: Progress::Unavailable,
    });
    let batch = mode.init_batch() == InitBatch::Whole;
    use crate::generated::claim_refusal as refusal;
    if request.liveness != meta.live.checks_temporal() {
        return Err(eyre!("the request and the model disagree about temporal checks"));
    }
    if meta.live.on {
        let why = match request.search {
            Search::Continue => Some("PROPERTIES under --continue"),
            Search::Simulate(_) | Search::Generate(_) => Some("PROPERTIES of random walks"),
            Search::Dfid { .. } if request.liveness => Some("temporal PROPERTIES under --dfid"),
            // a recovered search would hold no graph of the levels before it
            Search::Bfs if request.liveness && storage.checkpoint.active() => {
                Some("temporal PROPERTIES of a checkpointed search")
            }
            Search::Bfs | Search::Dfid { .. } => None,
        };
        if let Some(why) = why {
            return Ok(refusal(why, Progress::BeforeInit));
        }
    }
    let mut live = match request.liveness.then(|| storage.live_spill().and_then(|s| Recorder::<P>::new(&s))) {
        None => None,
        Some(Ok(recorder)) => Some(recorder),
        Some(Err(e)) => return refused(e),
    };
    let mut property_bits = vec![0u64; meta.live.state_atoms.max(meta.live.step_atoms).div_ceil(64).max(1)];
    if batch && meta.init_error.is_some() {
        return Ok(refusal("incomplete Init batch", Progress::Unavailable));
    }
    if let Search::Dfid { max_set_size, .. } = request.search
        && meta.init_generated > max_set_size.get()
    {
        return Ok(refusal(
            "depth-first initial states exceed max-set-size",
            Progress::Unavailable,
        ));
    }
    rt_begin::<P>(
        1,
        if batch {
            InitEffects::InitFirst
        } else {
            InitEffects::InOrder
        },
    )?;
    let mut history = History {
        roots: vec![],
        rows: vec![],
    };
    let mut events = Vec::new();
    let walk = matches!(request.search, Search::Generate(_) | Search::Simulate(_));
    use crate::init_order::ClaimRoot;
    use warpspec_abi::wire::claim::UnkeyedInit;
    let init_failure = |checked: Vec<Candidate>, earlier: Vec<Event>, ordinal: u64, failure: InitialCheck| -> Result<SearchExit> {
        let tail = if batch {
            InitTail::Batch {
                remaining: meta
                    .init_generated
                    .checked_sub(ordinal + 1)
                    .ok_or_else(|| eyre!("invalid Init batch"))?,
            }
        } else {
            InitTail::Immediate
        };
        let exit = InitExit { checked, tail, failure: InitFault::Check(failure) };
        Ok(if batch {
            SearchExit::Dfid(DfidExit::InitFailure(exit))
        } else if mode == CheckMode::Continue {
            SearchExit::Continue(ContinueExit::Interrupted { earlier, terminal: Box::new(FatalEvent::Init(exit)) })
        } else {
            SearchExit::Bfs(BfsExit::InitFailure(exit))
        })
    };
    let stopped = |stop: RowStop, progress: Progress| match stop {
        RowStop::Encoding(site) => Ok(SearchExit::Stopped(EngineStop { reason: Stop::Encoding { site }, progress })),
        RowStop::Damaged(why) => Ok(damaged(why)),
        RowStop::Refusal(why) => Ok(refusal(why, progress)),
        RowStop::Storage(_) | RowStop::Fault(_) | RowStop::Unchecked => Err(eyre!("invalid property stop")),
    };
    let mut root_ids = std::collections::HashMap::new();
    for (position, (at, item)) in crate::init_order::claim_roots::<P>(mode).enumerate() {
        let ordinal = u64::from(at);
        // histories require every root, but a walk names the failing state by its
        // original place in the batch, including any passing pruned states before it
        if !walk && ordinal != position as u64 {
            return Ok(refusal(
                "missing Init occurrence",
                crate::init_order::claim_progress::<P>(mode, position as u64, seen.states.len()),
            ));
        }
        let (state, fate) = match item {
            ClaimRoot::Listed(Item::Kept(index)) => (P::init()[index], Fate::Kept),
            ClaimRoot::Listed(Item::Pruned(_)) => return Ok(refusal(
                "missing pruned Init state",
                crate::init_order::claim_progress::<P>(mode, position as u64, seen.states.len()),
            )),
            ClaimRoot::Unkeyed(UnkeyedInit::Pruned { state, .. }) => {
                if !meta.view || state.len() != P::words() {
                    return Ok(damaged("invalid pruned initial row"));
                }
                let mut padded = vec![0; P::W];
                padded[..P::words()].copy_from_slice(&state);
                history.roots.push(Candidate { state, admission: Admission::Pruned });
                (P::load(&padded), Fate::Pruned)
            }
            ClaimRoot::Unkeyed(UnkeyedInit::View { state, fault, .. }) => {
                if !meta.view || meta.init_error != Some(InitStop::View) || ordinal + 1 != meta.init_generated {
                    return Ok(damaged("invalid initial VIEW failure"));
                }
                if mode != CheckMode::Bfs {
                    return Ok(refusal("unsupported initial VIEW failure", Progress::Unavailable));
                }
                history.roots.push(Candidate { state, admission: Admission::BeforeInsertion });
                return Ok(SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                    checked: history.roots,
                    tail: InitTail::Immediate,
                    failure: InitFault::Check(InitialCheck::View { fault }),
                })));
            }
        };
        if !walk && fate == Fate::Kept {
            table.start_row(seen.states.len());
            let mut admitted = match seen.admit(table, mode, state) {
                Ok(admitted) => admitted,
                Err(stop) => return capacity(stop),
            };
            // a claim always lists every root, so a repeated one needs its number
            let key = table.key::<P>(&state);
            match admitted {
                Admitted::New => {
                    root_ids.insert(key, seen.states.len() as u64 - 1);
                }
                Admitted::Repeat(None) => admitted = Admitted::Repeat(root_ids.get(&key).copied()),
                Admitted::Repeat(Some(_)) => {}
            }
            history.roots.push(kept_candidate::<P>(&state, admitted)?);
            if let Admitted::Repeat(discovery) = admitted {
                if let Some(recorder) = &mut live {
                    recorder.alias(u32::try_from(numbered(discovery)?)?, &state)?;
                }
                continue;
            }
            if let Some(recorder) = &mut live
                && let Some(raised) = recorder.admit(&state, true)?
            {
                return match raised_atom::<P>(&raised) {
                    Ok((which, fault)) => init_failure(history.roots, events, ordinal, InitialCheck::Atom { which, fault }),
                    Err(stop) => stopped(stop, crate::init_order::claim_progress::<P>(mode, ordinal + 1, seen.states.len())),
                };
            }
        }
        let Ok(checks) = violations::<P>(mode, true, &state) else {
            return Ok(damaged("invalid initial invariant evidence"));
        };
        for (which, predicate) in checks {
            let failure = InitialCheck::Invariant {
                which,
                fate,
                predicate,
            };
            match request.search {
                // a continued search records no encoding limit that ends it
                Search::Continue if predicate == (Predicate::EncodingOverflow {}) => {
                    return Ok(refusal("missing initial invariant evidence", crate::init_order::claim_progress::<P>(mode, ordinal + 1, seen.states.len())));
                }
                // a walk's replay reads only a false invariant
                Search::Generate(_) | Search::Simulate(_) if predicate == (Predicate::Unclassified {}) => {
                    return Ok(refusal("missing initial invariant evidence", Progress::Unavailable));
                }
                Search::Continue if predicate == (Predicate::Violated {}) => {
                    events.push(Event::Initial { ordinal, failure });
                }
                Search::Bfs | Search::Dfid { .. } | Search::Continue => return init_failure(history.roots, events, ordinal, failure),
                Search::Generate(_) | Search::Simulate(_) => {
                    return Ok(SearchExit::Simulate(SimulationExit {
                        stats: WalkStats {
                            initial: meta.init_generated,
                            generated: meta.init_generated,
                            completed_walks: 0,
                            max_depth_reached: 0,
                            total_depth: 0,
                        },
                        end: WalkEnd::Init(WalkInit::Check {
                            initial: Initial {
                                ordinal,
                                state: state.as_ref()[..P::words()].to_vec(),
                            },
                            failure,
                        }),
                    }));
                }
            }
        }
        match initial_property::<P>(&state, fate, &mut property_bits) {
            Ok(None) => {}
            Ok(Some(failure)) => return init_failure(history.roots, events, ordinal, failure),
            Err(stop) => return stopped(stop, crate::init_order::claim_progress::<P>(mode, ordinal + 1, seen.states.len())),
        }
    }
    drop(root_ids);
    if meta.runtime.is_some() {
        crate::rt::start_rest();
        crate::rt::started();
    }
    if let Some(recorder) = &mut live {
        recorder.start()?;
    }
    if batch && walk && meta.init_generated == 0 {
        return Ok(SearchExit::Simulate(SimulationExit {
            stats: WalkStats {
                initial: meta.init_generated,
                generated: meta.init_generated,
                completed_walks: 0,
                max_depth_reached: 0,
                total_depth: 0,
            },
            end: WalkEnd::EmptyInit,
        }));
    }
    if let Search::Simulate(w) | Search::Generate(w) = &request.search
        && meta.runtime.is_none() && meta.live.action.is_empty()
        && meta.init_error.is_none() && meta.init_generated == P::init().len() as u64
    {
        return walk::search::<P>(w, mode, request.deadlock);
    }
    if meta.init_error.is_some() || meta.init_generated != history.roots.len() as u64 || walk {
        return Ok(refusal(
            "missing search evidence after Init",
            crate::init_order::claim_progress::<P>(
                mode,
                history.roots.len() as u64,
                seen.states.len(),
            ),
        ));
    }
    let prefix = InitPrefix {
        emitted: meta.init_generated,
        inserted: seen.states.len() as u64,
    };
    let mut totals = prefix.close().ok_or_else(|| eyre!("invalid Init counts"))?;
    let mut frontier = BreadthFirst::begin(prefix);
    let mut level_end = seen.states.len();
    let mut level = 1u64;
    let (mut dfid, dfid_max_set_size) = match request.search {
        Search::Dfid {
            bound,
            max_set_size,
        } => (
            Some(crate::dfid::Iterations::begin(bound, level_end, prefix.emitted)?),
            Some(max_set_size.get()),
        ),
        _ => (None, None),
    };
    table.start_level(level_end);
    let mut widest = level_end as u64;
    let mut generated_in = prefix.emitted;
    if let Some(saved) = resume {
        use color_eyre::eyre::ensure;
        let mut level_start = 0;
        let prior = saved.history()?;
        ensure!(prior.roots == history.roots, "checkpoint Init differs");
        for row in prior.rows {
            let index = history.rows.len();
            ensure!(
                row.parent == index as u64 && index < level_end && row.visit == Visit::Dequeue,
                "invalid checkpoint parent"
            );
            let before = seen.states.len();
            table.start_row(before);
            for e in &row.emissions {
                let candidate = &e.candidate;
                ensure!(candidate.state.len() == P::words(), "invalid checkpoint state width");
                let mut words = candidate.state.clone();
                words.resize(P::W, 0);
                let state = P::load(&words);
                for i in 0..meta.var_names.len() {
                    P::decode_var(&state, i)?;
                }
                if candidate.admission != Admission::Pruned {
                    generated_in =
                        generated_in.checked_add(1).ok_or_else(|| eyre!("checkpoint count overflow"))?;
                    let restored = match seen.admit(table, mode, state) {
                        Ok(admitted) => kept_candidate::<P>(&state, admitted)?,
                        Err(stop) => return capacity(stop),
                    };
                    ensure!(restored == *candidate, "inconsistent checkpoint discovery");
                }
            }
            let delta = ExpansionDelta::from_visit(
                row.emissions.len() as u64,
                0,
                (seen.states.len() - before) as u64,
                VisitEnd::Settled,
            )
            .ok_or_else(|| eyre!("invalid checkpoint expansion"))?;
            totals = frontier
                .as_mut()
                .and_then(|f| f.expand(delta))
                .ok_or_else(|| eyre!("invalid checkpoint counters"))?;
            history.rows.push(row);
            if history.rows.len() == level_end {
                level_start = level_end;
                level_end = seen.states.len();
                table.start_level(level_end);
                level = level.checked_add(1).ok_or_else(|| eyre!("checkpoint depth overflow"))?;
                widest = widest.max(totals.queue);
            }
        }
        ensure!(
            saved.tot.depth == level
                && saved.tot.init == prefix.inserted
                && saved.tot.distinct == totals.distinct
                && saved.tot.gen_all == totals.generated
                && saved.states == totals.queue
                && totals.queue > 0
                && history.rows.len() == level_start
                && saved.tot.widest == widest
                && saved.tot.gen_in == generated_in
                && totals.diameter == level,
            "checkpoint counters differ from the search history"
        );
        let mut pending = seen.states.range(history.rows.len()..seen.states.len());
        saved.read_frontier(P::W, |words| {
            for state in words.chunks_exact(P::W) {
                ensure!(
                    pending.next().transpose()?.as_ref().map(AsRef::as_ref) == Some(state),
                    "checkpoint frontier differs from its history"
                );
            }
            Ok(())
        })?;
        ensure!(pending.next().is_none(), "incomplete checkpoint frontier");
    }
    // counts to make rows again from, where the claim does not list every row
    let mut trail = (!whole_history::<P>(request, storage)).then(trail::Trail::default);
    let mut last = trail::Last { row: 0, emitted: 0 };
    let mut expanded = history.rows.len();
    let mut boundary = true;
    let mut rows = crate::explore::OrderedRows::new::<P>(storage, mode);
    loop {
        let (index, visit) = if let Some(iterations) = &mut dfid {
            let Some(next) = iterations.next() else { break };
            table.start_level(iterations.level_start());
            next
        } else if expanded < seen.states.len() {
            (expanded, Visit::Dequeue)
        } else {
            break;
        };
        if dfid.is_none() && index == level_end {
            boundary = true;
            level_end = seen.states.len();
            table.start_level(level_end);
            level = level
                .checked_add(1)
                .ok_or_else(|| eyre!("level overflow"))?;
        }
        if boundary && let Some(trail) = &mut trail {
            trail.level(BfsFrontier {
                initial: prefix.emitted,
                generated: totals.generated,
                distinct: totals.distinct,
                width: ((level_end - index) as u64).try_into()?,
                level: level.try_into()?,
            });
        }
        if boundary && let Some(ck) = &mut seen.checkpoint {
            use warpspec_abi::wire::claim::Checkpoint;
            let current = index..level_end;
            widest = widest.max(current.len() as u64);
            let counts = crate::Totals {
                init: prefix.inserted,
                gen_all: totals.generated,
                gen_in: generated_in,
                distinct: totals.distinct,
                depth: level,
                widest,
            };
            if ck.boundary(&counts, |stage| {
                stage.history(&history)?;
                stage.frontier(P::W, |out| {
                    for state in seen.states.range(current.clone()) {
                        out.put(state?.as_ref())?;
                    }
                    Ok(())
                })
            })? {
                return Ok(SearchExit::Bfs(BfsExit::Paused(Checkpoint {
                    sequence: ck.sequence()?,
                    frontier: BfsFrontier {
                        initial: prefix.emitted,
                        generated: totals.generated,
                        distinct: totals.distinct,
                        width: (current.len() as u64).try_into()?,
                        level: level.try_into()?,
                    },
                })));
            }
        }
        // a report shows each level as it starts, and a wide one as it goes on
        if boundary || expanded.is_multiple_of(PROGRESS_ROWS) {
            crate::progress::publish(match &dfid {
                Some(iterations) => iterations.progress(),
                None => crate::progress::Snapshot::Bfs {
                    depth: level,
                    generated: totals.generated,
                    distinct: totals.distinct,
                    queue: totals.queue,
                    init: Some(prefix.inserted),
                    init_generated: Some(prefix.emitted),
                },
            });
        }
        boundary = false;
        if let Visit::Iteration { depth, .. } = visit { level = depth.get(); }
        if meta.runtime.is_some() {
            crate::rt::set_level(level);
            crate::rt::expand_begin();
        }
        let state = seen.states.get(index)?;
        let before = seen.states.len();
        table.start_row(before);
        if let Some(trail) = &mut trail {
            trail.expanding(index as u64, totals.generated, totals.distinct);
        }
        let mut visit = visit;
        let mut log = RowLog::new(trail.is_none());
        let mut stop = None;
        let mut built = 0u64;
        let mut failed_action = None;
        let mut action_state: Option<(u32, u64)> = None;
        let mut replay = EmissionCounter::default();
        // the kept successors, for the liveness graph
        let mut kept: Vec<(u32, P::St)> = Vec::new();
        let mut found: Vec<P::St> = Vec::new();
        if dfid.is_none() { rows.prepare::<P>(&seen.states, index..level_end)?; }
        let walk = rows.walk::<P>(&state, &mut |b| {
            if b.copies == 0 {
                stop = Some(RowStop::Damaged("malformed original build evidence"));
                return true;
            }
            built = built.saturating_add(u64::from(b.copies));
            if built >= u64::from(u32::MAX) {
                stop = Some(RowStop::Damaged("missing original build evidence"));
                return true;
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
            if let Some(limit) = dfid_max_set_size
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
                BuildOutcome::Kept => {
                    for copy in 0..b.copies {
                        let Some(number) = replay.number(action) else {
                            stop = Some(RowStop::Damaged(ACTIONS_OUT_OF_ORDER));
                            return true;
                        };
                        let admitted = match seen.admit(table, mode, *b.state) {
                            Ok(admitted) => admitted,
                            Err(error) => {
                                stop = Some(RowStop::Storage(error));
                                return true;
                            }
                        };
                        let new = admitted == Admitted::New;
                        let emission = log.emitted;
                        if let Err(e) = log.push(true, || Ok(Emission {
                            occurrence: occurrence(action, number, &b, copy),
                            candidate: kept_candidate::<P>(b.state, admitted)?,
                        })) {
                            stop = Some(RowStop::Storage(e.into()));
                            return true;
                        }
                        if request.liveness {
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
                        let checks = if new { violations::<P>(mode, false, b.state) } else { Ok(vec![]) };
                        let Ok(checks) = checks else {
                            stop = Some(RowStop::Damaged("invalid successor invariant evidence"));
                            return true;
                        };
                        for (which, predicate) in checks {
                            let overflow = predicate == (Predicate::EncodingOverflow {});
                            if overflow && mode == CheckMode::Continue {
                                // a continued search records no stop that ends it
                                stop = Some(RowStop::Unchecked);
                                return true;
                            }
                            let failure = invariant_check(which, Fate::Kept, predicate);
                            if mode == CheckMode::Continue && predicate == (Predicate::Violated {}) {
                                events.push(Event::Successor {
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
                        if let Some(fail) = eval_action_props::<P>(&state, b.state, &mut property_bits) {
                            stop = Some(failed_step::<P>(fail, if new { Fate::Kept } else { Fate::Seen }, || {
                                Fault::from_code(P::step_fault(&state, b.state))
                            }));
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
                BuildOutcome::Pruned { code } => {
                    for copy in 0..b.copies {
                        let Some(number) = replay.number(action) else {
                            stop = Some(RowStop::Damaged(ACTIONS_OUT_OF_ORDER));
                            return true;
                        };
                        if let Err(e) = log.push(false, || Ok(Emission {
                            occurrence: occurrence(action, number, &b, copy),
                            candidate: Candidate {
                                state: b.state.as_ref()[..P::words()].to_vec(),
                                admission: Admission::Pruned,
                            },
                        })) {
                            stop = Some(RowStop::Storage(e.into()));
                            return true;
                        }
                        // every pruned copy is checked, even when the preceding one failed
                        if code != 0 {
                            let failure = pruned_failure::<P>(mode, code);
                            match failure {
                                RowStop::Fault(ExpansionFault::Check(
                                    failure @ SuccessorCheck::Invariant { predicate: Predicate::Violated {}, .. },
                                )) if mode == CheckMode::Continue => {
                                    events.push(Event::Successor {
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
                            let raised = warpspec_abi::FaultKind::from_code(fault)
                                .filter(|kind| !kind.is_pruning())
                                .and_then(|kind| kind.raised())
                                .filter(|r| *r != RaisedKind::Unknown);
                            if meta.view && site == warpspec_abi::GENERATED_SITE
                                && let Some(raised) = raised
                            {
                                if let Err(e) = log.push(true, || Ok(Emission {
                                    occurrence,
                                    candidate: Candidate {
                                        state: b.state.as_ref()[..P::words()].to_vec(),
                                        admission: Admission::BeforeInsertion,
                                    },
                                })) {
                                    stop = Some(RowStop::Storage(e.into()));
                                    return true;
                                }
                                RowStop::Fault(ExpansionFault::Check(SuccessorCheck::View {
                                    fault: warpspec_abi::wire::claim::Fault { site, raised },
                                }))
                            } else {
                                failed_build(fault, site, occurrence)
                            }
                        }
                        None => RowStop::Damaged(ACTIONS_OUT_OF_ORDER),
                    });
                    // DFID checks a constraint once the action's vector is complete, and the
                    // slot's walk ends at the build that raised
                    if dfid_max_set_size.is_some()
                        && matches!(stop, Some(RowStop::Fault(ExpansionFault::Constraint { .. })))
                    {
                        stop = Some(RowStop::Refusal("incomplete depth-first action vector"));
                    }
                    true
                }
                BuildOutcome::Fork => {
                    stop = Some(RowStop::encoding(warpspec_abi::FORK_SITE));
                    true
                }
            }
        });
        let emitted = log.emitted;
        let inserted = (seen.states.len() - before) as u64;
        generated_in = generated_in.checked_add(log.kept).ok_or_else(|| eyre!("generated count overflow"))?;
        last = trail::Last { row: index as u64, emitted };
        expanded += 1;
        if let Some(emissions) = log.listed {
            history.rows.push(Expansion { parent: index as u64, visit, emissions });
        }
        let count = match walk {
            OrderedWalk::Walked(count) => count,
            OrderedWalk::Missing => return Ok(damaged("missing original build evidence")),
            OrderedWalk::Malformed => return Ok(damaged("malformed original build evidence")),
        };
        // a saturated count can hide builds the walk never reported
        if count == u32::MAX || u64::from(count) != built {
            return Ok(damaged("missing original build evidence"));
        }
        // pruned successors count as generated, so only a row with no emission deadlocks
        if stop.is_none() && emitted == 0 && request.deadlock {
            stop = Some(RowStop::Fault(ExpansionFault::Deadlock));
        }
        match stop {
            None => {}
            Some(RowStop::Storage(error)) => return capacity(error),
            Some(RowStop::Fault(mut failure)) => {
                if let ExpansionFault::Check(SuccessorCheck::Unclassified { fate: Fate::Kept, later, .. }) = &mut failure {
                    *later = later_successors(&seen.states, table, &state, emitted)?;
                }
                if let (Search::Dfid { .. }, ExpansionFault::Next { occurrence, .. }) = (&request.search, &failure) {
                    let last = history.rows.last().expect("failed row");
                    if last.emissions.last().is_some_and(|e| e.occurrence.action == occurrence.action)
                    {
                        return Ok(refusal("missing depth-first action replay evidence", Progress::Unavailable));
                    }
                }
                history = search_evidence(seen, table, trail.as_ref(), last, history, [])?;
                let step = match &mut live {
                    None => None,
                    Some(recorder) => {
                        let next = match liveness_step(recorder, &found, index, &state, (index as u64) < prefix.inserted, &kept) {
                            Ok(next) => next,
                            Err(e) => return refused(e),
                        };
                        seen.liveness = Some(recorder.stats());
                        Some(match next {
                            Next::Passed => StoppedStep::Passed,
                            Next::Atom(raised) => match raised_step::<P>(&history, index, &state, &raised) {
                                Ok(raised) => StoppedStep::Raised(raised),
                                Err(stop) => return stopped(stop, Progress::Unavailable),
                            },
                            Next::Safety { .. } => {
                                return Ok(refusal(
                                    "a safety-temporal violation the liveness step met after the search stopped, which TLC reports as a second error",
                                    Progress::Unavailable,
                                ));
                            }
                        })
                    }
                };
                let exit = ExpansionExit { history, failure, step };
                return Ok(if dfid.is_some() {
                    SearchExit::Dfid(DfidExit::ExpansionFailure(exit))
                } else if mode == CheckMode::Continue {
                    SearchExit::Continue(ContinueExit::Interrupted {
                        earlier: events,
                        terminal: Box::new(FatalEvent::Expansion(exit)),
                    })
                } else {
                    SearchExit::Bfs(BfsExit::ExpansionFailure(exit))
                });
            }
            Some(RowStop::Unchecked) => {
                let delta =
                    ExpansionDelta::from_visit(emitted, 0, inserted, VisitEnd::Inserted);
                let progress = delta.filter(|_| dfid.is_none())
                    .and_then(|d| frontier.as_mut()?.expand(d))
                    .map_or(Progress::Unavailable, Progress::WorkerStop);
                return Ok(refusal("missing successor invariant evidence", progress));
            }
            Some(RowStop::Encoding(site)) => {
                let delta = ExpansionDelta::from_visit(emitted, 0, inserted, VisitEnd::Settled);
                let progress = delta.filter(|_| dfid.is_none())
                    .and_then(|d| frontier.as_mut()?.expand(d))
                    .filter(|counts| counts.reachable())
                    .map_or(Progress::Unavailable, Progress::WorkerStop);
                return Ok(SearchExit::Stopped(EngineStop {
                    reason: Stop::Encoding { site },
                    progress,
                }));
            }
            Some(RowStop::Damaged(why)) => return Ok(damaged(why)),
            Some(RowStop::Refusal(why)) => return Ok(refusal(why, Progress::Unavailable)),
        }
        if let Some(recorder) = &mut live {
            let next = match liveness_step(recorder, &found, index, &state, (index as u64) < prefix.inserted, &kept) {
                Ok(next) => next,
                Err(e) => return refused(e),
            };
            match next {
                Next::Passed => {}
                Next::Atom(raised) => {
                    history = search_evidence(seen, table, trail.as_ref(), last, history, [])?;
                    let raised = match raised_step::<P>(&history, index, &state, &raised) {
                        Ok(raised) => raised,
                        Err(stop) => return stopped(stop, Progress::Unavailable),
                    };
                    seen.liveness = Some(recorder.stats());
                    return Ok(SearchExit::Bfs(BfsExit::TemporalNext(TemporalNextExit { history, raised })));
                }
                Next::Safety { check, path } => {
                    let property = named_check(check, meta.live.checks[check].0)
                        .ok_or_else(|| eyre!("missing temporal property"))?;
                    let status = if expanded < seen.states.len() {
                        TemporalStatus::Partial
                    } else {
                        TemporalStatus::Complete
                    };
                    // the last state of a path has no step from it
                    let sources = path[..path.len().saturating_sub(1)].iter().map(|&id| u64::from(id));
                    history = search_evidence(seen, table, trail.as_ref(), last, history, sources)?;
                    let states = path.iter().map(|&id| seen.states.words(id as usize)).collect::<Result<Vec<_>>>()?;
                    let path = finite_path(&history, &path, &states)
                        .ok_or_else(|| eyre!("a finite temporal counterexample leaves the search"))?;
                    seen.liveness = Some(recorder.stats());
                    let exit = FiniteTemporalExit { history, property, path, status };
                    return Ok(SearchExit::Bfs(BfsExit::SafetyTemporal(exit)));
                }
            }
        }
        if let Some(iterations) = &mut dfid {
            iterations.expanded(index, history.rows.last().expect("just pushed"))?;
            continue;
        }
        let delta = ExpansionDelta::from_visit(emitted, 0, inserted, VisitEnd::Settled)
            .ok_or_else(|| eyre!("invalid expansion counts"))?;
        totals = frontier
            .as_mut()
            .and_then(|f| f.expand(delta))
            .ok_or_else(|| eyre!("invalid BFS counts"))?;
    }
    if let Some(recorder) = live {
        let pruned = history.roots.iter().filter(|c| c.admission == Admission::Pruned).count() as u64;
        let generated = Generated { all: totals.generated, kept: generated_in - pruned };
        let threads = storage.workers.map_or(1, std::num::NonZeroUsize::get);
        let (cycle, stats) = match recorder.finish(threads, generated) {
            Ok(finished) => finished,
            Err(e) => return refused(e),
        };
        seen.liveness = Some(stats);
        if let Some(cycle) = cycle {
            let sources = cycle.nodes.iter().map(|&(id, _)| u64::from(id));
            history = search_evidence(seen, table, trail.as_ref(), last, history, sources)?;
            let states = cycle.nodes.iter().map(|&(id, _)| seen.states.words(id as usize)).collect::<Result<Vec<_>>>()?;
            let lasso = lasso_claim(&history, meta.live.checks[cycle.check].0, &cycle, &states)
                .ok_or_else(|| eyre!("a temporal counterexample leaves the search"))?;
            return Ok(SearchExit::Bfs(BfsExit::Lasso(LassoExit { history, lasso, status: TemporalStatus::Complete })));
        }
    }
    Ok(if let Some(iterations) = dfid {
        SearchExit::Dfid(iterations.finish())
    } else if mode == CheckMode::Continue {
        SearchExit::Continue(ContinueExit::Finished {
            violations: events,
            counts: FinishedCounts::Recorded(history),
        })
    } else {
        SearchExit::Bfs(if storage.graph {
            BfsExit::Recorded(history)
        } else {
            BfsExit::Finished { totals, roots: prefix.inserted }
        })
    })
}

// ---------------------------------------------------------------------------
// Comprehensive unit tests covering every TLC check-order & stop-precedence edge case
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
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
                    checks: &[],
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
            simulator_init_safety::<MockModel>(PrunedChecks::Unchecked, Candidates::Every)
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
    fn continue_init_walk_accumulates_nonfatal_pruned_and_kept_failures() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let mut hits = Vec::new();
        let walk = walk_init_continue::<MockModel>(None, |at, code| hits.push((at, code)));
        assert_eq!(walk.end, ContinueInitEnd::Done);
        // Kept(0) ([10]) and Kept(2) ([20]) are distinct; Kept(1) ([11]) shares orbit with Kept(0).
        assert_eq!(walk.kept, vec![[10], [20]]);
        assert_eq!(walk.gen_in, 3);
        // Place 0: Pruned(0) fails InvB (2); Place 3: Kept(2) fails both InvA (1) and InvC (3).
        assert_eq!(hits, vec![(0, 2), (3, 1), (3, 3)]);
    }

    #[test]
    fn continue_ranking_and_fatal_precedence() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let mut fs = vec![
            ContinueFailure::Deadlock,
            ContinueFailure::Overflow,
            ContinueFailure::Invariant(2 | INV_EVAL),
            ContinueFailure::Invariant(3),
            ContinueFailure::Invariant(1 | INV_OVF),
            ContinueFailure::Invariant(1),
        ];
        fs.sort_by_key(|&f| rank_continue(f));
        assert_eq!(
            fs,
            vec![
                ContinueFailure::Invariant(1),
                ContinueFailure::Invariant(3),
                ContinueFailure::Invariant(2 | INV_EVAL),
                ContinueFailure::Invariant(1 | INV_OVF),
                ContinueFailure::Overflow,
                ContinueFailure::Deadlock,
            ]
        );
        assert!(!is_continue_fatal(ContinueFailure::Invariant(1)));
        assert!(is_continue_fatal(ContinueFailure::Invariant(2 | INV_EVAL)));
        assert!(is_continue_fatal(ContinueFailure::Invariant(1 | INV_OVF)));
        assert!(is_continue_fatal(ContinueFailure::Overflow));
        assert!(is_continue_fatal(ContinueFailure::Deadlock));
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
        assert_eq!(pruned_fault(PrunedRaise::Eval), Fault::Eval);
        assert_eq!(pruned_fault(PrunedRaise::Assert), Fault::Assert);
        assert_eq!(pruned_fault(PrunedRaise::Overflow), Fault::Overflow);
        let (fail, to) = ActionFail::pruned::<MockModel>(PRUNED_PROP | INV_EVAL | INV_OVF | 1)
            .expect("a PROPERTY conjunct's failure");
        assert_eq!(fail, ActionFail::Error(0));
        assert!(matches!(to, StepTo::Pruned { error: Some(Fault::Assert), .. }));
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
    fn ordered_step_continue_fatal_records_nonfatal_before_fatal_stop() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // State 107 emits [20] (non-fatal InvA) then [21] (fatal EvalError InvB).
        let mut seen = FpSet::default();
        let mut step = OrderedStep::<MockModel, _, _, _>::new(
            StepConfig::continue_fatal(true),
            [107],
            |fp| seen.insert(fp),
            MockModel::fingerprint,
            |_, fp| fp,
        );
        let from = ExpandFrom::now::<MockModel>();
        let n = MockModel::successors(&[107], false, &mut step);
        step.finish_state(&[107], n, &from);
        assert!(matches!(
            step.stop,
            Some(OrderedStop::Safety(SafetyStop::Invariant(c))) if c == (2 | INV_EVAL)
        ));
        assert_eq!(step.nonfatal_invs.iter().copied().collect::<Vec<_>>(), vec![1]);
        assert_eq!(step.next, vec![[20]]);
        assert_eq!((step.gen_all, step.added, step.unqueued), (2, 2, 1));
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

        // DFID Beside and overflow-vs-invariant precedence:
        assert_eq!(Beside::of(Some(0), 0, false), Beside::Before);
        assert_eq!(Beside::of(Some(0), 0, true), Beside::Tied);
        assert_eq!(Beside::of(Some(2), 1, false), Beside::No);
        assert!(overflow_beats_invariant(Some(Fault::Eval)));
        assert!(overflow_beats_invariant(Some(Fault::Assert)));
        assert!(overflow_beats_invariant(Some(Fault::Module)));
        assert!(!overflow_beats_invariant(Some(Fault::Overflow)));
        assert!(!overflow_beats_invariant(None));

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

        // Fixed-table late failure weighing: pre-full failures beat late failures.
        assert_eq!(
            weigh(ERR_INVARIANT | ERR_TABLE_FULL, 2, Faults { err: ERR_DEADLOCK, inv: 0 }),
            (ERR_INVARIANT | ERR_TABLE_FULL, 2)
        );
        assert_eq!(
            weigh(ERR_TABLE_FULL, 0, Faults { err: ERR_INVARIANT, inv: 1 }),
            (ERR_TABLE_FULL | ERR_INVARIANT, 1)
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

        // --continue post-walk error: Eval and Constraint report message; View returns None.
        assert_eq!(
            post_init_continue_error::<MockInitStop<0>>(),
            Some("Evaluating Init failed: div0")
        );
        assert_eq!(
            post_init_continue_error::<MockInitStop<1>>(),
            Some("Evaluating Init failed: constraint")
        );
        assert_eq!(post_init_continue_error::<MockInitStop<2>>(), None);
    }

    #[test]
    fn spill_level_gate_enforces_init_stop_before_level_one() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let gate = SpillLevelGate::new(true, true);
        let err = gate.check_level::<MockInitStop<1>>(0, 0).unwrap_err();
        assert!(err.downcast_ref::<InitError>().is_some());
    }

    #[test]
    fn too_large_replay_marks_mixed_and_table_full_levels_ambiguous() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let ambiguous = |err: u64, inv: u32, multi_inv: bool, sym: bool| -> bool {
            let e = if sym {
                settle_level_stop::<MockModel>(err, inv, multi_inv, || StopReplay::TooLarge)
                    .unwrap_err()
            } else {
                settle_level_stop::<MockInitStop<0>>(err, inv, multi_inv, || StopReplay::TooLarge)
                    .unwrap_err()
            };
            e.downcast_ref::<RecountLimit>()
                .expect("RecountLimit")
                .ambiguous
        };

        // Single spec error without table overflow is unambiguous unless multiple invariants apply.
        assert!(!ambiguous(ERR_DEADLOCK, 0, false, false));
        assert!(!ambiguous(ERR_ENCODING, 0, false, false));
        assert!(!ambiguous(ERR_INVARIANT, 1, false, false));
        assert!(ambiguous(ERR_INVARIANT, 1, true, false));

        // Any two distinct spec error kinds leave TLC's first failure unknown.
        assert!(ambiguous(ERR_DEADLOCK | ERR_INVARIANT, 1, false, false));
        assert!(ambiguous(ERR_DEADLOCK | ERR_ENCODING, 0, false, false));
        assert!(ambiguous(ERR_INVARIANT | ERR_ENCODING, 1, false, false));

        // A full table beside any spec error may have skipped or masked an earlier failure,
        // both under full_stops (SYMMETRY/VIEW/runtime) and on plain multi-worker tables.
        for sym in [false, true] {
            assert!(ambiguous(ERR_TABLE_FULL | ERR_DEADLOCK, 0, false, sym));
            assert!(ambiguous(ERR_TABLE_FULL | ERR_ENCODING, 0, false, sym));
            assert!(ambiguous(ERR_TABLE_FULL | ERR_INVARIANT, 1, false, sym));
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

        struct Scripted<const DENSE: bool = false>;

        impl<const DENSE: bool> Spec for Scripted<DENSE> {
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
                if DENSE { &DENSE_META } else { &META }
            }

            fn init() -> &'static [Self::St] {
                static INIT: [[u64; 1]; 1] = [[0]];
                &INIT
            }

            fn load(w: &[u64]) -> Self::St {
                [w[0]]
            }

            fn successors<K: GenSink<Self::St>>(_: &Self::St, _: bool, _: &mut K) -> u32 {
                unreachable!("the claim search walks ordered builds")
            }

            // x = 9 violates Inv
            fn invariants_hold(s: &Self::St) -> u32 {
                u32::from(s[0] == 9)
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
        fn settle_with(builds: Vec<(u32, u32, BuildOutcome, u64)>, count: Count, search: Search, deadlock: bool) -> SearchExit {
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
            original_search::<Scripted>(&mut Discoveries::new(&Default::default()).unwrap(), &request, &Default::default()).unwrap()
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
                SearchExit::Stopped(EngineStop { reason: Stop::Refusal { reason }, .. }) => reason.as_str(),
                other => panic!("{other:?}"),
            }
        }

        fn encoding(exit: &SearchExit) -> u64 {
            match exit {
                SearchExit::Stopped(EngineStop { reason: Stop::Encoding { site }, .. }) => site.get(),
                other => panic!("{other:?}"),
            }
        }

        fn expansion(exit: &SearchExit) -> &warpspec_abi::wire::claim::ExpansionExit {
            match exit {
                SearchExit::Bfs(BfsExit::ExpansionFailure(e)) => e,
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
            use warpspec_abi::{INV_EVAL_ERROR, MULT_MAX, PRUNED_TRUNCATED};

            for (copies, outcome, count, malformed) in [
                (1, KEPT, Count::Exact, true),
                (1, KEPT, Count::Saturated, false),
                (1, KEPT, Count::OneShort, false),
                (0, KEPT, Count::Exact, false),
                (MULT_MAX + 1, KEPT, Count::Exact, false),
                (1, BuildOutcome::Fork, Count::Exact, false),
                (1, BuildOutcome::Failed { fault: FAULT_EVAL, site: 0 }, Count::Exact, false),
                (1, BuildOutcome::Pruned { code: PRUNED_TRUNCATED }, Count::Exact, false),
                (1, BuildOutcome::Pruned { code: INV_EVAL_ERROR | 1 }, Count::Exact, false),
            ] {
                SCRIPT.with_borrow_mut(|s| *s = Script { builds: vec![(0, copies, outcome, 1)], count, malformed });
                assert!(expansion::<Scripted>().is_err(), "{copies} {outcome:?}");
            }
        }

        /// A pruned successor its slot cut short holds no value to check, which stops matching
        /// only while a check is on, as the interpreter checks a pruned state only then
        #[test]
        fn conform_stops_on_a_cut_pruned_successor_only_while_checking() {
            use crate::conform::{Match, MatchOptions, observe::RawLog, reply};
            use crate::generated::WithModel;
            use warpspec_abi::PRUNED_TRUNCATED;

            let log = RawLog::parse("[{},{}]").unwrap();
            for no_invariants in [true, false] {
                SCRIPT.with_borrow_mut(|s| *s = Script {
                    builds: vec![(0, 1, BuildOutcome::Pruned { code: PRUNED_TRUNCATED }, 2), (0, 1, KEPT, 1)],
                    count: Count::Exact,
                    malformed: false,
                });
                let options = MatchOptions { hidden: 0, no_stutter: true, no_invariants, max_frontier: 1, nearest: 1, behavior: false };
                let report = reply(Match { log: &log, options: &options, skip_liveness: false }.run::<Scripted>()).unwrap();
                if no_invariants {
                    assert_eq!(report["status"], "ok", "{report}");
                    let answer = &report["conform"];
                    assert_eq!(answer["verdict"], "conforms");
                    assert_eq!(answer["explored"], 2);
                    assert_eq!(answer["matched"], 2);
                    assert_eq!(answer["frontier"], 1);
                } else {
                    assert_eq!(report["status"], "incomplete", "{report}");
                    assert!(report.get("conform").is_none(), "{report}");
                }
            }
        }

        #[test]
        fn replay_coordinates_count_each_tlc_action_and_every_copy() {
            let _runtime = crate::rt::test_support::runtime_alone();
            // A twice (the second build with 2 copies), B once: TLC actions 0, 0, 0, 1
            let exit = settle_with(vec![(0, 1, KEPT, 1), (0, 2, KEPT, 2), (1, 1, KEPT, 9)], Count::Exact, Search::Bfs, false);
            let e = expansion(&exit);
            let row: Vec<_> = e.history.rows[0].emissions.iter().map(|e| (e.occurrence.clone(), e.candidate.admission.clone())).collect();
            assert_eq!(
                row,
                [
                    (at(0, 0), Admission::New),
                    (at(0, 1), Admission::New),
                    (Occurrence { emission: 2, copy: 1, ..at(0, 1) }, Admission::Seen { discovery: 2 }),
                    (at(1, 0), Admission::New),
                ]
            );
            assert!(matches!(&e.failure, ExpansionFault::Check(SuccessorCheck::Invariant { which, fate: Fate::Kept, .. }) if which.name.as_str() == "Inv"));
            // actions out of order, or a slot naming none, cannot be replayed
            assert_eq!(damage(&settle(vec![(1, 1, KEPT, 1), (0, 1, KEPT, 2)])), ACTIONS_OUT_OF_ORDER);
            assert_eq!(damage(&settle(vec![(2, 1, KEPT, 1)])), "missing TLC action evidence");
            assert_eq!(damage(&settle(vec![(3, 1, KEPT, 1)])), "missing TLC action evidence");
        }

        fn indexed_claim(storage: &crate::Storage, word: u64) -> SearchExit {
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
            original_search::<Scripted<true>>(&mut Discoveries::new(storage).unwrap(), &request, storage).unwrap()
        }

        #[test]
        fn bitmap_returns_the_original_discovery() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let exit = indexed_claim(&Default::default(), 255);
            let row = &expansion(&exit).history.rows[0];
            assert_eq!(row.emissions[0].candidate.admission, Admission::New);
            assert_eq!(row.emissions[1].candidate.admission, Admission::Seen { discovery: 1 });
            assert_eq!(row.emissions[2].candidate.state, [9]);
        }

        #[test]
        fn wide_claims_keep_colliding_low_words_after_the_index_moves_to_disk() {
            let _runtime = crate::rt::test_support::runtime_alone();
            use crate::{Storage, StorageTable};
            let dir = std::env::temp_dir().join(format!("warpspec-wide-{}", std::process::id()));
            // x = 256 has the same low hash as the root but a different high word
            for spill in [None, Some((dir.clone(), 32))] {
                let storage = Storage { table: StorageTable::Wide, spill, ..Default::default() };
                let exit = indexed_claim(&storage, 256);
                let row = &expansion(&exit).history.rows[0];
                assert_eq!(row.emissions[0].candidate.admission, Admission::New);
                assert_eq!(row.emissions[1].candidate.admission, Admission::Seen { discovery: 1 });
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
                e.history.rows[0].emissions[1],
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
                    predicate: Predicate::EncodingOverflow {},
                })
            );
            assert_eq!(e.history.rows[0].emissions[1].candidate, Candidate { state: vec![5], admission: Admission::Pruned });
            // the code of a raised invariant keeps no class, which the claim says
            for (search, mode) in [(Search::Bfs, CheckMode::Bfs), (Search::Continue, CheckMode::Continue)] {
                let exit = settle_with(
                    vec![(0, 1, KEPT, 1), (1, 1, BuildOutcome::Pruned { code: 1 | INV_EVAL }, 5)],
                    Count::Exact,
                    search,
                    false,
                );
                let e = match (&exit, mode) {
                    (SearchExit::Continue(warpspec_abi::wire::claim::ContinueExit::Interrupted { earlier, terminal }), CheckMode::Continue) => {
                        assert!(earlier.is_empty());
                        let warpspec_abi::wire::claim::FatalEvent::Expansion(e) = &**terminal else { panic!("{exit:?}") };
                        e
                    }
                    _ => expansion(&exit),
                };
                assert_eq!(
                    e.failure,
                    ExpansionFault::Check(SuccessorCheck::Unclassified {
                        which: Check { index: 0, name: "Inv".to_owned().try_into().unwrap() },
                        fate: Fate::Pruned,
                        later: vec![],
                    })
                );
            }
            assert_eq!(damage(&pruned(PRUNED_PROP | 1)), "missing action property");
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

        #[test]
        fn a_failed_build_settles_as_the_gpu_records_do() {
            let _runtime = crate::rt::test_support::runtime_alone();
            let failed = |fault, site| settle(vec![(0, 1, KEPT, 1), (0, 1, BuildOutcome::Failed { fault, site }, 0)]);
            // an error Next raises, at the occurrence after the kept one
            for site in [0, 3, warpspec_abi::COMPOSED_SITE] {
                let exit = failed(FAULT_EVAL | FAULT_MODULE, site);
                let e = expansion(&exit);
                assert_eq!(e.failure, ExpansionFault::Next { occurrence: at(0, 1), fault: ClaimFault { site, raised: RaisedKind::Module } });
                assert_eq!(e.history.rows[0].emissions.len(), 1);
            }
            let exit = failed(FAULT_ASSERT, 0);
            assert!(matches!(expansion(&exit).failure, ExpansionFault::Next { fault: ClaimFault { raised: RaisedKind::Assert, .. }, .. }));
            // encoding limits name a site table entry or none
            assert_eq!(encoding(&failed(FAULT_OVERFLOW, 4)), 4);
            assert_eq!(encoding(&failed(FAULT_OVERFLOW, warpspec_abi::NO_SITE)), warpspec_abi::NO_SITE);
            for site in [0, warpspec_abi::COMPOSED_SITE, warpspec_abi::GENERATED_SITE, warpspec_abi::FORK_SITE, warpspec_abi::TRUNCATED_SITE] {
                assert_eq!(damage(&failed(FAULT_OVERFLOW, site)), "invalid encoding limit site");
            }
            for site in [warpspec_abi::GENERATED_SITE, warpspec_abi::NO_SITE, warpspec_abi::FORK_SITE, warpspec_abi::TRUNCATED_SITE] {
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
                    assert_eq!(e.history.rows[0].emissions.len(), 1);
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
            let exit = original_search::<Scripted>(&mut Discoveries::new(&Default::default()).unwrap(), &request, &Default::default()).unwrap();
            assert_eq!(damage(&exit), "malformed original build evidence");
        }

    }
}
