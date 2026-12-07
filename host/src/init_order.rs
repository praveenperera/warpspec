//! Init's states in the order TLC generates them
//!
//! The generated model lists the initial states the search keeps (`init()`) apart from the
//! failures of those the CONSTRAINT prunes (`SpecMeta::init_pruned`), and gives each its place
//! in Init's order (`SpecMeta::init_replay`). TLC checks each state as Init generates it, does
//! Init's prints and register writes as it goes, and stops at the first failure, so a search
//! that keeps TLC's verdict, counts and prints walks them here in that order

use std::collections::HashSet;

use color_eyre::eyre::Result;
use serde_json::{Value, json};

use crate::generated::{PrunedFail, Spec};
use crate::spill::SeedChecks;
use crate::trace::PrunedChecks;
use crate::{ERR_ENCODING, ERR_INVARIANT};

/// One of Init's states, as the generated model lists it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    /// `init()[i]`, a state the search keeps
    Kept(usize),
    /// `init_pruned[j]`, a state the CONSTRAINT prunes that fails a check TLC makes on it
    Pruned(usize),
}

/// Init's kept states and pruned failures in Init's order, each with its place there: how many
/// initial states Init generated before it. A model that gives no places lists its kept
/// states first
pub fn items<P: Spec>() -> Vec<(u32, Item)> {
    let (kept, pruned) = (P::init().len(), P::meta().init_pruned.len());
    let replay = P::meta().init_replay;
    // the model ABI and the generator give a place for each, or none
    debug_assert!(match replay {
        crate::generated::InitReplay::Indexed(at) => at.is_empty() || at.len() == kept + pruned,
        crate::generated::InitReplay::AllBeforeFirstCheck => true,
    });
    let place = |k: usize| replay.place(k);
    let mut v: Vec<(u32, Item)> = (0..kept).map(|i| (place(i), Item::Kept(i))).chain((0..pruned).map(|j| (place(kept + j), Item::Pruned(j)))).collect();
    // stable, so a kept state and a pruned one never share a place, but a kept state that
    // repeats an earlier one's place keeps its order
    v.sort_by_key(|&(at, _)| at);
    v
}

/// The first failure a search that stops at it meets in Init, `F` saying how it failed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop<F> {
    /// Its place in Init's order
    pub at: u32,
    /// The state that failed
    pub item: Item,
    /// How it failed
    pub fail: F,
}

/// What TLC has counted when it stops inside Init at a failure
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cutoff {
    /// Init's states generated up to and including the failing one, pruned ones too
    pub generated: u64,
    /// The distinct kept states among them, the failing one too when the search keeps it, all
    /// still on the queue
    pub distinct: u64,
}

impl<F> Stop<F> {
    /// What TLC has counted when it stops at this failure, as an exhaustive search keeps
    /// one state of each fingerprint class
    pub fn cutoff<P: Spec>(&self) -> Cutoff {
        let init = P::init();
        let mut seen = HashSet::with_capacity(init.len());
        for (_, item) in items::<P>() {
            if let Item::Kept(i) = item {
                seen.insert(P::fingerprint(&init[i]));
            }
            if item == self.item {
                break;
            }
        }
        Cutoff { generated: (u64::from(self.at) + 1).min(P::meta().init_generated), distinct: seen.len() as u64 }
    }

    /// The error evaluating the PROPERTY's initial predicate whose atom `live_state` names by
    /// its 1-based `code` raised on this state, with what TLC had counted when it stopped
    pub fn property_error<P: Spec>(&self, code: u32) -> PropertyError {
        PropertyError::at::<P>(code, self.cutoff::<P>())
    }
}

impl PropertyError {
    /// The error evaluating the state atom `live_state` names by its 1-based `code` raised on
    /// an initial state, TLC having counted `cutoff` when it stopped
    pub fn at<P: Spec>(code: u32, cutoff: Cutoff) -> Self {
        let atom = code.checked_sub(1).and_then(|a| P::meta().live.atom_names.get(a as usize)).copied().unwrap_or("?");
        Self { atom, cutoff }
    }
}

/// Number of distinct fingerprints among `P::init()`
pub fn distinct_init<P: Spec>() -> u64 {
    let init = P::init();
    let mut seen = HashSet::with_capacity(init.len());
    for s in init {
        seen.insert(P::fingerprint(s));
    }
    seen.len() as u64
}

impl Cutoff {
    /// The runner's `stopped_bfs`: TLC's totals after an error inside Init, at depth 1 with
    /// the distinct states on the queue and no count of initial states, as Init never finished
    pub fn stopped_bfs(self) -> Value {
        json!({"depth": 1, "generated": self.generated, "distinct": self.distinct, "queue": self.distinct, "init": null})
    }
}

/// An error evaluating a PROPERTY's initial predicate on an initial state, which stops TLC
/// inside Init, as an error evaluating an invariant there does
#[derive(Debug)]
pub struct PropertyError {
    /// The predicate's atom, as the model labels it
    pub atom: &'static str,
    /// What TLC had counted when it stopped
    pub cutoff: Cutoff,
}

impl std::fmt::Display for PropertyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "checker error: error evaluating liveness atom {}{}", self.atom, crate::generated::INIT_SUFFIX)
    }
}

impl std::error::Error for PropertyError {}

/// Which of Init's kept states a walk checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Candidates {
    /// The first state of each fingerprint class, as an exhaustive search keeps one state of
    /// a SYMMETRY or VIEW class and TLC checks only that one
    Distinct,
    /// Every kept state Init generates, as the simulator may start a behavior from any of
    /// them and TLC's simulator checks each
    Every,
}

/// How an initial state fails a safety check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Safety {
    /// The error bit it sets: `ERR_INVARIANT`, or `ERR_ENCODING` for a sequence the
    /// CONSTRAINT's state cut short
    pub err: u64,
    /// Its `invariants_hold` code, 0 for an encoding error
    pub inv: u32,
}

/// How an initial state fails the checks a run with a liveness pass makes on it once its
/// temporal atoms are evaluated: its invariants, then each PROPERTY's state-predicate conjuncts
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Live {
    Safety(Safety),
    /// The PROPERTY's conjunct at this index of `live.init` is false
    Property(usize),
    /// Evaluating a PROPERTY's initial-state conjunct failed: the code `live_state` gives,
    /// 1 + its atom
    Error(u32),
}

/// How TLC's pass over Init with a liveness pass stops at an initial state: on a kept state
/// new to its fingerprint set, it evaluates the temporal atoms its liveness graph needs first,
/// then on any state it has not checked its invariants and PROPERTY conjuncts
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveFail {
    /// A check failed or raised
    Check(Live),
    /// Evaluating an ordinary temporal state atom raised: the code `live_state` gives,
    /// 1 + its atom
    Temporal(u32),
}

/// How a run with a liveness pass ends inside Init, as TLC's passes over it decide.
///
/// TLC checks each initial state as Init generates it ([`LiveFail`]) and stops at the first
/// failure. When that is a temporal atom's error, TLC prints it and computes Init again with
/// every state checked, its fingerprint set kept, so the temporal atoms are evaluated only on
/// kept states the first pass never reached: that second pass decides what TLC reports with
/// the atom's error, and the counts it stops with
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveInit {
    /// Every state passes
    Passed,
    /// A check fails or raises on this state, before any temporal atom raised
    Failed(Stop<Live>),
    /// A temporal atom raised on the kept state at `atom`'s place
    Raised {
        /// The state, with the atom's `live_state` code
        atom: Stop<u32>,
        /// Where TLC's second pass stopped, if it did, and what it had counted there or at its end
        replay: Option<Stop<LiveFail>>,
        /// What TLC had counted when the second pass stopped or ended
        cutoff: Cutoff,
    },
}

impl LiveInit {
    /// The place in Init's order where TLC's first pass over Init stops, past which it does
    /// none of Init's effects; None where every state passes
    pub fn stop_at(&self) -> Option<u32> {
        match self {
            Self::Passed => None,
            Self::Failed(stop) => Some(stop.at),
            Self::Raised { atom, .. } => Some(atom.at),
        }
    }
}

/// The safety failure, if any, a pruned initial state's code gives
fn pruned_safety<P: Spec>(code: u32) -> Option<Safety> {
    match PrunedFail::parse::<P>(code) {
        PrunedFail::Invariant(inv) => Some(Safety { err: ERR_INVARIANT, inv }),
        PrunedFail::Truncated => Some(Safety { err: ERR_ENCODING, inv: 0 }),
        // the liveness pass's, which a safety search leaves
        PrunedFail::Property { .. } => None,
    }
}

/// The safety failure, if any, of a kept initial state
fn kept_safety<P: Spec>(s: &P::St) -> Option<Safety> {
    match P::invariants_hold(s) {
        0 => None,
        inv => Some(Safety { err: ERR_INVARIANT, inv }),
    }
}

/// Outcome of admitting a kept initial state into a table during Init's ordered walk
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Admit {
    /// Fingerprint was already present (duplicate orbit or view): skip safety checks
    Duplicate,
    /// State was newly admitted into the table: run its safety checks
    New,
    /// Fixed table had no slot for this state: stop immediately before checking or emitting later states
    Full,
}

/// Outcome of Init's ordered walk when admitting initial states into a fixed table
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checked {
    /// Every initial state was admitted and passed its checks
    Passed,
    /// An initial state failed a safety check in Init's order
    Failed(Stop<Safety>),
    /// The fixed table ran out of slots before every initial state could be admitted
    Full,
}

/// Checks and admits Init's states in TLC's order, calling `admit` for each kept state as Init
/// generates it between Init's prints and register writes. Stops at the first failure or when
/// `admit` reports [`Admit::Full`], halting runtime effects so nothing after it prints, writes
/// a register, or is checked. Else runs the rest of Init's effects and records the starting
/// registers
pub fn check_and_admit<P: Spec>(mut admit: impl FnMut(&P::St) -> Admit) -> Checked {
    let init = P::init();
    let mut outcome = Checked::Passed;
    for (at, item) in items::<P>() {
        start_through::<P>(at);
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
                if let Some(fail) = pruned_safety::<P>(P::meta().init_pruned[j]) {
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

/// Checks Init's states in TLC's order, as a search that stops at the first failure does:
/// each kept state's invariants the first time its fingerprint comes, each pruned state's
/// failure as the model recorded it. Does each of Init's effects once the states generated
/// before it are checked, as TLC does them while it generates the next; at a failure, a model
/// with runtime operators halts, so nothing after it prints or writes a register. Else does
/// the rest of Init's effects and records the registers the search starts with
pub fn check<P: Spec>() -> Option<Stop<Safety>> {
    let mut seen = HashSet::with_capacity(P::init().len());
    match check_and_admit::<P>(|s| if seen.insert(P::fingerprint(s)) { Admit::New } else { Admit::Duplicate }) {
        Checked::Passed => None,
        Checked::Failed(stop) => Some(stop),
        Checked::Full => unreachable!("unbounded HashSet never reports full"),
    }
}

/// Checks Init's states in TLC's order with effects enabled, as TLC's simulator does once it
/// has done Init's own effects: each state's invariants, then the effects of its CONSTRAINT.
/// Neither halts nor does the effects after a failure
pub fn simulator_safety<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> Option<Stop<Safety>> {
    walk::<P, _>(checks, candidates, EffectsAt::AfterChecks, kept_safety::<P>, pruned_safety::<P>)
}

/// Init's safety checks in the search's order with no effects, for a search that did Init's
/// effects before it and checks the initial states again as it seeds its own set: the first
/// failure in Init's order, which it stops at rather than at the lowest code. Pruned states count only when the search `checks`
/// them, and kept ones as `candidates` says
pub fn first_failure<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> Option<Stop<Safety>> {
    muted(|| walk::<P, _>(checks, candidates, EffectsAt::BeforeChecks, kept_safety::<P>, pruned_safety::<P>))
}

/// Outcome of checking a state's initial-state PROPERTY conjuncts in cfg order against the
/// `bits` and 1-based error code `err` returned by `live_state`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitPropCheck {
    /// Every initial-state conjunct evaluated to true
    Holds,
    /// Conjunct `k` evaluated to false before any earlier error
    Violated(usize),
    /// Evaluating an initial-state conjunct raised an error at 1-based atom code `err`, or an
    /// earlier atom erred before this conjunct could be evaluated
    Error(u32),
}

/// The PROPERTIES' initial predicates on `s`, as TLC checks them after the invariants: in
/// `live.init`'s order, stopping at the first that is false or raises. `live_init` evaluates
/// them alone, as `live_state` evaluates the tableau's atoms first, in TLC's order, so its
/// first error may come before a predicate it left unevaluated. A model without `live_init`
/// predates that order: its `live_state` evaluates the atoms in index order, predicates first
pub fn init_props<P: Spec>(s: &P::St, bits: &mut [u64]) -> InitPropCheck {
    let live = &P::meta().live;
    bits.fill(0);
    match P::live_init(s, bits) {
        // the predicates before the one that raised were evaluated, and none after it
        Some(err) => {
            for (k, &(_, a)) in live.init.iter().enumerate() {
                if err == a + 1 {
                    return InitPropCheck::Error(err);
                }
                if bits[a as usize / 64] >> (a % 64) & 1 == 0 {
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

/// Checks `init_props` in cfg order using `live_state`'s output `bits` and 1-based error code
/// `err`, for a model whose `live_state` evaluates state atoms in ascending index order and
/// stops at the first error `err`, so an atom `a` was evaluated without error iff
/// `err == 0 || a + 1 < err`
pub fn check_init_props<T>(init_props: &[(T, u32)], bits: &[u64], err: u32) -> InitPropCheck {
    for (k, &(_, a)) in init_props.iter().enumerate() {
        if err != 0 && a + 1 >= err {
            return InitPropCheck::Error(err);
        }
        if (bits[a as usize / 64] >> (a % 64)) & 1 == 0 {
            return InitPropCheck::Violated(k);
        }
    }
    InitPropCheck::Holds
}

/// How a search that does not check Init's states in TLC's order (the compact set, the spill
/// tier, the GPU) walks them in that order before it seeds its own set
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    /// Init's effects wait for the walk, which does each once the states before it are
    /// checked and the rest once all of them pass ([`check`]), checking pruned states too
    Effects,
    /// Init's effects are done, before the search or before the checkpoint it resumes: the
    /// walk does none ([`first_failure`]), and checks pruned states when the search does
    Muted(PrunedChecks),
}

/// Stops a search that does not check Init's states in TLC's order at the first failure
/// there, before it seeds its own set, walking them as `gate` says. Else says whether the
/// seed checks the initial states' invariants: a walk with Init's effects did their prints
/// and register writes already, so the seed must not do them again, and a muted one did none
pub fn stop_first<P: Spec>(gate: Gate) -> Result<SeedChecks> {
    let (stop, seed) = match gate {
        Gate::Effects => (check::<P>(), SeedChecks::Checked),
        Gate::Muted(checks) => (first_failure::<P>(checks, Candidates::Distinct), SeedChecks::Check),
    };
    match stop {
        Some(stop) => crate::generated::check_init::<P>(stop).map(|()| seed),
        None => Ok(seed),
    }
}

/// The first initial state, in Init's order, whose PROPERTY state-predicate conjuncts fail or
/// raise, with no effects: simulation checks them once TLC's scan of every initial state's
/// invariants found none failing ([`simulator_safety`]), as TLC's simulator scans the invariants
/// alone. Checks the kept states `candidates` names, and pruned ones when the search `checks`
/// them
pub fn first_property_failure<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> Option<Stop<Live>> {
    let live = &P::meta().live;
    if live.init.is_empty() {
        return None;
    }
    let mut bits = vec![0u64; crate::fair::words(live.state_atoms)];
    let kept = |s: &P::St| {
        match init_props::<P>(s, &mut bits) {
            InitPropCheck::Holds => None,
            InitPropCheck::Violated(k) => Some(Live::Property(k)),
            InitPropCheck::Error(code) => Some(Live::Error(code)),
        }
    };
    let pruned = |code: u32| match PrunedFail::parse::<P>(code) {
        PrunedFail::Property { k, error: None } => Some(Live::Property(k)),
        // the conjunct's atom, as `live_state` names one that fails
        PrunedFail::Property { k, error: Some(_) } => Some(Live::Error(live.init[k].1 + 1)),
        // the scan of the invariants before met these
        PrunedFail::Invariant(_) | PrunedFail::Truncated => None,
    };
    muted(|| walk::<P, _>(checks, candidates, EffectsAt::BeforeChecks, kept, pruned))
}

/// How a run with a liveness pass ends inside Init ([`LiveInit`]), checking Init's states in
/// TLC's order with no effects: kept states as `candidates` names in the first pass, and
/// pruned ones when the search `checks` them
pub fn live_init<P: Spec>(checks: PrunedChecks, candidates: Candidates) -> LiveInit {
    let mut eval = LiveEval::<P>::new();
    let first = muted(|| walk::<P, _>(checks, candidates, EffectsAt::BeforeChecks, |s| eval.first(s), LiveEval::<P>::pruned));
    let Some(stop) = first else {
        return LiveInit::Passed;
    };
    let atom = match stop.fail {
        LiveFail::Check(fail) => return LiveInit::Failed(Stop { at: stop.at, item: stop.item, fail }),
        LiveFail::Temporal(code) => Stop { at: stop.at, item: stop.item, fail: code },
    };
    // the second pass: TLC's fingerprint set holds each kept state of the first pass, and
    // every state is checked, whatever its fingerprint
    let init = P::init();
    let mut set = HashSet::with_capacity(init.len());
    for (_, item) in items::<P>() {
        if let Item::Kept(i) = item {
            set.insert(P::fingerprint(&init[i]));
        }
        if item == atom.item {
            break;
        }
    }
    let replay = muted(|| {
        walk::<P, _>(
            checks,
            Candidates::Every,
            EffectsAt::BeforeChecks,
            |s| {
                if set.insert(P::fingerprint(s))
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
        generated: replay.map_or(P::meta().init_generated, |r| (u64::from(r.at) + 1).min(P::meta().init_generated)),
        distinct: set.len() as u64,
    };
    LiveInit::Raised { atom, replay, cutoff }
}

/// What a run with a liveness pass evaluates on an initial state, with the buffer the state
/// atoms fill
struct LiveEval<P: Spec> {
    bits: Vec<u64>,
    _p: std::marker::PhantomData<P>,
}

/// The `live_state` code of the first ordinary temporal atom that raises on the initial state
/// `s` where TLC evaluates it as it adds the state to its liveness graph, in an initial tableau
/// node, filling `bits` with the atoms that hold; this leaves out the atoms only initial-state
/// conjuncts read, and those TLC first evaluates only as it expands the state (a `[]<>p`),
/// whose error a search meets there. It walks the atoms in the initial state's order, every
/// solution's initial nodes first, as the admission of the initial states does: a later node's
/// atom that raises must not hide an initial node's that TLC reaches first
pub fn temporal_error<P: Spec>(s: &P::St, bits: &mut [u64]) -> Option<u32> {
    if P::meta().live.state_atoms == 0 {
        return None;
    }
    bits.fill(0);
    let code = P::live_state(s, true, bits);
    let bit = |a: u32| bits[a as usize / 64] >> (a % 64) & 1 == 1;
    (P::meta().live.atom_at(code, true, bit) == Some(crate::generated::AtomAt::Found)).then_some(code)
}

impl<P: Spec> LiveEval<P> {
    fn new() -> Self {
        Self { bits: vec![0u64; crate::fair::words(P::meta().live.state_atoms)], _p: std::marker::PhantomData }
    }

    /// The first pass on a kept state new to TLC's set: its temporal atoms, then its checks
    fn first(&mut self, s: &P::St) -> Option<LiveFail> {
        match self.temporal(s) {
            Some(code) => Some(LiveFail::Temporal(code)),
            None => self.checks(s).map(LiveFail::Check),
        }
    }

    /// [`temporal_error`] on `s`
    fn temporal(&mut self, s: &P::St) -> Option<u32> {
        temporal_error::<P>(s, &mut self.bits)
    }

    /// The invariants, then each PROPERTY's state-predicate conjuncts
    fn checks(&mut self, s: &P::St) -> Option<Live> {
        if let Some(f) = kept_safety::<P>(s) {
            return Some(Live::Safety(f));
        }
        let live = &P::meta().live;
        if live.init.is_empty() {
            return None;
        }
        match init_props::<P>(s, &mut self.bits) {
            InitPropCheck::Holds => None,
            InitPropCheck::Violated(k) => Some(Live::Property(k)),
            InitPropCheck::Error(code) => Some(Live::Error(code)),
        }
    }

    /// A pruned state's failure, as the model recorded it; TLC evaluates no temporal atom on it
    fn pruned(code: u32) -> Option<LiveFail> {
        let live = &P::meta().live;
        let fail = match PrunedFail::parse::<P>(code) {
            PrunedFail::Property { k, error: None } => Live::Property(k),
            // the conjunct's atom, as `live_state` names one that fails
            PrunedFail::Property { k, error: Some(_) } => Live::Error(live.init[k].1 + 1),
            PrunedFail::Invariant(_) | PrunedFail::Truncated => Live::Safety(pruned_safety::<P>(code)?),
        };
        Some(LiveFail::Check(fail))
    }
}

/// Does Init's effects a search does before it checks the state at place `at`, as the model's
/// [`InitReplay`](crate::generated::InitReplay) numbers them
pub fn start_through<P: Spec>(at: u32) {
    crate::rt::start_through(P::meta().init_replay.effects_through(at));
}

/// `f` with no lasting effect ([`crate::rt::rehearse`]): nothing prints, and the registers
/// and Init's pending effects are as they were after it, while the states it checks read the
/// registers TLC's walk over Init sets before it checks them, the ASSUMEs' too
fn muted<T>(f: impl FnOnce() -> T) -> T {
    crate::rt::rehearse(f)
}

/// Where a walk over Init does the effects numbered with a state's place: Init's own and the
/// CONSTRAINT's on that state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EffectsAt {
    /// Before the state's checks, as TLC's search evaluates its CONSTRAINT before its
    /// invariants
    BeforeChecks,
    /// After them, as TLC's simulator, having done all of Init's own effects first
    /// ([`InitEffects::InitFirst`](crate::generated::InitEffects::InitFirst)), checks a
    /// state's invariants before its CONSTRAINT, so a state that fails makes none
    AfterChecks,
}

/// The first of Init's states, in Init's order, that `kept` or `pruned` says fails, doing
/// each of Init's effects once the states before it are checked, and a state's own as `fx`
/// says. Checks the kept states `candidates` names
fn walk<P: Spec, F>(checks: PrunedChecks, candidates: Candidates, fx: EffectsAt, mut kept: impl FnMut(&P::St) -> Option<F>, mut pruned: impl FnMut(u32) -> Option<F>) -> Option<Stop<F>> {
    let init = P::init();
    let mut seen = HashSet::with_capacity(init.len());
    for (at, item) in items::<P>() {
        if fx == EffectsAt::BeforeChecks {
            start_through::<P>(at);
        }
        let fail = match item {
            // under a SYMMETRY or a VIEW TLC's search checks only the first state of its class
            Item::Kept(i) if candidates == Candidates::Distinct && !seen.insert(P::fingerprint(&init[i])) => None,
            Item::Kept(i) => kept(&init[i]),
            Item::Pruned(_) if checks == PrunedChecks::Unchecked => None,
            Item::Pruned(j) => pruned(P::meta().init_pruned[j]),
        };
        if let Some(fail) = fail {
            return Some(Stop { at, item, fail });
        }
        if fx == EffectsAt::AfterChecks {
            start_through::<P>(at);
        }
    }
    None
}
