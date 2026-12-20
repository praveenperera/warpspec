//! Random-walk simulation of a generated model, as TLC's `-simulate` does: instead of every
//! reachable state, walk many random behaviors of a bounded length, checking the invariants on
//! each successor Next generates along the way and deadlock on each state the walk reaches.
//! The walk keeps its path, so a failure comes with its counterexample at once, with no search
//! to reconstruct it
//!
//! Behavior `i` draws its random choices from a generator seeded by `(seed, i)` alone, so a
//! seed gives the same behaviors whatever the thread count. Workers take behaviors in blocks
//! in order, and when one fails the run reports the failure of the lowest-numbered behavior,
//! with counts over the behaviors before it: every behavior below a failing one runs to its
//! end, so the reported failure and the counts do not depend on scheduling either
//!
//! The cfg's PROPERTIES are checked on the walks too, unless `--skip-liveness`. For each
//! successor Next generates, kept or pruned, the walk checks its invariants and then its
//! `[][A]_v` conjuncts in generation order, stopping at the first failure as TLC's simulator
//! does; initial-state predicates are left unchecked, as TLC's simulator leaves them unchecked;
//! and each temporal check, fairness included, runs on each behavior that ends, over the graph
//! of its states and steps with every state stuttering, as TLC's simulator checks a trace. None
//! of them draws, so the behaviors a seed walks do not depend on the PROPERTIES
//!
//! A step picks its successor as a reservoir of one picks from a stream, drawing a number
//! for each successor the CONSTRAINT keeps after the first. The GPU kernels (metal/msl/sim.metal,
//! cuda/cu/sim.cuh) pick that way as Next emits, with nowhere to keep the successors, and walk
//! the same behaviors from a seed as this does, so `--replay` retraces a behavior the GPU
//! found failing

use std::collections::BTreeMap;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Report, Result, bail};
use warpspec_abi::wire::{self, PropertyStatus};
use serde_json::{Value, json};

use super::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
use crate::check_err;
use crate::check_order::{
    ActionFail, PrunedCheck, check_post_init_stop, check_pre_init_eval, deadlock_on_simulation,
    eval_action_props, overflow_generated_at, pruned_burst_first_gen,
};
use crate::generated::{Cause, GenArgs, GenSink, OverflowAction, Raised, RaisedOn, SPEC_ERRORS, Spec, Stopped};
use crate::liveness::{self, BehaviorViolation};
use crate::trace::{self, PropertyKind, PrunedChecks, Target};

/// How many behaviors to walk, how far, and from which seed
#[derive(clap::Args, Clone, Copy, Debug)]
pub struct SimArgs {
    /// Behaviors to walk
    #[arg(long, default_value_t = 10_000, value_parser = clap::value_parser!(u64).range(1..))]
    pub num_traces: u64,
    /// The most steps a behavior takes after its initial state
    #[arg(long, default_value_t = 100, value_parser = clap::value_parser!(u64).range(1..))]
    pub depth: u64,
    /// The seed every behavior's random choices derive from; a random one when not given
    #[arg(long)]
    pub seed: Option<u64>,
    /// Walk behavior N of the run alone, as the run with this seed walks it, for the
    /// counterexample of a behavior the GPU found failing
    #[arg(long, value_name = "N", requires = "seed")]
    pub replay: Option<u64>,
    /// Stop with an error at the first choice whose outcome depends on a random draw, for a
    /// seed TLC's simulator draws from in its own way (`warpspec tlc -seed`): a walk with no
    /// such choice is the one TLC walks from any seed
    #[arg(long)]
    pub refuse_draws: bool,
}

/// A seed for a run that names none: 53 bits, so a JSON reader that holds numbers as doubles
/// reads it back exactly
fn random_seed() -> u64 {
    use std::hash::{BuildHasher, Hasher};
    let mut h = std::hash::RandomState::new().build_hasher();
    h.write_u128(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos()));
    h.finish() & ((1 << 53) - 1)
}

/// SplitMix64's output function, a bijection that mixes every input bit into every output bit
fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// SplitMix64, the generator of one behavior's choices
struct Rng(u64);

impl Rng {
    const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

    /// The generator for behavior `id` of a run seeded with `seed`
    fn for_trace(seed: u64, id: u64) -> Self {
        Self(mix(seed) ^ mix(id.wrapping_add(Self::GAMMA)))
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(Self::GAMMA);
        mix(self.0)
    }

    /// A uniform number below `n`, which is not 0 (Lemire's multiply and reject). The
    /// threshold `2^64 mod n` is below `n`, so it is computed only when the low half is too
    fn below(&mut self, n: u64) -> u64 {
        let mut m = u128::from(self.next()) * u128::from(n);
        if (m as u64) < n {
            let threshold = n.wrapping_neg() % n;
            while (m as u64) < threshold {
                m = u128::from(self.next()) * u128::from(n);
            }
        }
        (m >> 64) as u64
    }

    /// One of `n` successors, uniformly, as a reservoir of one picks from a stream: the j-th
    /// from 0 replaces the pick with chance 1 / (j + 1), the first with no draw
    fn pick(&mut self, n: usize) -> usize {
        (1..n).fold(0, |p, j| if self.below(j as u64 + 1) == 0 { j } else { p })
    }
}

/// One successor event in Next's emission order, paired with `Expansion::generated` when emitted
#[derive(Clone, Copy)]
enum Event {
    /// Kept successor at `kept[idx]`
    Kept { idx: usize, at_gen: u64 },
    /// Pruned successor that failed a check with `code`
    Pruned { code: u32, at_gen: u64 },
    /// Successor whose build overflowed or raised an error
    Overflow { at_gen: u64 },
}

/// The successors of one state: those the CONSTRAINT keeps, how many Next generated in all,
/// and every kept, pruned-failing, or overflowing event in Next's emission order
struct Expansion<St> {
    kept: Vec<St>,
    generated: u64,
    events: Vec<Event>,
    /// For a model that calls the checker's runtime, the invariants, checked on each kept
    /// successor as Next generates it, as TLC checks them, with their codes in `codes`
    check: Option<fn(&St) -> u32>,
    codes: Vec<u32>,
    /// For a model that calls the checker's runtime, how the walk judges a successor as Next
    /// emits it, so its effects stop at the first that fails, as TLC's simulator stops there
    halt: Option<Halt<St>>,
}

/// What a sink needs to judge each successor of `cur` as Next emits it: the state it expands
/// and whether the walk checks the PROPERTIES' `[][A]_v` conjuncts
struct Halt<St> {
    cur: Option<St>,
    props: bool,
    bits: Vec<u64>,
    /// Whether a `[][A]_v` conjunct fails or raises an error on the kept step `cur -> t`
    action_fails: fn(&St, &St, &mut Vec<u64>) -> bool,
    /// Whether a pruned successor's failure code stops the walk, PROPERTY conjuncts only when
    /// the walk checks them
    pruned_fails: fn(u32, bool) -> bool,
}

/// [`Halt::action_fails`] for model `P`
fn action_fails<P: Spec>(cur: &P::St, t: &P::St, bits: &mut Vec<u64>) -> bool {
    kept_action_fault::<P>(cur, t, bits).is_some()
}

/// [`Halt::pruned_fails`]: whether a pruned successor's code stops the walk, as its event loop classifies it
fn pruned_fails(code: u32, props: bool) -> bool {
    PrunedCheck::parse(code).stops_simulation(props)
}

impl<St: Copy> Expansion<St> {
    fn new<P: Spec<St = St>>(props: bool, generate: bool) -> Self {
        let check = (!generate)
            .then(|| P::meta().runtime.map(|_| P::invariants_hold as fn(&St) -> u32))
            .flatten();
        let halt = (!generate)
            .then(|| {
                P::meta().runtime.map(|_| Halt { cur: None, props, bits: Vec::new(), action_fails: action_fails::<P>, pruned_fails })
            })
            .flatten();
        Self { kept: Vec::new(), generated: 0, events: Vec::new(), check, codes: Vec::new(), halt }
    }

    /// Readies the sink for the successors of `cur`
    fn expand(&mut self, cur: &St) {
        self.clear();
        if let Some(h) = &mut self.halt {
            h.cur = Some(*cur);
        }
    }

    /// Stops the effects of the rest of the expansion at a successor that fails, as TLC's
    /// simulator throws at the first and evaluates nothing after it
    fn halt(&self) {
        if self.halt.is_some() && !crate::rt::halted() {
            crate::rt::halt();
        }
    }

    fn clear(&mut self) {
        self.kept.clear();
        self.codes.clear();
        self.generated = 0;
        self.events.clear();
    }
}

impl<St: Copy> GenSink<St> for Expansion<St> {

    fn generated(&mut self) {
        self.generated += 1;
    }

    fn emit(&mut self, s: &St) {
        if let Some(check) = self.check {
            let c = check(s);
            self.codes.push(c);
            let fails = c != 0
                || self.halt.as_mut().is_some_and(|h| match (h.props, h.cur) {
                    (true, Some(cur)) => (h.action_fails)(&cur, s, &mut h.bits),
                    _ => false,
                });
            if fails {
                self.halt();
            }
        }
        let idx = self.kept.len();
        self.kept.push(*s);
        self.events.push(Event::Kept { idx, at_gen: self.generated });
    }

    fn overflow(&mut self) {
        self.halt();
        self.events.push(Event::Overflow { at_gen: self.generated });
    }

    fn pruned(&mut self, code: u32) {
        if let Some(h) = &self.halt
            && (h.pruned_fails)(code, h.props)
        {
            self.halt();
        }
        self.events.push(Event::Pruned { code, at_gen: self.generated });
    }
}

/// Where a failed behavior's trace ends
#[derive(Clone, Copy)]
enum End {
    /// At the last of its states
    Kept,
    /// At a successor of its last state that CONSTRAINT or ACTION_CONSTRAINT pruned: the
    /// `ord`-th (0-based) distinct pruned `(slot, cursor)` entry that fails with `code`
    PrunedSuccessor { code: u32, ord: usize },
    /// At the initial state at this index of `SpecMeta::init_pruned`, the behavior having no states
    PrunedInit(usize),
}

/// What failed a behavior
enum Fault<St> {
    /// The error bits of its last step and the code of the first invariant that failed
    Safety { err: u64, code: u32 },
    /// A PROPERTY conjunct false on its initial state or on its last step, by index into the
    /// model's initial-state or `[][A]_v` conjuncts
    Property(PropertyKind, usize),
    /// Evaluating the `[][A]_v` conjunct at this index on its last step raised an error TLC
    /// raises too, a false Assert or another
    PropertyError(usize, Raised),
    /// A temporal check, and the lasso of the behavior that violates it
    Temporal(BehaviorViolation<St>),
    /// Evaluating a PROPERTY's atom raised an error, which stops the run as it stops the
    /// liveness pass
    Atom(Report),
    /// Under `--refuse-draws`, a choice whose outcome depends on how TLC's simulator draws
    Draw(Draw),
    /// Under `-generate`, Next/CONSTRAINT/INVARIANT ran TLCSet/Print/PrintT side effects during
    /// expansion whose order or per-successor isolation differs from TLC's probabilistic walk
    GenerateEffects { level: u64 },
}

/// A choice of the walk whose outcome depends on TLC's random draws, which this walk does not
/// reproduce
#[derive(Clone, Copy, Debug)]
enum Draw {
    /// TLC picks one of these many initial states
    Init(usize),
    /// From the state at this level, Next generated these many successors, or raised errors,
    /// which TLC tries action by action in an order it draws, picking one it keeps at random
    Successors { level: u64, events: u64 },
    /// From the state at this level, Next's actions printed or set a register, which TLC does
    /// only for the actions it tries before one yields a successor, in an order it draws
    Effects { level: u64 },
}

impl Draw {
    /// The error the run stops with
    fn error(self) -> Report {
        let why = match self {
            Self::Init(n) => format!("the behavior starts at one of {n} initial states, which TLC picks with its own random draws"),
            Self::Successors { level, events } => format!(
                "the state at level {level} has {events} successors or errors, among which TLC picks with its own random draws, action by action"
            ),
            Self::Effects { level } => format!(
                "Next's actions print or set registers from the state at level {level}, and which of them TLC evaluates depends on its own random draws"
            ),
        };
        crate::HostStop::unsupported(format!(
            "warpspec does not reproduce the draws of TLC's simulator for -seed: {why}; run without -seed for warpspec's own random walk"
        )).into()
    }
}

/// A behavior that stopped the run: what failed it, its states up to the failing one, and
/// where its trace ends. For an invariant or a `[][A]_v` conjunct the last state is the
/// successor that failed it, for a temporal check the behavior's last, and otherwise the state
/// whose expansion stopped
struct Failure<St> {
    trace_id: u64,
    fault: Fault<St>,
    states: Vec<St>,
    end: End,
    /// The registers as each state's expansion started, for a model that writes them, so the
    /// trace and the last step's fault replay reading what the walk read
    regs: Vec<BTreeMap<i64, i64>>,
}

/// How one behavior ended
enum Walk<St> {
    /// It ran `steps` steps, to the depth bound or, when the cfg does not check deadlock, to a
    /// state with no successor the CONSTRAINT keeps
    Done { steps: u64 },
    Failed(Failure<St>),
    /// A lower-numbered behavior failed, so this one no longer counts
    Abandoned,
}

/// The totals of some behaviors
#[derive(Default)]
struct Tally {
    completed: u64,
    steps: u64,
    generated: u64,
    max_depth: u64,
}

impl Tally {
    /// Counts a behavior that completed after `steps` steps
    fn done(&mut self, steps: u64) {
        self.completed += 1;
        self.steps += steps;
        self.max_depth = self.max_depth.max(steps);
    }

    /// Adds the totals of other behaviors
    fn add(&mut self, o: &Tally) {
        self.completed += o.completed;
        self.steps += o.steps;
        self.generated += o.generated;
        self.max_depth = self.max_depth.max(o.max_depth);
    }
}

/// The run's parameters
#[derive(Clone, Copy)]
struct Plan<'a> {
    inline: bool,
    /// Whether a state with no successor kept fails the behavior
    deadlock: bool,
    /// Whether the cfg's PROPERTIES are checked, as they are unless `--skip-liveness`
    props: bool,
    /// Where and within how much memory a behavior's temporal checks run, when the run has
    /// any
    live: Option<&'a liveness::LiveSpill>,
    seed: u64,
    traces: u64,
    depth: u64,
    /// `--refuse-draws`: stop at the first choice whose outcome depends on TLC's draws
    refuse_draws: bool,
    /// TLC `-generate` probabilistic single-successor mode: draw and check one candidate
    /// successor at a time instead of checking and counting every successor of a state
    generate: bool,
}

/// Environment variable set by the CLI on the spawned runner when `-generate` / `--generate`
/// asks for probabilistic single-successor behavior generation
const ENV_GENERATE: &str = "WARPSPEC_SIMULATE_GENERATE";

/// One non-kept candidate successor produced by `P::successors`, reconstructed from
/// [`Expansion::events`] so `-generate` can interleave kept and non-kept candidates uniformly
/// without disturbing the kept-successor RNG stream shared with `cli/src/sim_file.rs`
#[derive(Clone, Copy)]
enum NonKept {
    /// Pruned successor failing check `code` at 0-based `P::traced_pruned` occurrence `ord`
    Pruned { code: u32, ord: usize, wide_overflow: bool },
    Overflow,
}

/// Partition of `ex`'s candidate successors into kept `(idx, wide_overflow)` entries,
/// failing/overflowing non-kept events, and the count of pruned candidates that passed all checks
struct Candidates {
    kept: Vec<(usize, bool)>,
    non_kept: Vec<NonKept>,
    pruned_ok: u64,
}

/// Reconstructs the candidate events from `ex` together with the count of pruned candidates
/// that passed all invariants and action properties (which emit only `generated()` calls)
fn build_candidates<St>(ex: &Expansion<St>) -> Candidates {
    let mut kept = Vec::with_capacity(ex.kept.len());
    let mut non_kept = Vec::new();
    let mut seen_pruned: BTreeMap<u32, usize> = BTreeMap::new();
    let mut i = 0;
    while i < ex.events.len() {
        match ex.events[i] {
            Event::Kept { idx, at_gen } => {
                let wide_overflow = matches!(ex.events.get(i + 1), Some(Event::Overflow { at_gen: g2 }) if *g2 == at_gen);
                i += if wide_overflow { 2 } else { 1 };
                kept.push((idx, wide_overflow));
            }
            Event::Pruned { code, at_gen } => {
                // Multi-copy CONSTRAINED slots emit `j` Pruned events sharing the same `at_gen`
                // for one `(slot, cursor)` entry in `P::traced_pruned`
                let ord = *seen_pruned.entry(code).or_insert(0);
                let mut count = 0usize;
                while matches!(ex.events.get(i), Some(Event::Pruned { code: c2, at_gen: g2 }) if *c2 == code && *g2 == at_gen) {
                    count += 1;
                    i += 1;
                }
                let wide_overflow = matches!(ex.events.get(i), Some(Event::Overflow { at_gen: g2 }) if *g2 == at_gen);
                if wide_overflow {
                    i += 1;
                }
                *seen_pruned.entry(code).or_insert(0) += 1;
                for _ in 0..count {
                    non_kept.push(NonKept::Pruned { code, ord, wide_overflow });
                }
            }
            Event::Overflow { at_gen } => {
                i += 1;
                while matches!(ex.events.get(i), Some(Event::Overflow { at_gen: g2 }) if *g2 == at_gen) {
                    i += 1;
                }
                if let Some(&Event::Pruned { code, at_gen: g2 }) = ex.events.get(i)
                    && g2 == at_gen
                {
                    let ord = *seen_pruned.entry(code).or_insert(0);
                    *seen_pruned.entry(code).or_insert(0) += 1;
                    i += 1;
                    non_kept.push(NonKept::Pruned { code, ord, wide_overflow: true });
                } else {
                    non_kept.push(NonKept::Overflow);
                }
            }
        }
    }
    let accounted = kept.len() as u64 + non_kept.len() as u64;
    let pruned_ok = ex.generated.saturating_sub(accounted);
    Candidates { kept, non_kept, pruned_ok }
}

/// Maps a `[][A]_v` conjunct evaluation failure into `Fault`
fn property_error<P: Spec>(k: usize, f: Option<crate::generated::Fault>) -> Fault<P::St> {
    let live = &P::meta().live;
    // a check the encoding failed, such as an Append past its cap, is no error TLC raises,
    // and stops the run as an atom that could not be evaluated
    match Raised::of(f) {
        Some(r) => Fault::PropertyError(k, r),
        None => Fault::Atom(
            liveness::atom_error::<P>(live.state_atoms, live.action[k].1 + 1, false).expect_err("a nonzero atom code is an error"),
        ),
    }
}

/// The first `[][A]_v` conjunct that fails or raises an error on the kept step `cur -> t`,
/// using `bits` as scratch space
fn kept_action_fault<P: Spec>(cur: &P::St, t: &P::St, bits: &mut Vec<u64>) -> Option<Fault<P::St>> {
    let live = &P::meta().live;
    if live.action.is_empty() {
        return None;
    }
    bits.resize(live.step_atoms.div_ceil(64).max(1), 0);
    match eval_action_props::<P>(cur, t, bits)? {
        ActionFail::Error(k) => Some(property_error::<P>(k, crate::generated::Fault::from_code(P::step_fault(cur, t)))),
        ActionFail::Violated(k) => Some(Fault::Property(PropertyKind::Action, k)),
    }
}

/// Walks behavior `id` of block `block`, giving up once `stop` names a lower block; the states
/// Next generates go into `tally`, `path` and `ex` are scratch space
fn walk<P: Spec>(plan: Plan<'_>, id: u64, block: u64, stop: &AtomicU64, tally: &mut Tally, path: &mut Vec<P::St>, ex: &mut Expansion<P::St>) -> Walk<P::St> {
    let mut rng = Rng::for_trace(plan.seed, id);
    // Independent stream for interleaving kept vs pruned/overflow candidates in `-generate`,
    // keeping `rng` aligned with `cli/src/sim_file.rs` on Init and kept-successor picks
    let mut gen_rng = Rng::for_trace(mix(plan.seed ^ 0xA5A5_5A5A_5A5A_5A5A), id);
    let init = P::init();
    let mut bits = Vec::new();
    let writes = crate::generated::writes_registers::<P>();
    let mut regs = Vec::new();
    path.clear();
    let failed = |fault, states, regs| Walk::Failed(Failure { trace_id: id, fault, states, end: End::Kept, regs });
    if plan.refuse_draws && init.len() > 1 {
        return failed(Fault::Draw(Draw::Init(init.len())), Vec::new(), Vec::new());
    }
    path.push(init[rng.below(init.len() as u64) as usize]);
    for _ in 0..plan.depth {
        if stop.load(Ordering::Relaxed) < block {
            return Walk::Abandoned;
        }

        let cur = *path.last().expect("a behavior starts with its initial state");
        ex.expand(&cur);
        // TLC's level of `cur`, which Init's states start at 1
        crate::rt::set_thread_level(Some(path.len() as u64));
        if writes {
            regs.push(crate::rt::snapshot());
        }
        let effects = crate::rt::effects();
        let n = P::successors(&cur, plan.inline, ex);
        // TLC draws the first action to try. Several slots of one action still run in
        // generation order before the draw among successors
        // A build that fails, its guard included, is generated before its error, so
        // `generated` counts every successor and error once
        let level = path.len() as u64;
        let one_action = P::meta().single_action();
        if plan.generate {
            if plan.refuse_draws {
                let draw = match ex.generated {
                    events @ 2.. => Some(Draw::Successors { level, events }),
                    _ if !one_action && crate::rt::effects() != effects => Some(Draw::Effects { level }),
                    _ => None,
                };
                if let Some(d) = draw {
                    return failed(Fault::Draw(d), std::mem::take(path), std::mem::take(&mut regs));
                }
            }
            // Refuse TLCSet/Print/PrintT side effects executed during `P::successors` whenever
            // multiple actions, multiple successors, or CONSTRAINT/ACTION_CONSTRAINT checks
            // exist (disabled branches may mutate registers before enabled ones, multi-successor
            // expansions mutate/print for every successor, and CONSTRAINT effects run before
            // invariant checks). A lone deterministic successor with one action and no
            // constraints has unambiguous effect order.
            if crate::rt::effects() != effects && (!one_action || P::meta().pruned_checks || ex.generated > 1) {
                return failed(Fault::GenerateEffects { level }, std::mem::take(path), std::mem::take(&mut regs));
            }
            // Any non-TLC encoding or wide-fork overflow in `ex.events` must stop with
            // `ERR_ENCODING` on both rustc and JIT (`model_abi` increments `generated` for
            // both the wide-fork representative and its overflow marker), so `-generate`
            // triggers layout widening identically across backends instead of bypassing it.
            let has_overflow = ex.events.iter().any(|e| matches!(e, Event::Overflow { .. }));
            if has_overflow {
                if let Some(r) = regs.last() {
                    crate::rt::restore(r);
                }
                let action = P::overflow_action(&cur, PrunedChecks::Checked);
                let is_tlc_error = matches!(action, Some(OverflowAction::Slot { fault, .. }) if Raised::of(Some(fault)).is_some());
                if !is_tlc_error {
                    let pruning = matches!(action, Some(OverflowAction::Slot { stage, .. }) if stage.is_pruning());
                    if pruning {
                        tally.generated += 1;
                    }
                    return Walk::Failed(Failure {
                        trace_id: id,
                        fault: Fault::Safety { err: ERR_ENCODING, code: 0 },
                        states: std::mem::take(path),
                        end: End::Kept,
                        regs: std::mem::take(&mut regs),
                    });
                }
            }
            let Candidates { kept, mut non_kept, mut pruned_ok } = build_candidates(ex);
            let k = kept.len() as u64;
            let kept_pick = if kept.is_empty() { 0 } else { rng.pick(kept.len()) };
            let mut advanced = false;
            loop {
                let non_kept_rem = non_kept.len() as u64 + pruned_ok;
                let remaining = k + non_kept_rem;
                if remaining == 0 {
                    break;
                }
                let hit_kept = if non_kept_rem == 0 {
                    true
                } else if k == 0 {
                    false
                } else {
                    gen_rng.below(remaining) < k
                };
                if hit_kept {
                    let (idx, wide_overflow) = kept[kept_pick];
                    tally.generated += 1;
                    let t = &ex.kept[idx];
                    let inv_effects = crate::rt::effects();
                    let c = P::invariants_hold(t);
                    // When the cfg has a CONSTRAINT/ACTION_CONSTRAINT, `P::successors` already
                    // evaluated it before `P::invariants_hold`, so invariant side effects would
                    // run in reverse order relative to TLC
                    if P::meta().pruned_checks && crate::rt::effects() != inv_effects {
                        return failed(Fault::GenerateEffects { level }, std::mem::take(path), std::mem::take(&mut regs));
                    }
                    if c != 0 {
                        path.push(*t);
                        return Walk::Failed(Failure {
                            trace_id: id,
                            fault: Fault::Safety { err: ERR_INVARIANT, code: c },
                            states: std::mem::take(path),
                            end: End::Kept,
                            regs: std::mem::take(&mut regs),
                        });
                    }
                    if plan.props
                        && let Some(fault) = kept_action_fault::<P>(&cur, t, &mut bits)
                    {
                        path.push(*t);
                        return Walk::Failed(Failure {
                            trace_id: id,
                            fault,
                            states: std::mem::take(path),
                            end: End::Kept,
                            regs: std::mem::take(&mut regs),
                        });
                    }
                    if wide_overflow {
                        return Walk::Failed(Failure {
                            trace_id: id,
                            fault: Fault::Safety { err: ERR_ENCODING, code: 0 },
                            states: std::mem::take(path),
                            end: End::Kept,
                            regs: std::mem::take(&mut regs),
                        });
                    }
                    path.push(*t);
                    advanced = true;
                    break;
                }
                let nk = if non_kept_rem == 1 { 0 } else { gen_rng.below(non_kept_rem) };
                if nk >= non_kept.len() as u64 {
                    pruned_ok -= 1;
                    tally.generated += 1;
                    continue;
                }
                match non_kept.swap_remove(nk as usize) {
                    NonKept::Pruned { code, ord, wide_overflow } => {
                        tally.generated += 1;
                        match PrunedCheck::parse(code) {
                            PrunedCheck::Invariant { code: c, .. } => {
                                return Walk::Failed(Failure {
                                    trace_id: id,
                                    fault: Fault::Safety { err: ERR_INVARIANT, code: c },
                                    states: std::mem::take(path),
                                    end: End::PrunedSuccessor { code, ord },
                                    regs: std::mem::take(&mut regs),
                                });
                            }
                            PrunedCheck::Truncated => {
                                return Walk::Failed(Failure {
                                    trace_id: id,
                                    fault: Fault::Safety { err: ERR_ENCODING, code: 0 },
                                    states: std::mem::take(path),
                                    end: End::Kept,
                                    regs: std::mem::take(&mut regs),
                                });
                            }
                            PrunedCheck::Property { index: k, error } if plan.props => {
                                let fault = match error {
                                    Some(f) => property_error::<P>(k, Some(crate::check_order::pruned_fault(f))),
                                    None => Fault::Property(PropertyKind::Action, k),
                                };
                                return Walk::Failed(Failure {
                                    trace_id: id,
                                    fault,
                                    states: std::mem::take(path),
                                    end: End::PrunedSuccessor { code, ord },
                                    regs: std::mem::take(&mut regs),
                                });
                            }
                            PrunedCheck::Property { .. } => {
                                if wide_overflow {
                                    return Walk::Failed(Failure {
                                        trace_id: id,
                                        fault: Fault::Safety { err: ERR_ENCODING, code: 0 },
                                        states: std::mem::take(path),
                                        end: End::Kept,
                                        regs: std::mem::take(&mut regs),
                                    });
                                }
                            }
                        }
                    }
                    NonKept::Overflow => {
                        if let Some(r) = regs.last() {
                            crate::rt::restore(r);
                        }
                        let pruning = matches!(
                            P::overflow_action(&cur, PrunedChecks::Checked),
                            Some(OverflowAction::Slot { stage, .. }) if stage.is_pruning()
                        );
                        if pruning {
                            tally.generated += 1;
                        }
                        return Walk::Failed(Failure {
                            trace_id: id,
                            fault: Fault::Safety { err: ERR_ENCODING, code: 0 },
                            states: std::mem::take(path),
                            end: End::Kept,
                            regs: std::mem::take(&mut regs),
                        });
                    }
                }
            }
            if !advanced {
                if deadlock_on_simulation(n, true, plan.deadlock) {
                    return Walk::Failed(Failure {
                        trace_id: id,
                        fault: Fault::Safety { err: ERR_DEADLOCK, code: 0 },
                        states: std::mem::take(path),
                        end: End::Kept,
                        regs: std::mem::take(&mut regs),
                    });
                }
                break;
            }
            continue;
        }
        if plan.refuse_draws && !one_action {
            let draw = match ex.generated {
                events @ 2.. => Some(Draw::Successors { level, events }),
                _ if crate::rt::effects() != effects => Some(Draw::Effects { level }),
                _ => None,
            };
            if let Some(d) = draw {
                return failed(Fault::Draw(d), std::mem::take(path), std::mem::take(&mut regs));
            }
        }

        // TLC's simulator checks each successor's invariants and then `[][A]_v` action
        // properties in generation order, kept and pruned interleaved, stopping at the very
        // first failure or evaluation error and counting only states generated up to that stop
        for (i, &ev) in ex.events.iter().enumerate() {
            match ev {
                Event::Kept { idx, at_gen } => {
                    let t = &ex.kept[idx];
                    let c = match ex.check {
                        Some(_) => ex.codes[idx],
                        None => P::invariants_hold(t),
                    };
                    if c != 0 {
                        tally.generated += at_gen;
                        path.push(*t);
                        return Walk::Failed(Failure {
                            trace_id: id,
                            fault: Fault::Safety { err: ERR_INVARIANT, code: c },
                            states: std::mem::take(path),
                            end: End::Kept,
                            regs: std::mem::take(&mut regs),
                        });
                    }
                    if plan.props
                        && let Some(fault) = kept_action_fault::<P>(&cur, t, &mut bits)
                    {
                        tally.generated += at_gen;
                        path.push(*t);
                        return Walk::Failed(Failure {
                            trace_id: id,
                            fault,
                            states: std::mem::take(path),
                            end: End::Kept,
                            regs: std::mem::take(&mut regs),
                        });
                    }
                }
                Event::Pruned { code, at_gen } => {
                    // a multi-copy CONSTRAINED branch emits all `m` generated() calls before
                    // its `m` pruned(code) calls at the same `at_gen`, so the first failing
                    // copy is at `at_gen - burst + 1`
                    let burst = ex.events[i..]
                        .iter()
                        .take_while(|e| matches!(e, Event::Pruned { at_gen: g, .. } if *g == at_gen))
                        .count();
                    let first_gen = pruned_burst_first_gen(at_gen, burst);
                    match PrunedCheck::parse(code) {
                        PrunedCheck::Invariant { code: c, .. } => {
                            tally.generated += first_gen;
                            return Walk::Failed(Failure {
                                trace_id: id,
                                fault: Fault::Safety { err: ERR_INVARIANT, code: c },
                                states: std::mem::take(path),
                                end: End::PrunedSuccessor { code, ord: 0 },
                                regs: std::mem::take(&mut regs),
                            });
                        }
                        PrunedCheck::Truncated => {
                            tally.generated += first_gen;
                            return Walk::Failed(Failure {
                                trace_id: id,
                                fault: Fault::Safety { err: ERR_ENCODING, code: 0 },
                                states: std::mem::take(path),
                                end: End::Kept,
                                regs: std::mem::take(&mut regs),
                            });
                        }
                        PrunedCheck::Property { index: k, error } if plan.props => {
                            let fault = match error {
                                Some(f) => property_error::<P>(k, Some(crate::check_order::pruned_fault(f))),
                                None => Fault::Property(PropertyKind::Action, k),
                            };
                            tally.generated += first_gen;
                            return Walk::Failed(Failure {
                                trace_id: id,
                                fault,
                                states: std::mem::take(path),
                                end: End::PrunedSuccessor { code, ord: 0 },
                                regs: std::mem::take(&mut regs),
                            });
                        }
                        PrunedCheck::Property { .. } => {}
                    }
                }
                Event::Overflow { at_gen } => {
                    // restore registers as `cur`'s expansion began before classifying the fault
                    if let Some(r) = regs.last() {
                        crate::rt::restore(r);
                    }
                    // TLC counts a successor whose CONSTRAINT or ACTION_CONSTRAINT failed as
                    // generated, but not one whose evaluation in Next failed before producing
                    // a state
                    let pruning = matches!(
                        P::overflow_action(&cur, PrunedChecks::Checked),
                        Some(OverflowAction::Slot { stage, .. }) if stage.is_pruning()
                    );
                    tally.generated += overflow_generated_at(at_gen, pruning);
                    return Walk::Failed(Failure {
                        trace_id: id,
                        fault: Fault::Safety { err: ERR_ENCODING, code: 0 },
                        states: std::mem::take(path),
                        end: End::Kept,
                        regs: std::mem::take(&mut regs),
                    });
                }
            }
        }

        tally.generated += ex.generated;
        // TLC's simulator reports a deadlock at a state whose successors the CONSTRAINT all
        // prunes too, where its search reports none, after checking every successor above
        if deadlock_on_simulation(n, ex.kept.is_empty(), plan.deadlock) {
            return Walk::Failed(Failure {
                trace_id: id,
                fault: Fault::Safety { err: ERR_DEADLOCK, code: 0 },
                states: std::mem::take(path),
                end: End::Kept,
                regs: std::mem::take(&mut regs),
            });
        }

        if ex.kept.is_empty() {
            break;
        }
        // one action's successors are checked in the order it generates them, as TLC checks
        // them, so only the pick among them, once every one passed, is TLC's own draw
        if plan.refuse_draws && one_action && ex.generated >= 2 {
            return failed(Fault::Draw(Draw::Successors { level, events: ex.generated }), std::mem::take(path), std::mem::take(&mut regs));
        }

        path.push(ex.kept[rng.pick(ex.kept.len())]);
    }

    let steps = path.len() as u64 - 1;
    // the temporal checks hold of the behavior as it ended, as TLC checks each trace
    if let Some(spill) = plan.live {
        let fault = match liveness::check_behavior::<P>(path, spill) {
            Ok(None) => return Walk::Done { steps },
            Ok(Some(v)) => Fault::Temporal(v),
            Err(e) => Fault::Atom(e),
        };
        return Walk::Failed(Failure { trace_id: id, fault, states: std::mem::take(path), end: End::Kept, regs: Vec::new() });
    }

    Walk::Done { steps }
}

/// What one block of behaviors came to
struct BlockOut<St> {
    block: u64,
    tally: Tally,
    failure: Option<Failure<St>>,
}

/// Walks `plan.traces` behaviors on `threads` workers; the totals of every behavior before the
/// first that failed, and that failure
fn run_walks<P: Spec>(plan: Plan<'_>, threads: NonZeroUsize) -> (Tally, Option<Failure<P::St>>) {
    let threads = threads.get();
    // a few hundred blocks a worker keep every worker busy to the end, and the blocks few
    let size = (plan.traces / (threads as u64 * 256)).clamp(1, 1 << 12);
    let blocks = plan.traces.div_ceil(size);
    let next = AtomicU64::new(0);
    // the lowest block with a failure, u64::MAX while there is none
    let stop = AtomicU64::new(u64::MAX);
    // no more workers than blocks, so a short simulation spawns few threads
    let workers = (threads as u64).min(blocks).max(1) as usize;
    let outs: Vec<BlockOut<P::St>> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                sc.spawn(|| {
                    let mut mine = Vec::new();
                    let mut path = Vec::with_capacity(plan.depth.min(1 << 16) as usize + 1);
                    let mut ex = Expansion::new::<P>(plan.props, plan.generate);
                    loop {
                        let b = next.fetch_add(1, Ordering::Relaxed);
                        if b >= blocks || b > stop.load(Ordering::Relaxed) {
                            break;
                        }

                        let mut out = BlockOut { block: b, tally: Tally::default(), failure: None };
                        for id in b * size..((b + 1) * size).min(plan.traces) {
                            match walk::<P>(plan, id, b, &stop, &mut out.tally, &mut path, &mut ex) {
                                Walk::Done { steps } => out.tally.done(steps),
                                Walk::Failed(f) => {
                                    stop.fetch_min(b, Ordering::Relaxed);
                                    out.failure = Some(f);
                                    break;
                                }
                                Walk::Abandoned => break,
                            }
                        }

                        crate::progress::simulated(out.tally.generated, out.tally.completed);
                        mine.push(out);
                    }

                    mine
                })
            })
            .collect();

        handles.into_iter().flat_map(|h| h.join().expect("simulation worker panicked")).collect()
    });

    // every block below the lowest failing one ran to its end and holds no failure, and the
    // blocks above it no longer count
    let last = stop.into_inner();
    let mut total = Tally::default();
    let mut failure = None;
    for o in outs.into_iter().filter(|o| o.block <= last) {
        total.add(&o.tally);
        if o.block == last {
            failure = o.failure;
        }
    }

    (total, failure)
}

/// Behavior `id` of the run alone, its totals and its failure: what the run walks for it,
/// whichever behaviors walk around it
fn replay<P: Spec>(plan: Plan<'_>, id: u64) -> Result<(Tally, Option<Failure<P::St>>)> {
    if id >= plan.traces {
        return Err(color_eyre::Report::new(crate::HostStop::usage(
            format!("--replay {id}: the run walks behaviors 0 to {}", plan.traces - 1),
            None,
        )));
    }
    let mut tally = Tally::default();
    let mut path = Vec::new();
    let mut ex = Expansion::new::<P>(plan.props, plan.generate);
    Ok(match walk::<P>(plan, id, 0, &AtomicU64::new(u64::MAX), &mut tally, &mut path, &mut ex) {
        Walk::Done { steps } => {
            tally.done(steps);
            (tally, None)
        }
        Walk::Failed(f) => (tally, Some(f)),
        Walk::Abandoned => unreachable!("nothing stops a lone behavior"),
    })
}

/// Walks the random behaviors `sim` asks for of model `P` on `threads` workers; the run's
/// summary, or a `Stopped` error carrying it when a behavior fails
pub fn run<P: Spec>(args: &GenArgs, threads: usize, sim: &SimArgs) -> Result<Value> {
    let generate = std::env::var_os(ENV_GENERATE).is_some_and(|v| v == "1");
    run_with_mode::<P>(args, threads, sim, generate)
}

fn run_with_mode<P: Spec>(args: &GenArgs, threads: usize, sim: &SimArgs, generate: bool) -> Result<Value> {
    // TLC's simulator computes all of Init before it walks a behavior
    check_pre_init_eval::<P>()?;
    // the runner's own --threads 0 runs on one worker, which the summary reports
    let threads = NonZeroUsize::new(threads).unwrap_or(NonZeroUsize::MIN);
    let live = &P::meta().live;
    let props = live.on && !args.skip_liveness;
    if props && live.checks.windows(2).any(|w| w[0].0 != w[1].0) {
        bail!("simulation with multiple temporal properties needs TLC’s joint violation report");
    }
    // the bound is read once, as every behavior's product is small and checked many times
    let spill = if props && !live.checks.is_empty() { Some(liveness::LiveSpill::auto(None)?) } else { None };
    let plan = Plan { inline: args.inline, deadlock: args.deadlock::<P>(), props, live: spill.as_ref(), seed: sim.seed.unwrap_or_else(random_seed), traces: sim.num_traces, depth: sim.depth, refuse_draws: sim.refuse_draws, generate };
    let traced = !args.trace.no_trace;
    let start = Instant::now();
    // the live counts start from Init's states, as the summary's do
    crate::progress::simulated(P::meta().init_generated, 0);
    let summary = |t: &Tally, failing: Option<u64>| {
        let secs = start.elapsed().as_secs_f64();
        // Init's states count as generated once, as the search counts them
        let generated = t.generated + P::meta().init_generated;
        json!({
            "spec": P::meta().name, "mode": "simulate", "generated_model": true, "state_bytes": P::W * 8,
            "init": P::init().len(), "seconds": secs,
            "simulation": wire::Simulation {
                seed: Some(wire::Seed::Native(plan.seed)), traces: Some(plan.traces), depth: Some(plan.depth),
                init_generated: P::meta().init_generated,
                temporal_checks: if props { live.checks.len() as u64 } else { 0 },
                traces_completed: t.completed, states_generated: generated,
                max_depth_reached: t.max_depth,
                mean_depth: if t.completed == 0 { 0.0 } else { t.steps as f64 / t.completed as f64 },
                states_per_s: Some(generated as f64 / secs.max(1e-9)),
                failing_trace: failing,
            },
            "extra": {"threads": threads.get(), "inline": args.inline, "generate": plan.generate},
        })
    };

    // TLC checks every initial state in Init's order before it walks from any, so a failing
    // one stops the run whatever the seed, the CONSTRAINT's pruned ones and each state of a
    // SYMMETRY or VIEW class included; TLC's simulator leaves initial-state PROPERTY
    // predicates unchecked
    crate::rt::set_thread_level(Some(0));
    let item_end = |item: crate::init_order::Item| match item {
        crate::init_order::Item::Kept(i) => (vec![P::init()[i]], End::Kept),
        crate::init_order::Item::Pruned(j) => (Vec::new(), End::PrunedInit(j)),
    };
    // TLC's simulator scans every initial state's invariants first, its effects running
    if let Some(stop) = crate::init_order::simulator_safety::<P>(trace::PrunedChecks::Checked, crate::init_order::Candidates::Every) {
        let (states, end) = item_end(stop.item);
        let f = Failure {
            trace_id: 0,
            fault: Fault::Safety { err: stop.fail.err, code: stop.fail.inv },
            states,
            end,
            regs: Vec::new(),
        };
        return finish::<P>(f, true, traced, summary(&Tally::default(), None));
    }
    // the CONSTRAINT's effects on the state whose CONSTRAINT or VIEW raises, which TLC makes
    // before the error stops it, and the registers every behavior starts from
    crate::rt::start_rest();
    crate::rt::started();
    // a CONSTRAINT or VIEW error on a later initial state stops once earlier ones are checked
    check_post_init_stop::<P>()?;

    // TLC stops on an Init no state satisfies, and a pass over no behavior would claim too much
    if P::init().is_empty() {
        let flag = if plan.generate { "--generate" } else { "--simulate" };
        bail!("no initial state satisfies Init and the CONSTRAINT, so {flag} has no behavior to walk");
    }

    // TLC checks every concrete initial state before LiveCheck.checkTrace uses
    // symmetry fingerprints. Our behavior checker compares concrete states
    if plan.live.is_some() && P::meta().symmetry {
        return Err(Report::new(crate::HostStop::need_skip_liveness(
            "simulation with temporal PROPERTIES and SYMMETRY is not supported: TLC fingerprints the trace under symmetry",
        )));
    }

    let walked = match sim.replay {
        Some(id) => replay::<P>(plan, id)?,
        None => run_walks::<P>(plan, threads),
    };
    match walked {
        (tally, None) => Ok(summary(&tally, None)),
        (tally, Some(f)) => {
            let s = summary(&tally, Some(f.trace_id));
            finish::<P>(f, false, traced, s)
        }
    }
}

/// The path of a failed behavior through `states` to its end, failing as `target` says
fn failure_path<P: Spec>(target: Target, states: Vec<P::St>, end: End, regs: &[BTreeMap<i64, i64>]) -> Result<trace::Path<P::St>> {
    crate::progress::pause();
    match end {
        End::Kept => trace::path_through_regs::<P>(target, states, regs),
        End::PrunedSuccessor { code, ord } => {
            trace::path_through_regs::<P>(target, states, regs).and_then(|p| ends_pruned_at::<P>(p, code, ord))
        }
        End::PrunedInit(j) => Ok(trace::pruned_init(target, j)),
    }
}

/// Extends `path` past its last state to the `ord`-th (0-based) pruned successor failing with `code`
fn ends_pruned_at<P: Spec>(mut path: trace::Path<P::St>, code: u32, ord: usize) -> Result<trace::Path<P::St>> {
    if ord == 0 {
        return trace::ends_pruned::<P>(path, code);
    }
    let last = path.states.last().ok_or_else(|| color_eyre::eyre::eyre!("a pruned successor with no state before it"))?;
    let mut found = None;
    let mut seen = 0usize;
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    // the saved expansion records this level, which a stale thread level would replace
    crate::rt::set_thread_level(None);
    crate::rt::set_level(path.states.len() as u64);
    crate::rt::expand_begin();
    P::traced_pruned(last, &mut |k, c, it| {
        if found.is_none() && c == code {
            if seen == ord {
                found = Some(trace::PrunedEnd::successor(k, it));
            }
            seen += 1;
        }
    });
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    path.pruned = Some(found.ok_or_else(|| color_eyre::eyre::eyre!("no slot builds pruned successor #{ord} of trace state {}", path.states.len()))?);
    Ok(path)
}

/// What a run whose behavior failed comes to: a `Stopped` error for an invariant, a deadlock
/// or an overflow, as the search stops; for a PROPERTY, the summary with the liveness pass's
/// `status`, `kind` and `property`, and, when `traced`, the counterexample, printed to stderr
/// as TLC prints it and put in the summary as the liveness pass puts it
fn finish<P: Spec>(f: Failure<P::St>, initial: bool, traced: bool, mut summary: Value) -> Result<Value> {
    let live = &P::meta().live;
    // a fault replayed from the last state reads the registers its expansion started with, not
    // what that expansion or a later walk wrote
    if let Some(r) = f.regs.last() {
        crate::rt::restore(r);
    }
    match f.fault {
        Fault::Safety { err, code } => Err(stopped::<P>(crate::init_order::Safety { err, inv: code }, initial, f.states, f.end, &f.regs, traced, summary)),
        Fault::Atom(e) => Err(e),
        Fault::Draw(d) => Err(d.error()),
        Fault::GenerateEffects { level } => Err(color_eyre::eyre::eyre!(
            "warpspec -generate cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects at level {level}"
        )),
        Fault::Property(kind, k) => {
            let property = match kind {
                PropertyKind::Initial => live.init[k].0,
                PropertyKind::Action => live.action[k].0,
            };
            PropertyStatus::PropertyViolated { kind: match kind {
                PropertyKind::Initial => wire::Property::Initial,
                PropertyKind::Action => wire::Property::Action,
            }, property: property.into() }.attach(&mut summary);
            if traced {
                match failure_path::<P>(Target::Property(kind, property), f.states, f.end, &f.regs).and_then(|p| trace::render::<P>(&p, None, trace::PrunedChecks::Checked)) {
                    Ok(trace::RenderOutcome::Unprintable(e)) => eprintln!("no counterexample trace: {e}"),
                    Ok(trace::RenderOutcome::Rendered(r)) => {
                        eprint!("{}", r.text);
                        if let Some(fields) = r.json.as_object() {
                            summary.as_object_mut().expect("simulation summary").extend(fields.clone());
                        }
                    }
                    Err(e) => eprintln!("no counterexample trace: {e}"),
                }
            }
            Ok(summary)
        }
        Fault::PropertyError(k, raised) => {
            // TLC stops with its error and the behavior up to the step, exiting 14 for a false
            // Assert and 255 for any other error, as the liveness pass reports it
            let property = live.action[k].0;
            PropertyStatus::PropertyError { kind: wire::PropertyError::Action, property: property.into(), raised: raised.kind() }.attach(&mut summary);
            if traced {
                let mut head = format!("Error: Evaluating action property {property} failed.");
                if matches!(raised, Raised::Assert) {
                    head.push_str("\nThe first argument of Assert evaluated to FALSE.");
                }
                match failure_path::<P>(Target::Property(PropertyKind::Action, property), f.states, f.end, &f.regs).and_then(|p| trace::render_step_failure::<P>(&head, &p)) {
                    Ok(trace::RenderOutcome::Unprintable(e)) => eprintln!("no counterexample trace: {e}"),
                    Ok(trace::RenderOutcome::Rendered(r)) => {
                        eprint!("{}", r.text);
                        summary["trace"] = r.json;
                    }
                    Err(e) => eprintln!("no counterexample trace: {e}"),
                }
            }
            Ok(summary)
        }
        Fault::Temporal(v) => {
            let property = live.checks[v.check].0;
            PropertyStatus::LivenessViolated { kind: wire::Temporal::Temporal, property: property.into(), lasso: wire::Lasso { stem: v.lasso.stem_steps(), cycle: v.lasso.cycle_steps() } }.attach(&mut summary);
            summary["check"] = json!(v.check);
            if traced {
                match trace::render_lasso::<P>(property, &v.lasso) {
                    Ok(r) => {
                        eprint!("{}", r.text);
                        summary["counterexample"] = r.json;
                    }
                    Err(e) => eprintln!("no counterexample trace: {e}"),
                }
            }
            Ok(summary)
        }
    }
}

/// The error a behavior that failed with error bits `err` and invariant code `code` stops the
/// run with: its counterexample when `traced`, through `states` to `end`, and the run's
/// summary. An overflow's ends at the state whose successor overflowed
fn stopped<P: Spec>(safety: crate::init_order::Safety, initial: bool, states: Vec<P::St>, end: End, regs: &[BTreeMap<i64, i64>], traced: bool, summary: Value) -> Report {
    let (err, code) = (safety.err, safety.inv);
    // a behavior fails one way at its last step: a deadlock, or an invariant before an
    // overflow, as a level ranks them
    let cause = match Cause::of::<P>(err, code) {
        Ok(Some(c)) => c,
        Ok(None) => return check_err(err).expect_err("a failed behavior has an error bit"),
        Err(e) => return e,
    };
    let (inv, target) = match cause {
        Cause::Invariant { code, failure } => (Some(failure), Some(Target::Invariant(code))),
        Cause::Deadlock => (None, Some(Target::Deadlock)),
        Cause::Overflow => (None, Some(Target::Overflow)),
    };
    // how the overflowing successor failed, which a rendered trace names on its own
    let fault = match (cause, &end) {
        (Cause::Overflow, End::Kept) if !traced => trace::behavior_fault::<P>(&states, trace::PrunedChecks::Checked),
        _ => None,
    };
    let trace = match target.filter(|_| traced) {
        Some(t) => match failure_path::<P>(t, states, end, regs).and_then(|p| trace::render_simulation::<P>(&p, inv, trace::PrunedChecks::Checked)) {
            Ok(r) => Some(r),
            Err(e) => {
                eprintln!("no counterexample trace: {e}");
                None
            }
        },
        None => None,
    };

    // TLC's simulator stops on an initial state's invariant error with exit 255; marking
    // `initial` lets the CLI tell an initial-state error apart even under `--no-trace`
    Report::new(Stopped { cause, verification_trace: None, recovery_regs: None, stack_prints: Vec::new(), other: err & !SPEC_ERRORS, trace, fault, summary: Some(summary), raised_on: if initial { RaisedOn::Initial } else { RaisedOn::Kept }, pruned_state: None, rebuild: None, init_item: None, cutoff: None, replay: None, keep_call_stack: Default::default(), then_deadlocked: false })
}

// the tests run compiled-in generated models, which only a non-sweep build in the repository lists
#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use super::*;

    #[test]
    fn rng_is_a_function_of_seed_and_trace() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let draw = |seed, id| {
            let mut r = Rng::for_trace(seed, id);
            [r.next(), r.next(), r.below(7)]
        };
        assert_eq!(draw(42, 3), draw(42, 3));
        assert_ne!(draw(42, 3), draw(42, 4));
        assert_ne!(draw(42, 3), draw(43, 3));
        let mut r = Rng::for_trace(1, 0);
        let mut seen = [0u32; 3];
        for _ in 0..3000 {
            seen[r.below(3) as usize] += 1;
        }
        assert!(seen.iter().all(|&n| (800..1200).contains(&n)), "{seen:?}");
        assert!(random_seed() < 1 << 53);
    }

    type SimulationResult = std::result::Result<Value, (Cause, Option<Value>, Box<Value>)>;

    /// The simulation of a fixture model: its summary, or the stopped run's cause, trace and
    /// summary
    fn simulate(model: &str, threads: usize, sim: SimArgs) -> SimulationResult {
        simulate_with(model, threads, sim, false)
    }

    /// `simulate`, under `--no-deadlock` when `no_deadlock`
    fn simulate_with(model: &str, threads: usize, sim: SimArgs, no_deadlock: bool) -> SimulationResult {
        let args = GenArgs { model: Some(model.into()), lib: None, inline: false, skip_liveness: true, no_deadlock, fp128: false, installed: false, liveness_engine: Default::default(), symmetry_liveness: Default::default(), live_caps: Default::default(), trace: crate::generated::TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20, counterexample: false, max_set_size: crate::generated::TLC_MAX_SET_SIZE } };
        crate::generated::with_spec_64::<crate::generated::Models, _>(&args, crate::generated::Simulate { args: &args, threads, sim: &sim }).and_then(|r| r).map_err(|e| {
            let s = e.downcast::<Stopped>().expect("a stopped run");
            (s.cause, s.trace.and_then(trace::RenderOutcome::display).map(|t| t.json), Box::new(s.summary.expect("a summary")))
        })
    }

    /// The error a run under `--refuse-draws` stops with, which is no [`Stopped`]
    fn refused(model: &str, sim: SimArgs) -> String {
        let args = GenArgs { model: Some(model.into()), lib: None, inline: false, skip_liveness: true, no_deadlock: false, fp128: false, installed: false, liveness_engine: Default::default(), symmetry_liveness: Default::default(), live_caps: Default::default(), trace: crate::generated::TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20, counterexample: false, max_set_size: crate::generated::TLC_MAX_SET_SIZE } };
        let e = crate::generated::with_spec_64::<crate::generated::Models, _>(&args, crate::generated::Simulate { args: &args, threads: 2, sim: &sim }).and_then(|r| r).expect_err("a draw is refused");
        assert!(e.downcast_ref::<Stopped>().is_none(), "{e:#}");
        format!("{e:#}")
    }

    #[test]
    fn a_walk_that_draws_is_refused_under_refuse_draws() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // the jugs' first state has six successors, among which TLC's simulator draws its own
        let e = refused("trace_diehard", SimArgs { num_traces: 50, depth: 30, seed: Some(7), replay: None, refuse_draws: true });
        assert!(e.contains("does not reproduce the draws of TLC's simulator") && e.contains("the state at level 1 has"), "{e}");
        // without it the same walks run, the jugs to their violation
        let (cause, _, _) = simulate("trace_diehard", 2, SimArgs { num_traces: 2000, depth: 30, seed: Some(7), replay: None, refuse_draws: false }).expect_err("the jugs reach 4 gallons");
        assert!(matches!(cause, Cause::Invariant { .. }), "{cause:?}");
    }

    /// A summary's counts, without the timings that differ from run to run
    fn counts(v: &Value) -> Value {
        let mut s = v["simulation"].clone();
        s.as_object_mut().expect("an object").remove("states_per_s");
        s
    }

    #[test]
    fn violation_is_the_same_on_any_thread_count() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let sim = SimArgs { num_traces: 2000, depth: 30, seed: Some(7), replay: None, refuse_draws: false };
        let one = simulate("trace_diehard", 1, sim).expect_err("the jugs reach 4 gallons");
        let many = simulate("trace_diehard", 6, sim).expect_err("the jugs reach 4 gallons");
        assert!(matches!(one.0, Cause::Invariant { .. }), "{:?}", one.0);
        let trace = one.1.as_ref().expect("a trace");
        assert_eq!(trace["violation"]["kind"], "invariant");
        let steps = trace["trace"].as_array().expect("trace states");
        assert_eq!(steps[0]["action"], "Initial predicate");
        assert_eq!(steps.last().expect("a last state")["vars"]["big"], 4, "{trace}");
        assert_eq!(one.1, many.1);
        assert_eq!(counts(&one.2), counts(&many.2));
        assert_eq!(one.2["simulation"]["seed"], 7);
        assert_eq!(one.2["simulation"]["traces_completed"], one.2["simulation"]["failing_trace"]);

        // the failing behavior, walked alone, fails the same way with the same trace
        let id = one.2["simulation"]["failing_trace"].as_u64().expect("a failing behavior");
        let alone = simulate("trace_diehard", 1, SimArgs { replay: Some(id), ..sim }).expect_err("the same failure");
        assert_eq!((alone.0, alone.1), (one.0, one.1));
        assert_eq!(alone.2["simulation"]["failing_trace"], id);
        // a behavior that passes walks alone to its end, and one past the run is refused
        let passing = simulate("trace_diehard", 1, SimArgs { replay: Some(0), ..sim });
        assert!(id == 0 || passing.is_ok_and(|v| v["simulation"]["traces_completed"] == 1));
        let args = GenArgs { model: Some("trace_diehard".into()), lib: None, inline: false, skip_liveness: true, no_deadlock: false, fp128: false, installed: false, liveness_engine: Default::default(), symmetry_liveness: Default::default(), live_caps: Default::default(), trace: crate::generated::TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20, counterexample: false, max_set_size: crate::generated::TLC_MAX_SET_SIZE } };
        let past = crate::generated::with_spec_64::<crate::generated::Models, _>(&args, crate::generated::Simulate { args: &args, threads: 1, sim: &SimArgs { replay: Some(2000), ..sim } }).and_then(|r| r);
        assert!(past.is_err_and(|e| e.to_string().contains("--replay 2000")));
    }

    /// A seed's behaviors are fixed: these counts are the GPU tests' expectations too
    /// (metal/tests/sim.rs, lir/tests/cuda_host.rs), so CPU and GPU walk the same behaviors
    #[test]
    fn seeded_counts_are_fixed() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let sim = SimArgs { num_traces: 2000, depth: 30, seed: Some(7), replay: None, refuse_draws: false };
        let (_, trace, summary) = simulate("trace_diehard", 3, sim).expect_err("the jugs reach 4 gallons");
        let s = &summary["simulation"];
        assert_eq!((s["failing_trace"].as_u64(), s["states_generated"].as_u64()), (Some(141), Some(25537)), "{summary}");
        assert_eq!(trace.expect("a trace")["trace"].as_array().map(Vec::len), Some(27));
        let sim = SimArgs { num_traces: 500, depth: 100, seed: Some(1), replay: None, refuse_draws: false };
        let v = simulate("ewd998_n3", 4, sim).expect("EWD998's invariants hold");
        let s = &v["simulation"];
        assert_eq!((s["states_generated"].as_u64(), s["max_depth_reached"].as_u64(), s["mean_depth"].as_f64()), (Some(146148), Some(100), Some(47.096)), "{v}");
    }

    #[test]
    fn deadlock_stops_with_its_path() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let (err, trace, summary) = simulate("trace_deadlock", 3, SimArgs { num_traces: 50, depth: 100, seed: Some(1), replay: None, refuse_draws: false }).expect_err("a deadlock");
        assert_eq!(err, Cause::Deadlock);
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"]["kind"], "deadlock");
        assert!(summary["simulation"]["failing_trace"].is_u64(), "{summary}");

        // without the deadlock check every behavior ends at the deadlocked state
        let v = simulate_with("trace_deadlock", 3, SimArgs { num_traces: 50, depth: 100, seed: Some(1), replay: None, refuse_draws: false }, true).expect("no deadlock reported");
        assert_eq!(v["simulation"]["traces_completed"], 50, "{v}");
    }

    #[test]
    fn overflow_stops_with_its_path_and_action() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let (cause, trace, _) = simulate("trace_overflow", 2, SimArgs { num_traces: 50, depth: 100, seed: Some(3), replay: None, refuse_draws: false }).expect_err("Div divides by zero at x = 2");
        assert_eq!(cause, Cause::Overflow);
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "module", "site": 0, "stage": "next"}));
        // the walk may stutter through Div before x = 2, but it never goes down
        let xs: Vec<i64> = trace["trace"].as_array().expect("trace states").iter().map(|s| s["vars"]["x"].as_i64().expect("x")).collect();
        assert_eq!(xs.first(), Some(&0), "{trace}");
        assert_eq!(xs.last(), Some(&2), "{trace}");
        assert!(xs.windows(2).all(|w| w[1] == w[0] || w[1] == w[0] + 1), "{trace}");
    }

    #[test]
    fn pruned_states_fail_as_under_tlc() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC -simulate on TracePruned stops on Inv at a successor x > 3 the CONSTRAINT prunes,
        // the only states where r.b is "hi"
        let (err, trace, _) = simulate("trace_pruned", 2, SimArgs { num_traces: 50, depth: 10, seed: Some(7), replay: None, refuse_draws: false }).expect_err("a pruned state fails Inv");
        assert!(matches!(err, Cause::Invariant { .. }), "{err:?}");
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"]["name"], "Inv", "{trace}");
        let last = trace["trace"].as_array().expect("trace states").last().expect("a last state").clone();
        assert_eq!(last["pruned"], true, "{trace}");
        assert_eq!(last["tla"]["r"].as_str().map(|r| r.contains("\"hi\"")), Some(true), "{trace}");
        assert!(last["vars"]["x"].as_u64().expect("x") > 3, "{trace}");

        // and on PrunedStartInv at the pruned initial state x = 3, whatever the seed
        let (err, trace, _) = simulate("trace_pruned_init", 1, SimArgs { num_traces: 5, depth: 5, seed: Some(1), replay: None, refuse_draws: false }).expect_err("Init fails Low");
        assert!(matches!(err, Cause::Invariant { .. }), "{err:?}");
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"]["name"], "Low");
        assert_eq!(trace["trace"].as_array().map(Vec::len), Some(1));
        assert_eq!(trace["trace"][0]["vars"]["x"], 3, "{trace}");
    }

    #[test]
    fn safe_model_walks_every_trace() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let sim = SimArgs { num_traces: 300, depth: 40, seed: Some(11), replay: None, refuse_draws: false };
        let v = simulate("voting", 4, sim).expect("Voting's invariant holds");
        let s = &v["simulation"];
        assert_eq!(s["traces_completed"], 300);
        assert!(s["states_generated"].as_u64().expect("states") > 300, "{v}");
        assert!(s["max_depth_reached"].as_u64().expect("depth") <= 40, "{v}");
        assert_eq!(counts(&v), counts(&simulate("voting", 1, sim).expect("Voting's invariant holds")));
        // the runner's own --threads 0 runs on one worker, and says so
        let zero = simulate("voting", 0, sim).expect("Voting's invariant holds");
        assert_eq!(counts(&v), counts(&zero));
        assert_eq!(zero["extra"]["threads"], 1);
    }
}

#[cfg(test)]
mod generate_unit_tests {
    use super::*;

    fn expansion(generated: u64, events: Vec<Event>) -> Expansion<u64> {
        Expansion { kept: Vec::new(), generated, events, check: None, codes: Vec::new(), halt: None }
    }

    #[test]
    fn build_candidates_coalesces_wide_overflows_tracks_pruned_ord_and_counts_pruned_ok() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let ex = expansion(
            9,
            vec![
                Event::Kept { idx: 0, at_gen: 1 },
                Event::Kept { idx: 1, at_gen: 2 },
                Event::Overflow { at_gen: 2 },
                // Multi-copy burst of 2 pruned events at at_gen=4 shares ord=0
                Event::Pruned { code: 3, at_gen: 4 },
                Event::Pruned { code: 3, at_gen: 4 },
                // Second distinct pruned slot with same code=3 gets ord=1
                Event::Pruned { code: 3, at_gen: 5 },
                Event::Overflow { at_gen: 5 },
                Event::Overflow { at_gen: 6 },
                Event::Overflow { at_gen: 6 },
                Event::Overflow { at_gen: 7 },
                Event::Pruned { code: 9, at_gen: 7 },
            ],
        );
        let c = build_candidates(&ex);
        assert_eq!(c.kept, vec![(0, false), (1, true)]);
        assert_eq!(c.non_kept.len(), 5);
        assert_eq!(c.pruned_ok, 2);
        assert!(matches!(c.non_kept[0], NonKept::Pruned { code: 3, ord: 0, wide_overflow: false }));
        assert!(matches!(c.non_kept[1], NonKept::Pruned { code: 3, ord: 0, wide_overflow: false }));
        assert!(matches!(c.non_kept[2], NonKept::Pruned { code: 3, ord: 1, wide_overflow: true }));
        assert!(matches!(c.non_kept[3], NonKept::Overflow));
        assert!(matches!(c.non_kept[4], NonKept::Pruned { code: 9, ord: 0, wide_overflow: true }));
    }
}
