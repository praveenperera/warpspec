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
//! The cfg's PROPERTIES are checked on the walks too, unless `--skip-liveness`. A `[][A]_v`
//! conjunct is checked on each step to a successor the walk generates, kept or pruned, after
//! the invariants, as TLC's simulator checks it; a state-predicate conjunct on every initial
//! state, as the search checks it (TLC's simulator leaves these unchecked); and each temporal
//! check, fairness included, on each behavior that ends, over the graph of its states and
//! steps with every state stuttering, as TLC's simulator checks a trace. None of them draws,
//! so the behaviors a seed walks do not depend on the PROPERTIES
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
use serde_json::{Value, json};

use super::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
use crate::check_err;
use crate::generated::{Cause, GenArgs, GenSink, PrunedFail, RaisedOn, SPEC_ERRORS, Spec, Stopped, first_failure};
use crate::liveness::{self, BehaviorViolation};
use crate::trace::{self, PropertyKind, Target};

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

/// The successors of one state: those the CONSTRAINT keeps, how many Next generated in all,
/// whether one held a value outside the encoding, and the codes of the checks the pruned ones
/// failed
struct Expansion<St> {
    kept: Vec<St>,
    generated: u64,
    overflow: bool,
    pruned: Vec<u32>,
    /// For a model that calls the checker's runtime, the invariants, checked on each kept
    /// successor as Next generates it, as TLC checks them, with their codes in `codes`
    check: Option<fn(&St) -> u32>,
    codes: Vec<u32>,
}

impl<St: Copy> Expansion<St> {
    fn new<P: Spec<St = St>>() -> Self {
        let check = P::meta().runtime.map(|_| P::invariants_hold as fn(&St) -> u32);
        Self { kept: Vec::new(), generated: 0, overflow: false, pruned: Vec::new(), check, codes: Vec::new() }
    }

    fn clear(&mut self) {
        self.kept.clear();
        self.codes.clear();
        self.generated = 0;
        self.overflow = false;
        self.pruned.clear();
    }
}

impl<St: Copy> GenSink<St> for Expansion<St> {
    fn generated(&mut self) {
        self.generated += 1;
    }

    fn emit(&mut self, s: &St) {
        if let Some(check) = self.check {
            self.codes.push(check(s));
        }
        self.kept.push(*s);
    }

    fn overflow(&mut self) {
        self.overflow = true;
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push(code);
    }
}

/// Where a failed behavior's trace ends
#[derive(Clone, Copy)]
enum End {
    /// At the last of its states
    Kept,
    /// At a successor of its last state that CONSTRAINT or ACTION_CONSTRAINT pruned, the first
    /// that fails with this pruned-check code
    PrunedSuccessor(u32),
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
}

/// The error a `[][A]_v` conjunct raised on a step, which TLC tells apart by its exit code
#[derive(Clone, Copy)]
enum Raised {
    Assert,
    Error,
}

impl Raised {
    /// The error TLC raises for the model's fault, or `None` for one the encoding failed
    fn of(f: Option<crate::generated::Fault>) -> Option<Self> {
        match f? {
            crate::generated::Fault::Assert => Some(Self::Assert),
            crate::generated::Fault::Eval => Some(Self::Error),
            crate::generated::Fault::Overflow => None,
        }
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
}

/// Whether bit `atom` of `bits` is set
fn bit(bits: &[u64], atom: u32) -> bool {
    bits[atom as usize / 64] >> (atom % 64) & 1 != 0
}

/// Where a step that fails a `[][A]_v` conjunct goes
enum StepTo {
    /// To the successor at this index of the kept ones
    Kept(usize),
    /// To a successor the CONSTRAINT or ACTION_CONSTRAINT prunes, which fails with this code
    Pruned(u32),
}

/// The first step from `cur` that fails a `[][A]_v` conjunct, and how: the kept successors in
/// the order Next emitted them, then the pruned ones, whose conjuncts the model checked as it
/// pruned them. `bits` is scratch space
fn action_fault<P: Spec>(cur: &P::St, ex: &Expansion<P::St>, bits: &mut Vec<u64>) -> Option<(StepTo, Fault<P::St>)> {
    let live = &P::meta().live;
    if live.action.is_empty() {
        return None;
    }

    // a check the encoding failed, such as an Append past its cap, is no error TLC raises,
    // and stops the run as an atom that could not be evaluated
    let error = |k: usize, f: Option<crate::generated::Fault>| match Raised::of(f) {
        Some(r) => Fault::PropertyError(k, r),
        None => Fault::Atom(liveness::atom_error::<P>(live.state_atoms, live.action[k].1 + 1, false).expect_err("a nonzero atom code is an error")),
    };
    for (j, t) in ex.kept.iter().enumerate() {
        bits.clear();
        bits.resize(live.step_atoms.div_ceil(64).max(1), 0);
        let e = P::live_step(cur, t, true, bits);
        // the model evaluates the conjuncts first and in order, stopping at an error, so the
        // first that errs or fails is the one TLC reports
        for (k, &(_, a)) in live.action.iter().enumerate() {
            if e == a + 1 {
                return Some((StepTo::Kept(j), error(k, crate::generated::Fault::from_code(P::step_fault(cur, t)))));
            }
            if !bit(bits, a) {
                return Some((StepTo::Kept(j), Fault::Property(PropertyKind::Action, k)));
            }
        }
    }
    ex.pruned.iter().find_map(|&p| match PrunedFail::parse::<P>(p) {
        PrunedFail::Property { k, error: Some(f) } => Some((StepTo::Pruned(p), error(k, Some(f)))),
        PrunedFail::Property { k, error: None } => Some((StepTo::Pruned(p), Fault::Property(PropertyKind::Action, k))),
        PrunedFail::Invariant(_) | PrunedFail::Truncated => None,
    })
}

/// Walks behavior `id` of block `block`, giving up once `stop` names a lower block; the states
/// Next generates go into `tally`, `path` and `ex` are scratch space
fn walk<P: Spec>(plan: Plan<'_>, id: u64, block: u64, stop: &AtomicU64, tally: &mut Tally, path: &mut Vec<P::St>, ex: &mut Expansion<P::St>) -> Walk<P::St> {
    let mut rng = Rng::for_trace(plan.seed, id);
    let init = P::init();
    let mut bits = Vec::new();
    let writes = crate::generated::writes_registers::<P>();
    let mut regs = Vec::new();
    path.clear();
    path.push(init[rng.below(init.len() as u64) as usize]);
    for _ in 0..plan.depth {
        if stop.load(Ordering::Relaxed) < block {
            return Walk::Abandoned;
        }

        let cur = *path.last().expect("a behavior starts with its initial state");
        ex.clear();
        // TLC's level of `cur`, which Init's states start at 1
        crate::rt::set_thread_level(Some(path.len() as u64));
        if writes {
            regs.push(crate::rt::snapshot());
        }
        let n = P::successors(&cur, plan.inline, ex);
        tally.generated += ex.generated;

        // every successor's invariants are checked before the walk picks one, as the search
        // checks every state it adds; the lowest code wins, as it does across a level
        let (mut code, mut bad) = (0, None);
        for (j, t) in ex.kept.iter().enumerate() {
            let c = match ex.check {
                Some(_) => ex.codes[j],
                None => P::invariants_hold(t),
            };
            if c != 0 && first_failure(code, c) != code {
                (code, bad) = (c, Some(j));
            }
        }

        // so are the pruned ones', as TLC's simulator checks them; a sequence cut short there
        // holds no value to check, which stops the run as an overflow
        let mut pruned_bad = None;
        for &p in &ex.pruned {
            match PrunedFail::parse::<P>(p) {
                PrunedFail::Invariant(c) if first_failure(code, c) != code => {
                    (code, bad, pruned_bad) = (c, None, Some(p));
                }
                PrunedFail::Truncated => ex.overflow = true,
                PrunedFail::Invariant(_) | PrunedFail::Property { .. } => {}
            }
        }

        let mut err = 0;
        if ex.overflow {
            err |= ERR_ENCODING;
        }
        if bad.is_some() || pruned_bad.is_some() {
            err |= ERR_INVARIANT;
        }
        // TLC's simulator reports a deadlock at a state whose successors the CONSTRAINT all
        // prunes too, where its search reports none; a successor that failed to evaluate leaves
        // the expansion unknown, so no successor kept is no deadlock then. It checks every
        // successor before it calls the state deadlocked, so a pruned one that failed an
        // invariant is the failure instead
        let deadlock = (n == 0 || ex.kept.is_empty()) && !ex.overflow && pruned_bad.is_none() && plan.deadlock;
        // and checks each successor's `[][A]_v` conjuncts, pruned ones included, before that,
        // so a pruned successor failing one is the failure, not the deadlock
        if deadlock && err == 0 {
            if plan.props
                && let Some((StepTo::Pruned(p), fault)) = action_fault::<P>(&cur, ex, &mut bits)
            {
                return Walk::Failed(Failure { trace_id: id, fault, states: std::mem::take(path), end: End::PrunedSuccessor(p), regs: std::mem::take(&mut regs) });
            }
            err |= ERR_DEADLOCK;
        }
        if err != 0 {
            if let Some(j) = bad {
                path.push(ex.kept[j]);
            }

            let end = pruned_bad.map_or(End::Kept, End::PrunedSuccessor);
            return Walk::Failed(Failure { trace_id: id, fault: Fault::Safety { err, code }, states: std::mem::take(path), end, regs: std::mem::take(&mut regs) });
        }

        // TLC checks a successor's `[][A]_v` conjuncts after its invariants
        if plan.props
            && let Some((to, fault)) = action_fault::<P>(&cur, ex, &mut bits)
        {
            let end = match to {
                StepTo::Kept(j) => {
                    path.push(ex.kept[j]);
                    End::Kept
                }
                StepTo::Pruned(p) => End::PrunedSuccessor(p),
            };
            return Walk::Failed(Failure { trace_id: id, fault, states: std::mem::take(path), end, regs: std::mem::take(&mut regs) });
        }

        if ex.kept.is_empty() {
            break;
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
                    let mut ex = Expansion::new::<P>();
                    loop {
                        let b = next.fetch_add(1, Ordering::Relaxed);
                        if b >= blocks || b > stop.load(Ordering::Relaxed) {
                            break;
                        }

                        let mut out = BlockOut { block: b, tally: Tally::default(), failure: None };
                        for id in b * size..((b + 1) * size).min(plan.traces) {
                            match walk::<P>(plan, id, b, &stop, &mut out.tally, &mut path, &mut ex) {
                                Walk::Done { steps } => {
                                    out.tally.completed += 1;
                                    out.tally.steps += steps;
                                    out.tally.max_depth = out.tally.max_depth.max(steps);
                                }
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
        bail!("--replay {id}: the run walks behaviors 0 to {}", plan.traces - 1);
    }
    let mut tally = Tally::default();
    let mut path = Vec::new();
    let mut ex = Expansion::new::<P>();
    Ok(match walk::<P>(plan, id, 0, &AtomicU64::new(u64::MAX), &mut tally, &mut path, &mut ex) {
        Walk::Done { steps } => {
            (tally.completed, tally.steps, tally.max_depth) = (1, steps, steps);
            (tally, None)
        }
        Walk::Failed(f) => (tally, Some(f)),
        Walk::Abandoned => unreachable!("nothing stops a lone behavior"),
    })
}

/// Walks the random behaviors `sim` asks for of model `P` on `threads` workers; the run's
/// summary, or a `Stopped` error carrying it when a behavior fails
pub fn run<P: Spec>(args: &GenArgs, threads: usize, sim: &SimArgs) -> Result<Value> {
    // TLC's simulator computes all of Init before it walks a behavior
    crate::generated::init_eval_error::<P>()?;
    // the runner's own --threads 0 runs on one worker, which the summary reports
    let threads = NonZeroUsize::new(threads).unwrap_or(NonZeroUsize::MIN);
    let live = &P::meta().live;
    let props = live.on && !args.skip_liveness;
    // the bound is read once, as every behavior's product is small and checked many times
    let spill = if props && !live.checks.is_empty() { Some(liveness::LiveSpill::auto(None)?) } else { None };
    let plan = Plan { inline: args.inline, deadlock: args.deadlock::<P>(), props, live: spill.as_ref(), seed: sim.seed.unwrap_or_else(random_seed), traces: sim.num_traces, depth: sim.depth };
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
            "simulation": {
                "seed": plan.seed, "traces": plan.traces, "depth": plan.depth,
                "traces_completed": t.completed, "states_generated": generated,
                "max_depth_reached": t.max_depth,
                "mean_depth": if t.completed == 0 { 0.0 } else { t.steps as f64 / t.completed as f64 },
                "states_per_s": generated as f64 / secs.max(1e-9),
                "failing_trace": failing,
            },
            "extra": {"threads": threads.get(), "inline": args.inline},
        })
    };

    // TLC checks every initial state before it walks from any, so a failing one stops the run
    // whatever the seed, the CONSTRAINT's pruned ones included
    crate::rt::set_thread_level(Some(0));
    let (mut code, mut bad) = P::init().iter().fold((0, None), |(code, bad), s| {
        let c = P::invariants_hold(s);
        if c != 0 && first_failure(code, c) != code { (c, Some((vec![*s], End::Kept))) } else { (code, bad) }
    });
    for (j, &p) in P::meta().init_pruned.iter().enumerate() {
        if let PrunedFail::Invariant(c) = PrunedFail::parse::<P>(p)
            && first_failure(code, c) != code
        {
            (code, bad) = (c, Some((Vec::new(), End::PrunedInit(j))));
        }
    }
    if let Some((states, end)) = bad {
        let f = Failure { trace_id: 0, fault: Fault::Safety { err: ERR_INVARIANT, code }, states, end, regs: Vec::new() };
        return finish::<P>(f, traced, summary(&Tally::default(), None));
    }

    // so are the state predicates of the PROPERTIES, as the search checks them (TLC's
    // simulator does not), the CONSTRAINT's pruned initial states included
    if props && !live.init.is_empty() {
        let mut bits = vec![0; live.state_atoms.div_ceil(64).max(1)];
        let mut bad = None;
        for s in P::init() {
            bits.fill(0);
            liveness::atom_error::<P>(0, P::live_state(s, true, &mut bits), false)?;
            if let Some(k) = live.init.iter().position(|&(_, a)| !bit(&bits, a)) {
                bad = Some((k, vec![*s], End::Kept));
                break;
            }
        }
        if bad.is_none() {
            bad = P::meta().init_pruned.iter().enumerate().find_map(|(j, &c)| match PrunedFail::parse::<P>(c) {
                // the generator refuses a conjunct that is not a constant boolean here, so this one is false
                PrunedFail::Property { k, .. } => Some((k, Vec::new(), End::PrunedInit(j))),
                PrunedFail::Invariant(_) | PrunedFail::Truncated => None,
            });
        }
        if let Some((k, states, end)) = bad {
            let f = Failure { trace_id: 0, fault: Fault::Property(PropertyKind::Initial, k), states, end, regs: Vec::new() };
            return finish::<P>(f, traced, summary(&Tally::default(), None));
        }
    }

    // TLC stops on an Init no state satisfies, and a pass over no behavior would claim too much
    if P::init().is_empty() {
        bail!("no initial state satisfies Init and the CONSTRAINT, so --simulate has no behavior to walk");
    }

    let walked = match sim.replay {
        Some(id) => replay::<P>(plan, id)?,
        None => run_walks::<P>(plan, threads),
    };
    match walked {
        (tally, None) => Ok(summary(&tally, None)),
        (tally, Some(f)) => {
            let s = summary(&tally, Some(f.trace_id));
            finish::<P>(f, traced, s)
        }
    }
}

/// The path of a failed behavior through `states` to its end, failing as `target` says
fn failure_path<P: Spec>(target: Target, states: Vec<P::St>, end: End, regs: &[BTreeMap<i64, i64>]) -> Result<trace::Path<P::St>> {
    crate::progress::pause();
    match end {
        End::Kept => trace::path_through_regs::<P>(target, states, regs),
        End::PrunedSuccessor(code) => trace::path_through_regs::<P>(target, states, regs).and_then(|p| trace::ends_pruned::<P>(p, code)),
        End::PrunedInit(j) => Ok(trace::pruned_init(target, j)),
    }
}

/// What a run whose behavior failed comes to: a `Stopped` error for an invariant, a deadlock
/// or an overflow, as the search stops; for a PROPERTY, the summary with the liveness pass's
/// `status`, `kind` and `property`, and, when `traced`, the counterexample, printed to stderr
/// as TLC prints it and put in the summary as the liveness pass puts it
fn finish<P: Spec>(f: Failure<P::St>, traced: bool, mut summary: Value) -> Result<Value> {
    let live = &P::meta().live;
    // a fault replayed from the last state reads the registers its expansion started with, not
    // what that expansion or a later walk wrote
    if let Some(r) = f.regs.last() {
        crate::rt::restore(r);
    }
    match f.fault {
        Fault::Safety { err, code } => Err(stopped::<P>(err, code, f.states, f.end, &f.regs, traced, summary)),
        Fault::Atom(e) => Err(e),
        Fault::Property(kind, k) => {
            let property = match kind {
                PropertyKind::Initial => live.init[k].0,
                PropertyKind::Action => live.action[k].0,
            };
            summary["status"] = json!("property_violated");
            summary["kind"] = json!(kind.name());
            summary["property"] = json!(property);
            if traced {
                match failure_path::<P>(Target::Property(kind, property), f.states, f.end, &f.regs).and_then(|p| trace::render::<P>(&p, None, trace::PrunedChecks::Checked)) {
                    Ok(r) => {
                        eprint!("{}", r.text);
                        summary["violation"] = r.json["violation"].clone();
                        summary["trace"] = r.json["trace"].clone();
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
            summary["status"] = json!("property_error");
            summary["kind"] = json!("action");
            summary["property"] = json!(property);
            summary["raised"] = json!(match raised {
                Raised::Assert => "assert",
                Raised::Error => "error",
            });
            summary["violation"] = json!({"kind": "action property error", "name": property});
            if traced {
                let mut head = format!("Error: Evaluating action property {property} failed.");
                if matches!(raised, Raised::Assert) {
                    head.push_str("\nThe first argument of Assert evaluated to FALSE.");
                }
                match failure_path::<P>(Target::Property(PropertyKind::Action, property), f.states, f.end, &f.regs).and_then(|p| trace::render_step_failure::<P>(&head, &p)) {
                    Ok(r) => {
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
            summary["status"] = json!("liveness_violated");
            summary["kind"] = json!("temporal");
            summary["property"] = json!(property);
            summary["check"] = json!(v.check);
            summary["lasso"] = json!({"stem": v.lasso.stem_steps(), "cycle": v.lasso.cycle_steps()});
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
fn stopped<P: Spec>(err: u64, code: u32, states: Vec<P::St>, end: End, regs: &[BTreeMap<i64, i64>], traced: bool, summary: Value) -> Report {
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
        Some(t) => match failure_path::<P>(t, states, end, regs).and_then(|p| trace::render::<P>(&p, inv, trace::PrunedChecks::Checked)) {
            Ok(r) => Some(r),
            Err(e) => {
                eprintln!("no counterexample trace: {e}");
                None
            }
        },
        None => None,
    };

    // TLC's simulator stops on an initial state's error with a code of its own, 255
    Report::new(Stopped { cause, other: err & !SPEC_ERRORS, trace, fault, summary: Some(summary), raised_on: RaisedOn::Kept, pruned_state: None })
}

// the tests run compiled-in generated models, which a sweep build leaves out
#[cfg(all(test, not(feature = "sweep")))]
mod tests {
    use super::*;

    #[test]
    fn rng_is_a_function_of_seed_and_trace() {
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

    /// The simulation of a fixture model: its summary, or the stopped run's cause, trace and
    /// summary
    fn simulate(model: &str, threads: usize, sim: SimArgs) -> std::result::Result<Value, (Cause, Option<Value>, Value)> {
        simulate_with(model, threads, sim, false)
    }

    /// `simulate`, under `--no-deadlock` when `no_deadlock`
    fn simulate_with(model: &str, threads: usize, sim: SimArgs, no_deadlock: bool) -> std::result::Result<Value, (Cause, Option<Value>, Value)> {
        let args = GenArgs { model: Some(model.into()), lib: None, inline: false, skip_liveness: true, no_deadlock, installed: false, liveness_engine: Default::default(), symmetry_liveness: Default::default(), live_caps: Default::default(), trace: crate::generated::TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20 } };
        crate::generated::with_spec::<crate::generated::Models, _>(&args, crate::generated::Simulate { args: &args, threads, sim: &sim }).and_then(|r| r).map_err(|e| {
            let s = e.downcast::<Stopped>().expect("a stopped run");
            (s.cause, s.trace.map(|t| t.json), s.summary.expect("a summary"))
        })
    }

    /// A summary's counts, without the timings that differ from run to run
    fn counts(v: &Value) -> Value {
        let mut s = v["simulation"].clone();
        s.as_object_mut().expect("an object").remove("states_per_s");
        s
    }

    #[test]
    fn violation_is_the_same_on_any_thread_count() {
        let sim = SimArgs { num_traces: 2000, depth: 30, seed: Some(7), replay: None };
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
        let args = GenArgs { model: Some("trace_diehard".into()), lib: None, inline: false, skip_liveness: true, no_deadlock: false, installed: false, liveness_engine: Default::default(), symmetry_liveness: Default::default(), live_caps: Default::default(), trace: crate::generated::TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20 } };
        let past = crate::generated::with_spec::<crate::generated::Models, _>(&args, crate::generated::Simulate { args: &args, threads: 1, sim: &SimArgs { replay: Some(2000), ..sim } }).and_then(|r| r);
        assert!(past.is_err_and(|e| e.to_string().contains("--replay 2000")));
    }

    /// A seed's behaviors are fixed: these counts are the GPU tests' expectations too
    /// (metal/tests/sim.rs, lir/tests/cuda_host.rs), so CPU and GPU walk the same behaviors
    #[test]
    fn seeded_counts_are_fixed() {
        let sim = SimArgs { num_traces: 2000, depth: 30, seed: Some(7), replay: None };
        let (_, trace, summary) = simulate("trace_diehard", 3, sim).expect_err("the jugs reach 4 gallons");
        let s = &summary["simulation"];
        assert_eq!((s["failing_trace"].as_u64(), s["states_generated"].as_u64()), (Some(141), Some(25537)), "{summary}");
        assert_eq!(trace.expect("a trace")["trace"].as_array().map(Vec::len), Some(27));
        let sim = SimArgs { num_traces: 500, depth: 100, seed: Some(1), replay: None };
        let v = simulate("ewd998_n3", 4, sim).expect("EWD998's invariants hold");
        let s = &v["simulation"];
        assert_eq!((s["states_generated"].as_u64(), s["max_depth_reached"].as_u64(), s["mean_depth"].as_f64()), (Some(146148), Some(100), Some(47.096)), "{v}");
    }

    #[test]
    fn deadlock_stops_with_its_path() {
        let (err, trace, summary) = simulate("trace_deadlock", 3, SimArgs { num_traces: 50, depth: 100, seed: Some(1), replay: None }).expect_err("a deadlock");
        assert_eq!(err, Cause::Deadlock);
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"]["kind"], "deadlock");
        assert!(summary["simulation"]["failing_trace"].is_u64(), "{summary}");

        // without the deadlock check every behavior ends at the deadlocked state
        let v = simulate_with("trace_deadlock", 3, SimArgs { num_traces: 50, depth: 100, seed: Some(1), replay: None }, true).expect("no deadlock reported");
        assert_eq!(v["simulation"]["traces_completed"], 50, "{v}");
    }

    #[test]
    fn overflow_stops_with_its_path_and_action() {
        let (cause, trace, _) = simulate("trace_overflow", 2, SimArgs { num_traces: 50, depth: 100, seed: Some(3), replay: None }).expect_err("Div divides by zero at x = 2");
        assert_eq!(cause, Cause::Overflow);
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"], json!({"kind": "evaluation error", "name": "Div", "site": 0}));
        // the walk may stutter through Div before x = 2, but it never goes down
        let xs: Vec<i64> = trace["trace"].as_array().expect("trace states").iter().map(|s| s["vars"]["x"].as_i64().expect("x")).collect();
        assert_eq!(xs.first(), Some(&0), "{trace}");
        assert_eq!(xs.last(), Some(&2), "{trace}");
        assert!(xs.windows(2).all(|w| w[1] == w[0] || w[1] == w[0] + 1), "{trace}");
    }

    #[test]
    fn pruned_states_fail_as_under_tlc() {
        // TLC -simulate on TracePruned stops on Inv at a successor x > 3 the CONSTRAINT prunes,
        // the only states where r.b is "hi"
        let (err, trace, _) = simulate("trace_pruned", 2, SimArgs { num_traces: 50, depth: 10, seed: Some(7), replay: None }).expect_err("a pruned state fails Inv");
        assert!(matches!(err, Cause::Invariant { .. }), "{err:?}");
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"]["name"], "Inv", "{trace}");
        let last = trace["trace"].as_array().expect("trace states").last().expect("a last state").clone();
        assert_eq!(last["pruned"], true, "{trace}");
        assert_eq!(last["tla"]["r"].as_str().map(|r| r.contains("\"hi\"")), Some(true), "{trace}");
        assert!(last["vars"]["x"].as_u64().expect("x") > 3, "{trace}");

        // and on PrunedStartInv at the pruned initial state x = 3, whatever the seed
        let (err, trace, _) = simulate("trace_pruned_init", 1, SimArgs { num_traces: 5, depth: 5, seed: Some(1), replay: None }).expect_err("Init fails Low");
        assert!(matches!(err, Cause::Invariant { .. }), "{err:?}");
        let trace = trace.expect("a trace");
        assert_eq!(trace["violation"]["name"], "Low");
        assert_eq!(trace["trace"].as_array().map(Vec::len), Some(1));
        assert_eq!(trace["trace"][0]["vars"]["x"], 3, "{trace}");
    }

    #[test]
    fn safe_model_walks_every_trace() {
        let sim = SimArgs { num_traces: 300, depth: 40, seed: Some(11), replay: None };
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
