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
//! A step picks its successor as a reservoir of one picks from a stream, drawing a number
//! for each successor the CONSTRAINT keeps after the first. The GPU kernels (metal/msl/sim.metal,
//! cuda/cu/sim.cuh) pick that way as Next emits, with nowhere to keep the successors, and walk
//! the same behaviors from a seed as this does, so `--replay` retraces a behavior the GPU
//! found failing

use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Report, Result, bail, eyre};
use serde_json::{Value, json};

use super::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
use crate::check_err;
use crate::generated::{Cause, GenArgs, GenSink, SPEC_ERRORS, Spec, Stopped, first_failure};
use crate::liveness::{ActionFail, BehaviorViolation, action_fail, atom_error, check_behavior};
use crate::trace::{self, PropertyFailure, Target};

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
/// and whether one held a value outside the encoding
struct Expansion<St> {
    kept: Vec<St>,
    generated: u64,
    overflow: bool,
}

impl<St: Copy> GenSink<St> for Expansion<St> {
    fn generated(&mut self) {
        self.generated += 1;
    }

    fn emit(&mut self, s: &St) {
        self.kept.push(*s);
    }

    fn overflow(&mut self) {
        self.overflow = true;
    }
}

/// How a behavior failed
enum Fault<St> {
    /// The spec's errors: its error bits and the code of the first invariant that failed
    Spec { err: u64, code: u32 },
    /// A PROPERTY's `[][A]_v` conjunct failed on the behavior's last step
    Action(ActionFail),
    /// A temporal PROPERTY fails on the behavior as a whole, which ran to its end
    Temporal(BehaviorViolation<St>),
    /// Evaluating a liveness atom on the behavior raised this error
    Error(String),
}

/// A behavior that stopped the run: how, and its states up to the failing one, which for an
/// invariant or a `[][A]_v` conjunct is the successor that failed it, for a temporal property
/// the behavior's last state, and otherwise the state whose expansion stopped
struct Failure<St> {
    trace_id: u64,
    fault: Fault<St>,
    states: Vec<St>,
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
struct Plan {
    inline: bool,
    /// Whether a state with no successor kept fails the behavior
    deadlock: bool,
    seed: u64,
    traces: u64,
    depth: u64,
    /// Whether the PROPERTIES are checked: each step's `[][A]_v` conjuncts, and the temporal
    /// ones on each behavior that runs to its end
    live: bool,
}

/// Walks behavior `id` of block `block`, giving up once `stop` names a lower block; the states
/// Next generates go into `tally`, `path`, `ex` and `bits` (a step's atoms) are scratch space
fn walk<P: Spec>(plan: Plan, id: u64, block: u64, stop: &AtomicU64, tally: &mut Tally, path: &mut Vec<P::St>, ex: &mut Expansion<P::St>, bits: &mut [u64]) -> Walk<P::St> {
    let mut rng = Rng::for_trace(plan.seed, id);
    let init = P::init();
    path.clear();
    path.push(init[rng.below(init.len() as u64) as usize]);
    for _ in 0..plan.depth {
        if stop.load(Ordering::Relaxed) < block {
            return Walk::Abandoned;
        }

        let cur = *path.last().expect("a behavior starts with its initial state");
        ex.kept.clear();
        ex.generated = 0;
        ex.overflow = false;
        let n = P::successors(&cur, plan.inline, ex);
        tally.generated += ex.generated;

        // every successor's invariants are checked before the walk picks one, as the search
        // checks every state it adds; the lowest code wins, as it does across a level
        let (mut code, mut bad) = (0, None);
        for (j, t) in ex.kept.iter().enumerate() {
            let c = P::invariants_hold(t);
            if c != 0 && first_failure(code, c) != code {
                (code, bad) = (c, Some(j));
            }
        }

        let mut err = 0;
        if ex.overflow {
            err |= ERR_ENCODING;
        }
        if bad.is_some() {
            err |= ERR_INVARIANT;
        }
        // TLC's simulator reports a deadlock at a state whose successors the CONSTRAINT all
        // prunes too, where its search reports none; a successor that failed to evaluate leaves
        // the expansion unknown, so no successor kept is no deadlock then
        if (n == 0 || ex.kept.is_empty()) && !ex.overflow && plan.deadlock {
            err |= ERR_DEADLOCK;
        }
        if let Some(j) = bad {
            path.push(ex.kept[j]);
            return Walk::Failed(Failure { trace_id: id, fault: Fault::Spec { err, code }, states: std::mem::take(path) });
        }

        // TLC checks a `[][A]_v` conjunct on every successor it generates, after its
        // invariants, as the search does
        if plan.live && !P::meta().live.action.is_empty() {
            for t in &ex.kept {
                bits.fill(0);
                let e = P::live_step(&cur, t, true, bits);
                if let Some(f) = action_fail::<P>(e, bits) {
                    path.push(*t);
                    return Walk::Failed(Failure { trace_id: id, fault: Fault::Action(f), states: std::mem::take(path) });
                }
            }
        }

        if err != 0 {
            return Walk::Failed(Failure { trace_id: id, fault: Fault::Spec { err, code }, states: std::mem::take(path) });
        }

        if ex.kept.is_empty() {
            break;
        }

        path.push(ex.kept[rng.pick(ex.kept.len())]);
    }

    // TLC checks the temporal properties on each behavior that ends without an error
    // (`LiveCheck1.checkTrace`), at the depth bound or at a state with no successor
    if plan.live {
        let fault = match check_behavior::<P>(path) {
            Ok(None) => None,
            Ok(Some(v)) => Some(Fault::Temporal(v)),
            Err(e) => Some(Fault::Error(format!("{e}"))),
        };
        if let Some(fault) = fault {
            return Walk::Failed(Failure { trace_id: id, fault, states: std::mem::take(path) });
        }
    }

    Walk::Done { steps: path.len() as u64 - 1 }
}

/// Scratch space for one step's liveness atoms
fn step_bits<P: Spec>() -> Vec<u64> {
    vec![0; P::meta().live.step_atoms.div_ceil(64).max(1)]
}

/// What one block of behaviors came to
struct BlockOut<St> {
    block: u64,
    tally: Tally,
    failure: Option<Failure<St>>,
}

/// Walks `plan.traces` behaviors on `threads` workers; the totals of every behavior before the
/// first that failed, and that failure
fn run_walks<P: Spec>(plan: Plan, threads: NonZeroUsize) -> (Tally, Option<Failure<P::St>>) {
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
                    let mut ex = Expansion { kept: Vec::new(), generated: 0, overflow: false };
                    let mut bits = step_bits::<P>();
                    loop {
                        let b = next.fetch_add(1, Ordering::Relaxed);
                        if b >= blocks || b > stop.load(Ordering::Relaxed) {
                            break;
                        }

                        let mut out = BlockOut { block: b, tally: Tally::default(), failure: None };
                        for id in b * size..((b + 1) * size).min(plan.traces) {
                            match walk::<P>(plan, id, b, &stop, &mut out.tally, &mut path, &mut ex, &mut bits) {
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
fn replay<P: Spec>(plan: Plan, id: u64) -> Result<(Tally, Option<Failure<P::St>>)> {
    if id >= plan.traces {
        bail!("--replay {id}: the run walks behaviors 0 to {}", plan.traces - 1);
    }
    let mut tally = Tally::default();
    let mut path = Vec::new();
    let mut ex = Expansion { kept: Vec::new(), generated: 0, overflow: false };
    Ok(match walk::<P>(plan, id, 0, &AtomicU64::new(u64::MAX), &mut tally, &mut path, &mut ex, &mut step_bits::<P>()) {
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
    // the runner's own --threads 0 runs on one worker, which the summary reports
    let threads = NonZeroUsize::new(threads).unwrap_or(NonZeroUsize::MIN);
    let live = P::meta().live.on && !args.skip_liveness;
    let plan = Plan { inline: args.inline, deadlock: args.deadlock::<P>(), seed: sim.seed.unwrap_or_else(random_seed), traces: sim.num_traces, depth: sim.depth, live };
    let start = Instant::now();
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
    // whatever the seed
    let (code, bad) = P::init().iter().fold((0, None), |(code, bad), s| {
        let c = P::invariants_hold(s);
        if c != 0 && first_failure(code, c) != code { (c, Some(*s)) } else { (code, bad) }
    });
    if let Some(s) = bad {
        let f = Failure { trace_id: 0, fault: Fault::Spec { err: ERR_INVARIANT, code }, states: vec![s] };
        return finish::<P>(f, !args.trace.no_trace, summary(&Tally::default(), None));
    }

    // a PROPERTY's state-predicate conjuncts hold of every initial state, as the search checks
    // them; TLC's simulator skips them, though a behavior from such a state violates the
    // property all the same
    if live {
        let mut bits = vec![0; P::meta().live.state_atoms.div_ceil(64).max(1)];
        for s in P::init() {
            bits.fill(0);
            // an atom that fails to evaluate fails the behavior at its end, after the walk's
            // invariants, as TLC evaluates a behavior's atoms only once it is walked
            if P::live_state(s, true, &mut bits) != 0 {
                continue;
            }
            if let Some(&(name, _)) = P::meta().live.init.iter().find(|&&(_, a)| bits[a as usize / 64] >> (a % 64) & 1 == 0) {
                let traced = !args.trace.no_trace;
                let mut out = summary(&Tally::default(), None);
                property(&mut out, "initial", name);
                if traced {
                    render_into::<P>(&mut out, trace::render_property::<P>(vec![*s], PropertyFailure::Initial(name)));
                }
                return Ok(out);
            }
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
            finish::<P>(f, !args.trace.no_trace, s)
        }
    }
}

/// Marks `out` as the summary of a run a PROPERTY conjunct of `kind` (`initial` or `action`)
/// failed, as the liveness pass reports one
fn property(out: &mut Value, kind: &str, name: &str) {
    out["status"] = json!("property_violated");
    out["kind"] = json!(kind);
    out["property"] = json!(name);
}

/// Prints a rendered counterexample to stderr, as TLC prints it, and puts its JSON in `out`
fn render_into<P: Spec>(out: &mut Value, r: Result<trace::Rendered>) {
    match r {
        Ok(r) => {
            eprint!("{}", r.text);
            if let (Some(o), Value::Object(j)) = (out.as_object_mut(), r.json) {
                o.extend(j);
            }
        }
        Err(e) => eprintln!("no counterexample trace: {e}"),
    }
}

/// What the run ends with when behavior `f` failed: a `Stopped` error for the spec's errors,
/// as the search stops on them, and for a PROPERTY the summary with the liveness pass's
/// `status`, which the runner prints and exits 1 on; the counterexample when `traced`
fn finish<P: Spec>(f: Failure<P::St>, traced: bool, mut summary: Value) -> Result<Value> {
    let live = &P::meta().live;
    match f.fault {
        Fault::Spec { err, code } => Err(stopped::<P>(err, code, f.states, traced, summary)),
        Fault::Error(m) => Err(eyre!("{m}")),
        Fault::Action(ActionFail::Violated(k)) => {
            let name = live.action[k].0;
            property(&mut summary, "action", name);
            if traced {
                render_into::<P>(&mut summary, trace::render_property::<P>(f.states, PropertyFailure::Action(name)));
            }
            Ok(summary)
        }
        Fault::Action(ActionFail::Error(k)) => {
            // TLC reports the failed evaluation with the behavior up to it, as a violation
            let name = live.action[k].0;
            if traced {
                if let Ok(r) = trace::render_property::<P>(f.states, PropertyFailure::ActionError(name)) {
                    eprint!("{}", r.text);
                }
            }
            Err(atom_error::<P>(live.state_atoms, live.action[k].1 + 1).expect_err("a nonzero atom code is an error"))
        }
        Fault::Temporal(v) => {
            let name = live.checks[v.check].0;
            summary["status"] = json!("liveness_violated");
            summary["kind"] = json!("temporal");
            summary["property"] = json!(name);
            summary["check"] = json!(v.check);
            summary["lasso"] = json!({"stem": v.lasso.stem_steps(), "cycle": v.lasso.cycle_steps()});
            if traced {
                match trace::render_lasso::<P>(name, &v.lasso) {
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

/// The error a failed behavior stops the run with: its counterexample when `traced`, the
/// behavior up to the state it failed at, and the run's summary. An overflow's ends at the
/// state whose successor overflowed
fn stopped<P: Spec>(err: u64, code: u32, states: Vec<P::St>, traced: bool, summary: Value) -> Report {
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
    let trace = match target.filter(|_| traced) {
        Some(t) => match trace::path_through::<P>(t, states, None).and_then(|p| trace::render::<P>(&p, inv)) {
            Ok(r) => Some(r),
            Err(e) => {
                eprintln!("no counterexample trace: {e}");
                None
            }
        },
        None => None,
    };

    Report::new(Stopped { cause, other: err & !SPEC_ERRORS, trace, summary: Some(summary) })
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
        let args = GenArgs { model: Some(model.into()), lib: None, inline: false, skip_liveness: true, no_deadlock, installed: false, trace: crate::generated::TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20 } };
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
        let args = GenArgs { model: Some("trace_diehard".into()), lib: None, inline: false, skip_liveness: true, no_deadlock: false, installed: false, trace: crate::generated::TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20 } };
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
        assert_eq!((s["states_generated"].as_u64(), s["max_depth_reached"].as_u64(), s["mean_depth"].as_f64()), (Some(156050), Some(100), Some(50.194)), "{v}");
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
        assert_eq!(trace["violation"], json!({"kind": "encoding overflow", "name": "Div"}));
        // the walk may stutter through Div before x = 2, but it never goes down
        let xs: Vec<i64> = trace["trace"].as_array().expect("trace states").iter().map(|s| s["vars"]["x"].as_i64().expect("x")).collect();
        assert_eq!(xs.first(), Some(&0), "{trace}");
        assert_eq!(xs.last(), Some(&2), "{trace}");
        assert!(xs.windows(2).all(|w| w[1] == w[0] || w[1] == w[0] + 1), "{trace}");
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
