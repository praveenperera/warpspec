//! Depth-first iterative deepening for generated models, TLC's `-dfid N`
//!
//! The search keeps one mark per fingerprint: the depth the state was found at, the last
//! iteration that expanded it, and whether everything below it is known. Iteration `k`
//! (`1..N`) walks depth first from each initial state, following a step only into a state
//! marked one deeper than where it stands, and so only along shortest paths, expanding the
//! states above depth `k`. Expanding a state checks Next's successors: each new one is
//! marked one deeper and checked against the invariants, and a state with no successor is a
//! deadlock. Iteration `k` therefore finds exactly the states at depth `k`, as iteration `k - 1`
//! found every state above it, and a run to `N` finds the states a breadth-first search finds
//! within `N - 1` steps of Init. This is TLC's rule: its `FPIntSet` level is the iteration that
//! found a state, and its worker revisits a state only from a stack position below that level
//!
//! A state is expanded at most once an iteration. Once every successor of a state is done when
//! it is expanded, the state is done too and no later iteration enters it, as TLC's DONE mark
//! does. TLC takes initial states and successors in a random order, which changes how many
//! states it generates when some get done (not which states it finds or whether it fails);
//! this search takes them in the order Init lists them and Next emits them, so its counts and
//! traces are the same from run to run
//!
//! When a successor fails an invariant, a state deadlocks or expanding it overflows, the stack
//! holds the path from an initial state, which is a shortest one: that is the counterexample,
//! with no second search

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::{BuildHasherDefault, Hasher};
use std::time::Instant;

use color_eyre::eyre::{Report, Result};
use serde_json::{Value, json};

use crate::generated::{Cause, Fault, GenSink, InvFailure, PrunedFail, RaisedOn, Spec, Stopped, summary};
use crate::trace::{self, Target};
use crate::Totals;

/// Fingerprints are hashes already, so the map uses them as they are
#[derive(Default)]
struct FpHasher(u64);

impl Hasher for FpHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 << 8) ^ u64::from(b);
        }
    }

    fn write_u64(&mut self, x: u64) {
        self.0 = x;
    }
}

/// What the search knows of one state
#[derive(Clone, Copy, Debug)]
struct Mark {
    /// Steps from Init on a shortest path, the depth the state was found at
    depth: u32,
    /// The last iteration that expanded the state, 0 before any did
    expanded: u32,
    /// Every successor was done when the state was expanded, so nothing below it is left
    done: bool,
}

type Marks = HashMap<u64, Mark, BuildHasherDefault<FpHasher>>;

/// One state on the stack, with the successors the search may still enter from it
struct Frame<St> {
    state: St,
    fp: u64,
    /// Successors marked one deeper than this state, as of its expansion
    kids: Vec<(St, u64)>,
    next: usize,
}

/// Collects one expansion's successors and counts
struct Collect<St> {
    out: Vec<St>,
    gen_all: u64,
    gen_in: u64,
    overflow: bool,
    /// How many kept successors Next emitted before the first that overflowed
    overflow_at: Option<usize>,
    /// How many successors, kept or pruned, Next generated before the first that overflowed
    gen_before_overflow: u64,
    /// The codes of the checks pruned successors fail, each with the number of kept
    /// successors Next emitted before it, so they keep Next's order
    pruned: Vec<(usize, u32)>,
}

impl<St> Collect<St> {
    fn new() -> Self {
        Self { out: Vec::new(), gen_all: 0, gen_in: 0, overflow: false, overflow_at: None, gen_before_overflow: 0, pruned: Vec::new() }
    }

    fn clear(&mut self) {
        self.out.clear();
        (self.gen_all, self.gen_in, self.overflow, self.overflow_at, self.gen_before_overflow) = (0, 0, false, None, 0);
        self.pruned.clear();
    }
}

impl<St: Copy> GenSink<St> for Collect<St> {

    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: &St) {
        self.gen_in += 1;
        self.out.push(*s);
    }

    fn overflow(&mut self) {
        self.overflow = true;
        if self.overflow_at.is_none() {
            self.overflow_at = Some(self.out.len());
            // `generated` already counted the successor that failed
            self.gen_before_overflow = self.gen_all.saturating_sub(1);
        }
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push((self.out.len(), code));
    }
}

/// Where the first successor an expansion failed to compute falls beside the one that failed
/// an invariant
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Beside {
    /// None failed before it
    No,
    /// One failed before it, which TLC meets first
    Before,
    /// One failed at the same place as a pruned successor, so either may come first
    Tied,
}

impl Beside {
    /// Where an expansion's first failure, after `overflow_at` kept successors, falls beside
    /// a successor after `at` of them; `pruned`, a pruned one, which the count cannot order
    /// against a failure at the same place
    fn of(overflow_at: Option<usize>, at: usize, pruned: bool) -> Self {
        match overflow_at {
            Some(o) if o < at || (o == at && !pruned) => Self::Before,
            Some(o) if o == at => Self::Tied,
            _ => Self::No,
        }
    }
}

/// Why the search stopped early
enum Failure<St> {
    /// The last state of the path fails the invariant with this `invariants_hold` code;
    /// `beside` says whether a successor Next emitted before it overflowed, which may fail an
    /// invariant first in a wider layout, as a level's overflow beside its failed invariant may
    Invariant { code: u32, states: Vec<St>, beside: Beside },
    /// A successor CONSTRAINT or ACTION_CONSTRAINT prunes from the last state of the path
    /// fails the invariant with this code, which TLC checks on it all the same; `beside` as
    /// for `Invariant`
    PrunedInvariant { code: u32, states: Vec<St>, beside: Beside },
    /// The initial state at this index of `SpecMeta::init_pruned` fails the invariant with this code
    PrunedInit(u32, usize),
    /// The last state of the path has no successor
    Deadlock(Vec<St>),
    /// Expanding the path's last state left the state encoding or raised an error
    Encoding(Vec<St>),
    /// Init stopped after checking earlier initial states (a CONSTRAINT or VIEW error)
    InitStop(Report),
}

/// The counts TLC reports when it stops on an error computing a successor: its depth-first
/// worker computes Next one action at a time, counting each action's successors and
/// checking them before it computes the next. The successors Next emitted before the failing
/// one stand for those earlier actions' successors. When a deeper level is left to run, TLC
/// computes the failing state's actions again to print the call stack, counting their
/// successors a second time (see [`Replay`])
struct AtFault {
    tot: Totals,
    widths: Vec<u64>,
}

/// Whether TLC computes the failing state's actions a second time, with `CallStackTool`, after
/// an error computing a successor. `DFIDModelChecker.run` does that at the top of the next
/// level's turn of its loop, so only when the level that failed, `k + 1` for iteration `k`, is
/// below `-dfid`; the last level ends the loop with no replay
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Replay {
    /// The failing level is the last, so the earlier actions' successors count once
    No,
    /// A deeper level is left, so they count twice
    CallStack,
}

impl Replay {
    /// TLC's replay of an error in iteration `k` of a run to `max_depth`
    fn of(k: u32, max_depth: u32) -> Self {
        if k.saturating_add(1) < max_depth { Self::CallStack } else { Self::No }
    }

    /// How many times TLC counts the successors computed before the error
    fn passes(self) -> u64 {
        match self {
            Self::No => 1,
            Self::CallStack => 2,
        }
    }
}

struct Search<P: Spec> {
    inline: bool,
    /// TLC's `-dfid`, the most states a behavior the run explores has
    max_depth: u32,
    /// Whether a state with no successor stops the run
    deadlock: bool,
    marks: Marks,
    tot: Totals,
    /// States found at each depth
    widths: Vec<u64>,
    stack: Vec<Frame<P::St>>,
    /// Successor buffers of popped frames, kept for the next frames pushed
    spare: Vec<Vec<(P::St, u64)>>,
    sink: Collect<P::St>,
    /// The current iteration found a state
    found: bool,
    /// The counts where the expansion that failed met its first error computing a successor
    at_fault: Option<AtFault>,
}

impl<P: Spec> Search<P> {
    fn new(inline: bool, max_depth: u32, deadlock: bool) -> Self {
        Self {
            inline,
            max_depth,
            deadlock,
            marks: Marks::default(),
            tot: Totals::default(),
            widths: Vec::new(),
            stack: Vec::new(),
            spare: Vec::new(),
            sink: Collect::new(),
            found: false,
            at_fault: None,
        }
    }

    /// Marks the state with fingerprint `fp` found at `depth` unless it is marked; its mark,
    /// and whether it was new
    fn discover(&mut self, fp: u64, depth: u32) -> (Mark, bool) {
        match self.marks.entry(fp) {
            Entry::Occupied(o) => (*o.get(), false),
            Entry::Vacant(v) => {
                let m = *v.insert(Mark { depth, expanded: 0, done: false });
                self.tot.distinct += 1;
                let d = depth as usize;
                if self.widths.len() <= d {
                    self.widths.resize(d + 1, 0);
                }
                self.widths[d] += 1;
                self.found = true;
                (m, true)
            }
        }
    }

    /// The states on the stack, from the initial state down, then `last`
    fn path(&self, last: Option<P::St>) -> Vec<P::St> {
        self.stack.iter().map(|f| f.state).chain(last).collect()
    }

    /// Pushes `s`, found at the depth the stack reaches, and expands it in iteration `k`
    fn expand(&mut self, s: P::St, fp: u64, k: u32) -> Result<(), Failure<P::St>> {
        let depth = self.stack.len() as u32;
        if let Some(m) = self.marks.get_mut(&fp) {
            m.expanded = k;
        }

        let mut kids = self.spare.pop().unwrap_or_default();
        kids.clear();
        self.stack.push(Frame { state: s, fp, kids: Vec::new(), next: 0 });
        self.sink.clear();
        // TLC's level of `s`, which Init's states start at 1
        crate::rt::set_thread_level(Some(u64::from(depth) + 1));
        let n = P::successors(&s, self.inline, &mut self.sink);
        let pruned = std::mem::take(&mut self.sink.pruned);
        let mut failed_pruned = None;
        for &(at, code) in &pruned {
            match PrunedFail::parse::<P>(code) {
                PrunedFail::Invariant(c) if failed_pruned.is_none() => failed_pruned = Some((at, c)),
                PrunedFail::Truncated => {
                    self.sink.overflow = true;
                    let first = self.sink.overflow_at.get_or_insert(at);
                    *first = (*first).min(at);
                }
                _ => {}
            }
        }
        self.sink.pruned = pruned;
        // the counts before this expansion, which TLC's stop on an error computing a successor
        // goes back to
        let before = (self.tot.gen_all, self.tot.gen_in);
        self.tot.gen_all += self.sink.gen_all;
        self.tot.gen_in += self.sink.gen_in;
        // an error evaluating Next outranks the deadlock it leaves, as in the breadth-first
        // search and TLC, and a successor that fails an invariant outranks the error
        if n == 0 && self.deadlock && !self.sink.overflow {
            return Err(Failure::Deadlock(self.path(None)));
        }

        // successors at depth k are found in this iteration and expanded in the next
        let leaf = depth + 1 >= k;
        let mut all_done = true;
        let out = std::mem::take(&mut self.sink.out);
        // the new successors at or past the first that failed to compute, which TLC never finds
        let mut new_past_fault = 0;
        for (j, t) in out.iter().enumerate() {
            // a pruned successor Next emitted before this one fails first
            // an overflow at the same place may come before the pruned successor, so it is
            // taken to: that only costs a wider rerun
            let overflow_at = self.sink.overflow_at;
            if let Some((at, code)) = failed_pruned
                && at <= j
            {
                let beside = Beside::of(overflow_at, at, true);
                self.sink.out = out;
                self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
                return Err(Failure::PrunedInvariant { code, states: self.path(None), beside });
            }

            let tf = P::fingerprint(t);
            let (m, new) = self.discover(tf, depth + 1);
            if new {
                if overflow_at.is_some_and(|a| j >= a) {
                    new_past_fault += 1;
                }
                let code = P::invariants_hold(t);
                if code != 0 {
                    let beside = Beside::of(overflow_at, j, false);
                    self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
                    return Err(Failure::Invariant { code, states: self.path(Some(*t)), beside });
                }
            }

            all_done &= m.done;
            if !leaf && !m.done && m.depth == depth + 1 {
                kids.push((*t, tf));
            }
        }

        self.sink.out = out;
        if let Some((at, code)) = failed_pruned {
            let beside = Beside::of(self.sink.overflow_at, at, true);
            self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
            return Err(Failure::PrunedInvariant { code, states: self.path(None), beside });
        }

        if self.sink.overflow {
            self.note_fault(before, depth, new_past_fault, Replay::of(k, self.max_depth));
            // the state still heads the stack, so the path ends at it
            return Err(Failure::Encoding(self.path(None)));
        }

        if all_done && let Some(m) = self.marks.get_mut(&fp) {
            m.done = true;
        }

        self.stack.last_mut().expect("the state was pushed").kids = kids;
        Ok(())
    }

    /// Records [`AtFault`] for the expansion of a state at `depth` that is failing, where it
    /// met an error computing a successor: the counts were `before` it, `new_past_fault` of
    /// the new successors it found came at or past that error, and `replay` says whether TLC
    /// counts the successors before it twice
    fn note_fault(&mut self, before: (u64, u64), depth: u32, new_past_fault: u64, replay: Replay) {
        let Some(kept) = self.sink.overflow_at else {
            return;
        };
        let mut widths = self.widths.clone();
        if let Some(w) = widths.get_mut(depth as usize + 1) {
            *w -= new_past_fault;
        }
        while widths.last() == Some(&0) {
            widths.pop();
        }
        let tot = Totals {
            gen_all: before.0.saturating_add(self.sink.gen_before_overflow.saturating_mul(replay.passes())),
            gen_in: before.1.saturating_add((kept as u64).saturating_mul(replay.passes())),
            distinct: self.tot.distinct - new_past_fault,
            ..self.tot.clone()
        };
        self.at_fault = Some(AtFault { tot, widths });
    }

    /// Reports the counts so far of iteration `k`, which explores behaviors of `k + 1` states
    fn progress(&self, k: u32) {
        let init = P::init().len() as u64;
        crate::progress::publish(crate::progress::Snapshot::Dfid { depth: u64::from(k) + 1, generated: self.tot.gen_all, distinct: self.tot.distinct, init });
    }

    /// Whether iteration `k` still has to enter the state at depth `depth` marked `m`
    fn open(m: Mark, depth: u32, k: u32) -> bool {
        !m.done && m.expanded != k && m.depth == depth
    }

    /// Iteration `k` from the initial state `s`
    fn descend(&mut self, s: P::St, fp: u64, k: u32) -> Result<(), Failure<P::St>> {
        self.expand(s, fp, k)?;
        let mut steps: u32 = 0;
        loop {
            // a deep iteration can run for minutes, so it reports its counts as it goes
            steps = steps.wrapping_add(1);
            if steps.is_multiple_of(1 << 16) {
                self.progress(k);
            }
            // the depth of the top frame's successors
            let depth = self.stack.len() as u32;
            let Some(top) = self.stack.last_mut() else {
                break;
            };
            let mut pick = None;
            while let Some(&(t, tf)) = top.kids.get(top.next) {
                top.next += 1;
                if Self::open(self.marks[&tf], depth, k) {
                    pick = Some((t, tf));
                    break;
                }
            }

            match pick {
                Some((t, tf)) => self.expand(t, tf, k)?,
                None => {
                    let f = self.stack.pop().expect("the loop saw a frame");
                    debug_assert!(self.marks[&f.fp].expanded == k);
                    self.spare.push(f.kids);
                }
            }
        }

        Ok(())
    }

    /// Checks Init, then runs iterations `1..max_depth`; whether a last iteration found no
    /// state, so every reachable state was checked, and how many iterations ran
    fn run(&mut self, max_depth: u32) -> Result<(bool, u32), Failure<P::St>> {
        // Init's states the CONSTRAINT rejects still count as generated, as in TLC
        self.tot.gen_all += P::meta().init_generated;
        let mut roots = Vec::new();
        for (at, item) in crate::init_order::items::<P>() {
            // Init's own effects are done; the CONSTRAINT's on this state come as it is checked
            crate::init_order::start_through::<P>(at);
            match item {
                crate::init_order::Item::Kept(i) => {
                    let s = &P::init()[i];
                    self.tot.gen_in += 1;
                    let fp = P::fingerprint(s);
                    if self.discover(fp, 0).1 {
                        let code = P::invariants_hold(s);
                        if code != 0 {
                            return Err(Failure::Invariant { code, states: vec![*s], beside: Beside::No });
                        }
                        roots.push((*s, fp));
                    }
                }
                crate::init_order::Item::Pruned(j) => {
                    if let PrunedFail::Invariant(c) = PrunedFail::parse::<P>(P::meta().init_pruned[j]) {
                        return Err(Failure::PrunedInit(c, j));
                    }
                }
            }
        }

        crate::rt::start_rest();
        crate::rt::started();
        self.tot.init = roots.len() as u64;
        if let Err(e) = crate::generated::init_error::<P>() {
            return Err(Failure::InitStop(e));
        }

        if roots.is_empty() {
            return Ok((true, 0));
        }

        for k in 1..max_depth {
            self.progress(k);
            self.found = false;
            for &(s, fp) in &roots {
                if Self::open(self.marks[&fp], 0, k) {
                    self.descend(s, fp, k)?;
                }
            }

            if !self.found {
                return Ok((true, k));
            }
        }

        Ok((false, max_depth.saturating_sub(1)))
    }
}

/// Searches `P` by depth-first iterative deepening over behaviors of at most `max_depth`
/// states (TLC's `-dfid max_depth`) on one thread. A failed invariant, an overflow or, when
/// `deadlock`, a deadlock stops the run as `Stopped`, with its counterexample from the stack
/// unless `trace` is off
pub fn run<P: Spec>(inline: bool, max_depth: u32, trace: bool, deadlock: bool) -> Result<Value> {
    // TLC's depth-first search computes all of Init before it checks a state
    crate::generated::init_eval_error::<P>()?;
    let start = Instant::now();
    let mut search = Search::<P>::new(inline, max_depth, deadlock);
    crate::rt::set_thread_level(Some(0));
    let run = search.run(max_depth).map_err(settled::<P>);
    let secs = start.elapsed().as_secs_f64();
    // a stop on an error computing a successor reports what TLC had counted when it met it
    let (mut tot, widths) = match (&run, search.at_fault.take()) {
        (Err(Failure::Encoding(_)), Some(at)) => (at.tot, at.widths),
        _ => (search.tot, search.widths),
    };
    tot.depth = widths.len() as u64;
    tot.widest = widths.iter().copied().max().unwrap_or(0);
    let counted = |complete: bool, iterations: Option<u32>| {
        let mut out = summary::<P>("cpu-dfid", &tot, secs, json!({"threads": 1, "inline": inline, "iterations": iterations, "widths": widths}));
        out["dfid"] = json!({"max_depth": max_depth, "complete": complete, "deadlock": deadlock});
        out
    };
    match run {
        Ok((complete, iterations)) => Ok(counted(complete, Some(iterations))),
        Err(Failure::InitStop(e)) => Err(e),
        // TLC counts the states its depth-first search found before the failure too
        Err(f) => Err(stop::<P>(f, trace, counted(false, None))),
    }
}

/// `f`, or the error TLC raises computing a successor before the one that failed the
/// invariant: TLC's expansion stops at the first failure it meets, and an error TLC raises
/// fails in every layout, where a value outside the encoding may fit a wider one
fn settled<P: Spec>(f: Failure<P::St>) -> Failure<P::St> {
    // the state whose expansion failed ends the path a pruned successor's failure gives, and
    // comes before the kept successor that failed
    let (states, from) = match &f {
        Failure::Invariant { states, beside: Beside::Before, .. } => (states, states.len() - 1),
        Failure::PrunedInvariant { states, beside: Beside::Before, .. } => (states, states.len()),
        _ => return f,
    };
    match trace::behavior_fault::<P>(&states[..from], trace::PrunedChecks::Checked) {
        Some(failed) if failed.fault != Fault::Overflow => Failure::Encoding(states[..from].to_vec()),
        _ => f,
    }
}

/// The error a failure, [`settled`], stops the run with, carrying what the run counted, its counterexample
/// rendered when `trace` is on
fn stop<P: Spec>(f: Failure<P::St>, trace: bool, counted: Value) -> Report {
    /// Where the trace ends
    enum End {
        /// At the last state of the path
        Kept,
        /// At a pruned successor of the last state of the path that fails with this code
        PrunedSuccessor(u32),
        /// At the initial state at this index of `SpecMeta::init_pruned`
        PrunedInit(usize),
    }

    let mut beside = Beside::No;
    let invariant = |code: u32| InvFailure::parse::<P>(code).map(|failure| (Cause::Invariant { code, failure }, Target::Invariant(code)));
    let (cause, target, states, end) = match f {
        Failure::Encoding(states) => (Cause::Overflow, Target::Overflow, states, End::Kept),
        Failure::Deadlock(states) => (Cause::Deadlock, Target::Deadlock, states, End::Kept),
        Failure::Invariant { code, states, beside: b } => match invariant(code) {
            Ok((c, t)) => {
                beside = b;
                (c, t, states, End::Kept)
            }
            Err(e) => return e,
        },
        Failure::PrunedInvariant { code, states, beside: b } => match invariant(code) {
            Ok((c, t)) => {
                beside = b;
                (c, t, states, End::PrunedSuccessor(code))
            }
            Err(e) => return e,
        },
        Failure::PrunedInit(code, j) => match invariant(code) {
            Ok((c, t)) => (c, t, Vec::new(), End::PrunedInit(j)),
            Err(e) => return e,
        },
        Failure::InitStop(e) => return e,
    };
    let inv = match cause {
        Cause::Invariant { failure, .. } => Some(failure),
        _ => None,
    };

    // how the overflowing successor failed, which a rendered trace names on its own
    let fault = match (cause, &end) {
        (Cause::Overflow, End::Kept) if !trace => trace::behavior_fault::<P>(&states, trace::PrunedChecks::Checked),
        _ => None,
    };
    // TLC's DFID replay catches exceptions without replacing errorCode 2111, so a pruned
    // successor's invariant evaluation error exits 76 just like a kept successor's
    let raised_on = match cause {
        Cause::Invariant { code, failure: InvFailure::EvalError(_) } if crate::generated::fails_initially::<P>(1, code) => RaisedOn::Initial,
        _ => RaisedOn::Kept,
    };
    // an overflow beside the failed invariant is named, as the breadth-first search names one
    // in its level, so `warpspec check` settles it with a wider layout
    let other = if beside == Beside::No { 0 } else { crate::ERR_ENCODING };
    let mut stop = Stopped { cause, other, trace: None, fault, summary: Some(counted), raised_on, pruned_state: None, rebuild: None, init_item: None, cutoff: None };
    if trace {
        let path = match end {
            End::Kept => trace::path_through::<P>(target, states, None),
            End::PrunedSuccessor(code) => trace::path_through::<P>(target, states, None).and_then(|p| trace::ends_pruned::<P>(p, code)),
            End::PrunedInit(j) => Ok(trace::pruned_init(target, j)),
        };
        match path.and_then(|p| trace::render::<P>(&p, inv, trace::PrunedChecks::Checked)) {
            Ok(r) => stop.trace = Some(r),
            Err(e) => eprintln!("no counterexample trace: {e}"),
        }
    }

    Report::new(stop)
}

// the tests run the fixtures model/gen holds, which only a non-sweep build in the repository lists
#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::generated::{ewd998_n3, german_control, lm_c6, pc_r2, trace_deadlock, trace_diehard, trace_hanoi, trace_mcdieharder, trace_overflow, trace_pruned, trace_pruned_init, trace_twoinv, voting};

    /// Every successor Next emits from `s`
    fn successors_of<P: Spec>(s: &P::St) -> (u32, Vec<P::St>) {
        let mut c = Collect::new();
        let n = P::successors(s, false, &mut c);
        (n, c.out)
    }

    /// Each depth's distinct states, and the successors Next generates from them
    type Levels<St> = Vec<(Vec<St>, u64)>;

    /// A plain breadth-first search's levels, at most `levels` of them; whether no state lies
    /// deeper
    fn bfs<P: Spec>(levels: usize) -> (Levels<P::St>, bool) {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fingerprint(s))).collect();
        let mut out = Vec::new();
        while !level.is_empty() && out.len() < levels {
            let mut next = Vec::new();
            let mut generated = 0;
            for s in &level {
                let mut c = Collect::new();
                P::successors(s, false, &mut c);
                generated += c.gen_all;
                next.extend(c.out.into_iter().filter(|t| seen.insert(P::fingerprint(t))));
            }

            out.push((level, generated));
            level = next;
        }

        (out, level.is_empty())
    }

    fn run_to<P: Spec>(max_depth: u32) -> Value {
        run::<P>(false, max_depth, true, P::meta().check_deadlock).unwrap_or_else(|e| panic!("{} to depth {max_depth}: {e}", P::meta().name))
    }

    /// Runs to every depth up to `cap`, or two past the diameter, and checks each against the
    /// levels of a breadth-first search: the states within `N - 1` steps of Init, the levels
    /// they fill, and whether the run knows it has them all
    fn matches_bfs<P: Spec>(cap: u32) {
        let (levels, exhausted) = bfs::<P>(cap as usize);
        let diameter = if exhausted { levels.len() as u32 } else { u32::MAX };
        for n in 1..=cap.min(diameter.saturating_add(2)) {
            let v = run_to::<P>(n);
            let within: u64 = levels.iter().take(n as usize).map(|(l, _)| l.len() as u64).sum();
            assert_eq!(v["distinct"], within, "{} distinct to depth {n}", P::meta().name);
            assert_eq!(v["depth"], diameter.min(n), "{} depth to depth {n}", P::meta().name);
            assert_eq!(v["dfid"]["complete"], n > diameter, "{} complete to depth {n}", P::meta().name);
        }
    }

    #[test]
    fn distinct_counts_are_the_bfs_levels() {
        // these two run out of states within the bounds, so the last runs know they are complete
        matches_bfs::<voting::Params>(u32::MAX);
        matches_bfs::<german_control::Params>(u32::MAX);
        // Hanoi's goal, which NotSolved fails on, is 31 moves deep
        matches_bfs::<trace_hanoi::Params>(31);
        matches_bfs::<lm_c6::Params>(12);
        matches_bfs::<pc_r2::Params>(8);
        matches_bfs::<ewd998_n3::Params>(6);
    }

    #[test]
    fn generated_counts_reexpand_each_iteration() {
        // every Hanoi move can be undone, so no state is ever done: iteration k expands each
        // state above depth k once
        type P = trace_hanoi::Params;
        let (levels, _) = bfs::<P>(usize::MAX);
        for n in [1u32, 2, 3, 6, 10] {
            let v = run_to::<P>(n);
            let expected: u64 = P::meta().init_generated + (1..n).map(|k| levels.iter().take(k as usize).map(|(_, g)| g).sum::<u64>()).sum::<u64>();
            assert_eq!(v["generated_all"], expected, "generated to depth {n}");
            assert_eq!(v["extra"]["iterations"], n.saturating_sub(1));
        }
    }

    /// The invariant code a run stopped on
    fn code(stop: &Stopped) -> u32 {
        match stop.cause {
            Cause::Invariant { code, .. } => code,
            c => panic!("an invariant, not {c:?}"),
        }
    }

    /// The counterexample a run to `max_depth` stops with
    fn stopped<P: Spec>(max_depth: u32) -> Stopped {
        let e = run::<P>(false, max_depth, true, P::meta().check_deadlock).expect_err("the run stops");
        e.downcast::<Stopped>().expect("a stop on the spec")
    }

    /// The states of a rendered trace's JSON, decoded into the model's states
    fn trace_states(stop: &Stopped) -> Vec<Value> {
        stop.trace.as_ref().expect("a trace").json["trace"].as_array().expect("trace steps").iter().map(|s| s["vars"].clone()).collect()
    }

    #[test]
    fn overflow_ends_its_trace_at_the_state_and_names_the_action() {
        // Div divides by zero from x = 2, two steps from Init
        let stop = stopped::<trace_overflow::Params>(10);
        assert_eq!(stop.cause, Cause::Overflow);
        let r = stop.trace.as_ref().expect("a trace");
        assert_eq!(r.json["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "module", "site": 0}));
        assert_eq!(trace_states(&stop), vec![json!({"x": 0}), json!({"x": 1}), json!({"x": 2})]);
        assert!(r.text.starts_with("Error: Evaluating action Div failed computing a successor of state 3.\n"), "{}", r.text);
    }

    #[test]
    fn violation_shows_up_at_its_depth_with_a_shortest_trace() {
        type P = trace_diehard::Params;
        // DieHard's first solution takes six steps
        for n in 1..=6 {
            let v = run_to::<P>(n);
            assert_eq!(v["dfid"]["complete"], false);
        }

        let stop = stopped::<P>(7);
        assert!(matches!(stop.cause, Cause::Invariant { failure: InvFailure::Violated("NotSolved"), .. }), "{:?}", stop.cause);
        let states = trace_states(&stop);
        assert_eq!(states.len(), 7);
        assert_eq!(states[0], json!({"big": 0, "small": 0}));
        assert_eq!(states[6]["big"], 4);
        // the same counterexample however far past it the bound goes
        let deeper = stopped::<P>(40);
        assert_eq!(trace_states(&deeper), states);
        let text = &stop.trace.as_ref().expect("a trace").text;
        assert!(text.starts_with("Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n"), "{text}");

        // as long as the shortest trace the BFS driver reconstructs
        let bfs = trace::reconstruct::<P>(Target::Invariant(code(&stop)), trace::PrunedChecks::Checked, 1, 1 << 20).expect("a BFS trace");
        assert_eq!(bfs.states.len(), states.len());
    }

    #[test]
    fn mcdieharder_trace_steps_are_successors() {
        type P = trace_mcdieharder::Params;
        let stop = stopped::<P>(64);
        let path = stop.trace.as_ref().expect("a trace").json["trace"].as_array().expect("steps").len();
        let bfs = trace::reconstruct::<P>(Target::Invariant(code(&stop)), trace::PrunedChecks::Checked, 1, 1 << 20).expect("a BFS trace");
        assert_eq!(path, bfs.states.len());
    }

    #[test]
    fn deadlock_needs_the_state_expanded() {
        type P = trace_deadlock::Params;
        // the deadlocked state is two steps from Init: found by iteration 2, expanded by 3
        assert_eq!(run_to::<P>(3)["dfid"]["complete"], false);
        let stop = stopped::<P>(4);
        assert_eq!(stop.cause, Cause::Deadlock);
        let r = stop.trace.as_ref().expect("a trace");
        assert!(r.text.starts_with("Error: Deadlock reached.\nError: The behavior up to this point is:\n"), "{}", r.text);
        assert_eq!(r.json["trace"].as_array().map(Vec::len), Some(3));
        assert_eq!(r.json["trace"][2]["action"], json!("Acquire"));
        let (n, _) = successors_of::<P>(&P::load(&last_words::<P>(&stop)));
        assert_eq!(n, 0);
    }

    /// The words of a trace's last state, found again by walking its steps' slots from Init
    fn last_words<P: Spec>(stop: &Stopped) -> Vec<u64> {
        let steps = stop.trace.as_ref().expect("a trace").json["trace"].as_array().expect("steps").clone();
        let want = |s: &P::St, i: usize| P::meta().var_names.iter().enumerate().all(|(j, n)| P::decode_var(s, j).expect("decodes").to_json() == steps[i]["vars"][*n]);
        let mut cur = *P::init().iter().find(|s| want(s, 0)).expect("the trace starts in Init");
        for (i, step) in steps.iter().enumerate().skip(1) {
            let slot = step["slot"].as_u64().expect("a slot") as u32;
            let mut next = None;
            P::traced_successors(&cur, &mut |k, t| {
                if next.is_none() && k == slot && want(t, i) {
                    next = Some(*t);
                }
            });
            cur = next.unwrap_or_else(|| panic!("step {} is no successor through its slot", i + 1));
        }

        cur.as_ref()[..P::W].to_vec()
    }

    #[test]
    fn reports_the_first_failing_invariant_of_the_state() {
        type P = trace_twoinv::Params;
        let stop = stopped::<P>(2);
        let Cause::Invariant { failure: inv, .. } = stop.cause else { panic!("an invariant, not {:?}", stop.cause) };
        // the state that fails is the first successor Next emits, and its first failing
        // invariant in the cfg's order names it
        assert_eq!(InvFailure::parse::<P>(P::invariants_hold(&P::load(&last_words::<P>(&stop)))).expect("a code"), inv);
    }

    #[test]
    fn pruned_successors_fail_invariants_like_tlc() {
        // TLC -dfid 10 on TracePruned stops on Inv at x = 4, a CONSTRAINT-pruned successor of
        // 0 -> 2
        type P = trace_pruned::Params;
        let stop = stopped::<P>(10);
        assert_eq!(stop.cause, Cause::Invariant { code: 1, failure: InvFailure::Violated("Inv") });
        let xs: Vec<Value> = trace_states(&stop).iter().map(|s| s["x"].clone()).collect();
        assert_eq!(xs, vec![json!(0), json!(2), json!(4)]);

        // and on PrunedStartInv at the pruned initial state x = 3
        type Q = trace_pruned_init::Params;
        let stop = stopped::<Q>(10);
        assert!(matches!(stop.cause, Cause::Invariant { failure: InvFailure::Violated("Low"), .. }), "{:?}", stop.cause);
        assert_eq!(trace_states(&stop), vec![json!({"x": 3})]);
        let text = &stop.trace.as_ref().expect("a trace").text;
        assert!(text.starts_with("Error: Invariant Low is violated by the initial state:\n"), "{text}");
    }

    #[test]
    fn no_trace_leaves_the_counterexample_out() {
        let e = run::<trace_diehard::Params>(false, 7, false, true).expect_err("the run stops");
        assert!(e.downcast::<Stopped>().expect("a stop").trace.is_none());
    }
}
