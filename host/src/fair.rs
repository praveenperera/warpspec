//! The GPU liveness pass (`--liveness-engine coloring`): the state graph recorded during the
//! search, then per liveness check a product reachability search, a coloring decomposition
//! into strongly connected components, the fairness verdicts and a lasso, all as data-parallel
//! steps (host/src/shared/fair.rs). `gen-gpu-bfs` runs the steps as kernels; `gen-cpu-bfs` runs the same
//! steps on CPU threads, which is how they are checked against the CPU pass
//! (host/src/liveness.rs) without a GPU. `--liveness-engine cross` runs both CPU passes and
//! fails unless they agree
//!
//! Both drivers share this file's level loop, check loop and lasso search through `Dev`, and
//! every lasso is checked against the recorded graph before it is reported

use std::alloc::{Layout, alloc_zeroed};
use std::collections::{HashMap, HashSet};
use std::marker::PhantomData;
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value, json};

use crate::fairstep::{At, Desc, Flags, LiveModel, Need, PrunedCodes, Rec, Sweep, Tally, ctl};
use crate::generated::{
    AtomAt, Fault, GenSink, LiveCheck, PrunedFail, SPEC_ERRORS, SafetyStop, Spec, check, mask_deadlock, summary,
};
use crate::trace::PrunedChecks;
use crate::{ERR_ENCODING, Totals};

/// Where the coloring pass runs its steps
#[derive(clap::ValueEnum, Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LiveEngine {
    /// The CPU pass: Tarjan's algorithm over the graph `gen-cpu-bfs` records
    #[default]
    Tarjan,
    /// The GPU pass: on the GPU under `gen-gpu-bfs`, on CPU threads under `gen-cpu-bfs`
    Coloring,
    /// `gen-cpu-bfs` only: both, failing unless they agree on the verdict, the property and
    /// the counts
    Cross,
}

/// Buffer sizes of the coloring pass's recording
#[derive(clap::Args, Clone, Copy, Debug)]
pub struct LiveCaps {
    /// Most states the coloring pass records, up to 2^32 - 1 since state ids are 32 bits
    #[arg(long, default_value_t = LiveCaps::DEFAULT.live_states, value_parser = clap::value_parser!(u64).range(1..=u32::MAX as u64))]
    pub live_states: u64,
    /// Most edges the coloring pass records, stuttering steps included
    #[arg(long, default_value_t = LiveCaps::DEFAULT.live_edges, value_parser = clap::value_parser!(u64).range(1..))]
    pub live_edges: u64,
}

impl LiveCaps {
    /// The flags' defaults
    pub const DEFAULT: LiveCaps = LiveCaps {
        live_states: 1 << 24,
        live_edges: 1 << 27,
    };
}

impl Default for LiveCaps {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Length in elements of a buffer of `n` entries of `words` elements of `T`, refusing one
/// whose bytes overflow, so the descriptor never claims more than the allocation holds
pub(crate) fn buf_len<T>(n: u64, words: u64, what: &str) -> Result<usize> {
    n.checked_mul(words)
        .filter(|&x| {
            x.checked_mul(size_of::<T>() as u64)
                .is_some_and(|b| b <= isize::MAX as u64)
        })
        .and_then(|x| usize::try_from(x).ok())
        .ok_or_else(|| eyre!("{what}: {n} entries of {words} words do not fit in memory"))
}

/// Refuses a table the recording cannot probe
pub(crate) fn check_slots(slots: u64) -> Result<()> {
    if slots == 0 {
        bail!("--slots must be at least 1 for the coloring pass's state table");
    }
    Ok(())
}

/// `core::sync::atomic` on raw pointers
pub struct HostAt;

impl At for HostAt {
    unsafe fn ld32(p: *mut u32) -> u32 {
        unsafe { AtomicU32::from_ptr(p) }.load(Ordering::Relaxed)
    }

    unsafe fn st32(p: *mut u32, v: u32) {
        unsafe { AtomicU32::from_ptr(p) }.store(v, Ordering::Relaxed)
    }

    unsafe fn cas32(p: *mut u32, old: u32, new: u32) -> bool {
        unsafe { AtomicU32::from_ptr(p) }
            .compare_exchange(old, new, Ordering::Relaxed, Ordering::Relaxed)
            .is_ok()
    }

    unsafe fn max32(p: *mut u32, v: u32) {
        unsafe { AtomicU32::from_ptr(p) }.fetch_max(v, Ordering::Relaxed);
    }

    unsafe fn ld64(p: *mut u64) -> u64 {
        unsafe { AtomicU64::from_ptr(p) }.load(Ordering::Relaxed)
    }

    unsafe fn st64(p: *mut u64, v: u64) {
        unsafe { AtomicU64::from_ptr(p) }.store(v, Ordering::Relaxed)
    }

    unsafe fn add64(p: *mut u64, v: u64) -> u64 {
        unsafe { AtomicU64::from_ptr(p) }.fetch_add(v, Ordering::Relaxed)
    }

    unsafe fn or64(p: *mut u64, v: u64) {
        unsafe { AtomicU64::from_ptr(p) }.fetch_or(v, Ordering::Relaxed);
    }

    unsafe fn min64(p: *mut u64, v: u64) {
        unsafe { AtomicU64::from_ptr(p) }.fetch_min(v, Ordering::Relaxed);
    }

    unsafe fn cas64(p: *mut u64, old: u64, new: u64) -> u64 {
        match unsafe { AtomicU64::from_ptr(p) }.compare_exchange(
            old,
            new,
            Ordering::Relaxed,
            Ordering::Relaxed,
        ) {
            Ok(v) | Err(v) => v,
        }
    }
}

/// A generated model as the recording steps see it on the host
pub struct HostModel<P>(PhantomData<P>);

impl<P: Spec> LiveModel for HostModel<P> {
    type St = P::St;
    fn n_action() -> usize {
        P::meta().live.action.len()
    }

    fn action_atom(k: usize) -> u32 {
        P::meta().live.action[k].1
    }

    fn fingerprint(s: &P::St) -> u64 {
        P::fingerprint(s)
    }

    fn slot_of(fp: u64, cap: u64) -> u64 {
        P::slot_of(fp, cap)
    }

    unsafe fn store(p: *mut u64, s: &P::St) {
        let w = s.as_ref();
        // SAFETY: the caller's p has room for the state's words
        unsafe { std::ptr::copy_nonoverlapping(w.as_ptr(), p, w.len()) };
    }

    fn invariants_hold(s: &P::St) -> u32 {
        P::invariants_hold(s)
    }

    fn pruned_codes() -> PrunedCodes {
        let m = P::meta();
        PrunedCodes {
            property: m.pruned_property,
            truncated: m.pruned_truncated,
            eval_error: m.inv_eval_error,
        }
    }

    unsafe fn live_state(s: &P::St, init: bool, out: *mut u64) -> u32 {
        // SAFETY: the caller's out holds words(STATE_ATOMS) words
        P::live_state(s, init, unsafe {
            std::slice::from_raw_parts_mut(out, words(P::meta().live.state_atoms))
        })
    }

    unsafe fn live_step(s: &P::St, t: &P::St, real: bool, out: *mut u64) -> u32 {
        // SAFETY: as above, for the step atoms
        P::live_step(s, t, real, unsafe {
            std::slice::from_raw_parts_mut(out, words(P::meta().live.step_atoms))
        })
    }
}

/// Words of bits for `n` atoms; one at least, so every buffer has a word to point at
pub const fn words(n: usize) -> usize {
    if n == 0 { 1 } else { n.div_ceil(64) }
}

/// One liveness check's tableau, flattened as the steps read it
pub struct Tableau {
    pub k: u64,
    pub init: Vec<u32>,
    pub lo: Vec<u32>,
    pub lits: Vec<u32>,
    pub so: Vec<u32>,
    pub succ: Vec<u32>,
    pub acc: Vec<u64>,
    pub accw: u64,
    pub n_acc: u64,
}

impl Tableau {
    pub fn of(c: &LiveCheck) -> Self {
        let (_, nodes, accept) = *c;
        let k = nodes.len();
        let accw = words(accept.len()) as u64;
        let mut t = Tableau {
            k: k as u64,
            init: nodes.iter().map(|n| n.0 as u32).collect(),
            lo: vec![0],
            lits: Vec::new(),
            so: vec![0],
            succ: Vec::new(),
            acc: vec![0; k * accw as usize],
            accw,
            n_acc: accept.len() as u64,
        };
        for n in nodes {
            t.lits.extend_from_slice(n.1);
            t.lo.push(t.lits.len() as u32);
            t.succ.extend_from_slice(n.2);
            t.so.push(t.succ.len() as u32);
        }
        for (i, set) in accept.iter().enumerate() {
            for &q in *set {
                t.acc[q as usize * accw as usize + i / 64] |= 1 << (i % 64);
            }
        }
        t
    }

    fn state_ok(&self, g: &GraphView, q: usize, s: usize) -> bool {
        self.lits[self.lo[q] as usize..self.lo[q + 1] as usize]
            .iter()
            .all(|&l| l & 2 != 0 || g.state_bit(s, l >> 2) == (l & 1 != 0))
    }

    fn step_ok(&self, g: &GraphView, q: usize, e: usize) -> bool {
        self.lits[self.lo[q] as usize..self.lo[q + 1] as usize]
            .iter()
            .all(|&l| l & 2 == 0 || g.step_bit(e, l >> 2) == (l & 1 != 0))
    }

    fn accepts(&self, q: usize, i: usize) -> bool {
        self.acc[q * self.accw as usize + i / 64] >> (i % 64) & 1 != 0
    }
}

/// The recorded graph, on the host, for the lasso check
pub struct GraphView<'a> {
    pub src: &'a [u32],
    pub dst: &'a [u32],
    pub sbits: &'a [u64],
    pub ebits: &'a [u64],
    pub init: &'a [u32],
    pub sw: usize,
    pub ew: usize,
}

impl GraphView<'_> {
    fn state_bit(&self, s: usize, atom: u32) -> bool {
        self.sbits[s * self.sw + atom as usize / 64] >> (atom % 64) & 1 != 0
    }

    fn step_bit(&self, e: usize, atom: u32) -> bool {
        self.ebits[e * self.ew + atom as usize / 64] >> (atom % 64) & 1 != 0
    }
}

/// The buffers and steps of one run, on CPU threads or on the GPU
pub trait Dev {
    /// Adds the model's initial states
    fn seed(&mut self) -> Result<()>;
    /// Expands states `lo..hi`, the last level, adding their successors and edges
    fn expand(&mut self, lo: u64, hi: u64) -> Result<()>;
    /// Ends the recording at `n_states` states, `n_edges` edges and `n_init` initial states,
    /// and resolves the edges' targets
    fn resolve(&mut self, n_states: u64, n_edges: u64, n_init: u64) -> Result<()>;
    /// Sets up the product with tableau `t`, every cell array zeroed
    fn product(&mut self, t: &Tableau) -> Result<()>;
    /// Runs `step` on threads `0..n` with the scalars `a` and `b`
    fn run(&mut self, step: Sweep, n: u64, a: u64, b: u64) -> Result<()>;
    fn ctl(&mut self) -> Result<Vec<u64>>;
    fn set_ctl(&mut self, i: usize, v: u64) -> Result<()>;
    /// One BFS parent, one seek parent and one word of component flags
    fn par(&mut self, v: u64) -> Result<u32>;
    fn col(&mut self, v: u64) -> Result<u32>;
    fn flags(&mut self, i: u64) -> Result<u64>;
    /// The recorded graph on the host
    fn graph(&mut self) -> Result<GraphView<'_>>;
    /// Steps run so far
    fn launches(&self) -> u64;
    /// Whether the recording checks the states CONSTRAINT or ACTION_CONSTRAINT prunes, which
    /// the host's own checks of them follow so the two never disagree
    fn pruned_checks(&self) -> PrunedChecks;
}

/// A lasso through the product: cells from an initial cell to the cycle's start, then the
/// cycle back to that start
#[derive(Debug, Clone)]
pub struct Lasso {
    pub stem: Vec<u64>,
    pub cycle: Vec<u64>,
    pub k: u64,
}

impl Lasso {
    /// The states of the stem and of the cycle, by id
    pub fn states(&self) -> (Vec<u64>, Vec<u64>) {
        let s = |xs: &[u64]| xs.iter().map(|v| v / self.k).collect();
        (s(&self.stem), s(&self.cycle))
    }
}

/// Stops the run where evaluating the liveness atom `code` names failed, `initial` where an
/// initial state raised it. TLC reports that in a PROPERTY's initial predicate while computing
/// the initial states (exit 75), and in any other atom with an exception of its own
fn atom_error<P: Spec>(base: usize, code: u64, initial: bool) -> Result<()> {
    if code != ctl::NONE && code != 0 {
        let name = P::meta().live.atom_names
            .get(base + code as usize - 1)
            .copied()
            .unwrap_or("?");
        let init_pred = P::meta().live.init.iter().any(|&(_, a)| base == 0 && u64::from(a) + 1 == code);
        let on = if initial && init_pred { crate::generated::INIT_SUFFIX } else { "" };
        bail!("checker error: error evaluating liveness atom {name}{on}");
    }

    Ok(())
}

/// A liveness atom whose evaluation raised an error, as [`Firsts`] keeps it: the atoms before
/// its kind in `LiveMeta::atom_names`, its 1-based code past them, and what it raised, where
/// the model tells
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FirstAtom {
    base: usize,
    code: u32,
    fault: Option<Fault>,
}

/// The failures of one level that the Tarjan pass reports, each the first a one-worker
/// search meets: the first `[][A]_v` conjunct a step fails (`true`) or errs on (`false`)
/// where no other failure came first, and the first liveness atom error
#[derive(Debug, Default, PartialEq, Eq)]
struct Firsts {
    action: Option<(usize, bool)>,
    /// What the conjunct `action` errs on raised, as `Spec::step_fault` tells it
    action_fault: Option<Fault>,
    /// The first of a new state's failed invariant, a successor's error, a pruned successor's
    /// failed check or a deadlock, where it comes before any step fails a conjunct, which TLC
    /// then never reaches
    stopped: Option<SafetyStop>,
    atom: Option<FirstAtom>,
    /// The successors generated and emitted up to the first failure, and the new states met
    /// by then, the one that fails included, as TLC adds a state before it checks it
    gen_all: u64,
    gen_in: u64,
    distinct: u64,
    /// The states left on the queue at `stopped`, the new one that fails an invariant aside,
    /// as TLC never queues it
    queue: u64,
    /// Whether `stopped` is a new state that fails an invariant
    stop_new: bool,
}


/// A one-worker search's sink: it remembers the first failures of the steps it sees, and the
/// new states in the order it meets them
struct FirstSink<'a, P: Spec> {
    cur: P::St,
    seen: &'a mut HashSet<u64>,
    next: &'a mut Vec<P::St>,
    bits: Vec<u64>,
    /// Distinct kept successors of `cur` in generation order (TLC's `liveNextStates`)
    cur_next: Vec<P::St>,
    cur_fps: HashSet<u64>,
    f: Firsts,
    checks: PrunedChecks,
    /// Whether the last event was `generated`, for the successor the next event is about
    building: bool,
    /// Whether the overflow that stopped the search took back the count of the successor it
    /// was building, which `SafetyStop::of_overflow` may give back
    uncounted: bool,
    /// Whether the search's first failure is an overflow a build met, which
    /// `SafetyStop::of_overflow` settles once the state's expansion returns
    overflowed: bool,
}

impl<P: Spec> FirstSink<'_, P> {
    /// Whether the search met a failure, where TLC stops
    fn failed(&self) -> bool {
        self.f.action.is_some() || self.f.stopped.is_some() || self.f.atom.is_some()
    }

    /// Notes a failure that stops the search, unless one came before it
    fn stop(&mut self, stop: SafetyStop) {
        if !self.failed() {
            self.f.stopped = Some(stop);
        }
    }

    fn step(&mut self, t: &P::St, real: bool) {
        self.bits.fill(0);
        let e = P::live_step(&self.cur, t, real, &mut self.bits);
        if real && !self.failed() {
            // the model evaluates the conjuncts in order and stops at an error
            self.f.action = P::meta().live.action.iter().enumerate().find_map(|(k, &(_, a))| {
                if e == a + 1 {
                    Some((k, false))
                } else if self.bits[a as usize / 64] >> (a % 64) & 1 == 0 {
                    Some((k, true))
                } else {
                    None
                }
            });
            if matches!(self.f.action, Some((_, false))) {
                self.f.action_fault = Fault::from_code(P::step_fault(&self.cur, t));
            }
        }
    }
}

impl<P: Spec> GenSink<P::St> for FirstSink<'_, P> {

    fn generated(&mut self) {
        if !self.failed() {
            self.f.gen_all += 1;
            self.building = true;
        }
    }

    fn emit(&mut self, t: &P::St) {
        self.building = false;
        let counted = !self.failed();
        if counted {
            self.f.gen_in += 1;
        }
        // TLC checks a new successor's invariants as it adds it, before the `[][A]_v`
        // conjuncts on the step to it (Worker.addElement)
        let fp = P::fingerprint(t);
        let added = self.seen.insert(fp);
        if added {
            self.next.push(*t);
            if counted {
                self.f.distinct += 1;
                let c = P::invariants_hold(t);
                if c != 0 {
                    self.f.stop_new = true;
                    self.stop(SafetyStop::Invariant(c));
                }
            }
        }
        let was_failed = self.failed();
        self.step(t, true);
        if !was_failed && self.f.action.is_some() && added {
            self.f.stop_new = true;
        }
        if !self.failed() && self.cur_fps.insert(fp) {
            self.cur_next.push(*t);
        }
    }

    fn overflow(&mut self) {
        // TLC never generates the successor whose evaluation raised its error
        if !self.failed() {
            self.overflowed = true;
            if std::mem::take(&mut self.building) {
                self.f.gen_all -= 1;
                self.uncounted = true;
            }
        }
        self.stop(SafetyStop::Overflow);
    }

    fn pruned(&mut self, code: u32) {
        self.building = false;
        // TLC checks the [][A]_v conjuncts on the step to a pruned successor too, in the
        // order it generates them; the replay names what the recording saw
        if self.checks == PrunedChecks::Unchecked {
            return;
        }
        match PrunedFail::parse::<P>(code) {
            PrunedFail::Property { k, error, .. } => {
                if !self.failed() {
                    self.f.action = Some((k, error.is_none()));
                    self.f.action_fault = error;
                }
            }
            PrunedFail::Invariant(c) => self.stop(SafetyStop::Invariant(c)),
            PrunedFail::Truncated => self.stop(SafetyStop::Overflow),
        }
    }
}

/// The first failures of the level reached after `depth` expansions, from an ordered search
/// on one host thread. The sweeps record in no fixed order, so the pass replays the levels up
/// to a failing one to report what the Tarjan pass would; this runs only when one fails.
/// `checks` is the recording's, so the replay sees the pruned steps it saw
fn firsts<P: Spec>(depth: u64, checks: PrunedChecks, deadlock: bool) -> Firsts {
    let mut seen = HashSet::new();
    let mut level: Vec<P::St> = P::init()
        .iter()
        .filter(|s| seen.insert(P::fingerprint(s)))
        .copied()
        .collect();
    let mut f = Firsts::default();
    for d in 0..depth {
        let mut next = Vec::new();
        let mut sink = FirstSink::<P> {
            cur: level[0],
            seen: &mut seen,
            next: &mut next,
            bits: vec![0u64; words(P::meta().live.step_atoms)],
            cur_next: Vec::new(),
            cur_fps: HashSet::new(),
            f: Firsts::default(),
            checks,
            building: false,
            uncounted: false,
            overflowed: false,
        };
        let target = d + 1 == depth;
        for (i, s) in level.iter().enumerate() {
            sink.cur = *s;
            sink.cur_next.clear();
            sink.cur_fps.clear();
            let from = crate::generated::ExpandFrom::now::<P>();
            if P::successors(s, false, &mut sink) == 0 && deadlock {
                sink.stop(SafetyStop::Deadlock);
            }
            if std::mem::take(&mut sink.overflowed) {
                let (stop, counts) = SafetyStop::of_overflow::<P>(s, &from);
                sink.f.stopped = Some(stop);
                if std::mem::take(&mut sink.uncounted) && counts {
                    sink.f.gen_all += 1;
                }
            }
            // finish this source state's temporal graph checks before expanding the next,
            // keeping each solution's action, source-state and tableau checks together
            if !sink.failed() {
                if sink.cur_fps.insert(P::fingerprint(s)) {
                    sink.cur_next.push(*s);
                }
                if let Some(r) = crate::liveness::first_next_state_atom_err::<P>(s, d == 0, &sink.cur_next) {
                    sink.f.atom = Some(FirstAtom { base: r.base::<P>(), code: r.code, fault: r.fault::<P>() });
                }
            }
            if target && sink.failed() {
                sink.f.queue = (level.len() - 1 - i) as u64 + sink.f.distinct - u64::from(sink.f.stop_new);
                break;
            }
        }
        f = sink.f;
        level = next;
        if level.is_empty() {
            break;
        }
    }

    f
}

/// Stops on a full recording buffer, naming the flag that sizes it
fn check_room(err: u64, caps: &LiveCaps, slots: u64) -> Result<()> {
    if err & crate::fairstep::ERR_STATES_FULL != 0 {
        bail!(
            "checker error: the liveness graph has more than --live-states {} states",
            caps.live_states
        );
    }

    if err & crate::fairstep::ERR_EDGES_FULL != 0 {
        bail!(
            "checker error: the liveness graph has more than --live-edges {} edges",
            caps.live_edges
        );
    }

    if err & crate::fairstep::ERR_TABLE_FULL != 0 {
        bail!("checker error: table full (--slots {slots})");
    }

    Ok(())
}

/// The `invariants_hold` code in a control word kept as a minimum, 0 for none
fn inv_code(w: u64) -> u32 {
    if w == ctl::NONE { 0 } else { w as u32 }
}

fn violation(kind: &str, property: &str) -> Value {
    let status = if kind == "temporal" {
        "liveness_violated"
    } else {
        "property_violated"
    };
    json!({"status": status, "kind": kind, "property": property})
}

/// The whole pass on `dev`: the search with the graph recorded, then each check. One JSON
/// object as `liveness::run` prints it, with `mode` naming the driver
pub fn run<P: Spec, D: Dev>(
    dev: &mut D,
    mode: &str,
    caps: &LiveCaps,
    slots: u64,
    decode: bool,
    deadlock: bool,
    device: Value,
) -> Result<Value> {
    let start = Instant::now();
    let mut tot = Totals::default();
    let init = P::init();
    // Init's pruned states are the host's to check, as the recording's successors are its own
    let checks = dev.pruned_checks();
    dev.seed()?;
    let c = dev.ctl()?;
    check_room(c[ctl::ERR], caps, slots)?;
    tot.gen_in = init.len() as u64;
    tot.gen_all = P::meta().init_generated;
    tot.init = c[ctl::STATES];
    tot.distinct = tot.init;
    // a kept initial state with an atom TLC evaluates only as it expands the state that
    // raised an error, which the first level's replay meets
    let mut pending = {
        let mut seen = HashSet::new();
        let mut bits = vec![0u64; words(P::meta().live.state_atoms)];
        init.iter().any(|s| {
            if !seen.insert(P::fingerprint(s)) {
                return false;
            }
            bits.fill(0);
            let e = P::live_state(s, true, &mut bits);
            let bit = |a: u32| bits[a as usize / 64] >> (a % 64) & 1 == 1;
            P::meta().live.atom_at(e, true, bit) == Some(AtomAt::Expanded)
        })
    };
    let report = |tot: &Totals, status: Value, edges: u64, live: Option<(f64, f64, u64, Value)>| {
        let mut extra = json!({"device": device, "liveness": {"engine": "coloring", "states": tot.distinct, "edges": edges, "checks": P::meta().live.checks.len(), "fairness": P::meta().live.fair.len()}});
        if let Some((search_s, check_s, nodes, steps)) = live {
            extra["liveness"]["search_s"] = json!(search_s);
            extra["liveness"]["check_s"] = json!(check_s);
            extra["liveness"]["product_nodes"] = json!(nodes);
            extra["liveness"]["steps"] = steps;
        }
        let mut out = summary::<P>(mode, tot, start.elapsed().as_secs_f64(), extra);
        for (k, v) in status.as_object().expect("an object") {
            out[k] = v.clone();
        }
        out
    };

    // TLC checks each initial state as Init generates it, kept or pruned, its invariants and
    // then each PROPERTY's state-predicate conjuncts, and stops at the first that fails or
    // fails to evaluate; the host has them, so it checks them here
    let end = crate::init_order::live_init::<P>(checks, crate::init_order::Candidates::Distinct);
    let mut text = None;
    let out = crate::liveness::init_end::<P>(end, decode.then_some(&mut text), |cut, status| {
        // the counts TLC has when it stops inside Init, not all of Init's
        let at_stop = Totals { gen_all: cut.generated, distinct: cut.distinct, depth: 1, ..Totals::default() };
        report(&at_stop, status, 0, None)
    })?;
    if let Some(text) = text {
        eprint!("{text}");
    }
    if let Some(out) = out {
        return Ok(out);
    }
    // Init's walk found no failure, which the device's checks of the kept states agree with
    check::<P>(mask_deadlock(c[ctl::ERR], deadlock), inv_code(c[ctl::INV]))?;
    tot.distinct = c[ctl::STATES];
    // where TLC stops computing the initial states, once their invariants and properties are
    // checked; an error in another atom of theirs comes as TLC expands them
    crate::generated::init_error::<P>()?;

    let mut lo = 0;
    let mut c = c;
    while lo < c[ctl::STATES] {
        let hi = c[ctl::STATES];
        tot.depth += 1;
        tot.widest = tot.widest.max(hi - lo);
        crate::progress::level(tot.depth, tot.gen_all, hi, hi - lo);
        let (gen_all0, gen_in0) = (tot.gen_all, tot.gen_in);
        dev.expand(lo, hi)?;
        c = dev.ctl()?;
        check_room(c[ctl::ERR], caps, slots)?;
        tot.gen_all = P::meta().init_generated + c[ctl::GEN_ALL];
        tot.gen_in = init.len() as u64 + c[ctl::GEN_IN];
        tot.distinct = c[ctl::STATES];
        let err = mask_deadlock(c[ctl::ERR], deadlock);
        let any_live = [ctl::ACTION, ctl::STEP_ERR, ctl::STATE_ERR]
            .iter()
            .any(|&i| c[i] != ctl::NONE);
        // TLC stops at the first failure it meets, in the order one worker generates the
        // level, finishing each source state's temporal graph checks before expanding the
        // next source state, and counts the states up to it; the sweeps record in no fixed
        // order, so any failing level is replayed in order, as the Tarjan pass replays it, and
        // so is the level after one whose new state raised an error TLC meets only as it
        // expands that state
        if err != 0 || any_live || pending {
            let f = firsts::<P>(tot.depth, checks, deadlock);
            tot.gen_all = gen_all0 + f.gen_all;
            tot.gen_in = gen_in0 + f.gen_in;
            tot.distinct = hi + f.distinct;
            let depth = tot.depth + u64::from(f.distinct > 0);
            let at = crate::progress::Stop {
                start: (tot.depth, gen_all0, hi),
                depth,
                generated: tot.gen_all,
                distinct: tot.distinct,
                queue: f.queue,
            };
            if let Some(stop) = f.stopped {
                crate::progress::stopped(Some(at));
                stop.check::<P>(err, inv_code(c[ctl::INV]))?;
            }
            match f.action {
                Some((k, true)) => {
                    tot.depth = depth;
                    crate::progress::stopped(Some(at));
                    let mut out = report(
                        &tot,
                        violation("action", P::meta().live.action[k].0),
                        c[ctl::EDGES],
                        None,
                    );
                    if let Some(snap) = crate::progress::last_level() {
                        out["stopped_bfs"] = snap;
                    }
                    return Ok(out);
                }
                Some((k, false)) => {
                    // an error TLC raises too, as the Tarjan pass reports it; a check the
                    // encoding failed stops the run as an overflow a wider layout may hold
                    if f.action_fault == Some(Fault::Overflow) {
                        crate::progress::stopped(Some(at));
                        return Err(crate::liveness::atom_overflow::<P>(P::meta().live.state_atoms, P::meta().live.action[k].1 + 1));
                    }
                    let raised = crate::generated::Raised::of(f.action_fault).map(crate::generated::Raised::name);
                    if let Some(raised) = raised {
                        tot.depth = depth;
                        crate::progress::stopped(Some(at));
                        let property = P::meta().live.action[k].0;
                        let mut v = json!({"status": "property_error", "kind": "action", "property": property, "raised": raised});
                        v["violation"] = json!({"kind": "action property error", "name": property});
                        let mut out = report(&tot, v, c[ctl::EDGES], None);
                        if let Some(snap) = crate::progress::last_level() {
                            out["stopped_bfs"] = snap;
                        }
                        return Ok(out);
                    }
                    crate::progress::stopped(Some(at));
                    atom_error::<P>(P::meta().live.state_atoms, u64::from(P::meta().live.action[k].1) + 1, false)?;
                }
                None => {}
            }
            if let Some(a) = f.atom {
                crate::progress::stopped(Some(at));
                // an error TLC raises too, as the CPU pass reports it; a check the encoding
                // failed stops the run as an overflow a wider layout may hold
                if a.fault == Some(Fault::Overflow) {
                    return Err(crate::liveness::atom_overflow::<P>(a.base, a.code));
                }
                if let Some(raised) = crate::liveness::raised_name(a.fault) {
                    tot.depth = depth;
                    let name = crate::liveness::atom_name::<P>(a.base, a.code);
                    let mut v = json!({"status": "property_error", "kind": "atom", "property": name, "raised": raised});
                    v["violation"] = json!({"kind": "liveness atom error", "name": name});
                    let mut out = report(&tot, v, c[ctl::EDGES], None);
                    if let Some(snap) = crate::progress::last_level() {
                        out["stopped_bfs"] = snap;
                    }
                    return Ok(out);
                }
                atom_error::<P>(a.base, u64::from(a.code), false)?;
            }
            // a new state's atom error alone is one TLC meets as it expands the state, in the
            // next level, where the error already pending must have stopped the replay
            let state_err_only = c[ctl::ACTION] == ctl::NONE && c[ctl::STEP_ERR] == ctl::NONE;
            if err & SPEC_ERRORS != 0 || pending || (any_live && !state_err_only) {
                bail!(
                    "checker error: the liveness sweeps found a failure at depth {} that the ordered search did not",
                    tot.depth
                );
            }
            pending = any_live;
            // a capacity error alone
            check::<P>(err, 0)?;
        }
        lo = hi;
    }

    let (n, m, ni) = (c[ctl::STATES], c[ctl::EDGES], c[ctl::INITS]);
    let search_s = start.elapsed().as_secs_f64();
    let t_live = Instant::now();
    dev.resolve(n, m, ni)?;
    let mut nodes = 0u64;
    let mut steps = Vec::new();
    for (k, chk) in P::meta().live.checks.iter().enumerate() {
        let t = Tableau::of(chk);
        let before = dev.launches();
        let (lasso, cells) = check_one(dev, &t, P::meta().live.fair, n, m, ni)?;
        steps.push(dev.launches() - before);
        nodes = nodes.max(cells);
        if let Some(lasso) = lasso {
            let check_s = t_live.elapsed().as_secs_f64();
            validate(&dev.graph()?, &t, P::meta().live.fair, &lasso).map_err(|e| {
                eyre!(
                    "checker error: the coloring pass found an invalid lasso for {}: {e}",
                    chk.0
                )
            })?;
            let mut v = violation("temporal", chk.0);
            v["lasso"] = json!({"stem": lasso.stem.len() - 1, "cycle": lasso.cycle.len() - 1});
            let mut out = report(&tot, v, m, Some((search_s, check_s, nodes, json!(steps))));
            out["check"] = json!(k);
            // the states by id, for a decoder to print; the stem ends where the cycle starts
            let (stem, cycle) = lasso.states();
            out["extra"]["liveness"]["lasso_states"] = json!({"stem": stem, "cycle": cycle});
            return Ok(out);
        }
    }

    Ok(report(
        &tot,
        json!({"status": "ok"}),
        m,
        Some((
            search_s,
            t_live.elapsed().as_secs_f64(),
            nodes,
            json!(steps),
        )),
    ))
}

/// Runs `step` over `n` threads until a sweep changes nothing; returns the sweeps
fn fixpoint<D: Dev>(dev: &mut D, step: Sweep, n: u64, b: u64) -> Result<u64> {
    let mut round = 0;
    loop {
        dev.set_ctl(ctl::CHANGED, 0)?;
        dev.run(step, n, round, b)?;
        round += 1;
        if dev.ctl()?[ctl::CHANGED] == 0 {
            return Ok(round);
        }
    }
}

/// Searches one check's product for a fair accepting cycle; returns the lasso through the
/// first one found and the number of reachable product cells
pub fn check_one<D: Dev>(
    dev: &mut D,
    t: &Tableau,
    fair: &[(bool, u32, u32)],
    n: u64,
    m: u64,
    ni: u64,
) -> Result<(Option<Lasso>, u64)> {
    let cells = n.checked_mul(t.k).filter(|&c| c < u32::MAX as u64);
    if cells.is_none() {
        bail!(
            "checker error: liveness product of {n} states and {} tableau nodes is too large",
            t.k
        );
    }

    dev.product(t)?;
    for i in ctl::MINS {
        dev.set_ctl(i, ctl::NONE)?;
    }
    dev.set_ctl(ctl::NODES, 0)?;
    dev.run(Sweep::ReachInit, ni, 0, 0)?;
    fixpoint(dev, Sweep::ReachStep, m, 0)?;
    dev.run(Sweep::LabInit, n, 0, 0)?;
    let nodes = dev.ctl()?[ctl::NODES];
    if nodes == 0 {
        return Ok((None, 0));
    }

    loop {
        // decompose every active work set into components
        loop {
            dev.run(Sweep::ColInit, n, 0, 0)?;
            fixpoint(dev, Sweep::ColStep, m, 0)?;
            dev.run(Sweep::MarkInit, n, 0, 0)?;
            fixpoint(dev, Sweep::MarkStep, m, 0)?;
            dev.set_ctl(ctl::ACTIVE, 0)?;
            dev.run(Sweep::Settle, n, 0, 0)?;
            if dev.ctl()?[ctl::ACTIVE] == 0 {
                break;
            }
        }

        dev.run(Sweep::FlagsClear, n, 0, 0)?;
        dev.run(Sweep::FlagsCell, n, 0, 0)?;
        dev.run(Sweep::FlagsEdge, m, 0, 0)?;
        dev.set_ctl(ctl::FOUND, ctl::NONE)?;
        dev.set_ctl(ctl::AGAIN, 0)?;
        dev.run(Sweep::Verdict, n, 0, 0)?;
        let c = dev.ctl()?;
        if c[ctl::FOUND] != ctl::NONE {
            return Ok((Some(lasso(dev, t, fair, c[ctl::FOUND], n, m)?), nodes));
        }

        if c[ctl::AGAIN] == 0 {
            return Ok((None, nodes));
        }

        dev.set_ctl(ctl::ACTIVE, 0)?;
        dev.run(Sweep::Prune, n, 0, 0)?;
        if dev.ctl()?[ctl::ACTIVE] == 0 {
            return Ok((None, nodes));
        }
    }
}

/// The lasso through the component rooted at `r`, as the CPU pass builds it: the shortest
/// stem to the component's shallowest cell, then a cycle from there through a cell of every
/// acceptance set and a witness of every fairness constraint, and back
fn lasso<D: Dev>(
    dev: &mut D,
    t: &Tableau,
    fair: &[(bool, u32, u32)],
    r: u64,
    n: u64,
    m: u64,
) -> Result<Lasso> {
    dev.set_ctl(ctl::ROOT, r)?;
    dev.set_ctl(ctl::START, ctl::NONE)?;
    dev.run(Sweep::Start, n, 0, 0)?;
    let st = dev.ctl()?[ctl::START];
    let start = st & 0xffff_ffff;
    let mut stem = vec![start];
    let mut v = start;
    for _ in 0..st >> 32 {
        v = u64::from(dev.par(v)?);
        stem.push(v);
    }
    stem.reverse();

    let fw = Flags::words(t.n_acc, fair.len() as u64);
    let flag = |dev: &mut D, b: u32| -> Result<bool> {
        Ok(dev.flags(r * fw + u64::from(b / 64))? >> (b % 64) & 1 != 0)
    };
    let mut needs: Vec<Need> = (0..t.n_acc as u32).map(Need::Accept).collect();
    for (j, &(strong, _, _)) in fair.iter().enumerate() {
        if flag(dev, Flags::fair(t.n_acc, j as u64)[2])? {
            needs.push(Need::Taken(j as u32));
        } else if !strong {
            needs.push(Need::Disabled(j as u32));
        }
    }

    let mut cycle = vec![start];
    for need in needs {
        let cur = *cycle.last().expect("nonempty");
        cycle.extend(seek(dev, cur, need, n, m)?);
    }

    if cycle.len() == 1 {
        cycle.extend(seek(dev, start, Need::AnyEdge, n, m)?);
    }

    let cur = *cycle.last().expect("nonempty");
    cycle.extend(seek(dev, cur, Need::Cell(start as u32), n, m)?);
    Ok(Lasso {
        stem,
        cycle,
        k: t.k,
    })
}

/// Breadth-first from `cur` inside the lasso's component to the nearest cell meeting `need`,
/// or across the nearest edge meeting it; returns the cells after `cur` on the way
fn seek<D: Dev>(dev: &mut D, cur: u64, need: Need, n: u64, m: u64) -> Result<Vec<u64>> {
    dev.set_ctl(ctl::CUR, cur)?;
    dev.set_ctl(ctl::HIT, ctl::NONE)?;
    dev.run(Sweep::SeekInit, n, 0, need.code())?;
    if dev.ctl()?[ctl::HIT] != ctl::NONE {
        return Ok(Vec::new());
    }

    let mut round = 0;
    let hit = loop {
        dev.set_ctl(ctl::CHANGED, 0)?;
        dev.run(Sweep::SeekStep, m, round, need.code())?;
        let c = dev.ctl()?;
        if c[ctl::HIT] != ctl::NONE {
            break c[ctl::HIT];
        }
        if c[ctl::CHANGED] == 0 {
            bail!(
                "checker error: the coloring pass's lasso search found no {need:?} in its component"
            );
        }
        round += 1;
    };

    let mut path = vec![hit >> 32];
    let mut x = hit & 0xffff_ffff;
    while x != cur {
        path.push(x);
        x = u64::from(dev.col(x)?);
    }
    path.reverse();
    Ok(path)
}

/// Checks `l` against the recorded graph: the stem starts at an initial cell, each step is a
/// product edge, and the cycle returns to its start, meets every acceptance set and is fair
pub fn validate(g: &GraphView, t: &Tableau, fair: &[(bool, u32, u32)], l: &Lasso) -> Result<()> {
    let k = t.k as usize;
    let split = |v: u64| (v as usize / k, v as usize % k);
    let n = g.sbits.len() / g.sw;
    if let Some(v) = l.stem.iter().chain(&l.cycle).find(|&&v| split(v).0 >= n) {
        bail!(
            "cell {v} names state {}, past the {n} recorded",
            split(*v).0
        );
    }
    if l.stem.is_empty() {
        bail!("the stem is empty");
    }

    let (s0, q0) = split(l.stem[0]);
    if !g.init.contains(&(s0 as u32)) || t.init[q0] == 0 || !t.state_ok(g, q0, s0) {
        bail!(
            "the stem starts at cell {} (state {s0}, node {q0}), not an initial one",
            l.stem[0]
        );
    }

    if l.stem.last() != l.cycle.first() || l.cycle.first() != l.cycle.last() || l.cycle.len() < 2 {
        bail!(
            "the cycle does not close at the stem's end: stem {:?}, cycle {:?}",
            l.stem,
            l.cycle
        );
    }

    let steps: Vec<(u64, u64)> = l
        .stem
        .windows(2)
        .chain(l.cycle.windows(2))
        .map(|w| (w[0], w[1]))
        .collect();
    let wanted: HashSet<(u32, u32)> = steps
        .iter()
        .map(|&(a, b)| ((split(a).0) as u32, (split(b).0) as u32))
        .collect();
    let mut by_pair: HashMap<(u32, u32), Vec<usize>> = HashMap::new();
    for (e, (&s, &d)) in g.src.iter().zip(g.dst).enumerate() {
        if wanted.contains(&(s, d)) {
            by_pair.entry((s, d)).or_default().push(e);
        }
    }

    // the graph edges each step can take
    let edges = |a: u64, b: u64| -> Vec<usize> {
        let ((s, q), (t2, q2)) = (split(a), split(b));
        let succ = &t.succ[t.so[q] as usize..t.so[q + 1] as usize];
        if !succ.contains(&(q2 as u32)) || !t.state_ok(g, q2, t2) {
            return Vec::new();
        }
        by_pair
            .get(&(s as u32, t2 as u32))
            .into_iter()
            .flatten()
            .copied()
            .filter(|&e| t.step_ok(g, q, e))
            .collect()
    };
    for &(a, b) in &steps {
        if edges(a, b).is_empty() {
            bail!("no product edge from cell {a} to cell {b}");
        }
    }

    let ring = &l.cycle[..l.cycle.len() - 1];
    for i in 0..t.n_acc as usize {
        if !ring.iter().any(|&v| t.accepts(split(v).1, i)) {
            bail!("the cycle misses acceptance set {i}");
        }
    }

    for (j, &(strong, en, step)) in fair.iter().enumerate() {
        let taken = l
            .cycle
            .windows(2)
            .any(|w| edges(w[0], w[1]).iter().any(|&e| g.step_bit(e, step)));
        let enabled = ring.iter().map(|&v| g.state_bit(split(v).0, en));
        let ok = taken
            || if strong {
                !enabled.clone().any(|x| x)
            } else {
                enabled.clone().any(|x| !x)
            };
        if !ok {
            bail!(
                "the cycle is unfair to constraint {j} ({})",
                if strong { "SF" } else { "WF" }
            );
        }
    }

    Ok(())
}

// ---------------------------------------------------------------- CPU threads

/// Runs `f(worker state, i)` over `0..n` on `threads` workers in chunks; returns the
/// workers' states
fn par<S: Send>(
    n: u64,
    threads: usize,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, u64) + Sync,
) -> Vec<S> {
    const CHUNK: u64 = 1024;
    if n <= CHUNK || threads <= 1 {
        let mut st = init();
        for i in 0..n {
            f(&mut st, i);
        }
        return vec![st];
    }

    let next = AtomicUsize::new(0);
    std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads.min(n.div_ceil(CHUNK) as usize))
            .map(|_| {
                sc.spawn(|| {
                    let mut st = init();
                    loop {
                        let a = next.fetch_add(CHUNK as usize, Ordering::Relaxed) as u64;
                        if a >= n {
                            break;
                        }
                        for i in a..(a + CHUNK).min(n) {
                            f(&mut st, i);
                        }
                    }
                    st
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("worker panicked"))
            .collect()
    })
}

/// An element type whose all-zero bytes are a valid value
pub(crate) trait Zero: Copy {}
impl Zero for u32 {}
impl Zero for u64 {}

/// A zeroed buffer of `n` entries of `words` elements. The zeroed allocation leaves untouched
/// pages unmapped, so generous capacities cost only what is used, and one the system refuses
/// is an error rather than an abort
pub(crate) fn zeroed<T: Zero>(n: u64, words: u64, what: &str) -> Result<Vec<T>> {
    let len = buf_len::<T>(n, words, what)?;
    if len == 0 {
        return Ok(Vec::new());
    }
    let layout = Layout::array::<T>(len)
        .map_err(|_| eyre!("{what}: {n} entries of {words} words do not fit in memory"))?;
    // SAFETY: the layout's size is nonzero since `len` is and T is u32 or u64
    let p = unsafe { alloc_zeroed(layout) }.cast::<T>();
    if p.is_null() {
        bail!(
            "{what}: {n} entries of {words} words need {} bytes, which the system refused",
            layout.size()
        );
    }
    // SAFETY: `p` holds `len` zeroed elements, a valid value of T, allocated by the global
    // allocator with the layout a Vec of capacity `len` frees with
    Ok(unsafe { Vec::from_raw_parts(p, len, len) })
}

/// The steps on CPU threads, over buffers in host memory
pub struct CpuDev<P: Spec> {
    threads: usize,
    inline: bool,
    table: Vec<u64>,
    ids: Vec<u32>,
    states: Vec<u64>,
    sbits: Vec<u64>,
    src: Vec<u32>,
    dref: Vec<u64>,
    dst: Vec<u32>,
    ebits: Vec<u64>,
    init: Vec<u32>,
    ctl: Vec<u64>,
    tab: Option<Tableau>,
    fair: Vec<u32>,
    cells: [Vec<u32>; 6],
    flags: Vec<u64>,
    d: Desc,
    launches: u64,
    _p: PhantomData<P>,
}

impl<P: Spec> CpuDev<P> {
    pub fn new(threads: usize, inline: bool, slots: u64, caps: &LiveCaps) -> Result<Self> {
        let (sw, ew) = (
            words(P::meta().live.state_atoms) as u64,
            words(P::meta().live.step_atoms) as u64,
        );
        check_slots(slots)?;
        let mut ctl = vec![0u64; ctl::LEN];
        for i in ctl::MINS {
            ctl[i] = ctl::NONE;
        }
        let mut dev = CpuDev {
            threads,
            inline,
            table: zeroed(slots, 1, "--slots")?,
            ids: zeroed(slots, 1, "--slots")?,
            states: zeroed(caps.live_states, P::W as u64, "--live-states")?,
            sbits: zeroed(caps.live_states, sw, "--live-states")?,
            src: zeroed(caps.live_edges, 1, "--live-edges")?,
            dref: zeroed(caps.live_edges, 1, "--live-edges")?,
            dst: Vec::new(),
            ebits: zeroed(caps.live_edges, ew, "--live-edges")?,
            init: zeroed(P::init().len() as u64, 1, "Init")?,
            ctl,
            tab: None,
            fair: P::meta().live.fair
                .iter()
                .flat_map(|&(s, e, a)| [s as u32, e, a])
                .collect(),
            cells: Default::default(),
            flags: Vec::new(),
            d: Desc::default(),
            launches: 0,
            _p: PhantomData,
        };
        dev.d = Desc {
            cap: slots,
            cap_states: caps.live_states,
            w: P::W as u64,
            sw,
            ew,
            cap_edges: caps.live_edges,
            n_fair: P::meta().live.fair.len() as u64,
            ..Desc::default()
        };
        dev.point();
        Ok(dev)
    }

    /// Points the descriptor at the buffers, which move only when this replaces them
    fn point(&mut self) {
        let d = &mut self.d;
        d.table = self.table.as_mut_ptr() as u64;
        d.ids = self.ids.as_mut_ptr() as u64;
        d.states = self.states.as_mut_ptr() as u64;
        d.sbits = self.sbits.as_mut_ptr() as u64;
        d.src = self.src.as_mut_ptr() as u64;
        d.dref = self.dref.as_mut_ptr() as u64;
        d.dst = self.dst.as_mut_ptr() as u64;
        d.ebits = self.ebits.as_mut_ptr() as u64;
        d.init = self.init.as_mut_ptr() as u64;
        d.ctl = self.ctl.as_mut_ptr() as u64;
        d.fair = self.fair.as_mut_ptr() as u64;
        if let Some(t) = &mut self.tab {
            d.tinit = t.init.as_mut_ptr() as u64;
            d.tlo = t.lo.as_mut_ptr() as u64;
            d.tlits = t.lits.as_mut_ptr() as u64;
            d.tso = t.so.as_mut_ptr() as u64;
            d.tsucc = t.succ.as_mut_ptr() as u64;
            d.tacc = t.acc.as_mut_ptr() as u64;
        }
        let [dist, pr, lab, col, mark, comp] = &mut self.cells;
        d.dist = dist.as_mut_ptr() as u64;
        d.par = pr.as_mut_ptr() as u64;
        d.lab = lab.as_mut_ptr() as u64;
        d.col = col.as_mut_ptr() as u64;
        d.mark = mark.as_mut_ptr() as u64;
        d.comp = comp.as_mut_ptr() as u64;
        d.flags = self.flags.as_mut_ptr() as u64;
    }

    /// Adds a thread's counts and first failures to the control words
    fn flush(&mut self, tallies: &[Tally]) {
        let mut t = Tally::default();
        for x in tallies {
            t.merge(x);
        }
        self.ctl[ctl::GEN_ALL] += t.gen_all;
        self.ctl[ctl::GEN_IN] += t.gen_in;
        self.ctl[ctl::ERR] |= t.err;
        // SAFETY: the descriptor's ctl is this dev's, and no step runs
        unsafe { t.flush_mins::<HostAt>(&self.d) };
    }
}

/// A generated model's `Sink` calls, recorded
struct SimSink<'a, P: Spec>(Rec<'a, HostModel<P>, HostAt>);

impl<P: Spec> GenSink<P::St> for SimSink<'_, P> {

    fn generated(&mut self) {
        self.0.t.gen_all += 1;
    }

    fn emit(&mut self, s: &P::St) {
        // SAFETY: the descriptor points at this run's buffers
        unsafe { self.0.emit(s) };
    }

    fn overflow(&mut self) {
        self.0.t.err |= ERR_ENCODING;
    }

    fn pruned(&mut self, code: u32) {
        self.0.pruned(code);
    }
}

impl<P: Spec> Dev for CpuDev<P> {
    fn seed(&mut self) -> Result<()> {
        let d = self.d;
        let init = P::init();
        let tallies = par(init.len() as u64, self.threads, Tally::default, |t, i| {
            let mut rec = Rec::<HostModel<P>, HostAt>::new(&d, 0, init[i as usize]);
            // SAFETY: the descriptor points at this run's buffers
            unsafe { rec.intern(&init[i as usize], true) };
            t.merge(&rec.t);
        });
        self.launches += 1;
        self.flush(&tallies);
        Ok(())
    }

    fn expand(&mut self, lo: u64, hi: u64) -> Result<()> {
        let d = self.d;
        let inline = self.inline;
        let tallies = par(hi - lo, self.threads, Tally::default, |t, i| {
            let id = lo + i;
            // SAFETY: id < STATES, whose words an earlier level wrote
            let w = unsafe {
                std::slice::from_raw_parts((d.states as *const u64).add((id * d.w) as usize), d.w as usize)
            };
            let s = P::load(w);
            let mut sink = SimSink::<P>(Rec::new(&d, id, s));
            // SAFETY: as above
            unsafe { sink.0.stutter() };
            if P::successors(&s, inline, &mut sink) == 0 && P::meta().check_deadlock {
                sink.0.t.err |= crate::fairstep::ERR_DEADLOCK;
            }
            t.merge(&sink.0.t);
        });
        self.launches += 1;
        self.flush(&tallies);
        Ok(())
    }

    fn resolve(&mut self, n_states: u64, n_edges: u64, n_init: u64) -> Result<()> {
        self.dst = zeroed(n_edges, 1, "edges")?;
        self.d.n_states = n_states;
        self.d.n_edges = n_edges;
        self.d.n_init = n_init;
        self.point();
        self.run(Sweep::Resolve, n_edges, 0, 0)
    }

    fn product(&mut self, t: &Tableau) -> Result<()> {
        let cells = self.d.n_states * t.k;
        for c in &mut self.cells {
            *c = zeroed(cells, 1, "product")?;
        }
        let fw = Flags::words(t.n_acc, P::meta().live.fair.len() as u64);
        self.flags = zeroed(cells, fw, "product flags")?;
        self.tab = Some(Tableau {
            k: t.k,
            init: t.init.clone(),
            lo: t.lo.clone(),
            lits: t.lits.clone(),
            so: t.so.clone(),
            succ: t.succ.clone(),
            acc: t.acc.clone(),
            accw: t.accw,
            n_acc: t.n_acc,
        });
        self.d.k = t.k;
        self.d.accw = t.accw;
        self.d.n_acc = t.n_acc;
        self.d.fw = fw;
        self.point();
        Ok(())
    }

    fn run(&mut self, step: Sweep, n: u64, a: u64, b: u64) -> Result<()> {
        let d = self.d;
        // SAFETY: the descriptor points at this dev's buffers, sized for every step
        par(
            n,
            self.threads,
            || (),
            |_, i| unsafe { step.run::<HostAt>(&d, i, a, b) },
        );
        self.launches += 1;
        Ok(())
    }

    fn ctl(&mut self) -> Result<Vec<u64>> {
        Ok(self.ctl.clone())
    }

    fn set_ctl(&mut self, i: usize, v: u64) -> Result<()> {
        self.ctl[i] = v;
        Ok(())
    }

    fn par(&mut self, v: u64) -> Result<u32> {
        Ok(self.cells[1][v as usize])
    }

    fn col(&mut self, v: u64) -> Result<u32> {
        Ok(self.cells[3][v as usize])
    }

    fn flags(&mut self, i: u64) -> Result<u64> {
        Ok(self.flags[i as usize])
    }

    fn graph(&mut self) -> Result<GraphView<'_>> {
        let (n, m) = (self.d.n_states as usize, self.d.n_edges as usize);
        let (sw, ew) = (self.d.sw as usize, self.d.ew as usize);
        Ok(GraphView {
            src: &self.src[..m],
            dst: &self.dst[..m],
            sbits: &self.sbits[..n * sw],
            ebits: &self.ebits[..m * ew],
            init: &self.init[..self.d.n_init as usize],
            sw,
            ew,
        })
    }

    fn launches(&self) -> u64 {
        self.launches
    }

    fn pruned_checks(&self) -> PrunedChecks {
        // the model's Sink on the host always runs the pruned checks
        PrunedChecks::Checked
    }
}

/// `gen-cpu-bfs --liveness-engine coloring`: the GPU pass's steps on CPU threads
pub fn cpu<P: Spec>(
    inline: bool,
    threads: usize,
    slots: u64,
    caps: &LiveCaps,
    decode: bool,
    deadlock: bool,
) -> Result<Value> {
    let mut dev = CpuDev::<P>::new(threads, inline, slots, caps)?;
    run::<P, _>(
        &mut dev,
        "cpu-coloring-liveness",
        caps,
        slots,
        decode,
        deadlock,
        json!("cpu"),
    )
}

/// `gen-cpu-bfs --liveness-engine cross`: the CPU pass and the coloring pass, which must agree
/// on how the run ends, the property, the check and the counts; prints the CPU pass's result
/// with the coloring pass's beside it
pub fn cross<P: Spec>(
    inline: bool,
    threads: usize,
    slots: u64,
    caps: &LiveCaps,
    decode: bool,
    deadlock: bool,
    live: &crate::liveness::LiveSpill,
) -> Result<Value> {
    // the coloring pass refuses a SYMMETRY with temporal PROPERTIES, so the mode is moot
    let a = crate::liveness::run::<P>(inline, threads, decode, deadlock, live, Default::default());
    let b = cpu::<P>(inline, threads, slots, caps, false, deadlock);
    const SAME: [&str; 8] = [
        "status",
        "kind",
        "property",
        "check",
        "distinct",
        "generated_all",
        "generated_in_model",
        "depth",
    ];
    match (a, b) {
        (Ok(mut a), Ok(b)) => {
            for f in SAME {
                if a.get(f) != b.get(f) {
                    bail!(
                        "checker error: liveness cross-check: {f} is {} on the CPU pass but {} on the coloring pass",
                        a.get(f).unwrap_or(&Value::Null),
                        b.get(f).unwrap_or(&Value::Null)
                    );
                }
            }
            a["cross"] = json!({"agree": true, "coloring": {"lasso": b.get("lasso"), "liveness": b["extra"]["liveness"], "seconds": b["seconds"]}});
            Ok(a)
        }
        (Err(a), Err(b)) => {
            if a.to_string() != b.to_string() {
                bail!(
                    "checker error: liveness cross-check: the CPU pass stopped with \"{a}\" but the coloring pass with \"{b}\""
                );
            }
            Err(a)
        }
        (Ok(a), Err(b)) => bail!(
            "checker error: liveness cross-check: the CPU pass ended {} but the coloring pass stopped with \"{b}\"",
            a["status"]
        ),
        (Err(a), Ok(b)) => bail!(
            "checker error: liveness cross-check: the CPU pass stopped with \"{a}\" but the coloring pass ended {}",
            b["status"]
        ),
    }
}

// ---------------------------------------------------------------- the GPU

/// The steps as kernels on GPU 0 (`gen-gpu-bfs --liveness-engine coloring`)
#[cfg(feature = "gpu")]
pub mod gpu {
    use std::collections::HashMap;
    use std::sync::Arc;

    use cudarc::driver::{
        CudaContext, CudaFunction, CudaSlice, CudaStream, DevicePtr, PushKernelArg,
    };
    use cudarc::nvrtc::Ptx;

    use super::*;
    use crate::generated::gpu::cfg;

    /// A device buffer's address, which the descriptor carries
    fn addr<T>(b: &CudaSlice<T>, stream: &Arc<CudaStream>) -> u64 {
        let (p, _sync) = b.device_ptr(stream);
        p
    }

    /// A device buffer's length; `buf_len` with room for one element when empty
    fn len<T>(n: u64, words: u64, what: &str) -> Result<usize> {
        Ok(buf_len::<T>(n, words, what)?.max(1))
    }

    /// What the host keeps of the recorded graph once it checks a lasso
    #[derive(Default)]
    struct HostGraph {
        src: Vec<u32>,
        dst: Vec<u32>,
        sbits: Vec<u64>,
        ebits: Vec<u64>,
        init: Vec<u32>,
    }

    /// The steps on the GPU, over device buffers
    pub struct GpuDev<P: Spec> {
        stream: Arc<CudaStream>,
        kernels: HashMap<&'static str, CudaFunction>,
        lseed: CudaFunction,
        lexpand: CudaFunction,
        table: CudaSlice<u64>,
        ids: CudaSlice<u32>,
        states: CudaSlice<u64>,
        sbits: CudaSlice<u64>,
        src: CudaSlice<u32>,
        dref: CudaSlice<u64>,
        dst: Option<CudaSlice<u32>>,
        ebits: CudaSlice<u64>,
        init: CudaSlice<u32>,
        init_states: CudaSlice<u64>,
        ctl: CudaSlice<u64>,
        fair: CudaSlice<u32>,
        tab: Vec<CudaSlice<u32>>,
        tacc: Option<CudaSlice<u64>>,
        cells: Vec<CudaSlice<u32>>,
        flags: Option<CudaSlice<u64>>,
        desc: CudaSlice<u64>,
        d: Desc,
        host: Option<HostGraph>,
        launches: u64,
        _p: PhantomData<P>,
    }

    impl<P: Spec> GpuDev<P> {
        pub fn new(ctx: &Arc<CudaContext>, ptx: Ptx, slots: u64, caps: &LiveCaps) -> Result<Self> {
            check_slots(slots)?;
            let stream = ctx.default_stream();
            let module = ctx.load_module(ptx)?;
            let mut kernels = HashMap::new();
            for s in STEPS {
                kernels.insert(s.kernel(), module.load_function(s.kernel())?);
            }
            let lseed = module.load_function(&format!("{}_lseed", P::meta().name))?;
            let lexpand = module.load_function(&format!("{}_lexpand", P::meta().name))?;
            let (sw, ew) = (
                words(P::meta().live.state_atoms) as u64,
                words(P::meta().live.step_atoms) as u64,
            );
            let init = P::init();
            let init_words: Vec<u64> = init
                .iter()
                .flat_map(|s| s.as_ref().iter().copied())
                .collect();
            let mut init_states = stream.alloc_zeros::<u64>(init_words.len().max(1))?;
            if !init_words.is_empty() {
                stream.memcpy_htod(&init_words, &mut init_states.slice_mut(0..init_words.len()))?;
            }
            let mut ctl = vec![0u64; ctl::LEN];
            for i in ctl::MINS {
                ctl[i] = ctl::NONE;
            }
            let fair: Vec<u32> = P::meta().live.fair
                .iter()
                .flat_map(|&(s, e, a)| [s as u32, e, a])
                .collect();
            let mut dev = GpuDev {
                table: stream.alloc_zeros::<u64>(len::<u64>(slots, 1, "--slots")?)?,
                ids: stream.alloc_zeros::<u32>(len::<u32>(slots, 1, "--slots")?)?,
                states: stream.alloc_zeros::<u64>(len::<u64>(
                    caps.live_states,
                    P::W as u64,
                    "--live-states",
                )?)?,
                sbits: stream.alloc_zeros::<u64>(len::<u64>(
                    caps.live_states,
                    sw,
                    "--live-states",
                )?)?,
                src: stream.alloc_zeros::<u32>(len::<u32>(caps.live_edges, 1, "--live-edges")?)?,
                dref: stream.alloc_zeros::<u64>(len::<u64>(caps.live_edges, 1, "--live-edges")?)?,
                dst: None,
                ebits: stream.alloc_zeros::<u64>(len::<u64>(
                    caps.live_edges,
                    ew,
                    "--live-edges",
                )?)?,
                init: stream.alloc_zeros::<u32>(init.len().max(1))?,
                init_states,
                ctl: stream.clone_htod(&ctl)?,
                fair: stream.clone_htod(if fair.is_empty() {
                    &[0u32][..]
                } else {
                    &fair[..]
                })?,
                tab: Vec::new(),
                tacc: None,
                cells: Vec::new(),
                flags: None,
                desc: stream.alloc_zeros::<u64>(size_of::<Desc>() / 8)?,
                d: Desc {
                    cap: slots,
                    cap_states: caps.live_states,
                    w: P::W as u64,
                    sw,
                    ew,
                    cap_edges: caps.live_edges,
                    n_fair: P::meta().live.fair.len() as u64,
                    ..Desc::default()
                },
                host: None,
                launches: 0,
                stream,
                kernels,
                lseed,
                lexpand,
                _p: PhantomData,
            };
            dev.point()?;
            Ok(dev)
        }

        /// Points the descriptor at the buffers and uploads it
        fn point(&mut self) -> Result<()> {
            let s = &self.stream;
            let d = &mut self.d;
            d.table = addr(&self.table, s);
            d.ids = addr(&self.ids, s);
            d.states = addr(&self.states, s);
            d.sbits = addr(&self.sbits, s);
            d.src = addr(&self.src, s);
            d.dref = addr(&self.dref, s);
            d.dst = self.dst.as_ref().map_or(0, |b| addr(b, s));
            d.ebits = addr(&self.ebits, s);
            d.init = addr(&self.init, s);
            d.ctl = addr(&self.ctl, s);
            d.fair = addr(&self.fair, s);
            if let [tinit, tlo, tlits, tso, tsucc] = &self.tab[..] {
                d.tinit = addr(tinit, s);
                d.tlo = addr(tlo, s);
                d.tlits = addr(tlits, s);
                d.tso = addr(tso, s);
                d.tsucc = addr(tsucc, s);
            }
            d.tacc = self.tacc.as_ref().map_or(0, |b| addr(b, s));
            if let [dist, pr, lab, col, mark, comp] = &self.cells[..] {
                d.dist = addr(dist, s);
                d.par = addr(pr, s);
                d.lab = addr(lab, s);
                d.col = addr(col, s);
                d.mark = addr(mark, s);
                d.comp = addr(comp, s);
            }
            d.flags = self.flags.as_ref().map_or(0, |b| addr(b, s));
            // SAFETY: Desc is repr(C) and all u64 fields
            let words = unsafe {
                std::slice::from_raw_parts(d as *const Desc as *const u64, size_of::<Desc>() / 8)
            };
            self.stream.memcpy_htod(words, &mut self.desc)?;
            Ok(())
        }

        fn launch(&mut self, f: &CudaFunction, n: u64, a: u64, b: u64) -> Result<()> {
            let mut l = self.stream.launch_builder(f);
            l.arg(&self.desc).arg(&n).arg(&a).arg(&b);
            // SAFETY: every step and recording kernel takes (descriptor, threads, a, b), and
            // the descriptor points at this dev's buffers
            unsafe { l.launch(cfg(n)) }?;
            self.launches += 1;
            Ok(())
        }

        fn get<T: cudarc::driver::DeviceRepr + Default + Copy>(
            stream: &Arc<CudaStream>,
            b: &CudaSlice<T>,
            i: u64,
        ) -> Result<T> {
            let i = i as usize;
            Ok(stream.clone_dtoh(&b.slice(i..i + 1))?[0])
        }
    }

    /// Every step, for loading their kernels
    const STEPS: [Sweep; 17] = [
        Sweep::Resolve,
        Sweep::ReachInit,
        Sweep::ReachStep,
        Sweep::LabInit,
        Sweep::ColInit,
        Sweep::ColStep,
        Sweep::MarkInit,
        Sweep::MarkStep,
        Sweep::Settle,
        Sweep::FlagsClear,
        Sweep::FlagsCell,
        Sweep::FlagsEdge,
        Sweep::Verdict,
        Sweep::Prune,
        Sweep::Start,
        Sweep::SeekInit,
        Sweep::SeekStep,
    ];

    impl<P: Spec> Dev for GpuDev<P> {
        fn seed(&mut self) -> Result<()> {
            let f = self.lseed.clone();
            let a = addr(&self.init_states, &self.stream);
            self.launch(&f, P::init().len() as u64, a, 0)
        }

        fn expand(&mut self, lo: u64, hi: u64) -> Result<()> {
            let f = self.lexpand.clone();
            self.launch(&f, hi - lo, lo, 0)
        }

        fn resolve(&mut self, n_states: u64, n_edges: u64, n_init: u64) -> Result<()> {
            self.dst = Some(
                self.stream
                    .alloc_zeros::<u32>(len::<u32>(n_edges, 1, "edges")?)?,
            );
            self.d.n_states = n_states;
            self.d.n_edges = n_edges;
            self.d.n_init = n_init;
            self.point()?;
            self.run(Sweep::Resolve, n_edges, 0, 0)?;
            // the slot references are spent; their memory goes to the product
            self.dref = self.stream.alloc_zeros::<u64>(1)?;
            self.point()
        }

        fn product(&mut self, t: &Tableau) -> Result<()> {
            let cells = self.d.n_states * t.k;
            let fw = Flags::words(t.n_acc, P::meta().live.fair.len() as u64);
            // the last check's arrays go before this one's are made
            self.cells.clear();
            self.flags = None;
            for _ in 0..6 {
                self.cells.push(
                    self.stream
                        .alloc_zeros::<u32>(len::<u32>(cells, 1, "product")?)?,
                );
            }
            self.flags = Some(self.stream.alloc_zeros::<u64>(len::<u64>(
                cells,
                fw,
                "product flags",
            )?)?);
            let up = |v: &[u32]| {
                self.stream
                    .clone_htod(if v.is_empty() { &[0u32][..] } else { v })
            };
            self.tab = vec![
                up(&t.init)?,
                up(&t.lo)?,
                up(&t.lits)?,
                up(&t.so)?,
                up(&t.succ)?,
            ];
            self.tacc = Some(self.stream.clone_htod(&t.acc)?);
            self.d.k = t.k;
            self.d.accw = t.accw;
            self.d.n_acc = t.n_acc;
            self.d.fw = fw;
            self.point()
        }

        fn run(&mut self, step: Sweep, n: u64, a: u64, b: u64) -> Result<()> {
            let f = self.kernels[step.kernel()].clone();
            self.launch(&f, n, a, b)
        }

        fn ctl(&mut self) -> Result<Vec<u64>> {
            Ok(self.stream.clone_dtoh(&self.ctl)?)
        }

        fn set_ctl(&mut self, i: usize, v: u64) -> Result<()> {
            self.stream
                .memcpy_htod(&[v], &mut self.ctl.slice_mut(i..i + 1))?;
            Ok(())
        }

        fn par(&mut self, v: u64) -> Result<u32> {
            Self::get(&self.stream, &self.cells[1], v)
        }

        fn col(&mut self, v: u64) -> Result<u32> {
            Self::get(&self.stream, &self.cells[3], v)
        }

        fn flags(&mut self, i: u64) -> Result<u64> {
            Self::get(
                &self.stream,
                self.flags.as_ref().expect("a product is set up"),
                i,
            )
        }

        fn graph(&mut self) -> Result<GraphView<'_>> {
            let (n, m, ni) = (
                self.d.n_states as usize,
                self.d.n_edges as usize,
                self.d.n_init as usize,
            );
            let (sw, ew) = (self.d.sw as usize, self.d.ew as usize);
            if self.host.is_none() {
                let s = &self.stream;
                let dst = self.dst.as_ref().expect("the recording is resolved");
                self.host = Some(HostGraph {
                    src: s.clone_dtoh(&self.src.slice(0..m))?,
                    dst: s.clone_dtoh(&dst.slice(0..m))?,
                    sbits: s.clone_dtoh(&self.sbits.slice(0..n * sw))?,
                    ebits: s.clone_dtoh(&self.ebits.slice(0..m * ew))?,
                    init: s.clone_dtoh(&self.init.slice(0..ni))?,
                });
            }
            let h = self.host.as_ref().expect("just set");
            Ok(GraphView {
                src: &h.src,
                dst: &h.dst,
                sbits: &h.sbits,
                ebits: &h.ebits,
                init: &h.init,
                sw,
                ew,
            })
        }

        fn launches(&self) -> u64 {
            self.launches
        }

        fn pruned_checks(&self) -> PrunedChecks {
            PrunedChecks::GPU
        }
    }

    /// `gen-gpu-bfs --liveness-engine coloring`; `generated::gpu_liveness` has refused the
    /// arguments it cannot run
    pub fn run<P: Spec>(ptx: Ptx, slots: u64, caps: &LiveCaps, decode: bool, deadlock: bool) -> Result<Value> {
        let t_setup = Instant::now();
        let ctx = CudaContext::new(0)?;
        let mut dev = GpuDev::<P>::new(&ctx, ptx, slots, caps)?;
        dev.stream.synchronize()?;
        let setup_s = t_setup.elapsed().as_secs_f64();
        let mut out = super::run::<P, _>(
            &mut dev,
            "gpu-coloring-liveness",
            caps,
            slots,
            decode,
            deadlock,
            json!(ctx.name()?),
        )?;
        out["extra"]["setup_s"] = json!(setup_s);
        Ok(out)
    }
}

#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use super::*;
    use crate::generated::{
        live_action_order, live_counter, live_counter_action, live_counter_init, live_init_prune_div,
        live_pure_order, live_unfair, live_ewd998_atd, live_review_enabled, live_review_mixed, live_strong,
        live_fair_walk, live_safety_order, live_safety_order_dead, live_source_atom, live_square_order,
        live_strong_only, live_term, live_eachdone, live_weak, pruned_seq_guard_elem,
        pruned_seq_guard_fold, pruned_seq_guard_fork, pruned_seq_prop, init_prop_error,
        init_prop_error_pruned,
    };
    use crate::init_order::{Cutoff, PropertyError};

    const CAPS: LiveCaps = LiveCaps {
        live_states: 1 << 16,
        live_edges: 1 << 20,
    };

    /// The coloring pass stops inside Init on P's division by zero at x = 1 with what TLC
    /// (2026.12.01, -workers 1) counted there: 2 generated and 2 distinct when x = 1 is kept,
    /// 2 generated and 1 distinct when the CONSTRAINT prunes it
    #[test]
    fn an_initial_predicate_error_keeps_init_cutoff() {
        fn stop<P: Spec>() -> (&'static str, Cutoff) {
            let e = cpu::<P>(false, 1, 1 << 16, &CAPS, false, P::meta().check_deadlock).unwrap_err();
            let p = e.downcast_ref::<PropertyError>().unwrap_or_else(|| panic!("an initial predicate's error: {e}"));
            (p.atom, p.cutoff)
        }
        assert_eq!(stop::<init_prop_error::Params>(), ("P: initial predicate", Cutoff { generated: 2, distinct: 2 }));
        assert_eq!(stop::<init_prop_error_pruned::Params>(), ("P: initial predicate", Cutoff { generated: 2, distinct: 1 }));
    }

    /// Runs both passes through `cross` and returns the agreed status, property and counts
    fn agree<P: Spec>(threads: usize) -> (String, Option<String>, u64, u64) {
        let v = cross::<P>(false, threads, 1 << 16, &CAPS, false, P::meta().check_deadlock, &crate::liveness::LiveSpill::auto(None).unwrap()).unwrap();
        assert_eq!(v["cross"]["agree"], json!(true));
        let s = |k: &str| v[k].as_str().map(str::to_string);
        (
            s("status").unwrap(),
            s("property"),
            v["distinct"].as_u64().unwrap(),
            v["generated_all"].as_u64().unwrap(),
        )
    }

    fn ok(distinct: u64, generated: u64) -> (String, Option<String>, u64, u64) {
        ("ok".into(), None, distinct, generated)
    }

    fn failed(
        status: &str,
        prop: &str,
        distinct: u64,
        generated: u64,
    ) -> (String, Option<String>, u64, u64) {
        (status.into(), Some(prop.into()), distinct, generated)
    }

    #[test]
    fn passes_agree_on_fixtures() {
        assert_eq!(agree::<live_counter::Params>(1), ok(4, 5));
        assert_eq!(
            agree::<live_unfair::Params>(1),
            failed("liveness_violated", "ReachesN", 4, 5)
        );
        assert_eq!(
            agree::<live_counter_action::Params>(1),
            failed("property_violated", "OnlyInc", 4, 5)
        );
        assert_eq!(
            agree::<live_counter_init::Params>(1),
            failed("property_violated", "StartsHigh", 1, 1)
        );
        // coloring renders the initial-property counterexample trace when decode is enabled
        let v = cpu::<live_counter_init::Params>(
            false,
            1,
            1 << 16,
            &CAPS,
            true,
            live_counter_init::Params::meta().check_deadlock,
        )
        .unwrap();
        assert_eq!(v["status"], json!("property_violated"));
        assert_eq!(v["kind"], json!("initial"));
        assert_eq!(v["property"], json!("StartsHigh"));
        assert_eq!(v["trace"][0]["action"], json!("Initial predicate"));
        assert_eq!(v["trace"][0]["vars"]["x"], json!(0));
        // strong fairness holds only once the toggling cycle is pruned
        assert_eq!(agree::<live_strong::Params>(1), ok(3, 4));
        assert_eq!(
            agree::<live_weak::Params>(1),
            failed("liveness_violated", "EventuallyHit", 3, 4)
        );
        assert_eq!(agree::<live_term::Params>(1), ok(7, 10));
        assert_eq!(
            agree::<live_eachdone::Params>(1),
            failed("liveness_violated", "EachDone", 7, 10)
        );
        assert_eq!(agree::<live_review_enabled::Params>(1), ok(2, 3));
        // TLC stops at the first step, which breaks NoStep, and counts the states up to it
        assert_eq!(
            agree::<live_review_mixed::Params>(1),
            failed("property_violated", "NoStep", 2, 2)
        );
        assert_eq!(
            agree::<live_strong_only::Params>(1),
            failed("liveness_violated", "EventuallyHit", 3, 4)
        );
        // GoOne's step breaks Second before GoTwo's breaks First, and TLC reports Second
        // with the states up to that step
        assert_eq!(
            agree::<live_action_order::Params>(1),
            failed("property_violated", "Second", 2, 2)
        );
        assert_eq!(
            firsts::<live_action_order::Params>(1, PrunedChecks::Checked, true),
            Firsts {
                action: Some((1, true)),
                gen_all: 1,
                gen_in: 1,
                distinct: 1,
                stop_new: true,
                ..Firsts::default()
            }
        );
        // First's step breaks Prop before Bad's divides by zero, so TLC never reaches the
        // error, and counts only the states up to the step
        assert_eq!(
            agree::<live_pure_order::Params>(1),
            failed("property_violated", "Prop", 2, 2)
        );
        assert_eq!(
            firsts::<live_pure_order::Params>(1, PrunedChecks::Checked, true),
            Firsts {
                action: Some((0, true)),
                gen_all: 1,
                gen_in: 1,
                distinct: 1,
                stop_new: true,
                ..Firsts::default()
            }
        );
    }

    #[test]
    fn passes_stop_at_the_first_safety_failure_they_meet() {
        // x = 0's successor x = 1 fails Second before x = 2 fails First, which the cfg lists
        // first, and in the Dead cfg x = 0's successor x = 2 fails Check before the initial
        // x = 1 deadlocks; TLC stops on Second and on Check
        let stop = |r: Result<Value>| r.unwrap_err().to_string();
        let live = || crate::liveness::LiveSpill::auto(None).unwrap();
        assert_eq!(
            stop(cross::<live_safety_order::Params>(false, 1, 1 << 16, &CAPS, false, true, &live())),
            "checker error: invariant violated: Second"
        );
        // Second is the cfg's second invariant, code 2, met at the level's first successor
        assert_eq!(
            firsts::<live_safety_order::Params>(1, PrunedChecks::Checked, true),
            Firsts {
                stopped: Some(SafetyStop::Invariant(2)),
                gen_all: 1,
                gen_in: 1,
                distinct: 1,
                stop_new: true,
                ..Firsts::default()
            }
        );
        assert_eq!(
            stop(cross::<live_safety_order_dead::Params>(false, 1, 1 << 16, &CAPS, false, true, &live())),
            "checker error: invariant violated: Check"
        );
        // each atom below divides by zero, an error the Integers module raises, which the pass
        // reports as the atom that raised it
        let raised = |r: Result<Value>| {
            let v = r.unwrap();
            assert_eq!((&v["status"], &v["kind"], &v["raised"]), (&json!("property_error"), &json!("atom"), &json!("module")), "{v}");
            v["property"].as_str().unwrap().to_string()
        };
        // ENABLED A walks past x' = 0, which leaves x unchanged, to the branch that divides by
        // zero, so both passes stop with TLC's error evaluating the fairness condition
        assert_eq!(raised(cross::<live_fair_walk::Params>(false, 1, 1 << 16, &CAPS, false, false, &live())), "fairness 0 (WF): ENABLED <<A>>_v");
        // [A]_y evaluates A before it compares y, so x = 1's stutter divides by zero in A
        assert_eq!(raised(cross::<live_square_order::Params>(false, 1, 1 << 16, &CAPS, false, true, &live())), "Square: [A]_v");
        // []<>P's atom divides by zero on x = 2 as it is expanded, a level after it is found
        assert_eq!(raised(cross::<live_source_atom::Params>(false, 1, 1 << 16, &CAPS, false, true, &live())), "Goal: state predicate 0");
        // P's atom divides by zero on the kept initial x = 0, then TLC's second pass over Init
        // meets the pruned x = 1 failing Inv, which TLC prints after the atom's error
        let v = cross::<live_init_prune_div::Params>(false, 1, 1 << 16, &CAPS, false, true, &live()).unwrap();
        assert_eq!(
            (&v["status"], &v["atom"], &v["kind"], &v["property"]),
            (&json!("init_atom_error"), &json!("P: state predicate 0"), &json!("invariant"), &json!("Inv")),
            "{v}"
        );
    }

    #[test]
    fn pruned_steps_fail_as_in_the_tarjan_pass() {
        // TLC checks [A]_v on the step CONSTRAINT prunes, where Append passes the sequence
        // cap, so both passes must stop there as an overflow a wider cap may hold rather than
        // pass
        let runs = [
            ("Prop", cross::<pruned_seq_prop::Params>(false, 1, 1 << 16, &CAPS, false, true, &crate::liveness::LiveSpill::auto(None).unwrap())),
            ("PropFold", cross::<pruned_seq_guard_fold::Params>(false, 1, 1 << 16, &CAPS, false, true, &crate::liveness::LiveSpill::auto(None).unwrap())),
            ("PropFork", cross::<pruned_seq_guard_fork::Params>(false, 1, 1 << 16, &CAPS, false, true, &crate::liveness::LiveSpill::auto(None).unwrap())),
            ("PropElem", cross::<pruned_seq_guard_elem::Params>(false, 1, 1 << 16, &CAPS, false, true, &crate::liveness::LiveSpill::auto(None).unwrap())),
        ];
        for (prop, r) in runs {
            assert_eq!(
                r.unwrap_err().to_string(),
                format!("checker error: encoding overflow in liveness atom {prop}: [A]_v")
            );
        }
    }

    #[test]
    fn pruned_steps_replay_as_the_recording_checked_them() {
        // Prop errs on the step Bound prunes; a replay of a recording that skipped pruned
        // steps must not name it, or it would report a failure the recording never saw
        type P = pruned_seq_prop::Params;
        let (depth, action) = (1..=16)
            .find_map(|d| firsts::<P>(d, PrunedChecks::Checked, true).action.map(|a| (d, a)))
            .expect("the pruned step fails within 16 levels");
        assert_eq!(action, (0, false));
        assert_eq!(firsts::<P>(depth, PrunedChecks::Unchecked, true).action, None);
    }

    #[test]
    fn gpu_coloring_refuses_pruned_checks_the_kernels_skip() {
        use crate::generated::{GenArgs, GpuLiveness, TraceArgs, WithModel};
        let args = GenArgs {
            model: None,
            lib: None,
            inline: false,
            skip_liveness: false,
            no_deadlock: false,
            installed: false,
            liveness_engine: LiveEngine::Coloring,
            symmetry_liveness: Default::default(),
            live_caps: LiveCaps::DEFAULT,
            trace: TraceArgs { trace: false, no_trace: false, trace_limit: 1 << 20, max_set_size: crate::generated::TLC_MAX_SET_SIZE },
        };
        let gpu = |checks| GpuLiveness { args: &args, compact: None, slots: 1 << 16, checks };
        let e = gpu(PrunedChecks::Unchecked)
            .run::<pruned_seq_prop::Params>()
            .unwrap_err()
            .to_string();
        assert_eq!(
            e,
            "pruned_seq_prop's CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks, which these kernels skip (built without --cfg warpspec_gpu_pruned_checks); run gen-cpu-bfs, or pass --skip-liveness"
        );
        assert!(gpu(PrunedChecks::Checked).run::<pruned_seq_prop::Params>().unwrap());
        // a model with no pruned checks loses nothing to kernels that skip them
        assert!(!live_counter::Params::meta().pruned_checks);
        assert!(gpu(PrunedChecks::Unchecked).run::<live_counter::Params>().unwrap());
    }

    #[test]
    fn strong_fairness_keeps_the_pruned_states() {
        // without Toggle's fairness x may stay 0, where Hit is never enabled: pruning the
        // states that enable Hit must leave x = 0's stuttering loop to be found
        type P = live_strong_only::Params;
        let (mut dev, t, l) = lasso_of::<P>();
        validate(&dev.graph().unwrap(), &t, P::meta().live.fair, &l).unwrap();
        let (stem, cycle) = l.states();
        assert_eq!(stem, vec![0]);
        assert!(
            !cycle.is_empty() && cycle.iter().all(|&s| s == 0),
            "{cycle:?}"
        );
    }

    #[test]
    fn passes_agree_on_threads() {
        // 4097 states, so the steps run on several workers
        assert_eq!(agree::<live_ewd998_atd::Params>(4), ok(4097, 53271));
    }

    #[test]
    fn sizes_that_overrun_are_refused() {
        type P = live_counter::Params;
        let e = CpuDev::<P>::new(1, false, 0, &CAPS)
            .err()
            .unwrap()
            .to_string();
        assert!(e.contains("--slots must be at least 1"), "{e}");
        // 2^62 + 1 edges of 4 bytes wrap a 64-bit byte count to 4
        let wide = LiveCaps {
            live_states: 1 << 16,
            live_edges: (1 << 62) + 1,
        };
        let e = CpuDev::<P>::new(1, false, 1 << 16, &wide)
            .err()
            .unwrap()
            .to_string();
        assert!(
            e.contains("--live-edges: 4611686018427387905 entries of 1 words do not fit"),
            "{e}"
        );
        // 2^60 edges of 4 bytes fit a byte count, but no system holds 4 EiB: an error, not an
        // abort
        let huge = LiveCaps {
            live_states: 1 << 16,
            live_edges: 1 << 60,
        };
        let e = CpuDev::<P>::new(1, false, 1 << 16, &huge)
            .err()
            .unwrap()
            .to_string();
        assert!(
            e.contains("--live-edges: 1152921504606846976 entries of 1 words need 4611686018427387904 bytes, which the system refused"),
            "{e}"
        );
        assert_eq!(buf_len::<u32>(1 << 60, 1, "x").unwrap(), 1 << 60);
        assert!(buf_len::<u32>(1 << 62, 1, "x").is_err());
        assert!(buf_len::<u64>(1 << 32, 1 << 32, "x").is_err());
    }

    /// The coloring pass's lasso for check 0 of a model it finds violated, with the dev
    /// that holds the graph
    fn lasso_of<P: Spec>() -> (CpuDev<P>, Tableau, Lasso) {
        let mut dev = CpuDev::<P>::new(1, false, 1 << 16, &CAPS).unwrap();
        let v = run::<P, _>(&mut dev, "test", &CAPS, 1 << 16, false, true, json!("cpu")).unwrap();
        assert_eq!(v["status"], json!("liveness_violated"));
        let t = Tableau::of(&P::meta().live.checks[0]);
        let (n, m, ni) = (dev.d.n_states, dev.d.n_edges, dev.d.n_init);
        let (l, _) = check_one(&mut dev, &t, P::meta().live.fair, n, m, ni).unwrap();
        (dev, t, l.unwrap())
    }

    #[test]
    fn lasso_is_checked() {
        type P = live_weak::Params;
        let (mut dev, t, l) = lasso_of::<P>();
        let g = dev.graph().unwrap();
        validate(&g, &t, P::meta().live.fair, &l).unwrap();
        // x toggles under weak fairness of Hit, which x = 0 disables; the same cycle starves
        // Hit under strong fairness
        assert_eq!(P::meta().live.fair, &[(false, 1, 0), (false, 2, 1)]);
        let strong = [(false, 1, 0), (true, 2, 1)];
        let e = validate(&g, &t, &strong, &l).unwrap_err().to_string();
        assert!(e.contains("unfair to constraint 1 (SF)"), "{e}");

        // a step that skips a state is no edge
        let mut skip = l.clone();
        let far = (dev_states(&g) as u64 + 5) * t.k;
        skip.cycle.insert(1, far);
        let e = validate(&g, &t, P::meta().live.fair, &skip)
            .unwrap_err()
            .to_string();
        assert!(e.contains("past the 3 recorded"), "{e}");
        let mut skip = l.clone();
        // one worker numbers the states x = 0, then x = 1, then x = 1 /\ hit, which steps
        // only to itself and so never back to the initial state
        let init_cell = l.stem[0];
        skip.cycle.insert(1, init_cell);
        skip.cycle.insert(1, init_cell + 2 * t.k);
        let e = validate(&g, &t, P::meta().live.fair, &skip)
            .unwrap_err()
            .to_string();
        assert!(e.contains("no product edge"), "{e}");

        let mut open = l.clone();
        open.cycle.pop();
        assert!(validate(&g, &t, P::meta().live.fair, &open).is_err());
    }

    fn dev_states(g: &GraphView) -> usize {
        g.sbits.len() / g.sw
    }
}
