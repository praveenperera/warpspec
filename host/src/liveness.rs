//! The liveness pass for generated models whose PROPERTIES go beyond `[]P`: a breadth-first
//! search that counts, checks and fails exactly as `generated::cpu_bfs` does while it records
//! the state graph, then a search of each liveness check's product with its tableau for a
//! fair accepting cycle
//!
//! The graph has a node per distinct state and an edge per distinct step, including the
//! stuttering step `s -> s` every state has under `[][Next]_vars`. Successors the CONSTRAINT
//! or ACTION_CONSTRAINT prunes are not in it, as they are not in TLC's. Property conjuncts that
//! are state predicates are checked on the initial states and `[][A]_v` conjuncts on every
//! step Next generates, both during the search, as TLC checks them
//!
//! A check holds when no strongly connected subgraph of the product is reachable, has a cycle,
//! meets every acceptance set of the tableau and is fair. `WF_v(A)` holds on a subgraph that
//! has an `<<A>>_v` step or a state where `ENABLED <<A>>_v` is false. `SF_v(A)` holds on one
//! that has an `<<A>>_v` step or no state where `ENABLED <<A>>_v` is true; otherwise its states
//! where it is enabled are removed and what remains is searched again, until nothing changes

use std::collections::HashMap;
use std::collections::VecDeque;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Result, bail};
use serde_json::{Value, json};

use crate::generated::{GenSink, Spec, check, first_failure, summary};
use crate::trace::{Lasso, render_lasso};
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Totals};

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

type FpMap = HashMap<u64, u32, BuildHasherDefault<FpHasher>>;

/// The explored state graph: states by dense id in BFS order, each state's atom bits, and per
/// state a run of distinct successors with each step's atom bits
struct Graph<St> {
    states: Vec<St>,
    /// `sw` words of state atom bits per state
    sbits: Vec<u64>,
    /// state i's successors are `dst[off[i]..off[i + 1]]`
    off: Vec<usize>,
    dst: Vec<u32>,
    /// `ew` words of step atom bits per edge
    ebits: Vec<u64>,
    init: Vec<u32>,
    sw: usize,
    ew: usize,
}

impl<St> Graph<St> {
    /// Bytes the graph holds, with `index` mapping its fingerprints
    fn bytes(&self, index: &FpMap) -> usize {
        self.states.capacity() * size_of::<St>()
            + (self.sbits.capacity() + self.ebits.capacity()) * 8
            + self.off.capacity() * size_of::<usize>()
            + self.dst.capacity() * 4
            + index.capacity() * 16
    }

    fn state_bit(&self, s: u32, atom: u32) -> bool {
        self.sbits[s as usize * self.sw + atom as usize / 64] >> (atom % 64) & 1 != 0
    }

    fn step_bit(&self, e: usize, atom: u32) -> bool {
        self.ebits[e * self.ew + atom as usize / 64] >> (atom % 64) & 1 != 0
    }

    /// Whether literal `l` (`atom << 2 | step << 1 | positive`) holds at state `s`, or on edge
    /// `e` for a step literal
    fn lit(&self, l: u32, s: u32, e: usize) -> bool {
        let atom = l >> 2;
        let v = if l & 2 != 0 {
            self.step_bit(e, atom)
        } else {
            self.state_bit(s, atom)
        };
        v == (l & 1 != 0)
    }
}

/// What one expansion worker produced: per expanded state its successors, each with its
/// fingerprint, the new state when the map did not hold it yet, and its step atom bits
impl<St> Expansion<St> {
    fn bytes(&self) -> usize {
        self.runs.capacity() * size_of::<(u32, usize, usize)>()
            + (self.fps.capacity() + self.ebits.capacity()) * 8
            + self.fresh_ix.capacity() * 4
            + self.fresh.capacity() * size_of::<St>()
    }
}

/// The most memory the recorded graph may take: three quarters of what the system had available
/// when the run began, so a graph too large for this machine stops the run with an error rather
/// than with the OOM killer, which may take other processes with it. None where the system
/// does not report its available memory
fn memory_budget() -> Option<usize> {
    usize::try_from(crate::memory::available()? / 4 * 3).ok()
}

/// Stops the run when the graph has outgrown `budget`
fn within(budget: Option<usize>, bytes: usize, states: usize) -> Result<()> {
    if let Some(b) = budget
        && bytes > b
    {
        bail!(
            "checker error: the liveness graph needs over {} MiB at {states} states, past the {} MiB budget (3/4 of available memory); run with --skip-liveness to check safety only",
            bytes >> 20,
            b >> 20
        );
    }
    Ok(())
}

struct Expansion<St> {
    /// (source id, first edge, edge count)
    runs: Vec<(u32, usize, usize)>,
    fps: Vec<u64>,
    /// index into `fresh`, or `u32::MAX` for a state the map already held
    fresh_ix: Vec<u32>,
    fresh: Vec<St>,
    ebits: Vec<u64>,
    gen_all: u64,
    gen_in: u64,
    err: u64,
    /// the first `[][A]_v` property a step violated or failed to evaluate
    action: Option<ActionFail>,
    /// a step atom whose evaluation raised an error (1-based)
    atom_err: u32,
}

/// How a step failed a PROPERTY's `[][A]_v` conjunct, by index into `LIVE_ACTION`
#[derive(Clone, Copy)]
pub(crate) enum ActionFail {
    Violated(usize),
    Error(usize),
}

/// What a node of the recorded graph stands for
#[derive(Clone, Copy)]
enum Nodes {
    /// One of the model's fingerprints: under SYMMETRY a whole orbit, as in TLC's graph
    Fingerprints,
    /// One state, told apart from the others of its orbit
    States,
}

impl Nodes {
    fn fp<P: Spec>(self, s: &P::St) -> u64 {
        match self {
            Nodes::Fingerprints => P::fingerprint(s),
            Nodes::States => state_fp(s.as_ref()),
        }
    }
}

/// Which checks a search makes
#[derive(Clone, Copy, PartialEq, Eq)]
enum Checks {
    /// The invariants, deadlock, the initial and `[][A]_v` properties and the temporal ones
    All,
    /// All but the temporal properties
    Safety,
    /// Only the temporal properties, once a search by orbits has found the rest hold. A
    /// search by states meets states the one by orbits does not, as TLC's does not, so an
    /// invariant or property that is not symmetric would fail there where TLC finds it holds
    Temporal,
}

/// A hash of a state's own words, which differs between the states of one orbit
fn state_fp(words: &[u64]) -> u64 {
    // splitmix64's finalizer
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

/// The first `[][A]_v` conjunct a step fails, given its step atom bits and the error code
/// `live_step` returned: the model evaluates the conjuncts first and in order, stopping at an
/// error, so the first conjunct that errs or is false is the one TLC reports
pub(crate) fn action_fail<P: Spec>(e: u32, bits: &[u64]) -> Option<ActionFail> {
    P::meta().live.action.iter().enumerate().find_map(|(k, &(_, a))| {
        if e == a + 1 {
            Some(ActionFail::Error(k))
        } else if bits[a as usize / 64] >> (a % 64) & 1 == 0 {
            Some(ActionFail::Violated(k))
        } else {
            None
        }
    })
}

/// The sink one expansion worker hands the model: it records each successor of `cur`
struct EdgeSink<'a, P: Spec> {
    nodes: Nodes,
    /// Whether the step atoms only `[][A]_v` conjuncts read are evaluated
    safety: bool,
    cur: P::St,
    known: &'a FpMap,
    out: &'a mut Expansion<P::St>,
    ew: usize,
}

impl<P: Spec> EdgeSink<'_, P> {
    /// Records the step to `t`; `real` for a transition Next generated, not the stuttering
    /// step every behavior may take
    fn push(&mut self, t: &P::St, real: bool) {
        let fp = self.nodes.fp::<P>(t);
        self.out.fps.push(fp);
        if self.known.contains_key(&fp) {
            self.out.fresh_ix.push(u32::MAX);
        } else {
            self.out.fresh_ix.push(self.out.fresh.len() as u32);
            self.out.fresh.push(*t);
        }
        let at = self.out.ebits.len();
        self.out.ebits.resize(at + self.ew, 0);
        let e = P::live_step(&self.cur, t, real && self.safety, &mut self.out.ebits[at..]);
        if e != 0 && self.out.atom_err == 0 {
            self.out.atom_err = e;
        }
        if real && self.out.action.is_none() {
            // the model evaluates the conjuncts first and in order, stopping at an error, so
            // the first conjunct that errs or fails is the one TLC reports
            self.out.action = action_fail::<P>(e, &self.out.ebits[at..]);
        }
    }
}

impl<P: Spec> GenSink<P::St> for EdgeSink<'_, P> {
    fn generated(&mut self) {
        self.out.gen_all += 1;
    }

    fn emit(&mut self, s: &P::St) {
        self.out.gen_in += 1;
        self.push(s, true);
    }

    fn overflow(&mut self) {
        self.out.err |= ERR_ENCODING;
    }
}

/// Runs `f` over `lo..hi` on `threads` workers, each with its own state from `init`, in
/// chunks; returns the workers' states with each chunk's results in id order
fn par_range<S: Send>(
    lo: usize,
    hi: usize,
    threads: usize,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize) + Sync,
) -> Vec<(usize, S)> {
    const CHUNK: usize = 256;
    let next = AtomicUsize::new(lo);
    // no more workers than chunks, so a small graph spawns few threads
    let workers = threads.clamp(1, hi.saturating_sub(lo).div_ceil(CHUNK).max(1));
    let mut out: Vec<(usize, S)> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                sc.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let a = next.fetch_add(CHUNK, Ordering::Relaxed);
                        if a >= hi {
                            break;
                        }

                        let mut st = init();
                        for i in a..(a + CHUNK).min(hi) {
                            f(&mut st, i);
                        }

                        done.push((a, st));
                    }

                    done
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().expect("worker panicked"))
            .collect()
    });
    out.sort_by_key(|(a, _)| *a);
    out
}

/// A violation of a property, as the run reports it
struct Violation {
    status: &'static str,
    kind: &'static str,
    property: &'static str,
    lasso: Option<(u64, u64)>,
}

impl Violation {
    fn json(&self) -> Value {
        let mut v = json!({"status": self.status, "kind": self.kind, "property": self.property});
        if let Some((stem, cycle)) = self.lasso {
            v["lasso"] = json!({"stem": stem, "cycle": cycle});
        }
        v
    }
}

pub(crate) fn atom_error<P: Spec>(base: usize, code: u32) -> Result<()> {
    if code != 0 {
        let name = P::meta().live.atom_names
            .get(base + code as usize - 1)
            .copied()
            .unwrap_or("?");
        bail!("checker error: error evaluating liveness atom {name}");
    }

    Ok(())
}

/// The liveness pass: the search with the graph recorded, then each check; one JSON object
/// whose `status` is `ok`, `property_violated` (an initial-state or `[][A]_v` conjunct) or
/// `liveness_violated`. With `decode`, a violated temporal property's lasso is printed to
/// stderr as TLC prints it and its decoded states go in the object's `counterexample`
pub fn run<P: Spec>(inline: bool, threads: usize, decode: bool, deadlock: bool) -> Result<Value> {
    run_counted::<P>(inline, threads, decode, deadlock, &mut Totals::default())
}

/// `run`, leaving in `tot` the counts of the search as far as it went, so the caller knows
/// the level it stopped after even when it failed
pub fn run_counted<P: Spec>(
    inline: bool,
    threads: usize,
    decode: bool,
    deadlock: bool,
    tot: &mut Totals,
) -> Result<Value> {
    let mut text = None;
    let out = search::<P>(inline, threads, decode.then_some(&mut text), deadlock, tot)?;
    if let Some(text) = text {
        eprint!("{text}");
    }

    Ok(out)
}

/// `run`, writing the lasso's text to `text` in place of printing it
fn search<P: Spec>(
    inline: bool,
    threads: usize,
    text: Option<&mut Option<String>>,
    deadlock: bool,
    tot: &mut Totals,
) -> Result<Value> {
    let m = P::meta();
    if !(m.symmetry && !m.live.checks.is_empty()) {
        return explore::<P>(Nodes::Fingerprints, Checks::All, inline, threads, text, deadlock, tot);
    }

    // under SYMMETRY a cycle of orbits need not be one of any behavior, and a fairness
    // condition can hold somewhere on it though no behavior through it meets it, so the
    // temporal properties are checked over every state. The counts, the safety checks and
    // the initial and `[][A]_v` properties are the reduced search's, as TLC's are, and so is
    // the level `tot` says the search stopped after
    let reduced = explore::<P>(Nodes::Fingerprints, Checks::Safety, inline, threads, None, deadlock, tot)?;
    if reduced["status"] != "ok" {
        return Ok(reduced);
    }

    let mut full = explore::<P>(Nodes::States, Checks::Temporal, inline, threads, text, deadlock, &mut Totals::default())?;
    for k in ["distinct", "generated_all", "generated_in_model", "depth", "widest_level"] {
        full[k] = reduced[k].clone();
    }
    let secs = reduced["seconds"].as_f64().unwrap_or(0.0) + full["seconds"].as_f64().unwrap_or(0.0);
    full["seconds"] = json!(secs);
    for (rate, k) in [("distinct_per_s", "distinct"), ("generated_per_s", "generated_all")] {
        full[rate] = json!(full[k].as_f64().unwrap_or(0.0) / secs);
    }
    full["extra"]["liveness"]["reduced_states"] = reduced["extra"]["liveness"]["states"].clone();
    Ok(full)
}

/// The search with the graph recorded, its nodes standing for `nodes`, making `checks`,
/// leaving its counts in `tot`
fn explore<P: Spec>(
    nodes: Nodes,
    checks: Checks,
    inline: bool,
    threads: usize,
    text: Option<&mut Option<String>>,
    deadlock: bool,
    tot: &mut Totals,
) -> Result<Value> {
    let start = Instant::now();
    let sw = P::meta().live.state_atoms.div_ceil(64).max(1);
    let ew = P::meta().live.step_atoms.div_ceil(64).max(1);
    let mut g = Graph::<P::St> {
        states: Vec::new(),
        sbits: Vec::new(),
        off: vec![0],
        dst: Vec::new(),
        ebits: Vec::new(),
        init: Vec::new(),
        sw,
        ew,
    };
    let mut index = FpMap::default();
    let budget = memory_budget();

    // Init, through the same steps as the safety driver's seed
    for s in P::init() {
        tot.gen_in += 1;
        let fp = nodes.fp::<P>(s);
        if let std::collections::hash_map::Entry::Vacant(v) = index.entry(fp) {
            v.insert(g.states.len() as u32);
            g.init.push(g.states.len() as u32);
            g.states.push(*s);
        }
    }

    tot.gen_all += P::meta().init_generated;
    let safety = checks != Checks::Temporal;
    let (err, inv, aerr) = admit::<P>(&mut g, 0, threads, safety)?;
    // an invariant's failure comes before an atom's, as TLC checks invariants first
    if safety {
        check::<P>(err, inv)?;
    }
    atom_error::<P>(0, aerr)?;
    tot.distinct = g.states.len() as u64;
    // TLC checks a property's state-predicate conjuncts on the initial states before it
    // explores any
    for &s in g.init.iter().filter(|_| safety) {
        if let Some(&(name, _)) = P::meta().live.init.iter().find(|&&(_, a)| !g.state_bit(s, a)) {
            let v = Violation {
                status: "property_violated",
                kind: "initial",
                property: name,
                lasso: None,
            };
            return Ok(report::<P>(tot, &g, start, v.json(), None));
        }
    }

    let mut lo = 0;
    while lo < g.states.len() {
        let hi = g.states.len();
        tot.depth += 1;
        tot.widest = tot.widest.max((hi - lo) as u64);
        let parts = {
            let states = &g.states;
            let known = &index;
            par_range(
                lo,
                hi,
                threads,
                || Expansion::<P::St> {
                    runs: Vec::new(),
                    fps: Vec::new(),
                    fresh_ix: Vec::new(),
                    fresh: Vec::new(),
                    ebits: Vec::new(),
                    gen_all: 0,
                    gen_in: 0,
                    err: 0,
                    action: None,
                    atom_err: 0,
                },
                |out, i| {
                    let s = states[i];
                    let first = out.fps.len();
                    let mut sink = EdgeSink::<P> {
                        nodes,
                        safety,
                        cur: s,
                        known,
                        out,
                        ew,
                    };
                    // the stuttering step, which every behavior may take
                    sink.push(&s, false);
                    if P::successors(&s, inline, &mut sink) == 0 && deadlock {
                        sink.out.err |= ERR_DEADLOCK;
                    }

                    let n = out.fps.len() - first;
                    out.runs.push((i as u32, first, n));
                },
            )
        };

        let level_bytes: usize = parts.iter().map(|(_, p)| p.bytes()).sum();
        within(budget, g.bytes(&index) + 2 * level_bytes, g.states.len())?;

        // successors get ids in the order a one-worker search would meet them
        let mut err = 0;
        let mut action = None;
        let mut atom_err = 0;
        for (_, p) in &parts {
            err |= p.err;
            tot.gen_all += p.gen_all;
            tot.gen_in += p.gen_in;
            action = action.or(p.action);
            if atom_err == 0 {
                atom_err = p.atom_err;
            }
        }

        let mut run: Vec<(u32, usize)> = Vec::new();
        for (_, p) in parts {
            for &(src, first, n) in &p.runs {
                debug_assert_eq!(src as usize + 1, g.off.len());
                run.clear();
                for e in first..first + n {
                    let fp = p.fps[e];
                    let id = match index.get(&fp) {
                        Some(&id) => id,
                        None => {
                            let ix = p.fresh_ix[e];
                            debug_assert_ne!(ix, u32::MAX);
                            let id = g.states.len() as u32;
                            g.states.push(p.fresh[ix as usize]);
                            index.insert(fp, id);
                            id
                        }
                    };
                    run.push((id, e));
                }

                // a step reached through several actions is one edge
                run.sort_unstable_by_key(|&(id, _)| id);
                run.dedup_by_key(|&mut (id, _)| id);
                for &(id, e) in run.iter() {
                    g.dst.push(id);
                    g.ebits.extend_from_slice(&p.ebits[e * ew..(e + 1) * ew]);
                }

                g.off.push(g.dst.len());
            }
        }

        let (ierr, inv, aerr) = admit::<P>(&mut g, hi, threads, safety)?;
        if safety {
            check::<P>(err | ierr, inv)?;
        } else {
            // an error generating a successor (an overflow, say) leaves the graph without a
            // step; the invariants' verdicts and deadlock are the search by orbits'
            check::<P>(err & !ERR_DEADLOCK, 0)?;
        }
        tot.distinct = g.states.len() as u64;
        // TLC checks a [][A]_v conjunct on each transition as it generates it, before it
        // evaluates any liveness predicate on the states reached
        match action.filter(|_| safety) {
            Some(ActionFail::Violated(k)) => {
                let v = Violation {
                    status: "property_violated",
                    kind: "action",
                    property: P::meta().live.action[k].0,
                    lasso: None,
                };
                return Ok(report::<P>(tot, &g, start, v.json(), None));
            }
            Some(ActionFail::Error(k)) => {
                atom_error::<P>(P::meta().live.state_atoms, P::meta().live.action[k].1 + 1)?;
            }
            None => {}
        }
        atom_error::<P>(P::meta().live.state_atoms, atom_err)?;
        atom_error::<P>(0, aerr)?;

        lo = hi;
    }

    // the last level's states have no successors yet; they had none to find
    debug_assert_eq!(g.off.len(), g.states.len() + 1);
    let search_s = start.elapsed().as_secs_f64();
    let t_live = Instant::now();
    let mut product_nodes = 0u64;
    let temporal = if checks == Checks::Safety { &[] } else { P::meta().live.checks };
    for (k, c) in temporal.iter().enumerate() {
        let r = check_one::<P>(&g, c)?;
        product_nodes = product_nodes.max(r.nodes as u64);
        if let Some((stem, cycle)) = r.lasso {
            let at = |ids: Vec<u32>| ids.into_iter().map(|i| g.states[i as usize]).collect();
            let lasso = Lasso::new(at(stem), at(cycle))?;
            let v = Violation {
                status: "liveness_violated",
                kind: "temporal",
                property: c.0,
                lasso: Some((lasso.stem_steps(), lasso.cycle_steps())),
            };
            let mut out = report::<P>(
                tot,
                &g,
                start,
                v.json(),
                Some((search_s, t_live.elapsed().as_secs_f64(), product_nodes)),
            );
            out["check"] = json!(k);
            if let Some(text) = text {
                // the counterexample goes to stderr as TLC prints it and into the JSON
                match render_lasso::<P>(c.0, &lasso) {
                    Ok(r) => {
                        *text = Some(r.text);
                        out["counterexample"] = r.json;
                    }
                    Err(e) => eprintln!("no counterexample trace: {e}"),
                }
            }

            return Ok(out);
        }
    }

    Ok(report::<P>(
        tot,
        &g,
        start,
        json!({"status": "ok"}),
        Some((search_s, t_live.elapsed().as_secs_f64(), product_nodes)),
    ))
}

/// Checks the invariants of states `from..`, unless `safety` is unset, and records their state
/// atoms; returns the error bits and the first failed invariant's code, as the safety driver's
/// sink would, and the first state atom whose evaluation failed (1-based), which the caller
/// reports in TLC's order
fn admit<P: Spec>(g: &mut Graph<P::St>, from: usize, threads: usize, safety: bool) -> Result<(u64, u32, u32)> {
    let sw = g.sw;
    let n = g.states.len();
    let parts = {
        let states = &g.states;
        par_range(
            from,
            n,
            threads,
            || (Vec::<u64>::new(), 0u64, 0u32, 0u32),
            |(bits, err, inv, aerr), i| {
                let s = &states[i];
                // a search for the temporal checks alone evaluates no invariant, and no atom only
                // an initial-state conjunct reads, which could fail on a state the search by
                // orbits never kept
                let c = if safety { P::invariants_hold(s) } else { 0 };
                if c != 0 {
                    *err |= ERR_INVARIANT;
                    *inv = first_failure(*inv, c);
                }

                let at = bits.len();
                bits.resize(at + sw, 0);
                // only the first call admits the initial states
                let e = P::live_state(s, from == 0 && safety, &mut bits[at..]);
                if e != 0 && *aerr == 0 {
                    *aerr = e;
                }
            },
        )
    };
    let (mut err, mut inv, mut aerr) = (0, 0, 0);
    for (_, (bits, e, i, a)) in parts {
        g.sbits.extend_from_slice(&bits);
        err |= e;
        inv = first_failure(inv, i);
        if aerr == 0 {
            aerr = a;
        }
    }

    Ok((err, inv, aerr))
}

fn report<P: Spec>(
    tot: &Totals,
    g: &Graph<P::St>,
    start: Instant,
    status: Value,
    live: Option<(f64, f64, u64)>,
) -> Value {
    let secs = start.elapsed().as_secs_f64();
    let mut extra = json!({"liveness": {"states": g.states.len(), "edges": g.dst.len(), "checks": P::meta().live.checks.len(), "fairness": P::meta().live.fair.len()}});
    if let Some((search_s, live_s, nodes)) = live {
        extra["liveness"]["search_s"] = json!(search_s);
        extra["liveness"]["check_s"] = json!(live_s);
        extra["liveness"]["product_nodes"] = json!(nodes);
    }

    let mut out = summary::<P>("cpu-liveness", tot, secs, extra);
    for (k, v) in status.as_object().expect("an object") {
        out[k] = v.clone();
    }

    out
}

struct CheckResult {
    nodes: usize,
    /// The graph states of a counterexample's stem and cycle
    lasso: Option<(Vec<u32>, Vec<u32>)>,
}

/// The product of the graph with one tableau: nodes (state, tableau node) reachable from an
/// initial pair, each edge with the graph edge it follows
struct Product {
    st: Vec<u32>,
    q: Vec<u32>,
    /// the node a breadth-first search from the initial pairs first reached this one from, or
    /// `u32::MAX` for an initial pair
    parent: Vec<u32>,
    off: Vec<usize>,
    dst: Vec<u32>,
    edge: Vec<usize>,
}

fn build_product<St>(g: &Graph<St>, nodes: &[(bool, &[u32], &[u32])]) -> Result<Product> {
    let k = nodes.len();
    let n = g.states.len();
    let Some(cells) = n.checked_mul(k).filter(|&c| c < u32::MAX as usize) else {
        bail!("checker error: liveness product of {n} states and {k} tableau nodes is too large");
    };
    // the graph is already resident, so what is available now bounds the product's map
    within(memory_budget(), cells * 4, n)?;
    let mut map = vec![u32::MAX; cells];
    let mut p = Product {
        st: Vec::new(),
        q: Vec::new(),
        parent: Vec::new(),
        off: vec![0],
        dst: Vec::new(),
        edge: Vec::new(),
    };
    let state_ok = |q: usize, s: u32| nodes[q].1.iter().all(|&l| l & 2 != 0 || g.lit(l, s, 0));
    let add = |p: &mut Product, map: &mut Vec<u32>, s: u32, q: usize, from: u32| -> u32 {
        let c = s as usize * k + q;
        if map[c] == u32::MAX {
            map[c] = p.st.len() as u32;
            p.st.push(s);
            p.q.push(q as u32);
            p.parent.push(from);
        }

        map[c]
    };
    for &s in &g.init {
        for (q, node) in nodes.iter().enumerate() {
            if node.0 && state_ok(q, s) {
                add(&mut p, &mut map, s, q, u32::MAX);
            }
        }
    }

    let mut i = 0;
    while i < p.st.len() {
        let (s, q) = (p.st[i], p.q[i] as usize);
        let steps: Vec<u32> = nodes[q].1.iter().copied().filter(|l| l & 2 != 0).collect();
        for e in g.off[s as usize]..g.off[s as usize + 1] {
            if !steps.iter().all(|&l| g.lit(l, s, e)) {
                continue;
            }

            let t = g.dst[e];
            for &q2 in nodes[q].2 {
                if state_ok(q2 as usize, t) {
                    let id = add(&mut p, &mut map, t, q2 as usize, i as u32);
                    p.dst.push(id);
                    p.edge.push(e);
                }
            }
        }

        p.off.push(p.dst.len());
        i += 1;
    }

    Ok(p)
}

/// The strongly connected components of the nodes `members` whose label is `lbl`, through
/// edges between such nodes (Tarjan's algorithm without recursion)
fn sccs(
    p: &Product,
    members: &[u32],
    label: &[u32],
    lbl: u32,
    index: &mut [u32],
    low: &mut [u32],
    on: &mut [bool],
) -> Vec<Vec<u32>> {
    let mut comps = Vec::new();
    let mut counter = 0u32;
    let mut stack: Vec<u32> = Vec::new();
    let mut call: Vec<(u32, usize)> = Vec::new();
    for &root in members {
        if index[root as usize] != u32::MAX {
            continue;
        }

        index[root as usize] = counter;
        low[root as usize] = counter;
        counter += 1;
        stack.push(root);
        on[root as usize] = true;
        call.push((root, p.off[root as usize]));
        while let Some(&mut (v, ref mut ei)) = call.last_mut() {
            if *ei < p.off[v as usize + 1] {
                let w = p.dst[*ei];
                *ei += 1;
                if label[w as usize] != lbl {
                    continue;
                }

                if index[w as usize] == u32::MAX {
                    index[w as usize] = counter;
                    low[w as usize] = counter;
                    counter += 1;
                    stack.push(w);
                    on[w as usize] = true;
                    call.push((w, p.off[w as usize]));
                } else if on[w as usize] {
                    low[v as usize] = low[v as usize].min(index[w as usize]);
                }
            } else {
                call.pop();
                if let Some(&(u, _)) = call.last() {
                    low[u as usize] = low[u as usize].min(low[v as usize]);
                }

                if low[v as usize] == index[v as usize] {
                    let mut comp = Vec::new();
                    loop {
                        let w = stack.pop().expect("v is on the stack");
                        on[w as usize] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }

                    comps.push(comp);
                }
            }
        }
    }

    for &m in members {
        index[m as usize] = u32::MAX;
    }

    comps
}

/// What a cycle through a component must pass: a node, an edge, or either
enum Need<'a> {
    Node(&'a dyn Fn(u32) -> bool),
    NodeOrEdge(&'a dyn Fn(u32) -> bool, &'a dyn Fn(usize) -> bool),
    Edge(&'a dyn Fn(usize) -> bool),
}

/// Searches one check's product for a fair accepting cycle; returns the lasso's stem and cycle
/// as graph states when there is one
fn check_one<P: Spec>(g: &Graph<P::St>, c: &crate::generated::LiveCheck) -> Result<CheckResult> {
    let (_, nodes, accept) = *c;
    let p = build_product(g, nodes)?;
    let m = p.st.len();
    if m == 0 {
        return Ok(CheckResult {
            nodes: 0,
            lasso: None,
        });
    }

    let in_accept: Vec<Vec<bool>> = accept
        .iter()
        .map(|set| {
            let mut v = vec![false; nodes.len()];
            for &q in *set {
                v[q as usize] = true;
            }

            v
        })
        .collect();
    let mut label = vec![0u32; m];
    let mut next_label = 1u32;
    let (mut index, mut low, mut on) = (vec![u32::MAX; m], vec![0u32; m], vec![false; m]);
    let mut work: Vec<Vec<u32>> = vec![(0..m as u32).collect()];
    // every fair accepting component with its label, so the lasso can take the one with the
    // shortest stem; a component that qualifies keeps its label, as only pruned ones split
    let mut found: Vec<(Vec<u32>, u32)> = Vec::new();
    while let Some(set) = work.pop() {
        let lbl = next_label;
        next_label += 1;
        for &v in &set {
            label[v as usize] = lbl;
        }

        let comps = sccs(&p, &set, &label, lbl, &mut index, &mut low, &mut on);
        let mut labels = Vec::with_capacity(comps.len());
        for comp in &comps {
            let l = next_label;
            next_label += 1;
            for &v in comp {
                label[v as usize] = l;
            }

            labels.push(l);
        }

        'comp: for (comp, &cl) in comps.iter().zip(&labels) {
            let (pr, lab) = (&p, &label);
            let internal = |v: u32| {
                (pr.off[v as usize]..pr.off[v as usize + 1])
                    .filter(move |&i| lab[pr.dst[i] as usize] == cl)
            };
            if comp.len() == 1 && internal(comp[0]).next().is_none() {
                continue;
            }

            for acc in &in_accept {
                if !comp.iter().any(|&v| acc[p.q[v as usize] as usize]) {
                    continue 'comp;
                }
            }

            let mut prune = Vec::new();
            for &(strong, en, step) in P::meta().live.fair {
                let taken = comp
                    .iter()
                    .any(|&v| internal(v).any(|i| g.step_bit(p.edge[i], step)));
                if taken {
                    continue;
                }

                if strong {
                    if comp.iter().any(|&v| g.state_bit(p.st[v as usize], en)) {
                        prune.push(en);
                    }
                } else if comp.iter().all(|&v| g.state_bit(p.st[v as usize], en)) {
                    // weak fairness fails on every cycle inside this component
                    continue 'comp;
                }
            }

            if prune.is_empty() {
                found.push((comp.clone(), cl));
                continue;
            }

            let rest: Vec<u32> = comp
                .iter()
                .copied()
                .filter(|&v| !prune.iter().any(|&en| g.state_bit(p.st[v as usize], en)))
                .collect();
            if !rest.is_empty() {
                work.push(rest);
            }
        }
    }

    if found.is_empty() {
        return Ok(CheckResult {
            nodes: m,
            lasso: None,
        });
    }

    // the stem: fewest behavior steps from an initial pair into any of the components
    let mut target = vec![u32::MAX; m];
    for (k, (comp, _)) in found.iter().enumerate() {
        for &v in comp {
            target[v as usize] = k as u32;
        }
    }
    let inits: Vec<u32> = (0..m as u32)
        .filter(|&v| p.parent[v as usize] == u32::MAX)
        .collect();
    let (_, parent, start) = zero_one(&p, &inits, |_| true, |v| target[v as usize] != u32::MAX);
    let start = start.expect("an initial pair reaches every node of the product");
    let mut stem = path_back(&parent, start);
    // the cycle starts at `start`
    stem.pop();
    let (comp, cl) = &found[target[start as usize] as usize];
    let cycle = lasso::<P>(g, &p, comp, *cl, &label, &in_accept, start);
    Ok(CheckResult {
        nodes: m,
        lasso: Some((stem.iter().map(|&v| p.st[v as usize]).collect(), cycle)),
    })
}

/// A temporal property one finite behavior violates, as `--simulate` checks it: the index of
/// the liveness check into `LiveMeta::checks` and the lasso through the behavior's states
pub(crate) struct BehaviorViolation<St> {
    pub check: usize,
    pub lasso: Lasso<St>,
}

/// Checks every temporal property of the model on the behavior `path` alone, as TLC's
/// simulator does (`LiveCheck1.checkTrace`): a graph with a node per distinct state of the
/// path, an edge per step it takes, and the stuttering step every state may take, so a state
/// the path revisits closes a cycle and its last state stutters forever. The first check that
/// has a fair accepting cycle is the violation, with its lasso
pub(crate) fn check_behavior<P: Spec>(path: &[P::St]) -> Result<Option<BehaviorViolation<P::St>>> {
    let live = &P::meta().live;
    if live.checks.is_empty() || path.is_empty() {
        return Ok(None);
    }

    let sw = live.state_atoms.div_ceil(64).max(1);
    let ew = live.step_atoms.div_ceil(64).max(1);
    let mut index = FpMap::default();
    let mut states: Vec<P::St> = Vec::new();
    let mut sbits: Vec<u64> = Vec::new();
    // per node, its distinct successors with the step atoms of the first step taken to each
    let mut succ: Vec<Vec<(u32, Vec<u64>)>> = Vec::new();
    let mut node = |s: &P::St, states: &mut Vec<P::St>, sbits: &mut Vec<u64>, succ: &mut Vec<Vec<(u32, Vec<u64>)>>| -> Result<u32> {
        let fp = state_fp(s.as_ref());
        if let Some(&id) = index.get(&fp) {
            return Ok(id);
        }

        let id = states.len() as u32;
        index.insert(fp, id);
        states.push(*s);
        let at = sbits.len();
        sbits.resize(at + sw, 0);
        atom_error::<P>(0, P::live_state(s, false, &mut sbits[at..]))?;
        succ.push(Vec::new());
        Ok(id)
    };
    let edge = |from: u32, to: u32, s: &P::St, t: &P::St, succ: &mut Vec<Vec<(u32, Vec<u64>)>>| -> Result<()> {
        if succ[from as usize].iter().any(|&(d, _)| d == to) {
            return Ok(());
        }

        let mut bits = vec![0; ew];
        atom_error::<P>(live.state_atoms, P::live_step(s, t, false, &mut bits))?;
        succ[from as usize].push((to, bits));
        Ok(())
    };

    let mut prev: Option<(u32, P::St)> = None;
    for s in path {
        let id = node(s, &mut states, &mut sbits, &mut succ)?;
        if succ[id as usize].is_empty() {
            // the stuttering step first, as the search records it
            edge(id, id, s, s, &mut succ)?;
        }
        if let Some((p, ps)) = prev {
            edge(p, id, &ps, s, &mut succ)?;
        }
        prev = Some((id, *s));
    }

    let mut g = Graph::<P::St> { states, sbits, off: vec![0], dst: Vec::new(), ebits: Vec::new(), init: vec![0], sw, ew };
    for out in &mut succ {
        out.sort_unstable_by_key(|&(d, _)| d);
        for (d, bits) in out.iter() {
            g.dst.push(*d);
            g.ebits.extend_from_slice(bits);
        }
        g.off.push(g.dst.len());
    }

    for (k, c) in live.checks.iter().enumerate() {
        if let Some((stem, cycle)) = check_one::<P>(&g, c)?.lasso {
            let at = |ids: Vec<u32>| ids.into_iter().map(|i| g.states[i as usize]).collect();
            return Ok(Some(BehaviorViolation { check: k, lasso: Lasso::new(at(stem), at(cycle))? }));
        }
    }

    Ok(None)
}

/// Behavior steps a product edge `i` out of `v` takes: none for a stuttering step, which a
/// lasso drops, else one
fn cost(p: &Product, v: u32, i: usize) -> u32 {
    u32::from(p.st[p.dst[i] as usize] != p.st[v as usize])
}

/// Breadth-first search from `sources` through product edges into nodes `inside` admits,
/// counting behavior steps (`cost`), until a node `done` accepts is settled: each node's
/// distance and predecessor, and that node. Nodes are settled in order of distance
fn zero_one(
    p: &Product,
    sources: &[u32],
    inside: impl Fn(u32) -> bool,
    done: impl Fn(u32) -> bool,
) -> (Vec<u32>, Vec<u32>, Option<u32>) {
    let m = p.st.len();
    let (mut dist, mut parent, mut settled) = (vec![u32::MAX; m], vec![u32::MAX; m], vec![false; m]);
    let mut queue = VecDeque::new();
    for &s in sources {
        dist[s as usize] = 0;
        queue.push_back(s);
    }

    while let Some(v) = queue.pop_front() {
        if std::mem::replace(&mut settled[v as usize], true) {
            continue;
        }

        if done(v) {
            return (dist, parent, Some(v));
        }

        for i in p.off[v as usize]..p.off[v as usize + 1] {
            let w = p.dst[i];
            if !inside(w) {
                continue;
            }

            let c = cost(p, v, i);
            let d = dist[v as usize] + c;
            if d < dist[w as usize] {
                dist[w as usize] = d;
                parent[w as usize] = v;
                if c == 0 {
                    queue.push_front(w);
                } else {
                    queue.push_back(w);
                }
            }
        }
    }

    (dist, parent, None)
}

/// The nodes on the recorded path to `v`, from where the search began through `v`
fn path_back(parent: &[u32], mut v: u32) -> Vec<u32> {
    let mut path = vec![v];
    while parent[v as usize] != u32::MAX {
        v = parent[v as usize];
        path.push(v);
    }
    path.reverse();
    path
}

/// The graph states of a lasso through component `comp` (label `cl`) entered at `start`: the
/// cycle from there through a node of every acceptance set and a witness of every fairness
/// constraint, its last state stepping back to its first. Each hop is a shortest one, and the
/// last need is the one that makes the way out to it and back to `start` shortest, so a cycle
/// with at most one need is a shortest such cycle through `start`
fn lasso<P: Spec>(
    g: &Graph<P::St>,
    p: &Product,
    comp: &[u32],
    cl: u32,
    label: &[u32],
    in_accept: &[Vec<bool>],
    start: u32,
) -> Vec<u32> {
    let accs: Vec<Box<dyn Fn(u32) -> bool + '_>> = in_accept
        .iter()
        .map(|acc| {
            Box::new(move |v: u32| acc[p.q[v as usize] as usize]) as Box<dyn Fn(u32) -> bool>
        })
        .collect();
    let mut node_preds: Vec<Box<dyn Fn(u32) -> bool + '_>> = Vec::new();
    let mut edge_preds: Vec<Box<dyn Fn(usize) -> bool + '_>> = Vec::new();
    let mut kinds: Vec<(Option<usize>, Option<usize>)> = Vec::new();
    for &(strong, en, step) in P::meta().live.fair {
        let taken = move |i: usize| g.step_bit(p.edge[i], step);
        let has_taken = comp.iter().any(|&v| {
            (p.off[v as usize]..p.off[v as usize + 1])
                .any(|i| label[p.dst[i] as usize] == cl && taken(i))
        });
        edge_preds.push(Box::new(taken));
        let edge = has_taken.then_some(edge_preds.len() - 1);
        // weak fairness also holds on a cycle through a state that disables the action,
        // which may be shorter than one taking it
        let node = (!strong).then(|| {
            node_preds.push(Box::new(move |v: u32| !g.state_bit(p.st[v as usize], en)));
            node_preds.len() - 1
        });
        if edge.is_some() || node.is_some() {
            kinds.push((node, edge));
        }
    }

    let mut needs: Vec<Need> = accs.iter().map(|f| Need::Node(&**f)).collect();
    for (n, e) in &kinds {
        needs.push(match (n, e) {
            (Some(n), None) => Need::Node(&*node_preds[*n]),
            (None, Some(e)) => Need::Edge(&*edge_preds[*e]),
            (Some(n), Some(e)) => Need::NodeOrEdge(&*node_preds[*n], &*edge_preds[*e]),
            (None, None) => unreachable!(),
        });
    }

    // walk to each need in turn, then back to the start, inside the component
    // without the way back, the walk closes as it may and the cycle can be longer
    let back = steps_to(p, label, cl, comp, start);
    let mut walk = vec![start];
    for (k, need) in needs.iter().enumerate() {
        let closing = back.as_deref().filter(|_| k + 1 == needs.len());
        let from = *walk.last().expect("the walk starts at start");
        walk.extend(seek(p, label, cl, from, need, closing));
    }

    if walk.len() == 1 {
        // any internal edge, then back
        walk.extend(seek(p, label, cl, start, &Need::Edge(&|_| true), back.as_deref()));
    }

    let from = *walk.last().expect("a nonempty walk");
    walk.extend(seek(p, label, cl, from, &Need::Node(&|v| v == start), None));
    // the walk ends where it began, which the cycle's last step returns to
    walk.pop();
    walk.iter().map(|&v| p.st[v as usize]).collect()
}

/// Behavior steps from each node of component `comp` (label `cl`) to `to`, through the
/// component's edges; `u32::MAX` outside it. None when the component's reverse edges would
/// not fit the memory budget, as they need not for the verdict
fn steps_to(p: &Product, label: &[u32], cl: u32, comp: &[u32], to: u32) -> Option<Vec<u32>> {
    let m = p.st.len();
    let inside = |v: u32| label[v as usize] == cl;
    let internal: usize = comp
        .iter()
        .map(|&v| {
            p.dst[p.off[v as usize]..p.off[v as usize + 1]]
                .iter()
                .filter(|&&w| inside(w))
                .count()
        })
        .sum();
    // reverse offsets, sources, distances and settled flags, all live at the peak
    let bytes = (m + 1) * size_of::<usize>() + internal * 4 + m * 5;
    within(memory_budget(), bytes, m).ok()?;

    // the component's edges reversed, by target; a step's cost depends only on its ends.
    // `off[w]` counts up to the end of w's sources, then back down to their start as they
    // are filled, so `off[w + 1]` is their end
    let mut off = vec![0usize; m + 1];
    for &v in comp {
        for &w in &p.dst[p.off[v as usize]..p.off[v as usize + 1]] {
            if inside(w) {
                off[w as usize] += 1;
            }
        }
    }
    for i in 1..=m {
        off[i] += off[i - 1];
    }
    let mut src = vec![0u32; internal];
    for &v in comp {
        for &w in &p.dst[p.off[v as usize]..p.off[v as usize + 1]] {
            if inside(w) {
                off[w as usize] -= 1;
                src[off[w as usize]] = v;
            }
        }
    }

    let mut dist = vec![u32::MAX; m];
    let mut settled = vec![false; m];
    dist[to as usize] = 0;
    let mut queue = VecDeque::from([to]);
    while let Some(w) = queue.pop_front() {
        if std::mem::replace(&mut settled[w as usize], true) {
            continue;
        }

        for &v in &src[off[w as usize]..off[w as usize + 1]] {
            let c = u32::from(p.st[w as usize] != p.st[v as usize]);
            let d = dist[w as usize] + c;
            if d < dist[v as usize] {
                dist[v as usize] = d;
                if c == 0 {
                    queue.push_front(v);
                } else {
                    queue.push_back(v);
                }
            }
        }
    }

    Some(dist)
}

/// From `from` inside the component labeled `cl`, the fewest behavior steps to a node meeting
/// `need` or across an edge meeting it; with `back`, the steps from each node to where the
/// cycle closes, the end that makes the way there and back shortest. Returns the nodes
/// stepped to, in order
fn seek(
    p: &Product,
    label: &[u32],
    cl: u32,
    from: u32,
    need: &Need,
    back: Option<&[u32]>,
) -> Vec<u32> {
    let rest = |v: u32| back.map_or(0, |b| b[v as usize]);
    let m = p.st.len();
    let (mut dist, mut parent, mut settled) =
        (vec![u32::MAX; m], vec![u32::MAX; m], vec![false; m]);
    dist[from as usize] = 0;
    let mut queue = VecDeque::from([from]);
    // the best end so far: its steps there and back, the node, and the edge's target past it
    let mut best: Option<(u32, u32, Option<u32>)> = None;
    while let Some(v) = queue.pop_front() {
        if std::mem::replace(&mut settled[v as usize], true) {
            continue;
        }

        let dv = dist[v as usize];
        // nodes settle in order of distance, so nothing further can beat the best
        if best.is_some_and(|(b, _, _)| dv >= b) {
            break;
        }

        let node_ok = match need {
            Need::Node(f) | Need::NodeOrEdge(f, _) => f(v),
            Need::Edge(_) => false,
        };
        let score = dv.saturating_add(rest(v));
        if node_ok && best.is_none_or(|(b, _, _)| score < b) {
            best = Some((score, v, None));
        }

        for i in p.off[v as usize]..p.off[v as usize + 1] {
            let w = p.dst[i];
            if label[w as usize] != cl {
                continue;
            }

            let c = cost(p, v, i);
            let edge_ok = match need {
                Need::Edge(f) | Need::NodeOrEdge(_, f) => f(i),
                Need::Node(_) => false,
            };
            let score = (dv + c).saturating_add(rest(w));
            if edge_ok && best.is_none_or(|(b, _, _)| score < b) {
                best = Some((score, v, Some(w)));
            }

            if dv + c < dist[w as usize] {
                dist[w as usize] = dv + c;
                parent[w as usize] = v;
                if c == 0 {
                    queue.push_front(w);
                } else {
                    queue.push_back(w);
                }
            }
        }
    }

    let (_, v, past) =
        best.expect("a strongly connected component reaches every need it was found to meet");
    let mut path = path_back(&parent, v);
    // the path starts at `from`, where the walk already is
    path.remove(0);
    path.extend(past);
    path
}

// the tests run the liveness fixtures, which a sweep build leaves out
#[cfg(all(test, not(feature = "sweep")))]
mod tests {
    use serde_json::Value;

    use super::*;
    use crate::generated::{
        live_anglestutter, live_eachdone, live_idle, live_loop, live_stayslow, live_unfair, live_weak,
    };
    use crate::trace::tests::{TlcLoop, canon, tlc_lasso};

    /// Runs the fixture's liveness pass and compares its counterexample with TLC's in `log`:
    /// the same number of states, the same actions and the same way back into the cycle, and
    /// with `same`, when no other lasso of that shape exists, the same action arguments and
    /// states too
    fn check_lasso<P: Spec>(property: &str, log: &str, same: bool) -> Value {
        let mut text = None;
        let out = search::<P>(
            false,
            2,
            Some(&mut text),
            P::meta().check_deadlock,
            &mut Totals::default(),
        )
        .unwrap();
        let text = text.expect("a lasso's text");
        assert!(
            text.starts_with(&format!(
                "Error: Temporal property {property} was violated.\n"
            )),
            "{text}"
        );
        assert_eq!(out["status"], "liveness_violated", "{out}");
        assert_eq!(out["property"], property);
        // the counterexample does not depend on how many threads search
        assert_eq!(
            run::<P>(false, 1, true, P::meta().check_deadlock).unwrap()["counterexample"],
            out["counterexample"]
        );

        let ce = &out["counterexample"];
        let ours: Vec<&Value> = ce["stem"]
            .as_array()
            .unwrap()
            .iter()
            .chain(ce["cycle"].as_array().unwrap())
            .collect();
        assert_eq!(out["lasso"]["stem"], ce["stem"].as_array().unwrap().len());
        assert_eq!(out["lasso"]["cycle"], ce["cycle"].as_array().unwrap().len());
        let (tlc, back) = tlc_lasso(log);
        assert_eq!(ours.len(), tlc.len(), "TLC's lasso length: {ce}");
        for (i, (s, t)) in ours.iter().zip(&tlc).enumerate() {
            assert_eq!(s["state"], i + 1);
            assert_eq!(s["action"].as_str().unwrap(), t.action, "state {}", i + 1);
            let tla = s["tla"].as_object().unwrap();
            assert_eq!(tla.len(), t.vars.len());
            if same {
                for (name, v) in &t.vars {
                    assert_eq!(
                        canon(tla[name].as_str().unwrap()),
                        canon(v),
                        "state {} variable {name}",
                        i + 1
                    );
                }
            }
        }

        match back {
            TlcLoop::Back(k, action) => {
                assert_eq!(ce["back_to"]["state"], k);
                assert_eq!(ce["back_to"]["action"], action.as_str());
                assert!(
                    text.ends_with(&format!("\n\nBack to state {k}: <{action}>\n\n")),
                    "{text}"
                );
            }
            TlcLoop::Stuttering => {
                assert!(
                    text.ends_with(&format!("\n\nState {}: Stuttering\n", ours.len() + 1)),
                    "{text}"
                );
                assert_eq!(
                    ce["back_to"],
                    json!({"state": ours.len(), "action": "Stuttering"})
                );
                assert_eq!(out["lasso"]["cycle"], 1);
            }
        }

        out
    }

    #[test]
    fn cycle_back_to_initial_state() {
        let out =
            check_lasso::<live_stayslow::Params>("StaysLow", "regress/live_stayslow-w1.log", true);
        assert_eq!(out["lasso"], json!({"stem": 0, "cycle": 4}));
        assert_eq!(out["counterexample"]["cycle"][3]["vars"], json!({"x": 3}));
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 1, "action": "Reset", "slot": 1})
        );
    }

    #[test]
    fn cycle_back_to_a_later_state() {
        let out = check_lasso::<live_loop::Params>("BackHome", "regress/live_loop-w1.log", true);
        assert_eq!(out["lasso"], json!({"stem": 1, "cycle": 2}));
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 2, "action": "Step", "slot": 0})
        );
    }

    #[test]
    fn unchanged_action_closes_as_stuttering() {
        // Next is a no-op action, yet TLC names the repeated state stuttering
        let out = check_lasso::<live_anglestutter::Params>(
            "RepeatedAngle",
            "regress/live_anglestutter-w1.log",
            true,
        );
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 1, "action": "Stuttering"})
        );
    }

    #[test]
    fn cycle_of_two_variables() {
        let out =
            check_lasso::<live_weak::Params>("EventuallyHit", "regress/live_weak-w1.log", true);
        assert_eq!(
            out["counterexample"]["cycle"][1]["vars"],
            json!({"x": 1, "hit": false})
        );
        assert_eq!(
            out["counterexample"]["cycle"][1]["tla"],
            json!({"x": "1", "hit": "FALSE"})
        );
    }

    #[test]
    fn stuttering_cycle_takes_the_shortest_stem() {
        // without fairness the counter may stutter at x = 0 forever, which never reaches
        // x = 3: a lasso of one state. TLC's search prints one that climbs to x = 2 first
        let mut text = None;
        let out = search::<live_unfair::Params>(false, 2, Some(&mut text), true, &mut Totals::default()).unwrap();
        assert_eq!(out["status"], "liveness_violated");
        assert_eq!(out["lasso"], json!({"stem": 0, "cycle": 1}));
        let ce = &out["counterexample"];
        assert_eq!(ce["cycle"][0]["vars"], json!({"x": 0}));
        assert_eq!(ce["back_to"], json!({"state": 1, "action": "Stuttering"}));
        assert!(text.unwrap().ends_with("State 2: Stuttering\n"));
        let (tlc, back) = tlc_lasso("regress/live_unfair-w1.log");
        assert_eq!((tlc.len(), back), (3, TlcLoop::Stuttering));
    }

    #[test]
    fn weak_fairness_holds_where_the_action_is_disabled() {
        // the component holds a Down step, but stuttering at x = 0, where Down is disabled,
        // is fair without it
        let out = check_lasso::<live_idle::Params>("ReachesTwo", "regress/live_idle-w1.log", true);
        assert_eq!(out["lasso"], json!({"stem": 0, "cycle": 1}));
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 1, "action": "Stuttering"})
        );
    }

    #[test]
    fn stuttering_after_a_function_valued_stem() {
        // TLC lets p3 then p2 step; which two of the three is a free choice
        let out =
            check_lasso::<live_eachdone::Params>("EachDone", "regress/live_eachdone-w1.log", false);
        let last = &out["counterexample"]["cycle"][0]["vars"];
        assert_eq!(last["x"], 2);
        assert_eq!(
            last["done"]
                .as_object()
                .unwrap()
                .values()
                .filter(|d| **d == json!(true))
                .count(),
            2
        );
    }

    #[test]
    fn lasso_drops_stuttering_steps() {
        let s = |x: u64| [x];
        let l = Lasso::new(vec![s(0), s(0), s(1)], vec![s(1), s(2), s(2), s(1)]).unwrap();
        assert_eq!((l.stem, l.cycle), (vec![s(0)], vec![s(1), s(2)]));
        let stutter = Lasso::new(vec![s(0)], vec![s(0), s(0)]).unwrap();
        assert_eq!((stutter.stem_steps(), stutter.cycle_steps()), (0, 1));
    }
}
