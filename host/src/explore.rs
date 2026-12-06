//! The CPU search `--dump-dot` and `--coverage` run in place of the plain one, which they
//! leave untouched: every copy of a successor is labeled with the slot that built it
//! (`trace::successors`), and each level is expanded on all threads but merged into the
//! visited set in the order a one-worker TLC meets it, so which action finds a state first,
//! and the file the dump writes, do not depend on the thread count
//!
//! It finds the same states, counts and verdict as the plain search, and stops after the
//! same level. The dump stops where one-worker TLC stops: after the first state that fails
//! an invariant, before the first state with no successor, or at the first successor that
//! fails to evaluate, and writes no state when an initial one fails. A model with liveness
//! PROPERTIES gets its verdict from the liveness pass first, and this search then stops
//! after the level that pass stopped after; its dump stops at the first step that fails a
//! `[][A]_v` conjunct when that is the verdict, as TLC's does

use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Report, Result, eyre};
use serde_json::{Value, json};

use crate::coverage::Coverage;
use crate::dump::{DumpWriter, Format};
use crate::generated::{
    GenArgs, GenSink, PrunedFail, Spec, Stopped, check, first_failure, init_error, init_pruned_first, init_unordered,
    summary,
};
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Totals};

/// What the search reports besides its verdict
#[derive(clap::Args, Clone, Debug, Default)]
pub struct DiagArgs {
    /// Write the explored state graph to PATH as Graphviz DOT, in the form TLC's
    /// `-dump dot,actionlabels` writes
    #[arg(long, value_name = "PATH", conflicts_with = "dump_states")]
    pub dump_dot: Option<PathBuf>,
    /// With --dump-dot, leave the edges unlabeled, as TLC's `-dump dot` without
    /// `actionlabels` does
    #[arg(long, requires = "dump_dot")]
    pub dump_dot_unlabeled: bool,
    /// With --dump-dot, color each edge by its action, as TLC's `-dump dot,colorize` does
    #[arg(long, requires = "dump_dot")]
    pub dump_dot_colorize: bool,
    /// Write every distinct state to PATH as TLC's plain `-dump` does, `State n:` and its
    /// variables, in the order the search meets them
    #[arg(long, value_name = "PATH")]
    pub dump_states: Option<PathBuf>,
    /// Count the states each action generates and how many of them are new, as TLC's
    /// `-coverage` does; an action the generator finds can never be taken has no row here,
    /// which the CLI adds from the generator's list of Next's actions
    #[arg(long)]
    pub coverage: bool,
}

impl DiagArgs {
    /// Whether the run needs this search
    pub fn any(&self) -> bool {
        self.dump().is_some() || self.coverage
    }

    /// The file a dump goes to and its format, when one is asked for
    fn dump(&self) -> Option<(&std::path::Path, Format)> {
        match (&self.dump_dot, &self.dump_states) {
            (Some(p), _) => Some((
                p,
                Format::Dot {
                    labels: !self.dump_dot_unlabeled,
                    colorize: self.dump_dot_colorize,
                },
            )),
            (None, Some(p)) => Some((p, Format::States)),
            (None, None) => None,
        }
    }
}

/// The fingerprints are hashes already, so the set uses them as they are
#[derive(Default)]
struct FpHasher(u64);

impl Hasher for FpHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, _: &[u8]) {
        unreachable!("only u64 fingerprints are hashed");
    }

    fn write_u64(&mut self, x: u64) {
        self.0 = x;
    }
}

type FpSet = HashSet<u64, BuildHasherDefault<FpHasher>>;

/// What `successors` reports for one state: the successors the CONSTRAINT keeps, in order,
/// each as many times as TLC generates it, how many failed to evaluate, and how many of
/// `kept` came before the first that failed, and the codes of the checks TLC still makes on
/// the pruned ones that failed
struct Record<St> {
    kept: Vec<St>,
    gen_all: u64,
    failed: u64,
    failed_at: Option<usize>,
    pruned: Vec<u32>,
}

impl<St: Copy> GenSink<St> for Record<St> {
    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: &St) {
        self.kept.push(*s);
    }

    fn overflow(&mut self) {
        self.failed += 1;
        self.failed_at.get_or_insert(self.kept.len());
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push(code);
    }
}

/// One successor: the slot that built it, how many times TLC generates it and how many of
/// those come before the first successor that failed to evaluate, its fingerprint, and its
/// `invariants_hold` code when it was not visited before its level was expanded
struct Succ<St> {
    slot: u32,
    mult: u32,
    /// `mult` when none failed
    before_failure: u32,
    t: St,
    fp: u64,
    inv: u32,
}

/// One expanded state
struct Expanded {
    fp: u64,
    gen_all: u64,
    gen_in: u64,
    /// Successors that failed to evaluate, which stop the run
    failed: u64,
    /// The error bits and lowest invariant code of the checks its pruned successors failed,
    /// which stop the run as on a kept successor
    pruned_err: u64,
    pruned_inv: u32,
    dead: bool,
    /// Its successors, a range of its chunk's `succ`
    first: usize,
    len: usize,
}

struct Chunk<St> {
    states: Vec<Expanded>,
    succ: Vec<Succ<St>>,
}

/// States expanded per task
const CHUNK: usize = 256;
/// The bytes of expanded states and successors a batch holds before its workers stop taking
/// chunks; a worker finishes the chunk it holds, so a batch passes it by at most one chunk
/// a worker
const BATCH_BYTES: usize = 256 << 20;

impl<St> Chunk<St> {
    fn bytes(&self) -> usize {
        self.states.len() * size_of::<Expanded>() + self.succ.len() * size_of::<Succ<St>>()
    }
}

/// Pairs the successors `successors` emitted (`kept`) with the slots `trace::successors`
/// names (`traced`), both once per copy in the same order, calling `f(slot, mult, t)` for each
/// run of `mult` equal copies one slot built
fn align<St: Copy + AsRef<[u64]>>(
    kept: &[St],
    traced: &[(u32, St)],
    mut f: impl FnMut(u32, u32, &St),
) -> Result<()> {
    if kept.len() != traced.len() {
        return Err(eyre!(
            "checker error: the labeled successors disagree with Next ({} emitted, {} labeled)",
            kept.len(),
            traced.len()
        ));
    }

    let mut i = 0;
    while i < traced.len() {
        let (slot, t) = &traced[i];
        let m = traced[i..]
            .iter()
            .zip(&kept[i..])
            .take_while(|((k, u), v)| k == slot && u.as_ref() == t.as_ref() && v.as_ref() == t.as_ref())
            .count();
        if m == 0 {
            return Err(eyre!(
                "checker error: the labeled successors disagree with Next at successor {}",
                i + 1
            ));
        }

        f(*slot, m as u32, t);
        i += m;
    }

    Ok(())
}

/// Expands `states`, one chunk of a level; `seen` is the visited set before the level, and
/// `deadlock` whether a state with no successor deadlocks
fn expand_chunk<P: Spec>(
    states: &[P::St],
    seen: &FpSet,
    inline: bool,
    deadlock: bool,
) -> Result<Chunk<P::St>> {
    let mut chunk = Chunk {
        states: Vec::with_capacity(states.len()),
        succ: Vec::new(),
    };
    let mut rec = Record {
        kept: Vec::new(),
        gen_all: 0,
        failed: 0,
        failed_at: None,
        pruned: Vec::new(),
    };
    let mut traced = Vec::new();
    for s in states {
        rec.kept.clear();
        rec.gen_all = 0;
        rec.failed = 0;
        rec.failed_at = None;
        rec.pruned.clear();
        traced.clear();
        let n = P::successors(s, inline, &mut rec);
        P::traced_successors(s, &mut |k, t| traced.push((k, *t)));
        let first = chunk.succ.len();
        // TLC tries the actions in the order `successors` does, so it writes the copies
        // emitted before the first failure
        let failed_at = rec.failed_at.unwrap_or(usize::MAX);
        let mut at = 0;
        align(&rec.kept, &traced, |slot, mult, t| {
            let before_failure = failed_at.saturating_sub(at).min(mult as usize) as u32;
            at += mult as usize;
            let fp = P::fingerprint(t);
            // a state visited before this level cannot be new, so its invariants wait
            let inv = if seen.contains(&fp) {
                0
            } else {
                P::invariants_hold(t)
            };
            chunk.succ.push(Succ {
                slot,
                mult,
                before_failure,
                t: *t,
                fp,
                inv,
            });
        })?;
        let (mut pruned_err, mut pruned_inv) = (0, 0);
        for &c in &rec.pruned {
            PrunedFail::parse::<P>(c).fold_safety(&mut pruned_err, &mut pruned_inv);
        }
        chunk.states.push(Expanded {
            fp: P::fingerprint(s),
            gen_all: rec.gen_all,
            gen_in: rec.kept.len() as u64,
            failed: rec.failed,
            pruned_err,
            pruned_inv,
            dead: n == 0 && deadlock,
            first,
            len: chunk.succ.len() - first,
        });
    }

    Ok(chunk)
}

/// Expands chunks of `level` on up to `threads` workers until they hold `budget` bytes; the
/// chunks expanded, which cover a prefix of `level`, in level order
fn expand<P: Spec>(
    level: &[P::St],
    seen: &FpSet,
    inline: bool,
    deadlock: bool,
    threads: usize,
    budget: usize,
) -> Result<Vec<Chunk<P::St>>> {
    let n = level.len().div_ceil(CHUNK);
    let part = |c: usize| &level[c * CHUNK..((c + 1) * CHUNK).min(level.len())];
    let workers = threads.clamp(1, n.max(1));
    // a narrow level, common in a deep model, costs less than starting a thread
    if workers == 1 {
        let (mut out, mut held) = (Vec::new(), 0);
        for c in 0..n {
            if held >= budget {
                break;
            }

            let chunk = expand_chunk::<P>(part(c), seen, inline, deadlock)?;
            held += chunk.bytes();
            out.push(chunk);
        }

        return Ok(out);
    }

    // chunks are claimed in order and each claimed one is expanded, so the ones expanded
    // are a prefix of the level
    let (idx, held) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let mut outs: Vec<(usize, Result<Chunk<P::St>>)> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                sc.spawn(|| {
                    let mut mine = Vec::new();
                    while held.load(Ordering::Relaxed) < budget {
                        let c = idx.fetch_add(1, Ordering::Relaxed);
                        if c >= n {
                            break;
                        }

                        let r = expand_chunk::<P>(part(c), seen, inline, deadlock);
                        if let Ok(chunk) = &r {
                            held.fetch_add(chunk.bytes(), Ordering::Relaxed);
                        }
                        mine.push((c, r));
                    }

                    mine
                })
            })
            .collect();

        handles
            .into_iter()
            .flat_map(|h| h.join().expect("explore worker panicked"))
            .collect()
    });
    outs.sort_by_key(|(c, _)| *c);
    outs.into_iter().map(|(_, r)| r).collect()
}

/// The dump while it is still being written, and once it has stopped
struct Dump {
    w: Option<DumpWriter>,
    /// The search passed the point where one-worker TLC stops
    stopped: bool,
}

/// How the search ended, apart from a failure of the runner itself
enum Ended {
    /// It met every reachable state, or every level up to its bound
    Done(Value),
    /// The spec stopped it, as it stops the plain search: a failed invariant, a deadlock, or
    /// a successor that failed to evaluate
    Spec(Report),
}

impl Dump {
    fn live(&mut self) -> Option<&mut DumpWriter> {
        if self.stopped { None } else { self.w.as_mut() }
    }

    fn level(&mut self) -> Result<()> {
        match self.live() {
            Some(w) => w.level(),
            None => Ok(()),
        }
    }
}

/// The search's diagnostics, as fields of the runner's JSON object
fn diagnostics(cov: Option<&Coverage>, dump: Dump) -> Result<Value> {
    let mut out = json!({});
    if let Some(c) = cov {
        out["coverage"] = c.json();
    }

    if let Some(w) = dump.w {
        let (field, report) = w.finish()?;
        out[field] = report;
    }

    Ok(out)
}

/// `out` with the fields of `diag` added
fn merged(mut out: Value, diag: &Value) -> Value {
    if let (Some(o), Some(d)) = (out.as_object_mut(), diag.as_object()) {
        o.extend(d.iter().map(|(k, v)| (k.clone(), v.clone())));
    }

    out
}

/// A failed run with what `--dump-dot` and `--coverage` reported before it failed, which
/// the runner prints as its JSON; it reads as the failure it wraps
#[derive(Debug)]
pub struct Diagnosed {
    pub diagnostics: Value,
    inner: Report,
}

impl std::fmt::Display for Diagnosed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.inner)
    }
}

impl std::error::Error for Diagnosed {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.inner.source()
    }
}

/// `e` carrying `diag`: a run the spec stopped keeps its counterexample beside it
fn with_diag(e: Report, diag: Value) -> Report {
    match e.downcast::<Stopped>() {
        Ok(mut s) => {
            let base = s.summary.take().unwrap_or_else(|| json!({}));
            s.summary = Some(merged(base, &diag));
            Report::new(s)
        }
        Err(inner) => Report::new(Diagnosed {
            diagnostics: diag,
            inner,
        }),
    }
}

/// Where the search stops when the liveness pass gave the verdict
#[derive(Clone, Copy, Default)]
struct Bound {
    /// The levels it expands
    levels: Option<u64>,
    /// The verdict is a step that fails a `[][A]_v` conjunct, in the last of those levels
    action: bool,
}

/// Whether the step `s -> t` fails a PROPERTY's `[][A]_v` conjunct or cannot evaluate one,
/// as the liveness pass decides it; `bits` is scratch space
fn fails_action<P: Spec>(s: &P::St, t: &P::St, bits: &mut Vec<u64>) -> bool {
    bits.resize(P::meta().live.step_atoms.div_ceil(64).max(1), 0);
    crate::generated::fails_action::<P>(s, t, bits)
}

/// The liveness pass when the model needs one, then the search; the runner's JSON object,
/// with `coverage` and `dump_dot` added
/// `live` gives the liveness pass's budget, read only when the run has a liveness pass, so a
/// bad budget stops only a run that uses it
pub fn run<P: Spec>(args: &GenArgs, threads: usize, diag: &DiagArgs, live: &dyn Fn() -> Result<crate::liveness::LiveSpill>) -> Result<Value> {
    // the liveness pass below is the plain search's, with its refusals
    if P::meta().live.on && !args.skip_liveness {
        crate::generated::view_liveness_ok::<P>()?;
    }
    if !P::meta().labels_each_copy {
        return Err(eyre!(
            "--dump-dot and --coverage need a model library built for model ABI version 3 or later, which reports each successor's copies and its first overflow in Next's order; rebuild it against host/include/model_abi.h"
        ));
    }
    // the liveness pass gives the verdict, as it does without these flags. It stops after a
    // level, as the safety checks do, or before any level when an initial state fails a
    // PROPERTY, so the search stops after the same level, however the pass ended
    let mut bound = Bound::default();
    let live = if P::meta().live.on && !args.skip_liveness {
        let mut tot = Totals::default();
        let spill = live()?;
        let res = crate::liveness::run_counted::<P>(
            args.inline,
            threads,
            !args.trace.no_trace,
            args.deadlock::<P>(),
            &spill,
            args.symmetry_liveness,
            &mut tot,
        );
        // a step that fails a [][A]_v conjunct stops the pass as a violation, and one that
        // fails to evaluate it as an error; either way the dump stops at the first such step
        // in the last level, as TLC checks each step as it generates it
        let action = match &res {
            Ok(out) => {
                (out["status"] == "property_violated" || out["status"] == "property_error")
                    && out["kind"] == "action"
            }
            Err(_) => true,
        };
        bound = Bound {
            levels: Some(tot.depth),
            action,
        };
        Some(res)
    } else {
        None
    };

    let mut cov = diag.coverage.then(Coverage::new::<P>);
    let mut dump = Dump {
        w: diag
            .dump()
            .map(|(path, format)| DumpWriter::create(path, format))
            .transpose()?,
        stopped: false,
    };
    let res = search::<P>(
        args.inline,
        args.deadlock::<P>(),
        threads,
        bound,
        BATCH_BYTES,
        cov.as_mut(),
        &mut dump,
    );
    let d = diagnostics(cov.as_ref(), dump)?;
    match (live, res?) {
        (Some(res), _) => res.map(|out| merged(out, &d)).map_err(|e| with_diag(e, d)),
        (None, Ended::Done(out)) => Ok(merged(out, &d)),
        (None, Ended::Spec(e)) => Err(with_diag(e, d)),
    }
}

/// The search, stopping where `bound` says, in batches of about `budget` bytes, reporting a
/// state with no successor when `deadlock`; fails only when the runner does
fn search<P: Spec>(
    inline: bool,
    deadlock: bool,
    threads: usize,
    bound: Bound,
    budget: usize,
    mut cov: Option<&mut Coverage>,
    dump: &mut Dump,
) -> Result<Ended> {
    let start = Instant::now();
    let mut seen = FpSet::default();
    let mut tot = Totals::default();
    let (mut err, mut inv) = (0, 0);
    let mut level = Vec::new();
    // the initial states the CONSTRAINT prunes still have their invariants checked, as in TLC,
    // each in its place in Init's order
    let mut pruned = init_pruned_first::<P>();
    for (i, s) in P::init().iter().enumerate() {
        if let Some((Some(at), c)) = pruned
            && at <= i
        {
            err |= ERR_INVARIANT;
            inv = c;
            pruned = None;
            dump.stopped = true;
            break;
        }
        tot.gen_in += 1;
        let fp = P::fingerprint(s);
        if !seen.insert(fp) {
            continue;
        }

        level.push(*s);
        let c = P::invariants_hold(s);
        // TLC checks each initial state as Init finds it and stops on the first that fails
        if c != 0 {
            err |= ERR_INVARIANT;
            inv = c;
            dump.stopped = true;
            break;
        }
    }

    // one Init lists after its kept states, or one a model library cannot place, whose order
    // with a kept state's failure is unknown
    match pruned {
        Some((None, _)) if inv != 0 => return Err(init_unordered::<P>()),
        Some((_, c)) if inv == 0 => {
            err |= ERR_INVARIANT;
            inv = c;
            dump.stopped = true;
        }
        _ => {}
    }

    // TLC writes Init's states once they all pass the invariants and, when the liveness pass
    // ran, the PROPERTIES' initial predicates; that pass stops before any level otherwise
    if bound.levels != Some(0)
        && let Some(w) = dump.live()
    {
        for s in &level {
            w.init::<P>(P::fingerprint(s), s)?;
        }
    }

    // Init's states the CONSTRAINT rejects still count as generated, as in TLC
    tot.gen_all += P::meta().init_generated;
    tot.distinct = level.len() as u64;
    if let Some(c) = cov.as_deref_mut() {
        c.init(P::meta().init_generated, tot.distinct);
    }

    if let Err(e) = check::<P>(err, inv) {
        return Ok(Ended::Spec(e));
    }
    // where the plain search stops on an error evaluating an initial state's VIEW
    if let Err(e) = init_error::<P>() {
        return Ok(Ended::Spec(e));
    }

    let mut bits = Vec::new();
    while !level.is_empty() && bound.levels.is_none_or(|b| tot.depth < b) {
        tot.depth += 1;
        tot.widest = tot.widest.max(level.len() as u64);
        crate::progress::level(tot.depth, tot.gen_all, tot.distinct, level.len() as u64);
        let action_stop = bound.action && bound.levels == Some(tot.depth);
        let mut next = Vec::new();
        let mut pos = 0;
        while pos < level.len() {
            let chunks = expand::<P>(&level[pos..], &seen, inline, deadlock, threads, budget)?;
            let mut src = pos;
            pos += chunks.iter().map(|c| c.states.len()).sum::<usize>();
            for chunk in chunks {
                for e in &chunk.states {
                    let from = &level[src];
                    src += 1;
                    tot.gen_all += e.gen_all;
                    tot.gen_in += e.gen_in;
                    if let Some(c) = cov.as_deref_mut() {
                        c.pruned(e.gen_all - e.gen_in - e.failed);
                    }

                    // the level reports the error `check` ranks first, as the plain search
                    // does, while the dump stops where TLC meets the first: a deadlock
                    // before writing anything from the state, and a successor that fails
                    // to evaluate after the ones the actions before it built
                    if e.failed > 0 {
                        err |= ERR_ENCODING;
                    }
                    // a pruned successor that fails a check stops the run after its level,
                    // ranked as a kept one would be, and the dump after this state
                    err |= e.pruned_err;
                    inv = first_failure(inv, e.pruned_inv);
                    if e.dead {
                        err |= ERR_DEADLOCK;
                        dump.stopped = true;
                    }
                    // TLC ranks a state whose successors the CONSTRAINT all pruned too; one
                    // that failed is ranked only by the edges written before its failure,
                    // as the pruned ones' places among them are not known
                    if e.failed == 0
                        && e.gen_all > e.gen_in
                        && let Some(w) = dump.live()
                    {
                        w.rank(e.fp);
                    }

                    for s in &chunk.succ[e.first..e.first + e.len] {
                        if s.before_failure == 0 {
                            dump.stopped = true;
                        }
                        let new = seen.insert(s.fp);
                        if let Some(c) = cov.as_deref_mut() {
                            c.step(s.slot, s.mult, new);
                        }

                        // TLC stops at the first of a violating state's repeats, and at the
                        // first step that fails a [][A]_v conjunct
                        let stops = new && s.inv != 0;
                        let mut fails = false;
                        if let Some(w) = dump.live() {
                            fails = action_stop && fails_action::<P>(from, &s.t, &mut bits);
                            let mult = if stops || fails {
                                1
                            } else {
                                s.before_failure
                            };
                            w.edge(e.fp, s.fp, P::meta().slot_names[s.slot as usize], mult)?;
                            if new {
                                w.node::<P>(s.fp, &s.t)?;
                            }
                        }
                        dump.stopped |= fails;

                        if new {
                            next.push(s.t);
                            if stops {
                                err |= ERR_INVARIANT;
                                inv = first_failure(inv, s.inv);
                                dump.stopped = true;
                            }
                        }
                    }
                    if e.failed > 0 || e.pruned_err != 0 {
                        dump.stopped = true;
                    }
                }
            }
        }

        tot.distinct += next.len() as u64;
        dump.level()?;
        // a level's errors stop the run once it is expanded, as in the plain search
        if let Err(e) = check::<P>(err, inv) {
            return Ok(Ended::Spec(e));
        }
        level = next;
    }

    let secs = start.elapsed().as_secs_f64();
    Ok(Ended::Done(summary::<P>(
        "cpu",
        &tot,
        secs,
        json!({"threads": threads, "inline": inline, "search": "labeled"}),
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checkpoint::CheckpointArgs;
    use crate::generated::{AutoArgs, CpuBfs, Models, TraceArgs, with_spec};
    use crate::spill::SpillArgs;

    fn run_model(model: &str, threads: usize, diag: &DiagArgs) -> Value {
        let args = GenArgs {
            model: Some(model.into()),
            lib: None,
            installed: false,
            inline: false,
            skip_liveness: false,
            no_deadlock: false,
            liveness_engine: Default::default(),
            symmetry_liveness: Default::default(),
            live_caps: Default::default(),
            trace: TraceArgs {
                trace: false,
                no_trace: true,
                trace_limit: 1 << 20,
            },
        };
        let (spill, ck, auto) = (SpillArgs::default(), CheckpointArgs::default(), AutoArgs::default());
        let bfs = CpuBfs {
            args: &args,
            threads,
            slots: None,
            compact: None,
            spill: &spill,
            auto: &auto,
            live_dir: None,
            ck: &ck,
            diag,
        };
        with_spec::<Models, _>(&args, bfs).unwrap().unwrap()
    }

    fn totals(v: &Value) -> [u64; 5] {
        [
            "distinct",
            "generated_all",
            "generated_in_model",
            "depth",
            "widest_level",
        ]
        .map(|k| v[k].as_u64().unwrap())
    }

    /// (action, distinct, generated) per row
    fn rows(v: &Value) -> Vec<(String, u64, u64)> {
        v["coverage"]["actions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| {
                (
                    r["action"].as_str().unwrap().to_string(),
                    r["distinct"].as_u64().unwrap(),
                    r["generated"].as_u64().unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn coverage_of_ewd998_matches_tlc_and_the_plain_search() {
        let plain = run_model("ewd998_n3", 4, &DiagArgs::default());
        assert!(plain.get("coverage").is_none());
        let cov = DiagArgs {
            dump_dot: None,
            coverage: true,
            ..DiagArgs::default()
        };
        let one = run_model("ewd998_n3", 1, &cov);
        let four = run_model("ewd998_n3", 4, &cov);
        // TLC 2026.11.28, one worker: 11238019 generated, 1520618 distinct, depth 59, and its
        // StateConstraint coverage line 9631005:11238019 counts the successors it kept
        assert_eq!(totals(&one), totals(&plain));
        assert_eq!(totals(&four), totals(&plain));
        assert_eq!(
            &totals(&plain)[..4],
            &[1_520_618, 11_238_019, 9_631_005, 59]
        );

        // which action meets a state first follows the search order, which is the same for
        // any thread count
        let r = rows(&four);
        assert_eq!(r, rows(&one));
        // TLC's -coverage generated counts, less the 1607014 of SendMsg's that the
        // CONSTRAINT pruned, which no action is credited with here
        let generated: Vec<(&str, u64)> = r.iter().map(|(a, _, g)| (a.as_str(), *g)).collect();
        assert_eq!(
            generated,
            [
                ("Init", 192),
                ("InitiateProbe", 1_541_940),
                ("PassToken", 373_492),
                ("SendMsg", 4_246_146 - 1_607_014),
                ("RecvMsg", 2_953_176),
                ("Deactivate", 2_123_073)
            ]
        );
        assert_eq!(four["coverage"]["constraint_pruned"], 1_607_014);
        assert_eq!(r.iter().map(|(_, d, _)| d).sum::<u64>(), 1_520_618);
        // TLC credits Init and InitiateProbe with these; the other actions' split depends on
        // the order Init's states are listed in, which differs from TLC's
        assert_eq!((r[0].1, r[1].1), (192, 1464));
    }

    /// A dump's states, each with whether it is initial
    type Nodes = Vec<(i64, bool)>;
    /// A dump's transitions, each with its action
    type Edges = Vec<(i64, i64, String)>;

    /// The nodes and edges of a dump, checking each line is one this writer makes
    fn parse_dot(text: &str) -> (Nodes, Edges) {
        let body = text.strip_prefix("strict digraph DiskGraph {\nnode [shape=box,style=rounded]\nnodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n").unwrap().strip_suffix("}\n}\n").unwrap();
        let (mut nodes, mut edges) = (Vec::new(), Vec::new());
        for line in body.lines() {
            if line.starts_with("{rank = same; ") && line.ends_with(";}") {
                continue;
            }

            let (head, attrs) = line
                .split_once(" [label=\"")
                .unwrap_or_else(|| panic!("not a node or edge: {line}"));
            match head.split_once(" -> ") {
                Some((a, b)) => {
                    let label = attrs
                        .strip_suffix("\",color=\"black\",fontcolor=\"black\"];")
                        .unwrap();
                    edges.push((a.parse().unwrap(), b.parse().unwrap(), label.to_string()));
                }
                None => {
                    let init = attrs.ends_with("\",style = filled]");
                    assert!(init || attrs.ends_with("\"];"), "{line}");
                    nodes.push((head.parse().unwrap(), init));
                }
            }
        }

        (nodes, edges)
    }

    #[test]
    fn dump_holds_every_state_and_transition() {
        let dir = std::env::temp_dir().join(format!("warpspec-dump-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for model in ["german_control", "voting", "ewd998big_n2"] {
            let dot = dir.join(format!("{model}.dot"));
            let v = run_model(
                model,
                4,
                &DiagArgs {
                    dump_dot: Some(dot.clone()),
                    coverage: true,
                    ..DiagArgs::default()
                },
            );
            let plain = run_model(model, 4, &DiagArgs::default());
            assert_eq!(totals(&v), totals(&plain), "{model}");
            let text = std::fs::read_to_string(&dot).unwrap();
            let (nodes, edges) = parse_dot(&text);
            let [distinct, _, gen_in, ..] = totals(&v);
            // a state once, an edge per successor the CONSTRAINT kept besides Init's states
            assert_eq!(nodes.len() as u64, distinct, "{model}");
            let inits = v["init"].as_u64().unwrap();
            assert_eq!(edges.len() as u64, gen_in - inits, "{model}");
            assert_eq!(
                nodes.iter().filter(|n| n.1).count() as u64,
                rows(&v)[0].1,
                "{model}"
            );
            let known: HashSet<i64> = nodes.iter().map(|n| n.0).collect();
            assert!(
                edges
                    .iter()
                    .all(|(a, b, l)| known.contains(a) && known.contains(b) && !l.is_empty()),
                "{model}"
            );
            assert_eq!(v["dump_dot"]["nodes"], distinct);
            assert_eq!(v["dump_dot"]["edges"], edges.len() as u64);
            // a level of several chunks is split across the threads, and the file is the same
            // as one thread writes
            if model == "ewd998big_n2" {
                assert!(totals(&v)[4] > (CHUNK * 4) as u64);
            }
            let one = dir.join(format!("{model}-1.dot"));
            run_model(
                model,
                1,
                &DiagArgs {
                    dump_dot: Some(one.clone()),
                    coverage: false,
                    ..DiagArgs::default()
                },
            );
            assert!(std::fs::read(&one).unwrap() == text.as_bytes(), "{model}");
            // the plain dump lists the same states, numbered in the order the DOT meets them
            let states = dir.join(format!("{model}.dump"));
            let s = run_model(
                model,
                4,
                &DiagArgs {
                    dump_states: Some(states.clone()),
                    ..DiagArgs::default()
                },
            );
            assert_eq!(s["dump_states"]["states"], distinct, "{model}");
            let listed = std::fs::read_to_string(&states).unwrap();
            let heads: Vec<&str> = listed.lines().filter(|l| l.starts_with("State ")).collect();
            assert_eq!(heads.len() as u64, distinct, "{model}");
            assert_eq!((heads[0], heads[heads.len() - 1]), ("State 1:", &*format!("State {distinct}:")), "{model}");
            assert!(listed.ends_with("\n\n"), "{model}");
            // the coverage counts the same transitions
            assert_eq!(
                rows(&v)[1..].iter().map(|r| r.2).sum::<u64>(),
                edges.len() as u64,
                "{model}"
            );
        }

        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn small_batches_write_the_same_dump_and_coverage() {
        type P = crate::generated::ewd998big_n2::Params;
        let dir = std::env::temp_dir().join(format!("warpspec-batch-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let whole = dir.join("whole.dot");
        let v = run_model(
            "ewd998big_n2",
            4,
            &DiagArgs {
                dump_dot: Some(whole.clone()),
                coverage: true,
                ..DiagArgs::default()
            },
        );
        // a budget of one byte merges each level a chunk a worker at a time
        let small = dir.join("small.dot");
        let mut cov = Coverage::new::<P>();
        let mut dump = Dump {
            w: Some(DumpWriter::create(&small, Format::Dot { labels: true, colorize: false }).unwrap()),
            stopped: false,
        };
        let Ended::Done(out) =
            search::<P>(false, P::meta().check_deadlock, 4, Bound::default(), 1, Some(&mut cov), &mut dump).unwrap()
        else {
            panic!("ewd998big_n2 has no violation");
        };
        dump.w.unwrap().finish().unwrap();
        assert!(totals(&v)[4] > (CHUNK * 4) as u64);
        assert_eq!(totals(&out), totals(&v));
        assert_eq!(cov.json(), v["coverage"]);
        assert!(std::fs::read(&small).unwrap() == std::fs::read(&whole).unwrap());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn liveness_model_reports_coverage_with_its_verdict() {
        let v = run_model(
            "live_stayslow",
            2,
            &DiagArgs {
                dump_dot: None,
                coverage: true,
                ..DiagArgs::default()
            },
        );
        assert_eq!(v["status"], "liveness_violated");
        let r = rows(&v);
        assert_eq!(r[0], ("Init".to_string(), 1, 1));
        assert_eq!(
            r.iter().map(|x| x.1).sum::<u64>(),
            v["distinct"].as_u64().unwrap()
        );
    }

    #[test]
    fn repeated_successors_pair_with_their_slots() {
        let mut got = Vec::new();
        // slot 0 builds [1] twice; slot 1 builds [2] once and slot 2 three times, as
        // MultiLabel's A and B do; slot 3 builds [3]
        align(
            &[[1u64], [1], [2], [2], [2], [2], [3]],
            &[(0, [1]), (0, [1]), (1, [2]), (2, [2]), (2, [2]), (2, [2]), (3, [3])],
            |k, m, t| got.push((k, m, t[0])),
        )
        .unwrap();
        assert_eq!(got, [(0, 2, 1), (1, 1, 2), (2, 3, 2), (3, 1, 3)]);
        assert!(align(&[[1u64]], &[(0, [2])], |_, _, _| {}).is_err());
        assert!(align(&[[1u64], [2]], &[(0, [1])], |_, _, _| {}).is_err());
    }
}
