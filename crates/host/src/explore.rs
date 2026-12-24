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

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Report, Result, eyre};
use serde_json::{Value, json};

use crate::check_order::{
    ActionFail, KeepCallStack, LevelTotals, PrunedCheck, PrunedSafety, StepTo, is_fatal_invariant, keep_call_stack_after,
    overflow_generated_at, with_keep_call_stack,
};
use crate::coverage::Coverage;
use crate::dump::{DumpWriter, Format};
use crate::witness::WitnessLog;
use crate::generated::{
    Fault, GenArgs, GenSink, NextOverflow, OverflowAction, Raised, Spec, Stopped, TraceRebuild, check, first_failure, init_error,
    summary,
};
use crate::trace::{self, FpMap, FpSet, PropertyKind, PrunedChecks};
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
    /// Write the states and steps TLC evaluates the cfg's `_POSSIBLE` predicates on to PATH,
    /// up to where one-worker TLC stops, as JSON lines the generator counts them over
    #[arg(long, value_name = "PATH")]
    pub possible_log: Option<PathBuf>,
}

impl DiagArgs {
    /// Whether the run needs this search
    pub fn any(&self) -> bool {
        self.dump().is_some() || self.coverage || self.possible_log.is_some()
    }

    /// What asked for this search and why it cannot run a model, for a refusal
    pub fn cannot_run(&self) -> &'static str {
        match self.dump().is_some() || self.coverage {
            true => "--dump-dot and --coverage do not run as TLC does",
            false => "the search that counts the cfg's _POSSIBLE predicates does not run as TLC does",
        }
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

/// What `successors` reports for one state, each event with its place among the successors
/// TLC generates, counted from 1: the successors the CONSTRAINT keeps, in order, each as many
/// times as TLC generates it, how many failed to evaluate, how many of `kept` came before the
/// first that failed, and the codes of the checks TLC still makes on the pruned ones that
/// failed
struct Record<St> {
    kept: Vec<St>,
    /// Each copy in `kept`'s place
    kept_at: Vec<u64>,
    gen_all: u64,
    failed: u64,
    failed_at: Option<usize>,
    /// The place of the first that failed, which a slot too wide to count reports after the
    /// copy it built
    failed_gen: Option<u64>,
    /// Each pruned copy's code and the successors generated when it was reported, after
    /// every copy of its slot
    pruned: Vec<(u32, u64)>,
}

impl<St> Record<St> {
    fn clear(&mut self) {
        self.kept.clear();
        self.kept_at.clear();
        self.gen_all = 0;
        self.failed = 0;
        self.failed_at = None;
        self.failed_gen = None;
        self.pruned.clear();
    }
}

impl<St: Copy> GenSink<St> for Record<St> {

    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: &St) {
        self.kept.push(*s);
        self.kept_at.push(self.gen_all);
    }

    fn overflow(&mut self) {
        self.failed += 1;
        self.failed_at.get_or_insert(self.kept.len());
        self.failed_gen.get_or_insert(self.gen_all);
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push((code, self.gen_all));
    }
}

/// One successor: the slot that built it, its first copy's place among the successors TLC
/// generates, how many times TLC generates it and how many of those come before the first
/// successor that failed to evaluate, its fingerprint, and its `invariants_hold` code when it
/// was not visited before its level was expanded
struct Succ<St, K> {
    slot: u32,
    at: u64,
    mult: u32,
    /// `mult` when none failed
    before_failure: u32,
    t: St,
    fp: K,
    inv: u32,
}

/// One expanded state
struct Expanded<K> {
    fp: K,
    gen_all: u64,
    gen_in: u64,
    /// Successors that failed to evaluate, which stop the run
    failed: u64,
    /// The place of the first of them among the successors TLC generates
    failed_gen: Option<u64>,
    /// The error bits and lowest invariant code of the checks its pruned successors failed,
    /// which stop the run as on a kept successor
    pruned_err: u64,
    pruned_inv: u32,
    dead: bool,
    /// Its successors, a range of its chunk's `succ`
    first: usize,
    len: usize,
    /// Its pruned successors that failed a check, a range of its chunk's `pruned`
    pruned_first: usize,
    pruned_len: usize,
}

struct Chunk<St, K> {
    states: Vec<Expanded<K>>,
    succ: Vec<Succ<St, K>>,
    /// The first copy of each pruned successor that failed a check: its place among its
    /// state's successors and its code
    pruned: Vec<(u64, u32)>,
}

/// States expanded per task
const CHUNK: usize = 256;
/// The bytes of expanded states and successors a batch holds before its workers stop taking
/// chunks; a worker finishes the chunk it holds, so a batch passes it by at most one chunk
/// a worker
const BATCH_BYTES: usize = 256 << 20;

impl<St, K> Chunk<St, K> {
    fn bytes(&self) -> usize {
        self.states.len() * size_of::<Expanded<K>>()
            + self.succ.len() * size_of::<Succ<St, K>>()
            + self.pruned.len() * size_of::<(u64, u32)>()
    }
}

/// Pairs the successors `successors` emitted (`kept`, each copy at its place `kept_at` among
/// the successors TLC generates) with the slots `trace::successors` names (`traced`), both
/// once per copy in the same order, calling `f(slot, mult, t)` for each run of `mult` equal
/// copies one slot built at consecutive places. A successor generated between two equal
/// copies, one the CONSTRAINT prunes or one that fails, splits them, as TLC may stop there
fn align<St: Copy + AsRef<[u64]>>(
    kept: &[St],
    kept_at: &[u64],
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
            .zip(&kept_at[i..])
            .enumerate()
            .take_while(|&(j, (((k, u), v), &g))| {
                k == slot && u.as_ref() == t.as_ref() && v.as_ref() == t.as_ref() && g == kept_at[i] + j as u64
            })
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

/// Sink for [`expand_one_rt`] that checks each new kept successor's invariants inline during
/// `P::successors` (matching TLC's exact interleaved order for `Print`/`PrintT`/`TLCSet`) and
/// halts further runtime effects at the first failure.
struct RtRecord<'a, P: Spec> {
    seen: &'a FpSet<P::Fp>,
    local_seen: FpSet<P::Fp>,
    kept: Vec<P::St>,
    kept_at: Vec<u64>,
    kept_fp: Vec<P::Fp>,
    kept_inv: Vec<u32>,
    gen_all: u64,
    failed: u64,
    failed_at: Option<usize>,
    failed_gen: Option<u64>,
    pruned: Vec<(u32, u64)>,
}

impl<P: Spec> GenSink<P::St> for RtRecord<'_, P> {
    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: &P::St) {
        let fp = P::fp(s);
        let inv = if self.seen.contains(&fp) || !self.local_seen.insert(fp) || crate::rt::halted() {
            0
        } else {
            let code = P::invariants_hold(s);
            if code != 0 {
                crate::rt::halt();
            }
            code
        };
        self.kept.push(*s);
        self.kept_at.push(self.gen_all);
        self.kept_fp.push(fp);
        self.kept_inv.push(inv);
    }

    fn overflow(&mut self) {
        self.failed += 1;
        self.failed_at.get_or_insert(self.kept.len());
        self.failed_gen.get_or_insert(self.gen_all);
        crate::rt::halt();
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push((code, self.gen_all));
        if code != 0 {
            crate::rt::halt();
        }
    }
}

/// Expands a single state `s` in-order for a model with TLC runtime operators (`Print`,
/// `PrintT`, `TLCGet`, `TLCSet`), running `successors` once with inline invariant checking
/// and live effects (halting immediately on the first failure), then muting and restoring
/// registers around `traced_successors` to recover action labels.
fn expand_one_rt<P: Spec>(
    s: &P::St,
    seen: &FpSet<P::Fp>,
    inline: bool,
    deadlock: bool,
) -> Result<Chunk<P::St, P::Fp>> {
    let mut chunk = Chunk {
        states: Vec::with_capacity(1),
        succ: Vec::new(),
        pruned: Vec::new(),
    };
    let mut rec = RtRecord::<P> {
        seen,
        local_seen: FpSet::default(),
        kept: Vec::new(),
        kept_at: Vec::new(),
        kept_fp: Vec::new(),
        kept_inv: Vec::new(),
        gen_all: 0,
        failed: 0,
        failed_at: None,
        failed_gen: None,
        pruned: Vec::new(),
    };
    let before = crate::rt::snapshot();
    let n = P::successors(s, inline, &mut rec);
    let after = crate::rt::snapshot();
    let mut traced = Vec::new();
    let rehearsed_after = {
        let mut local_seen2 = FpSet::default();
        let failed_at = rec.failed_at;
        crate::rt::rehearse(|| {
            crate::rt::restore(&before);
            crate::rt::expand_begin();
            if failed_at == Some(0) {
                crate::rt::halt();
            }
            P::traced_successors(s, &mut |k, t| {
                let fp = P::fp(t);
                if !seen.contains(&fp) && local_seen2.insert(fp) && !crate::rt::halted() {
                    let code = P::invariants_hold(t);
                    if code != 0 {
                        crate::rt::halt();
                    }
                }
                traced.push((k, *t));
                if failed_at == Some(traced.len()) {
                    crate::rt::halt();
                }
            });
            crate::rt::snapshot()
        })
    };
    crate::rt::restore(&after);
    if rehearsed_after != after {
        return Err(eyre!(
            "checker error: runtime register state diverged while recovering action labels"
        ));
    }
    let failed_at = rec.failed_at.unwrap_or(usize::MAX);
    let mut at = 0;
    align(&rec.kept, &rec.kept_at, &traced, |slot, mult, t| {
        let first_idx = at;
        let before_failure = failed_at.saturating_sub(at).min(mult as usize) as u32;
        at += mult as usize;
        let fp = rec.kept_fp[first_idx];
        let inv = rec.kept_inv[first_idx..at].iter().copied().find(|&c| c != 0).unwrap_or(0);
        chunk.succ.push(Succ {
            slot,
            at: rec.kept_at[first_idx],
            mult,
            before_failure,
            t: *t,
            fp,
            inv,
        });
    })?;
    let (mut pruned_err, mut pruned_inv) = (0, 0);
    let mut i = 0;
    while i < rec.pruned.len() {
        let (code, end) = rec.pruned[i];
        let run = rec.pruned[i..].iter().take_while(|&&(_, e)| e == end).count();
        chunk.pruned.push((end + 1 - run as u64, code));
        for &(c, _) in &rec.pruned[i..i + run] {
            PrunedCheck::parse(c).fold_safety(&mut pruned_err, &mut pruned_inv);
        }
        i += run;
    }
    chunk.states.push(Expanded {
        fp: P::fp(s),
        gen_all: rec.gen_all,
        gen_in: rec.kept.len() as u64,
        failed: rec.failed,
        failed_gen: rec.failed_gen,
        pruned_err,
        pruned_inv,
        dead: n == 0 && deadlock,
        first: 0,
        len: chunk.succ.len(),
        pruned_first: 0,
        pruned_len: chunk.pruned.len(),
    });
    Ok(chunk)
}

/// Expands `states`, one chunk of a level; `seen` is the visited set before the level, and
/// `deadlock` whether a state with no successor deadlocks
fn expand_chunk<P: Spec>(
    states: &[P::St],
    seen: &FpSet<P::Fp>,
    inline: bool,
    deadlock: bool,
) -> Result<Chunk<P::St, P::Fp>> {
    let mut chunk = Chunk {
        states: Vec::with_capacity(states.len()),
        succ: Vec::new(),
        pruned: Vec::new(),
    };
    let mut rec = Record {
        kept: Vec::new(),
        kept_at: Vec::new(),
        gen_all: 0,
        failed: 0,
        failed_at: None,
        failed_gen: None,
        pruned: Vec::new(),
    };
    let mut traced = Vec::new();
    for s in states {
        rec.clear();
        traced.clear();
        let n = P::successors(s, inline, &mut rec);
        P::traced_successors(s, &mut |k, t| traced.push((k, *t)));
        let first = chunk.succ.len();
        // TLC tries the actions in the order `successors` does, so it writes the copies
        // emitted before the first failure
        let failed_at = rec.failed_at.unwrap_or(usize::MAX);
        let mut at = 0;
        align(&rec.kept, &rec.kept_at, &traced, |slot, mult, t| {
            let before_failure = failed_at.saturating_sub(at).min(mult as usize) as u32;
            at += mult as usize;
            let fp = P::fp(t);
            // a state visited before this level cannot be new, so its invariants wait
            let inv = if seen.contains(&fp) {
                0
            } else {
                P::invariants_hold(t)
            };
            chunk.succ.push(Succ {
                slot,
                at: rec.kept_at[at - mult as usize],
                mult,
                before_failure,
                t: *t,
                fp,
                inv,
            });
        })?;
        let (mut pruned_err, mut pruned_inv) = (0, 0);
        let pruned_first = chunk.pruned.len();
        // a slot reports its pruned copies' codes once each after generating them all, so a
        // run of codes reported at one count is a slot's, and TLC stops at its first copy
        let mut i = 0;
        while i < rec.pruned.len() {
            let (code, end) = rec.pruned[i];
            let run = rec.pruned[i..].iter().take_while(|&&(_, e)| e == end).count();
            chunk.pruned.push((end + 1 - run as u64, code));
            for &(c, _) in &rec.pruned[i..i + run] {
                PrunedCheck::parse(c).fold_safety(&mut pruned_err, &mut pruned_inv);
            }
            i += run;
        }
        chunk.states.push(Expanded {
            fp: P::fp(s),
            gen_all: rec.gen_all,
            gen_in: rec.kept.len() as u64,
            failed: rec.failed,
            failed_gen: rec.failed_gen,
            pruned_err,
            pruned_inv,
            dead: n == 0 && deadlock,
            first,
            len: chunk.succ.len() - first,
            pruned_first,
            pruned_len: chunk.pruned.len() - pruned_first,
        });
    }

    Ok(chunk)
}

/// The slots that built the `pruned` successors of `s` the constraints prune, each with how
/// many, as the model's ordered walk names them. None where it has no such walk or the walk
/// does not find as many, and where the search writes registers, which another walk of `s`
/// could read differently
fn pruned_slots<P: Spec>(s: &P::St, pruned: u64) -> Option<Vec<(u32, u64)>> {
    use crate::generated::{BuildOutcome, OrderedWalk, writes_registers};
    if writes_registers::<P>() {
        return None;
    }
    let mut slots = Vec::new();
    let end = crate::rt::rehearse(|| {
        crate::rt::expand_begin();
        P::ordered_builds(s, &mut |b| {
            if let BuildOutcome::Pruned { .. } = b.outcome {
                slots.push((b.slot, u64::from(b.copies)));
            }
            false
        })
    });
    let found: u64 = slots.iter().map(|(_, n)| n).sum();
    (matches!(end, OrderedWalk::Walked(_)) && found == pruned).then_some(slots)
}

/// Expands chunks of `level` on up to `threads` workers until they hold `budget` bytes; the
/// chunks expanded, which cover a prefix of `level`, in level order
fn expand<P: Spec>(
    level: &[P::St],
    seen: &FpSet<P::Fp>,
    inline: bool,
    deadlock: bool,
    threads: usize,
    budget: usize,
) -> Result<Vec<Chunk<P::St, P::Fp>>> {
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
    let mut outs: crate::generated::Placed<Result<Chunk<P::St, P::Fp>>> = std::thread::scope(|sc| {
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

/// The dump and the witness log, written up to where one-worker TLC stops, and that stop
/// once the search has met it
struct Dump<St> {
    w: Option<DumpWriter>,
    witness: Option<WitnessLog>,
    first: FirstStop<St>,
}

/// One-worker TLC's totals where it stops its search, which it reports after the failure
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AtStop {
    /// The level of the deepest state it found
    depth: u64,
    generated: u64,
    distinct: u64,
    /// States queued and not yet expanded
    queue: u64,
    /// Distinct initial states
    init: u64,
    /// Initial states Init generated, pruned and duplicate ones too
    init_generated: u64,
}

impl AtStop {
    fn json(self) -> Value {
        json!({
            "depth": self.depth,
            "generated": self.generated,
            "distinct": self.distinct,
            "queue": self.queue,
            "init": self.init,
            "init_generated": self.init_generated,
        })
    }
}

/// The failure one-worker TLC stops its search at
#[derive(Clone, Copy, Debug)]
enum Failure<St> {
    /// A state with no successor, which TLC reports before expanding any later one
    Deadlock,
    /// A new successor, or a pruned one, fails the invariant with this `invariants_hold` code,
    /// the first it fails
    Invariant(u32),
    /// The step from `from` fails a PROPERTY's `[][A]_v` conjunct
    Action {
        fail: ActionFail,
        from: St,
        to: StepTo<St>,
    },
    /// A successor raised an error TLC raises too as it generates it, the first failure of the
    /// state it expanded, where TLC stops with that error and the trace to that state
    Raised,
}

impl<St> Failure<St> {
    /// Whether TLC stops here with `keepCallStack` set, to replay the state it expanded
    /// (`Worker.doNextFailed`): an error, not a violation or a deadlock
    fn keeps_call_stack(&self) -> bool {
        match self {
            Self::Raised | Self::Action { fail: ActionFail::Error(_), .. } => true,
            Self::Invariant(code) => is_fatal_invariant(*code),
            Self::Deadlock | Self::Action { fail: ActionFail::Violated(_), .. } => false,
        }
    }
}

/// What TLC meets after its stop as it prints the trace to it: it rebuilds the trace's last
/// step from the state before it action by action, so it meets a failure of a later
/// successor of that state again when that is in the stop's own action, or hits `StateVec`'s
/// cap (`TLCGlobals.setBound`, TLC's `-maxSetSize`) when an action reached rebuilding that
/// step generates more copies, and throws `Too many possible next states for the last state
/// in the trace.`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rebuild {
    /// Nothing: TLC prints the whole trace
    Clean,
    /// A later successor left the encoding, or the model does not say how it failed, in the
    /// stop's own action or one the search cannot tell is later: a wider layout settles
    /// whether TLC meets an error there
    Encoding,
    /// A later successor in the stop's own action raised this error TLC raises too: TLC keeps
    /// its verdict, prints the states up to the step's source, then fails with it
    Raised(Raised),
    /// An action reached rebuilding the step generates more than `-maxSetSize` copies: TLC keeps its verdict, prints the states before that step, throws
    /// `Too many possible next states`, and skips postconditions and `-dumpTrace`
    TooManyNextStates,
    /// Whether TLC can rebuild the trace's last step cleanly is unknown (e.g., an ABI model
    /// omitted `overflow_next` after a pruning fault, or pruned copies across multiple actions
    /// could pass `-maxSetSize`)
    Unknown,
}

/// Whether TLC hits its `StateVec` cap (`cap` copies in one action, `-maxSetSize`) rebuilding
/// the step from `e` to `stop_slot`
fn rebuild_cap<St: Copy, K>(meta: &crate::generated::SpecMeta, succs: &[Succ<St, K>], e: &Expanded<K>, stop_slot: Option<u32>, cap: u64) -> Rebuild {
    if e.gen_all <= cap {
        return Rebuild::Clean;
    }
    let reached = |slot: u32| match stop_slot {
        Some(k) => slot <= k || meta.action_key(slot) == meta.action_key(k),
        None => true,
    };
    let mut by_action: Vec<(crate::generated::ActionKey, u64)> = Vec::new();
    for s in succs {
        if !reached(s.slot) {
            continue;
        }
        let name = meta.action_key(s.slot);
        if let Some((_, count)) = by_action.iter_mut().find(|(n, _)| *n == name) {
            *count = count.saturating_add(u64::from(s.mult));
        } else {
            by_action.push((name, u64::from(s.mult)));
        }
    }
    let max_kept = by_action.iter().map(|(_, c)| *c).max().unwrap_or(0);
    if max_kept > cap {
        return Rebuild::TooManyNextStates;
    }
    // `Tool.getNextStates(action, s)` runs without constraints, so pruned copies also enter
    // `StateVec`
    let non_failed = e.gen_all.saturating_sub(e.failed);
    if non_failed > cap {
        let single_action = meta.single_action();
        if single_action {
            return Rebuild::TooManyNextStates;
        }
        let pruned = non_failed.saturating_sub(e.gen_in);
        if max_kept.saturating_add(pruned) > cap {
            return Rebuild::Unknown;
        }
    }
    Rebuild::Clean
}

/// Where one-worker TLC stops in a level, which the search places among the successors in
/// the order TLC generates them
#[derive(Clone, Copy, Debug)]
struct Stop<St> {
    failure: Failure<St>,
    /// TLC's totals there
    at: AtStop,
    /// What TLC meets printing the trace to it
    rebuild: Rebuild,
    /// Whether TLC's liveness step on the state it expanded leaves the replay of that state
    keep: KeepCallStack,
}

/// How far the search knows where one-worker TLC stops: TLC stops at the first failure it
/// meets, while the search meets every failure of the level before it ranks them
#[derive(Clone, Copy, Debug)]
enum FirstStop<St> {
    /// No failure so far
    Clear,
    /// The only distinct initial state that fails an invariant, with its `invariants_hold`
    /// code; TLC checks every initial state before its search
    Init(u32),
    /// The first failure among a level's successors
    Placed(Stop<St>),
    /// A successor that left the encoding, or failed in a way the model does not name, comes
    /// first, which may be only the encoding's limit, past which TLC goes on; or more than
    /// one initial state fails and the order TLC computes them in is not known. The failures
    /// are ranked as the plain search ranks them, and a witness log says it is inexact
    Unplaced,
}

impl<St> FirstStop<St> {
    fn clear(&self) -> bool {
        matches!(self, Self::Clear)
    }

    /// The error bits and invariant code a level whose failures are `err` and lowest `inv`
    /// stops with: TLC's first stop when the search placed it, and an encoding failure beside
    /// it that TLC may meet printing the trace. An error raised computing a successor is the
    /// encoding bit alone, whose trace leads to the first state the search expands with one,
    /// the stop's own, as no state before it in the search's order had a failing successor
    fn reported(&self, err: u64, inv: u32) -> (u64, u32) {
        let beside = |s: &Stop<St>| match s.rebuild {
            Rebuild::Encoding => ERR_ENCODING,
            Rebuild::Clean | Rebuild::Raised(_) | Rebuild::TooManyNextStates | Rebuild::Unknown => 0,
        };
        match self {
            Self::Init(code) => (ERR_INVARIANT, *code),
            Self::Placed(s @ Stop { failure: Failure::Deadlock, .. }) => (ERR_DEADLOCK | beside(s), 0),
            Self::Placed(s @ Stop { failure: Failure::Invariant(code), .. }) => (ERR_INVARIANT | beside(s), *code),
            Self::Placed(Stop { failure: Failure::Raised, .. }) => (ERR_ENCODING, 0),
            Self::Placed(Stop { failure: Failure::Action { .. }, .. }) | Self::Clear | Self::Unplaced => (err, inv),
        }
    }

    /// `e`, the run's stop at this, with why TLC fails (or may fail) printing its trace
    fn with_rebuild(&self, e: Report) -> Report {
        let e = match self {
            Self::Placed(Stop { keep, .. }) => with_keep_call_stack(e, *keep),
            _ => e,
        };
        let rebuild = match self {
            Self::Placed(Stop { rebuild: Rebuild::Raised(r), .. }) => Some(TraceRebuild::Raised(*r)),
            Self::Placed(Stop { rebuild: Rebuild::TooManyNextStates, .. }) => Some(TraceRebuild::TooManyNextStates),
            Self::Placed(Stop { rebuild: Rebuild::Unknown, .. }) => Some(TraceRebuild::Unknown),
            _ => None,
        };
        match e.downcast::<Stopped>() {
            Ok(mut s) => {
                s.rebuild = rebuild;
                Report::new(s)
            }
            Err(e) => e,
        }
    }

    /// TLC's totals at a stop among the successors of a level
    fn at(&self) -> Option<AtStop> {
        match self {
            Self::Placed(s) => Some(s.at),
            Self::Clear | Self::Init(_) | Self::Unplaced => None,
        }
    }
}

/// How the search ended, apart from a failure of the runner itself
enum Ended<St> {
    /// It met every reachable state, or every level up to its bound
    Done(Value),
    /// The spec stopped it, as it stops the plain search: a failed invariant, a deadlock, or
    /// a successor that failed to evaluate
    Spec(Report),
    /// The first failure is the step from `from` to `to`, which fails a `[][A]_v` conjunct as
    /// `fail` says: the run's summary, TLC's totals at the step, and the behavior to `from`
    Action {
        out: Value,
        fail: ActionFail,
        from: St,
        to: StepTo<St>,
        at: AtStop,
        keep: KeepCallStack,
        behavior: Result<Vec<St>>,
    },
}

impl<St> Dump<St> {
    fn live(&mut self) -> Option<&mut DumpWriter> {
        if self.first.clear() { self.w.as_mut() } else { None }
    }

    fn witness(&mut self) -> Option<&mut WitnessLog> {
        if self.first.clear() { self.witness.as_mut() } else { None }
    }

    fn level(&mut self) -> Result<()> {
        match self.live() {
            Some(w) => w.level(),
            None => Ok(()),
        }
    }

    /// Meets `stop` in TLC's order, which is the first stop if none came before it
    fn meet(&mut self, stop: FirstStop<St>) {
        if self.first.clear() {
            self.first = stop;
        }
    }
}

/// The search's diagnostics, as fields of the runner's JSON object
fn diagnostics<St>(cov: Option<&Coverage>, dump: Dump<St>) -> Result<Value> {
    let mut out = json!({});
    if let Some(c) = cov {
        out["coverage"] = c.json();
    }

    if let Some(w) = dump.w {
        let (field, report) = w.finish()?;
        out[field] = report;
    }

    if let Some(w) = dump.witness {
        w.finish()?;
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

impl Diagnosed {
    pub fn inner(&self) -> &Report {
        &self.inner
    }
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

/// `e` carrying `diag`: a run the spec stopped keeps its counterexample beside it, with
/// one-worker TLC's totals where it stops (`at_stop`) when the search knows them
fn with_diag(e: Report, diag: Value, at_stop: Option<AtStop>) -> Report {
    match e.downcast::<Stopped>() {
        Ok(mut s) => {
            // a breadth-first stop has no summary, so the runner gives TLC's totals at the stop
            // from the failing level's counts only when it has none; the diagnostics fill it,
            // so those counts go in here, TLC's own where the search placed the stop
            // the counts the failing level started from are not TLC's at its stop, so a stop
            // the search did not place has no totals
            let base = s.summary.take().unwrap_or_else(|| match (at_stop, crate::progress::last_level()) {
                (Some(at), _) => json!({ "stopped_bfs": at.json() }),
                (None, Some(_)) => crate::generated::unknown_totals("the search did not place TLC's stop among the level's successors"),
                (None, None) => json!({}),
            });
            s.summary = Some(merged(base, &diag));
            Report::new(s)
        }
        Err(inner) => Report::new(Diagnosed {
            diagnostics: diag,
            inner,
        }),
    }
}

/// Where the search stops when the liveness pass ran, and what it checks
#[derive(Clone, Copy, Default)]
struct Bound {
    /// The levels it expands: the liveness pass's
    levels: Option<u64>,
    /// Whether it checks each step against the PROPERTIES' `[][A]_v` conjuncts, as TLC does
    /// when it checks them
    actions: bool,
}

/// The first `[][A]_v` conjunct the step `s -> t` fails or cannot evaluate, as the liveness
/// pass decides it; `bits` is scratch space
fn fails_action<P: Spec>(s: &P::St, t: &P::St, bits: &mut Vec<u64>) -> Option<ActionFail> {
    bits.resize(P::meta().live.step_atoms.div_ceil(64).max(1), 0);
    crate::generated::action_fail::<P>(s, t, bits)
}

use warpspec_abi::check_order::OtherSuccessor as Other;

/// A state's failing successors that are not kept, in the order TLC generates them
struct Others<'a> {
    pruned: &'a [(u64, u32)],
    failed: Option<u64>,
}

impl Others<'_> {
    /// The next of them TLC generates before its `g`th successor; a pruned slot reports its
    /// codes before a slot too wide to count reports its failure
    fn before(&mut self, g: u64) -> Option<Other> {
        let event = Other::before(g, self.pruned.first().copied(), self.failed)?;
        match event {
            Other::Pruned(..) => self.pruned = &self.pruned[1..],
            Other::Failed(_) => self.failed = None,
        }
        Some(event)
    }
}

/// Where TLC stops at `o`, a successor of `from` that is not kept, with `at` its totals there
/// once TLC generated as many successors as it is given, when it stops; and whether `o` failed
/// to evaluate or left the encoding, which TLC meets again as it prints a trace through
/// `from`. A successor that failed is the first of `from`'s to, so the first action the model
/// names failing from `from` is its own: an error TLC raises there stops TLC, while a value
/// past the encoding, or a failure the model does not name, leaves where TLC stops unknown.
/// TLC counts a pruned successor it generated, and one whose CONSTRAINT or ACTION_CONSTRAINT
/// check failed, but not one whose evaluation in Next failed, which it never generated
fn other_stop<P: Spec>(o: Other, from: &P::St, actions: bool, at: &dyn Fn(u64) -> AtStop) -> (Option<FirstStop<P::St>>, bool) {
    match o {
        Other::Failed(g) => match P::overflow_action(from, PrunedChecks::Checked) {
            Some(OverflowAction::Slot { fault, stage, .. }) if Raised::of(Some(fault)).is_some() => {
                let generated = overflow_generated_at(g, stage.is_pruning());
                (Some(FirstStop::Placed(Stop { failure: Failure::Raised, at: at(generated), rebuild: Rebuild::Clean, keep: KeepCallStack::Kept })), true)
            }
            _ => (Some(FirstStop::Unplaced), true),
        },
        Other::Pruned(g, code) => {
            let placed = |failure| Some(FirstStop::Placed(Stop { failure, at: at(g), rebuild: Rebuild::Clean, keep: KeepCallStack::Kept }));
            match PrunedCheck::parse(code) {
            PrunedCheck::Invariant { code: c, .. } => (placed(Failure::Invariant(c)), false),
            PrunedCheck::Truncated => (Some(FirstStop::Unplaced), true),
            // a [][A]_v conjunct is checked only when the liveness pass ran
            PrunedCheck::Property { .. } => match ActionFail::pruned::<P>(code).filter(|_| actions) {
                Some((fail, to)) => (placed(Failure::Action { fail, from: *from, to }), false),
                None => (None, false),
            },
            }
        }
    }
}

type Parents<K> = FpMap<K, K>;

/// The behavior to the state with fingerprint `fp`: each state from the first successor
/// with the next one's fingerprint, as the search met it, from the state `parents` names
fn behavior_to<P: Spec>(parents: &Parents<P::Fp>, fp: P::Fp) -> Result<Vec<P::St>> {
    let mut fps = vec![fp];
    while let Some(&p) = parents.get(fps.last().expect("one fingerprint")) {
        fps.push(p);
    }
    fps.reverse();
    let lost = || eyre!("checker error: the labeled search lost the behavior to a step it stopped at");
    let mut cur = *P::init().iter().find(|s| P::fp(s) == fps[0]).ok_or_else(lost)?;
    let mut states = vec![cur];
    for &fp in &fps[1..] {
        let mut found = None;
        P::traced_successors(&cur, &mut |_, t| {
            if found.is_none() && P::fp(t) == fp {
                found = Some(*t);
            }
        });
        cur = found.ok_or_else(lost)?;
        states.push(cur);
    }
    Ok(states)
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
    // the liveness pass stops after a level, as the safety checks do, or before any level when
    // an initial state fails a PROPERTY, so the search stops after the same level, however the
    // pass ended. It ranks a level's failures, so the search, which checks each step's
    // [][A]_v conjuncts as the pass does, finds the one TLC meets first
    let mut bound = Bound::default();
    let live = if P::meta().live.on && !args.skip_liveness {
        let mut tot = Totals::default();
        let spill = live()?;
        let res = crate::liveness::candidate::<P>(
            args.inline,
            threads,
            !args.trace.no_trace,
            args.deadlock::<P>(),
            &spill,
            &mut tot,
        );
        bound = Bound {
            levels: Some(tot.depth),
            actions: !P::meta().live.action.is_empty(),
        };
        Some(res)
    } else {
        None
    };

    // Only initialize the runtime when `explore::run` is the primary diagnostic search
    // (`diag.any()`); post-stop placement replays (`generated.rs`) call `explore::run` with
    // `DiagArgs::default()` inside `exploring_again`, which has already muted effects.
    let rt_live = diag.any() && P::meta().runtime.is_some();
    let threads = if rt_live {
        crate::generated::rt_begin::<P>(1, crate::generated::InitEffects::InOrder)?
    } else {
        threads
    };
    let mut cov = diag.coverage.then(Coverage::new::<P>);
    let mut dump = Dump {
        w: diag
            .dump()
            .map(|(path, format)| DumpWriter::create(path, format))
            .transpose()?,
        witness: diag.possible_log.as_deref().map(WitnessLog::create).transpose()?,
        first: FirstStop::Clear,
    };
    let res = search::<P>(
        args.inline,
        args.deadlock::<P>(),
        threads,
        rt_live,
        bound,
        BATCH_BYTES,
        args.trace.max_set_size,
        cov.as_mut(),
        &mut dump,
    );
    let at_stop = dump.first.at();
    let d = diagnostics(cov.as_ref(), dump)?;
    match (live, res?) {
        // only the labeled pass proves the path to the first action failure in TLC order
        (_, Ended::Action { out, fail, from, to, at, keep, behavior }) => {
            action_verdict::<P>(out, fail, (&from, to), at, keep, behavior, args.trace)
                .map(|out| merged(out, &d))
                .map_err(|e| with_diag(e, d, None))
        }
        // a stop the search placed among a level's successors is TLC's, which the pass may
        // have ranked below another failure of the level
        (Some(_), Ended::Spec(e)) if at_stop.is_some() => Err(with_diag(e, d, at_stop)),
        (Some(res), _) => res.map(|out| merged(out.publish(), &d)).map_err(|e| with_diag(e, d, None)),
        (None, Ended::Done(out)) => Ok(merged(out, &d)),
        (None, Ended::Spec(e)) => Err(with_diag(e, d, at_stop)),
    }
}

/// The run's JSON object for a step from `from` to `to` that fails a `[][A]_v` conjunct as
/// `fail` says, the first failure TLC meets, with TLC's totals `at` it and, when `behavior` is
/// `Some`, its trace, which goes to stderr as TLC prints it and into the JSON
fn action_verdict<P: Spec>(
    mut out: Value,
    fail: ActionFail,
    step: (&P::St, StepTo<P::St>),
    at: AtStop,
    keep: KeepCallStack,
    behavior: Result<Vec<P::St>>,
    display: crate::generated::TraceArgs,
) -> Result<Value> {
    let (from, to) = step;
    let (status, head) = fail.verdict::<P>(|| match to {
        StepTo::Kept(t) => Fault::from_code(P::step_fault(from, &t)),
        // the pruned step's code says which error the conjunct raised
        StepTo::Pruned { error, .. } => error,
    })?;
    if let (Some(o), Some(f)) = (out.as_object_mut(), status.as_object()) {
        o.extend(f.iter().map(|(k, v)| (k.clone(), v.clone())));
    }
    out["stopped_bfs"] = at.json();
    if keep == KeepCallStack::Cleared {
        out["keep_call_stack"] = json!(KeepCallStack::CLEARED_WIRE);
    }
    {
        let target = trace::Target::Property(PropertyKind::Action, fail.property::<P>());
        let path = behavior.and_then(|mut states| match to {
            StepTo::Kept(t) => {
                states.push(t);
                trace::path_through::<P>(target, states, None)
            }
            StepTo::Pruned { code, .. } => trace::path_through::<P>(target, states, None).and_then(|p| trace::ends_pruned::<P>(p, code)),
        });
        let path = path.map_err(trace::unsupported)?;
        let search = trace::SearchRecovery::Bfs(None, warpspec_abi::trace_recovery::StorageMode::Exact, warpspec_abi::trace_recovery::DeadlockAfterError::NotReported);
        let recovery = trace::decide::<P>(&path, None, display, search);
        if recovery.outcome() != warpspec_abi::trace_recovery::TraceRecoveryOutcome::Succeeded {
            return Err(crate::HostStop::trace_recovery("cannot confirm TLC's recovery of the action property trace").into());
        }
        if !display.no_trace && path.len() as u64 > display.trace_limit {
            eprintln!("no counterexample trace: the trace search passed --trace-limit ({})", display.trace_limit);
        } else if !display.no_trace
            && let Some(rendered) = trace::render_step_failure::<P>(&head, &path).map_err(trace::unsupported)?.display() {
            eprint!("{}", rendered.text);
            out["trace"] = rendered.json;
        }
    }
    Ok(out)
}

/// The search, stopping where `bound` says, in batches of about `budget` bytes, reporting a
/// state with no successor when `deadlock`, and TLC's `StateVec` cap where its trace rebuild
/// passes `max_set_size`; fails only when the runner does
#[allow(clippy::too_many_arguments)]
fn search<P: Spec>(
    inline: bool,
    deadlock: bool,
    threads: usize,
    rt_live: bool,
    bound: Bound,
    budget: usize,
    max_set_size: u64,
    mut cov: Option<&mut Coverage>,
    dump: &mut Dump<P::St>,
) -> Result<Ended<P::St>> {
    let start = Instant::now();
    let mut seen = FpSet::<P::Fp>::default();
    // the state each was first met from, which gives the behavior to a step that fails a
    // [][A]_v conjunct
    let mut parents = bound.actions.then(Parents::default);
    let mut tot = Totals::default();
    let (mut err, mut inv) = (0, 0);
    let mut level = Vec::new();
    // the distinct initial states that fail an invariant: the witness log places TLC's stop
    // only when one does, as which initial states TLC computed before it is otherwise unknown
    let mut init_failing = 0usize;
    // TLCGet("level") reads 0 while the initial states are checked, as in the plain search,
    // whatever level an earlier search in this process stopped at
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    // TLC checks each initial state, kept or pruned, as Init generates it and stops at the
    // first that fails (running Init's effects in order once when runtime operators are live)
    let init_stop = crate::init_order::first_failure::<P>(PrunedChecks::Checked, crate::init_order::Candidates::Distinct);
    let init_snap = rt_live.then(crate::rt::snapshot);
    let init_mute = rt_live.then(|| crate::rt::mute(crate::rt::Mute::All));
    for s in P::init() {
        tot.gen_in += 1;
        let fp = P::fp(s);
        if !seen.insert(fp) {
            continue;
        }

        level.push(*s);
        // counted only to tell the witness log whether which initial state TLC stops at
        // matters to what it evaluated before it; the stop itself is Init's order's
        if P::invariants_hold(s) != 0 {
            init_failing += 1;
        }
    }
    if let Some(snap) = init_snap {
        crate::rt::restore(&snap);
    }
    if let Some(was) = init_mute {
        crate::rt::mute(was);
    }
    // a pruned initial state that fails an invariant, which the witness log cannot place
    let pruned = P::meta().init_pruned.iter().any(|&c| matches!(PrunedCheck::parse(c), PrunedCheck::Invariant { .. }));
    dump.first = match (init_stop, init_failing, pruned) {
        (None, ..) => FirstStop::Clear,
        (Some(stop), 1, false) => FirstStop::Init(stop.fail.inv),
        (Some(_), ..) => FirstStop::Unplaced,
    };
    // a search explored again from Init in its order (`exploring_again`) holds Init's
    // effects pending, which the walk above rehearses only; TLC has done them all once Init's
    // states pass, so the first level reads the registers they set
    if init_stop.is_none() && P::meta().runtime.is_some() {
        crate::rt::start_rest();
    }

    // TLC writes Init's states once they all pass the invariants and, when the liveness pass
    // ran, the PROPERTIES' initial predicates; that pass stops before any level otherwise
    if bound.levels != Some(0)
        && let Some(w) = dump.live()
    {
        for s in &level {
            w.init::<P>(P::fp(s), s)?;
        }
    }

    // TLC evaluates the _POSSIBLE state predicates on each initial state as it computes it,
    // before its invariants and the PROPERTIES' initial predicates, and stops at the first
    // that fails a check, whose place among them is not known here; the liveness pass stops
    // before any level only on an initial state that fails a PROPERTY
    if let Some(w) = dump.witness.as_mut() {
        match dump.first {
            FirstStop::Init(_) => w.init_violated("an initial state fails an invariant")?,
            FirstStop::Unplaced => w.init_unplaced("more than one initial state fails an invariant, or one the CONSTRAINT prunes does, and which of them TLC checks first is not known")?,
            FirstStop::Clear if bound.levels == Some(0) => w.init_violated("an initial state fails a PROPERTY")?,
            FirstStop::Clear | FirstStop::Placed(_) => {
                for s in P::init() {
                    w.init::<P>(s)?;
                }
            }
        }
    }

    // Init's states the CONSTRAINT rejects still count as generated, as in TLC
    tot.gen_all += P::meta().init_generated;
    tot.init = level.len() as u64;
    tot.distinct = tot.init;
    let init = tot.init;
    if let Some(c) = cov.as_deref_mut() {
        c.init(P::meta().init_generated, tot.distinct);
    }

    if let Some(stop) = init_stop
        && let Err(e) = crate::generated::check_init::<P>(stop)
    {
        return Ok(Ended::Spec(e));
    }
    // where the plain search stops on an error evaluating an initial state's VIEW
    if let Err(e) = init_error::<P>() {
        return Ok(Ended::Spec(e));
    }

    let mut bits = Vec::new();
    while !level.is_empty() && bound.levels.is_none_or(|b| tot.depth < b) {
        tot.depth += 1;
        // TLCGet("level") reads it, as in the plain search
        crate::rt::set_level(tot.depth);
        tot.widest = tot.widest.max(level.len() as u64);
        crate::progress::level(tot.depth, tot.gen_all, tot.distinct, level.len() as u64);
        let mut next = Vec::new();
        let mut pos = 0;
        let rt_in_order = rt_live;
        while pos < level.len() {
            if rt_in_order && !dump.first.clear() {
                crate::rt::halt();
                break;
            }
            let chunks = if rt_in_order {
                vec![expand_one_rt::<P>(&level[pos], &seen, inline, deadlock)?]
            } else {
                expand::<P>(&level[pos..], &seen, inline, deadlock, threads, budget)?
            };
            let mut src = pos;
            pos += chunks.iter().map(|c| c.states.len()).sum::<usize>();
            for chunk in chunks {
                for e in &chunk.states {
                    let from = &level[src];
                    src += 1;
                    // TLC's totals at a stop at its `g`th successor of this state, with
                    // `found` new states queued before it, the last of them the stop's own
                    // when `own`, which TLC counts but does not queue; its depth is the
                    // deepest state it found
                    let (gen_before, depth, distinct) = (tot.gen_all, tot.depth, tot.distinct);
                    let queued = (level.len() - src) as u64;
                    let at = |g: u64, found: usize, own: bool| {
                        let t = LevelTotals::at_stop(depth, gen_before, distinct, queued, g, found as u64, u64::from(own));
                        AtStop {
                            depth: t.depth,
                            generated: t.generated,
                            distinct: t.distinct,
                            queue: t.queue,
                            init,
                            init_generated: P::meta().init_generated,
                        }
                    };
                    tot.gen_all += e.gen_all;
                    tot.gen_in += e.gen_in;
                    if let Some(c) = cov.as_deref_mut() {
                        let pruned = e.gen_all - e.gen_in - e.failed;
                        if pruned > 0 {
                            match pruned_slots::<P>(from, pruned) {
                                Some(slots) => slots.into_iter().for_each(|(slot, n)| c.pruned(slot, n)),
                                None => c.pruned_unplaced(pruned),
                            }
                        }
                    }

                    // the level reports the failure TLC meets first when the search placed it,
                    // and otherwise the error `check` ranks first, as the plain search does,
                    // while the dump stops where TLC meets the first
                    if e.failed > 0 {
                        err |= ERR_ENCODING;
                    }
                    err |= e.pruned_err;
                    inv = first_failure(inv, e.pruned_inv);
                    if e.dead {
                        // one-worker TLC stops here, having queued the new states before it
                        let at = at(0, next.len(), false);
                        dump.meet(FirstStop::Placed(Stop { failure: Failure::Deadlock, at, rebuild: Rebuild::Clean, keep: KeepCallStack::Kept }));
                        err |= ERR_DEADLOCK;
                    }
                    // TLC ranks a state whose successors the CONSTRAINT all pruned too; one
                    // that failed is ranked only by the edges written before its failure
                    if e.failed == 0
                        && e.pruned_err == 0
                        && e.gen_all > e.gen_in
                        && let Some(w) = dump.live()
                    {
                        w.rank(e.fp);
                    }

                    // whether the first stop is among this state's successors, the slot of the
                    // successor it is on, and whether one after it failed to evaluate or
                    // left the encoding
                    let (mut here, mut tail) = (false, false);
                    let mut stop_slot = None;
                    let mut others = Others {
                        pruned: &chunk.pruned[e.pruned_first..e.pruned_first + e.pruned_len],
                        failed: e.failed_gen,
                    };
                    let meet = |o: Other, found: usize, dump: &mut Dump<P::St>, here: &mut bool, tail: &mut bool| -> Result<()> {
                        let (stop, failing) = other_stop::<P>(o, from, bound.actions, &|g| at(g, found, false));
                        *tail |= failing && *here;
                        if let Some(stop) = stop
                            && dump.first.clear()
                        {
                            if matches!(stop, FirstStop::Unplaced)
                                && let Some(w) = dump.witness()
                            {
                                w.inexact(match o {
                                    Other::Pruned(..) => "a successor the CONSTRAINT prunes holds a sequence cut short at its capacity, and what TLC generated after it is not known",
                                    Other::Failed(_) => "a successor left the state encoding, or failed in a way the model does not name, and whether TLC stops there is not known",
                                })?;
                            }
                            *here = matches!(stop, FirstStop::Placed(_));
                            dump.first = stop;
                        }
                        Ok(())
                    };
                    // the successors TLC puts in the state's `SetOfStates` before the stop, seen
                    // or new, which its liveness step reads once the stop leaves the expansion
                    let mut kept = Vec::new();
                    for s in &chunk.succ[e.first..e.first + e.len] {
                        while let Some(o) = others.before(s.at) {
                            meet(o, next.len(), dump, &mut here, &mut tail)?;
                        }
                        if bound.levels.is_some() && !here {
                            kept.push(s.t);
                        }
                        let new = seen.insert(s.fp);
                        if let Some(c) = cov.as_deref_mut() {
                            c.step(s.slot, s.mult, new);
                        }
                        if new {
                            next.push(s.t);
                            if let Some(p) = parents.as_mut() {
                                p.insert(s.fp, e.fp);
                            }
                            if s.inv != 0 {
                                err |= ERR_INVARIANT;
                                inv = first_failure(inv, s.inv);
                            }
                        }
                        if !dump.first.clear() {
                            continue;
                        }

                        // TLC checks a new state's invariants, then the step's [][A]_v
                        // conjuncts, and stops at the first copy of a step that fails either
                        let failure = if new && s.inv != 0 {
                            Some(Failure::Invariant(s.inv))
                        } else if bound.actions {
                            fails_action::<P>(from, &s.t, &mut bits).map(|fail| Failure::Action {
                                fail,
                                from: *from,
                                to: StepTo::Kept(s.t),
                            })
                        } else {
                            None
                        };
                        let mult = if failure.is_some() { 1 } else { s.before_failure };
                        if let Some(w) = dump.live() {
                            w.edge(e.fp, s.fp, P::meta().slot_names[s.slot as usize], mult)?;
                            if new {
                                w.node::<P>(s.fp, &s.t)?;
                            }
                        }
                        if let Some(w) = dump.witness() {
                            w.step::<P>(from, &s.t, mult)?;
                        }
                        if let Some(failure) = failure {
                            let at = at(s.at, next.len(), new);
                            dump.first = FirstStop::Placed(Stop { failure, at, rebuild: Rebuild::Clean, keep: KeepCallStack::Kept });
                            here = true;
                            stop_slot = Some(s.slot);
                        }
                    }
                    while let Some(o) = others.before(u64::MAX) {
                        meet(o, next.len(), dump, &mut here, &mut tail)?;
                    }
                    // TLC runs its liveness step on the state after the stop
                    // (`Worker.doNextCheckLiveness`), and an error there skips the replay
                    // of the state that an error stop sets up
                    if here
                        && bound.levels.is_some()
                        && let FirstStop::Placed(stop) = &mut dump.first
                        && stop.failure.keeps_call_stack()
                    {
                        kept.push(*from);
                        stop.keep = keep_call_stack_after::<P>(from, tot.depth == 1, &kept)?;
                    }
                    // the pruned event carries only its check code. Recover its slot as
                    // trace::ends_pruned does, so a later failure in the same TLC action
                    // is a rebuild error, not an encoding overflow. A live expansion
                    // cannot be repeated here from its final registers
                    if (tail || e.gen_all > max_set_size) && here && stop_slot.is_none() && P::meta().runtime.is_none()
                        && let FirstStop::Placed(Stop { failure: Failure::Invariant(code), .. }) = dump.first
                    {
                        stop_slot = trace::first_pruned::<P, _>(from, code, |slot, _| slot);
                    }
                    if tail && let FirstStop::Placed(stop) = &mut dump.first {
                        // TLC rebuilds the trace's last step action by action using Next alone
                        // (without running CONSTRAINT or ACTION_CONSTRAINT), so only a failing
                        // build in Stage::Next can be reached during trace reconstruction; if
                        // `overflow_next` is absent after a pruning fault, that is unknown
                        let next_failed = P::next_overflow_action(from, PrunedChecks::Checked);
                        match stop.failure {
                            // TLC meets a Next failure again printing the trace to the step,
                            // which the search cannot show
                            Failure::Action { .. } => {
                                if !matches!(next_failed, NextOverflow::None) {
                                    dump.first = FirstStop::Unplaced;
                                    if let Some(w) = dump.witness.as_mut() {
                                        w.inexact("a successor after the step that fails a [][A]_v conjunct fails to evaluate, and how TLC prints the step's trace is not known")?;
                                    }
                                }
                            }
                            // TLC rebuilds the trace's last step action by action, so it meets
                            // a Next failure again unless that is in a later action; slots can split
                            // TLC actions further. Older libraries supply only names,
                            // so equal names there can be ambiguous. An error TLC raises
                            // there is its own, after the verdict and the states before the step
                            Failure::Deadlock | Failure::Invariant(_) => {
                                let meta = P::meta();
                                stop.rebuild = match (stop_slot, next_failed) {
                                    (_, NextOverflow::None) => Rebuild::Clean,
                                    (_, NextOverflow::Unknown) => Rebuild::Unknown,
                                    (Some(k), NextOverflow::Action(OverflowAction::Slot { slot, fault, site, .. })) => {
                                        match (trace::Reach::in_model(meta, slot, k), Raised::of(Some(fault))) {
                                            (trace::Reach::Skipped, _) => Rebuild::Clean,
                                            (reach, _) if reach.exceeds_cap(site, max_set_size) => match stop.failure {
                                                Failure::Invariant(code) if code & warpspec_abi::INV_EVAL_ERROR != 0 => Rebuild::Unknown,
                                                _ => Rebuild::TooManyNextStates,
                                            },
                                            // a narrow-encoding overflow is not a TLC error, so let
                                            // auto-widen retry in a wider layout rather than refusing
                                            (_, None) => Rebuild::Encoding,
                                            (trace::Reach::Unknown, Some(_)) => Rebuild::Unknown,
                                            (trace::Reach::Built, Some(r)) => Rebuild::Raised(r),
                                        }
                                    }
                                    _ => Rebuild::Encoding,
                                };
                            }
                            // TLC stops at the error, with the trace to the state it expanded
                            Failure::Raised => {}
                        }
                    }
                    // TLC's trace reconstruction collects every successor of each action up to
                    // the stop's action into a `StateVec` capped at `-maxSetSize` copies
                    if here
                        && e.gen_all > max_set_size
                        && let FirstStop::Placed(stop) = &mut dump.first
                        && stop.rebuild == Rebuild::Clean
                        && matches!(stop.failure, Failure::Invariant(_) | Failure::Action { .. })
                    {
                        let cap = rebuild_cap(P::meta(), &chunk.succ[e.first..e.first + e.len], e, stop_slot, max_set_size);
                        if cap != Rebuild::Clean {
                            match stop.failure {
                                // TLC keeps a false invariant's verdict, but the error it
                                // throws printing the trace to an invariant's own error ends
                                // the run before the replay that gives its exit and totals
                                Failure::Invariant(code) if code & warpspec_abi::INV_EVAL_ERROR != 0 => stop.rebuild = Rebuild::Unknown,
                                Failure::Invariant(_) => stop.rebuild = cap,
                                Failure::Action { .. } => {
                                    dump.first = FirstStop::Unplaced;
                                    if let Some(w) = dump.witness.as_mut() {
                                        w.inexact("an action rebuilding the step that fails a [][A]_v conjunct passes TLC's trace-rebuild next-state cap")?;
                                    }
                                }
                                Failure::Deadlock | Failure::Raised => {}
                            }
                        }
                    }
                }
            }
        }

        tot.distinct += next.len() as u64;
        dump.level()?;
        if let FirstStop::Placed(Stop { failure: Failure::Action { fail, from, to }, at, keep, .. }) = dump.first {
            let behavior = match &parents {
                Some(p) => behavior_to::<P>(p, P::fp(&from)),
                None => Err(eyre!("checker error: the labeled search kept no behavior to a step")),
            };
            let out = summary::<P>(
                "cpu",
                &tot,
                start.elapsed().as_secs_f64(),
                json!({"threads": threads, "inline": inline, "search": "labeled"}),
            );
            return Ok(Ended::Action { out, fail, from, to, at, keep, behavior });
        }
        // a level's errors stop the run once it is expanded, as in the plain search, with the
        // failure TLC stops at, so the verdict, its trace and the totals at the stop agree
        let (stop_err, stop_inv) = dump.first.reported(err, inv);
        if let Err(e) = check::<P>(stop_err, stop_inv) {
            return Ok(Ended::Spec(dump.first.with_rebuild(e)));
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
mod test_support;

/// A bucket count representable by the compact set geometry
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BucketCount(u64);

impl BucketCount {
    /// Number of buckets to allocate
    pub fn get(self) -> u64 { self.0 }
}

impl TryFrom<u64> for BucketCount {
    type Error = Report;

    fn try_from(n: u64) -> Result<Self> {
        if !(crate::cset::MIN_NB..=1 << 32).contains(&n) {
            return Err(eyre!("--compact takes {}..=2^32 buckets", crate::cset::MIN_NB));
        }
        Ok(Self(n))
    }
}

impl std::str::FromStr for BucketCount {
    type Err = Report;

    fn from_str(s: &str) -> Result<Self> { s.parse::<u64>()?.try_into() }
}

/// Visited keys for an ordered host search
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Table {
    /// Use a bitmap when the model proves that each state is its key
    #[default]
    Automatic,
    /// Use one fingerprint word
    Exact,
    /// Use both independent fingerprint words
    Wide,
    /// Keep narrow keys in fixed-size buckets
    Compact(BucketCount),
}

/// Resource limits for a single ordered search, independent of its verdict request
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Storage {
    /// Save or recover a level boundary of the ordered CPU search
    pub checkpoint: crate::CheckpointArgs,
    /// Key representation
    pub table: Table,
    /// Fixed capacity, per level for compact searches
    pub slots: Option<std::num::NonZeroU64>,
    /// Maximum discoveries on a single level
    pub frontier: Option<std::num::NonZeroU64>,
    /// Maximum workers for independent parent expansions
    pub workers: Option<std::num::NonZeroUsize>,
    /// Spill directory and resident index budget in bytes
    pub spill: Option<(PathBuf, u64)>,
    /// Return the whole state graph with a finished search, for a state dump or action coverage
    pub graph: bool,
    /// Where the liveness pass spills when no spill directory is set, the default cache's
    /// spill directory when None
    pub live_dir: Option<PathBuf>,
}

impl Storage {
    /// Pass this search's policy to an isolated generated runner
    pub fn configure(&self, cmd: &mut std::process::Command) {
        if let Some(d) = &self.checkpoint.checkpoint {
            cmd.arg("--checkpoint").arg(d);
        }
        if let Some(d) = &self.checkpoint.recover {
            cmd.arg("--recover").arg(d);
        }
        if let Some(s) = self.checkpoint.checkpoint_interval {
            cmd.arg("--checkpoint-interval").arg(s.to_string());
        }
        match self.table {
            Table::Automatic => {}
            Table::Exact => { cmd.arg("--no-dense-bitmap"); }
            Table::Wide => { cmd.arg("--fp128"); }
            Table::Compact(n) => { cmd.arg("--compact").arg(n.get().to_string()); }
        }
        if let Some(n) = self.slots { cmd.arg("--slots").arg(n.to_string()); }
        if let Some(n) = self.frontier { cmd.arg("--frontier").arg(n.to_string()); }
        if let Some(n) = self.workers { cmd.arg("--workers").arg(n.to_string()); }
        if let Some((dir, ram)) = &self.spill {
            cmd.arg("--spill").arg(dir).arg("--spill-ram").arg(ram.to_string());
        }
        if self.graph { cmd.arg("--graph"); }
        if let Some(d) = &self.live_dir { cmd.arg("--live-spill-dir").arg(d); }
    }

    /// Where the visited index goes past half the spill budget, and that half
    pub(crate) fn index_spill(&self) -> Option<Config> {
        self.spill.as_ref().map(|(dir, ram)| Config { dir: dir.clone(), ram: ram / 2 })
    }

    /// Where the discovered states go past a quarter of the spill budget, and that quarter
    pub(crate) fn state_spill(&self) -> Option<Config> {
        self.spill.as_ref().map(|(dir, ram)| Config { dir: dir.clone(), ram: ram / 4 })
    }

    /// Where and within how much memory the search records the liveness graph: the spill
    /// directory and the rest of the budget, unless they are the compact set's, else the pass's
    /// own
    pub(crate) fn live_spill(&self) -> Result<crate::liveness::LiveSpill> {
        match (&self.table, &self.spill) {
            (Table::Automatic | Table::Exact | Table::Wide, Some((dir, ram))) => {
                Ok(crate::liveness::LiveSpill { dir: dir.clone(), ram: ram / 4 })
            }
            (Table::Compact(_), Some(_)) | (_, None) => crate::liveness::LiveSpill::auto(self.live_dir.clone()),
        }
    }

    pub(crate) fn child(args: impl IntoIterator<Item = std::ffi::OsString>) -> Result<Self> {
        use clap::Parser;
        use std::num::{NonZeroU64, NonZeroUsize};
        #[derive(Parser)]
        struct Args {
            #[command(flatten)]
            checkpoint: crate::CheckpointArgs,
            #[arg(long, conflicts_with_all = ["compact", "no_dense_bitmap"])]
            fp128: bool,
            #[arg(long, conflicts_with = "compact")]
            no_dense_bitmap: bool,
            #[arg(long)]
            compact: Option<BucketCount>,
            #[arg(long)]
            slots: Option<NonZeroU64>,
            #[arg(long)]
            frontier: Option<NonZeroU64>,
            #[arg(long)]
            workers: Option<NonZeroUsize>,
            #[arg(long, requires = "spill_ram")]
            spill: Option<PathBuf>,
            #[arg(long, requires = "spill")]
            spill_ram: Option<u64>,
            #[arg(long)]
            graph: bool,
            #[arg(long)]
            live_spill_dir: Option<PathBuf>,
        }
        let args = Args::try_parse_from(args)?;
        let table = if let Some(n) = args.compact { Table::Compact(n) }
            else if args.fp128 { Table::Wide }
            else if args.no_dense_bitmap { Table::Exact }
            else { Table::Automatic };
        Ok(Self { checkpoint: args.checkpoint, table, slots: args.slots, frontier: args.frontier, workers: args.workers,
            spill: args.spill.zip(args.spill_ram), graph: args.graph, live_dir: args.live_spill_dir })
    }
}

use crate::check_order::States;
use crate::generated::{CSet, Fp128, FpKey, Wide};
use std::collections::{HashMap, HashSet};
use warpspec_store::spill::{Config, DiscoveryRuns};
use warpspec_store::dense::{AtomicBitmap, DenseKey, Insert};
use warpspec_abi::CapacityKind;

enum Index {
    // keys alone, for a search that never asks which discovery a repeat stands for
    NarrowSet(HashSet<u64>),
    WideSet(HashSet<Fp128>),
    Narrow(HashMap<u64, u64>),
    Wide(HashMap<Fp128, u64>),
    Bitmap(AtomicBitmap, Representatives),
    Compact(CSet, Representatives),
    Disk(Box<DiscoveryRuns>),
}

pub(crate) enum IndexStop {
    Full(CapacityKind),
    Error(Report),
    /// A depth-first search met a VIEW class through two distinct states
    MergedView,
}

impl From<Report> for IndexStop {
    fn from(error: Report) -> Self { Self::Error(error) }
}

/// Whether the caller's state is new to the search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Admitted {
    /// It takes the next discovery number
    New,
    /// An earlier discovery has its key: its number, where the index keeps numbers
    Repeat(Option<u64>),
}

/// Whether an index can say which discovery a repeated key stands for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Numbering {
    Numbered,
    KeysAlone,
}

/// Discovery numbers by a key's low word, beside a set that holds keys alone
#[derive(Default)]
struct Representatives(Option<Vec<Vec<usize>>>);

impl Representatives {
    fn new(numbering: Numbering) -> Self {
        Self((numbering == Numbering::Numbered).then(Vec::new))
    }

    /// Bytes `states` discoveries take
    fn bytes(&self, states: u64) -> u64 {
        if self.0.is_some() { states.saturating_mul(12) } else { 0 }
    }

    fn bucket(lo: u64, size: usize) -> usize {
        (lo ^ (lo >> 32)) as usize & (size - 1)
    }

    fn insert<P: Spec>(&mut self, states: &States<P>, lo: u64) -> Result<()> {
        let Some(buckets) = &mut self.0 else { return Ok(()) };
        if states.len() == buckets.len().saturating_mul(16) {
            let size = buckets.len().saturating_mul(2).max(1);
            *buckets = vec![Vec::new(); size];
            for (i, s) in states.range(0..states.len()).enumerate() {
                buckets[Self::bucket(P::fp(&s?).lo(), size)].push(i);
            }
        }
        let size = buckets.len();
        buckets[Self::bucket(lo, size)].push(states.len());
        Ok(())
    }

    fn find<P: Spec>(&self, states: &States<P>, lo: u64) -> Result<Option<u64>> {
        let Some(buckets) = &self.0 else { return Ok(None) };
        for &i in &buckets[Self::bucket(lo, buckets.len())] {
            if P::fp(&states.get(i)?).lo() == lo {
                return Ok(Some(i as u64));
            }
        }
        Err(eyre!("missing discovery for visited key"))
    }
}

/// IDs are assigned by the ordered walk, never by a table's iteration order
pub(crate) struct ClaimIndex {
    policy: Storage,
    spill: Option<Config>,
    index: Index,
    level_start: u64,
    /// Discoveries when the state being expanded, or generated by Init, began
    row_start: u64,
}

impl ClaimIndex {
    pub(crate) fn new<P: Spec>(policy: &Storage, numbering: Numbering) -> Result<Self> {
        let meta = P::meta();
        let spill = policy.index_spill();
        let dense = || DenseKey::new(meta.dense_key_bits).filter(|key| {
            policy.slots.is_none() && spill.as_ref().is_none_or(|cfg| key.bytes() <= cfg.ram / 2)
                && P::words() == 1 && !meta.symmetry && !meta.view && meta.intern.is_none()
                && P::init().iter().all(|s| key.fingerprints(s.as_ref()[0], P::fp(s).lo()))
        });
        let narrow = || match numbering {
            Numbering::Numbered => Index::Narrow(HashMap::new()),
            Numbering::KeysAlone => Index::NarrowSet(HashSet::new()),
        };
        let index = match policy.table {
            Table::Automatic => match dense() {
                Some(key) => Index::Bitmap(AtomicBitmap::new(key), Representatives::new(numbering)),
                None => narrow(),
            },
            Table::Exact => narrow(),
            Table::Wide => {
                P::fp128_support()?;
                match numbering {
                    Numbering::Numbered => Index::Wide(HashMap::new()),
                    Numbering::KeysAlone => Index::WideSet(HashSet::new()),
                }
            }
            Table::Compact(n) => match &spill {
                Some(cfg) if crate::cset::Geo::new(n.get()).bytes() >= cfg.ram => {
                    Index::Disk(Box::new(DiscoveryRuns::new(cfg)?))
                }
                _ => Index::Compact(CSet::from_buckets(n)?, Representatives::new(numbering)),
            },
        };
        Ok(Self { policy: policy.clone(), spill, index, level_start: 0, row_start: 0 })
    }

    pub(crate) fn summary(&self) -> warpspec_abi::wire::VisitedIndex {
        use warpspec_abi::wire::VisitedIndex;
        match &self.index {
            Index::Bitmap(..) => VisitedIndex::Bitmap,
            Index::Compact(..) => VisitedIndex::Compact,
            Index::Narrow(_) | Index::NarrowSet(_) => VisitedIndex::Narrow,
            Index::Wide(_) | Index::WideSet(_) => VisitedIndex::Wide,
            Index::Disk(runs) => {
                let (flushes, file_runs) = runs.run_counts();
                VisitedIndex::Spill { flushes, file_runs }
            }
        }
    }

    pub(crate) fn start_level(&mut self, start: usize) { self.level_start = start as u64; }

    pub(crate) fn start_row(&mut self, start: usize) { self.row_start = start as u64; }

    /// The key that tells `state` apart from the others the index holds
    pub(crate) fn key<P: Spec>(&self, state: &P::St) -> Fp128 {
        match self.policy.table {
            Table::Wide => Wide::<P>::fp(state),
            Table::Automatic | Table::Exact | Table::Compact(_) => Fp128 { lo: P::fp(state).lo(), hi: 0 },
        }
    }

    /// The memory the index holds at the most until it next takes a key: a hash table that
    /// has no room left holds its old buckets beside twice as many new ones
    fn resident(&self, states: u64) -> u64 {
        fn table(len: usize, capacity: usize, entry: u64) -> u64 {
            let bytes = (capacity as u64).saturating_mul(8).div_ceil(7).saturating_mul(entry + 1);
            if len == capacity { bytes.saturating_mul(3) } else { bytes }
        }
        match &self.index {
            Index::NarrowSet(set) => table(set.len(), set.capacity(), 8),
            Index::WideSet(set) => table(set.len(), set.capacity(), 16),
            Index::Narrow(map) => table(map.len(), map.capacity(), 16),
            Index::Wide(map) => table(map.len(), map.capacity(), 24),
            Index::Bitmap(bits, ids) => bits.bytes().saturating_add(ids.bytes(states)),
            Index::Compact(set, ids) => set.g.bytes().saturating_add(ids.bytes(states)),
            Index::Disk(_) => 0,
        }
    }

    /// Move the index to files, reading its keys back off the states it numbers so that both
    /// forms are never held at once
    fn move_to_files<P: Spec>(&mut self, states: &States<P>) -> Result<(), IndexStop> {
        let Some(cfg) = &self.spill else {
            return Err(IndexStop::Full(CapacityKind::CompactSetFull));
        };
        self.index = Index::Disk(Box::new(DiscoveryRuns::new(cfg)?));
        for (id, state) in states.range(0..states.len()).enumerate() {
            let key = self.key::<P>(&state?);
            let Index::Disk(runs) = &mut self.index else { unreachable!("just set") };
            runs.insert(key, id as u64)?;
        }
        Ok(())
    }

    /// The discovery that holds `key`, None where the index keeps no numbers
    pub(crate) fn find<P: Spec>(&mut self, states: &States<P>, key: Fp128) -> Result<Option<u64>> {
        Ok(match &mut self.index {
            Index::NarrowSet(_) | Index::WideSet(_) => None,
            Index::Narrow(ids) => ids.get(&key.lo).copied(),
            Index::Wide(ids) => ids.get(&key).copied(),
            Index::Disk(runs) => runs.find(key)?,
            Index::Bitmap(_, ids) | Index::Compact(_, ids) => ids.find::<P>(states, key.lo)?,
        })
    }

    /// Whether `state` is new. The caller appends a new state to `states` before it admits
    /// another
    pub(crate) fn admit<P: Spec>(&mut self, states: &States<P>, state: &P::St) -> Result<Admitted, IndexStop> {
        use std::collections::hash_map::Entry;
        let key = self.key::<P>(state);
        let id = states.len() as u64;
        if !matches!(self.index, Index::Disk(_)) && self.spill.as_ref().is_some_and(|cfg| self.resident(id) >= cfg.ram) {
            self.move_to_files::<P>(states)?;
        }
        let keyed = |added| if added { Admitted::New } else { Admitted::Repeat(None) };
        let numbered = |known: Option<u64>| known.map_or(Admitted::New, |old| Admitted::Repeat(Some(old)));
        let admitted = match &mut self.index {
            Index::NarrowSet(keys) => keyed(keys.insert(key.lo)),
            Index::WideSet(keys) => keyed(keys.insert(key)),
            Index::Narrow(ids) => match ids.entry(key.lo) {
                Entry::Occupied(old) => Admitted::Repeat(Some(*old.get())),
                Entry::Vacant(new) => {
                    new.insert(id);
                    Admitted::New
                }
            },
            Index::Wide(ids) => match ids.entry(key) {
                Entry::Occupied(old) => Admitted::Repeat(Some(*old.get())),
                Entry::Vacant(new) => {
                    new.insert(id);
                    Admitted::New
                }
            },
            Index::Disk(runs) => numbered(runs.admit(key, id)?),
            Index::Bitmap(bits, ids) => {
                if !bits.key().fingerprints(state.as_ref()[0], key.lo) {
                    return Err(IndexStop::Error(eyre!("invalid dense key")));
                }
                match bits.insert(state.as_ref()[0]) {
                    Insert::Added => {
                        ids.insert::<P>(states, key.lo)?;
                        Admitted::New
                    }
                    Insert::Present => Admitted::Repeat(ids.find::<P>(states, key.lo)?),
                    Insert::Outside => return Err(IndexStop::Full(CapacityKind::TableFull)),
                }
            }
            Index::Compact(set, ids) if set.has(key.lo) => Admitted::Repeat(ids.find::<P>(states, key.lo)?),
            Index::Compact(set, ids) if set.add(key.lo) => {
                ids.insert::<P>(states, key.lo)?;
                Admitted::New
            }
            Index::Compact(..) => {
                self.move_to_files::<P>(states)?;
                return self.admit::<P>(states, state);
            }
        };
        if admitted == Admitted::New {
            let level = id - self.level_start;
            let used = match (self.policy.table, &self.spill) {
                (Table::Automatic | Table::Exact | Table::Wide, _) => id,
                (Table::Compact(_), None) => level,
                // the tier takes a level past its level table in parts, the least of them one
                // state's successors
                (Table::Compact(_), Some(_)) => id - self.row_start,
            };
            if self.policy.slots.is_some_and(|n| used >= n.get()) {
                return Err(IndexStop::Full(CapacityKind::TableFull));
            }
            if self.policy.frontier.is_some_and(|n| level >= n.get()) {
                return Err(IndexStop::Full(CapacityKind::FrontierFull));
            }
        }
        Ok(admitted)
    }
}

/// Only effect-free walks can run ahead. Admission and checks always consume
/// their results in the original parent and build order
pub(crate) struct OrderedRows<St> {
    workers: usize,
    ready: std::collections::VecDeque<RecordedRow<St>>,
}

struct RecordedRow<St> {
    builds: Vec<(u32, u32, crate::generated::BuildOutcome, St, Vec<u64>)>,
    end: crate::generated::OrderedWalk,
}

impl<St: Copy + Sync + Send> OrderedRows<St> {
    pub(crate) fn new<P: Spec<St = St>>(storage: &Storage, mode: crate::check_order::CheckMode) -> Self {
        use warpspec_abi::{AfterSearch, EffectGate, SpeculativeRun};
        let requested = storage.workers.map_or(1, |n| n.get());
        let workers = if requested > 1 && mode != crate::check_order::CheckMode::Dfid
            && EffectGate::new(AfterSearch::Nothing).is_ok_and(|gate| {
                let mut probe = gate.probe_ledger(SpeculativeRun::Generation);
                if let Some(runtime) = P::meta().runtime {
                    runtime.check_probe(&mut probe);
                }
                probe.refusal().is_none()
            })
        { requested } else { 1 };
        Self { workers, ready: Default::default() }
    }

    /// Expand the next states of `remaining`, discoveries of the level being expanded, unless
    /// expanded ones are left
    pub(crate) fn prepare<P: Spec<St = St>>(&mut self, states: &States<P>, remaining: std::ops::Range<usize>) -> Result<()> {
        use crate::generated::par_chunks_ordered;
        if self.workers > 1 && remaining.len() > 1 && self.ready.is_empty() {
            let end = remaining.end.min(remaining.start + self.workers.saturating_mul(32));
            let batch = states.range(remaining.start..end).collect::<Result<Vec<_>>>()?;
            self.ready = par_chunks_ordered(&[&batch], 1, self.workers, |_: &mut (), _, states| {
                let mut builds = Vec::new();
                let end = P::ordered_builds(&states[0], &mut |b| {
                    builds.push((b.slot, b.copies, b.outcome, *b.state, b.cursor.to_vec()));
                    false
                });
                RecordedRow { builds, end }
            }).into();
        }
        Ok(())
    }

    pub(crate) fn walk<P: Spec<St = St>>(&mut self, parent: &St,
        visit: &mut dyn FnMut(crate::generated::OrderedBuild<'_, St>) -> bool,
    ) -> crate::generated::OrderedWalk {
        use crate::generated::{OrderedBuild, OrderedWalk};
        let Some(row) = self.ready.pop_front() else {
            return P::ordered_builds(parent, visit);
        };
        let mut visited = 0u32;
        for (slot, copies, outcome, state, cursor) in row.builds {
            visited = visited.saturating_add(copies);
            // the claim owner assigns replay coordinates from TLC action order
            if visit(OrderedBuild { slot, copies, outcome, state: &state, cursor: &cursor }) {
                // a sequential walk stops here, before any later malformed build
                return OrderedWalk::Walked(visited);
            }
        }
        match row.end {
            OrderedWalk::Walked(n) if n != visited || n == u32::MAX => OrderedWalk::Malformed,
            end => end,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::checkpoint::CheckpointArgs;
    use crate::generated::{AutoArgs, CpuBfs, Models, TraceArgs, with_spec_64};
    use crate::spill::SpillArgs;

    #[test]
    fn parallel_rows_retain_the_family_cursor_before_each_build() {
        use crate::generated::{OrderedWalk, Registry};
        use super::test_support::{Models, family::Params};
        assert_eq!(Models::NAMES, &["family", "pruned"]);
        let state = Params::init()[0];
        let storage = Storage { workers: std::num::NonZeroUsize::new(2), ..Default::default() };
        let mut rows = OrderedRows::new::<Params>(&storage, crate::check_order::CheckMode::Bfs);
        let mut states = States::<Params>::new(None).unwrap();
        states.push(&state).unwrap();
        states.push(&state).unwrap();
        rows.prepare::<Params>(&states, 0..2).unwrap();
        assert_eq!(rows.ready.len(), 2);
        let mut expected = Vec::new();
        let end = Params::ordered_builds(&state, &mut |b| {
            expected.push((b.slot, b.cursor.to_vec(), b.copies));
            false
        });
        assert!(matches!(end, OrderedWalk::Walked(n) if n > 0));
        assert_eq!(&expected[..2], &[(0, vec![0], 1), (0, vec![1], 1)]);
        for _ in 0..2 {
            let mut actual = Vec::new();
            assert_eq!(rows.walk::<Params>(&state, &mut |b| {
                actual.push((b.slot, b.cursor.to_vec(), b.copies));
                false
            }), end);
            assert_eq!(actual, expected);
        }
        rows.prepare::<Params>(&states, 0..2).unwrap();
        for row in &mut rows.ready {
            row.end = OrderedWalk::Malformed;
        }
        assert_eq!(rows.walk::<Params>(&state, &mut |_| true), OrderedWalk::Walked(1));
        assert_eq!(rows.walk::<Params>(&state, &mut |_| false), OrderedWalk::Malformed);
    }

    #[test]
    fn automatic_storage_stays_in_memory_and_respects_the_model_key() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let storage = Storage::default();
        let dense = ClaimIndex::new::<crate::generated::trace_hanoi::Params>(&storage, Numbering::KeysAlone).unwrap();
        assert!(matches!(dense.index, Index::Bitmap(..)));
        assert_eq!(dense.policy.spill, None);
        let storage = Storage { table: Table::Exact, ..storage };
        let exact = ClaimIndex::new::<crate::generated::trace_hanoi::Params>(&storage, Numbering::KeysAlone).unwrap();
        assert!(matches!(exact.index, Index::NarrowSet(_)));
        assert_eq!(exact.policy.spill, None);
    }

    #[test]
    fn generated_child_round_trips_every_storage_option() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use std::process::Command;
        for table in [Table::Automatic, Table::Exact, Table::Wide, Table::Compact(16.try_into().unwrap())] {
            for spill in [None, Some((PathBuf::from("spill files"), 0))] {
                let storage = Storage {
                    checkpoint: crate::CheckpointArgs { checkpoint: Some("new".into()), recover: Some("old".into()), checkpoint_interval: Some(0) },
                    table, spill, slots: Some(11.try_into().unwrap()), frontier: Some(7.try_into().unwrap()), workers: Some(3.try_into().unwrap()), graph: true, live_dir: Some("live files".into()),
                };
                let mut cmd = Command::new("runner");
                storage.configure(&mut cmd);
                let args = std::iter::once(cmd.get_program()).chain(cmd.get_args()).map(ToOwned::to_owned);
                assert_eq!(Storage::child(args).unwrap(), storage);
            }
        }
        for (text, valid) in [("0", false), ("15", false), ("16", true), ("4294967296", true), ("4294967297", false)] {
            let parsed = Storage::child(["runner", "--compact", text].map(Into::into));
            assert_eq!(parsed.is_ok(), valid, "{text}");
        }
    }

    #[test]
    fn copies_pruned_across_actions_can_hide_a_cap_failure() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = crate::generated::trace_diehard::Params;
        let successor = Succ { slot: 0, at: 0, mult: 2, before_failure: 2, t: (), fp: (), inv: 0 };
        let state = Expanded {
            fp: (), gen_all: 4, gen_in: 2, failed: 0, failed_gen: None, pruned_err: 0,
            pruned_inv: 0, dead: false, first: 0, len: 1, pruned_first: 0, pruned_len: 0,
        };
        let successors = [successor];
        let rebuild = |cap| rebuild_cap(P::meta(), &successors, &state, Some(0), cap);
        assert_eq!(rebuild(1), Rebuild::TooManyNextStates);
        assert_eq!(rebuild(3), Rebuild::Unknown);
        assert_eq!(rebuild(4), Rebuild::Clean);
    }

    fn run_model(model: &str, threads: usize, diag: &DiagArgs) -> Value {
        let args = GenArgs {
            model: Some(model.into()),
            lib: None,
            installed: false,
            inline: false,
            skip_liveness: false,
            no_deadlock: false,
            fp128: false,
            liveness_engine: Default::default(),
            live_caps: Default::default(),
            trace: TraceArgs {
                trace: false,
                no_trace: true,
                trace_limit: 1 << 20,
                counterexample: false, max_set_size: crate::generated::TLC_MAX_SET_SIZE,
            },
        };
        let (spill, ck, auto) = (SpillArgs::default(), CheckpointArgs::default(), AutoArgs::default());
        let bfs = CpuBfs {
            args: &args,
            threads,
            slots: None,
            dense: true,
            compact: None,
            spill: &spill,
            auto: &auto,
            live_dir: None,
            ck: &ck,
            diag,
        };
        with_spec_64::<Models, _>(&args, bfs).unwrap().unwrap()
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
        let _runtime = crate::rt::test_support::runtime_alone();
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
        // CONSTRAINT pruned, whose action this model, written before the ordered walk, does
        // not name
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
        assert_eq!(four["coverage"]["constraint_pruned_unplaced"], 1_607_014);
        assert_eq!(r.iter().map(|(_, d, _)| d).sum::<u64>(), 1_520_618);
        // TLC credits Init and InitiateProbe with these; the other actions' split depends on
        // the order Init's states are listed in, which differs from TLC's
        assert_eq!((r[0].1, r[1].1), (192, 1464));
    }

    #[test]
    fn a_pruned_successor_counts_under_the_action_that_generated_it() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use super::test_support::pruned::Params;
        // Next steps from x = 0 to 1, which Keep keeps, and to 2, which it prunes
        let init = Params::init()[0];
        let slots = pruned_slots::<Params>(&init, 1).expect("the ordered walk names it");
        assert_eq!(slots.iter().map(|(_, n)| n).sum::<u64>(), 1);
        // a count the walk does not explain is credited to no action
        assert_eq!(pruned_slots::<Params>(&init, 2), None);

        let mut cov = Coverage::new::<Params>();
        let mut dump = Dump { w: None, witness: None, first: FirstStop::Clear };
        search::<Params>(false, false, 1, false, Bound::default(), 1, crate::generated::TLC_MAX_SET_SIZE, Some(&mut cov), &mut dump).unwrap();
        assert_eq!(
            cov.json(),
            json!({
                "actions": [
                    {"action": "Init", "distinct": 1, "generated": 1},
                    {"action": "Next", "distinct": 1, "generated": 2},
                ],
                "constraint_pruned": 1,
                "constraint_pruned_unplaced": 0,
            })
        );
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
        let _runtime = crate::rt::test_support::runtime_alone();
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
        let _runtime = crate::rt::test_support::runtime_alone();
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
            witness: None,
            first: FirstStop::Clear,
        };
        let Ended::Done(out) =
            search::<P>(false, P::meta().check_deadlock, 4, false, Bound::default(), 1, crate::generated::TLC_MAX_SET_SIZE, Some(&mut cov), &mut dump).unwrap()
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
        let _runtime = crate::rt::test_support::runtime_alone();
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
        let _runtime = crate::rt::test_support::runtime_alone();
        let mut got = Vec::new();
        // slot 0 builds [1] twice; slot 1 builds [2] once and slot 2 three times, as
        // MultiLabel's A and B do; slot 3 builds [3]
        align(
            &[[1u64], [1], [2], [2], [2], [2], [3]],
            &[1, 2, 3, 4, 5, 6, 7],
            &[(0, [1]), (0, [1]), (1, [2]), (2, [2]), (2, [2]), (2, [2]), (3, [3])],
            |k, m, t| got.push((k, m, t[0])),
        )
        .unwrap();
        assert_eq!(got, [(0, 2, 1), (1, 1, 2), (2, 3, 2), (3, 1, 3)]);
        // slot 0's cursor builds [1], a pruned successor at place 2, then [1] again, as
        // WitnessCursorGap's `\E i \in 1..n` does: the two copies stay apart
        got.clear();
        align(&[[1u64], [1]], &[1, 3], &[(0, [1]), (0, [1])], |k, m, t| got.push((k, m, t[0]))).unwrap();
        assert_eq!(got, [(0, 1, 1), (0, 1, 1)]);
        assert!(align(&[[1u64]], &[1], &[(0, [2])], |_, _, _| {}).is_err());
        assert!(align(&[[1u64], [2]], &[1, 2], &[(0, [1])], |_, _, _| {}).is_err());
    }
}
