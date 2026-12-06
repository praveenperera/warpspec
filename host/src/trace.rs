//! Shortest counterexample traces for generated models
//!
//! The checking runs record nothing a trace needs, so they stay as fast as before. When a
//! run stops on a failed invariant, a deadlock or an overflow computing a successor,
//! `reconstruct` explores the model again on the CPU, breadth first and only to the depth
//! where it stopped, keeping each level's states with the index of their parent. The first
//! state that fails the way the run reported then leads back to an initial state through its
//! parents, which is a shortest path, and each step's action is the slot `trace::successors`
//! names for it. A failure on a state CONSTRAINT or ACTION_CONSTRAINT prunes ends the path in
//! that state, which the search never keeps: the slot's own values for it, or Init's for a
//! pruned initial state
//!
//! The run stops at the first depth where any state fails, so no state fails the same way at
//! a shallower depth, and the breadth-first search meets the reported failure at that depth
//! first. Within a depth the path ends at the first failing state in level order, which does
//! not depend on the thread count

use std::collections::{BTreeMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};

use color_eyre::eyre::{Result, WrapErr, bail, eyre};
use serde_json::{Map, Value, json};

use crate::generated::{Failed, Fault, GenSink, InvFailure, OverflowAction, Spec, StopCounts};

/// The kind of a compound TLA+ value, as a model's `trace::Kind`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Set,
    Seq,
    Rec,
    Fun,
}

/// A decoded TLA+ value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    Int(i64),
    Bool(bool),
    Str(&'static str),
    Model(&'static str),
    Set(Vec<Val>),
    Seq(Vec<Val>),
    Rec(Vec<(&'static str, Val)>),
    Fun(Vec<(Val, Val)>),
}

impl Val {
    /// The value as JSON: sets and sequences as arrays, records as objects, a function as
    /// an object when its keys are all numbers, all strings, all model values or all Booleans
    /// and as an array of `[key, value]` pairs otherwise, so no two keys share an object key
    pub fn to_json(&self) -> Value {
        match self {
            Val::Int(i) => json!(i),
            Val::Bool(b) => json!(b),
            Val::Str(s) | Val::Model(s) => json!(s),
            Val::Set(xs) | Val::Seq(xs) => Value::Array(xs.iter().map(Val::to_json).collect()),
            Val::Rec(fs) => Value::Object(fs.iter().map(|(n, v)| (n.to_string(), v.to_json())).collect()),
            Val::Fun(kv) => {
                let key = |k: &Val| match k {
                    Val::Int(i) => Some((0, i.to_string())),
                    Val::Bool(b) => Some((1, if *b { "TRUE" } else { "FALSE" }.to_string())),
                    Val::Str(s) => Some((2, s.to_string())),
                    Val::Model(s) => Some((3, s.to_string())),
                    _ => None,
                };
                let keyed: Option<Vec<(u8, String)>> = kv.iter().map(|(k, _)| key(k)).collect();
                let keys = keyed.filter(|ks| ks.iter().all(|(c, _)| *c == ks[0].0)).map(|ks| ks.into_iter().map(|(_, k)| k).collect::<Vec<_>>());
                match keys {
                    Some(keys) => Value::Object(keys.into_iter().zip(kv).map(|(k, (_, v))| (k, v.to_json())).collect()),
                    None => Value::Array(kv.iter().map(|(k, v)| json!([k.to_json(), v.to_json()])).collect()),
                }
            }
        }
    }

    #[cfg(any(feature = "dynamic", test))]
    /// Appends the value as TLA+ text, the way TLC prints it and a generated model's
    /// `trace::Text` writes it
    pub fn write_tla(&self, out: &mut String) {
        use std::fmt::Write as _;
        let list = |out: &mut String, open: &str, xs: &[Val], close: &str| {
            out.push_str(open);
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                x.write_tla(out);
            }
            out.push_str(close);
        };
        match self {
            Val::Int(i) => {
                let _ = write!(out, "{i}");
            }
            Val::Bool(b) => out.push_str(if *b { "TRUE" } else { "FALSE" }),
            Val::Str(s) => {
                out.push('"');
                // TLC escapes a string's quotes, backslashes and control characters
                for c in s.chars() {
                    match c {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        '\x0c' => out.push_str("\\f"),
                        c => out.push(c),
                    }
                }
                out.push('"');
            }
            Val::Model(s) => out.push_str(s),
            Val::Set(xs) => list(out, "{", xs, "}"),
            Val::Seq(xs) => list(out, "<<", xs, ">>"),
            Val::Rec(fs) => {
                out.push('[');
                for (i, (n, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(n);
                    out.push_str(" |-> ");
                    v.write_tla(out);
                }
                out.push(']');
            }
            Val::Fun(kv) => {
                out.push('(');
                for (i, (k, v)) in kv.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" @@ ");
                    }
                    k.write_tla(out);
                    out.push_str(" :> ");
                    v.write_tla(out);
                }
                out.push(')');
            }
        }
    }
}

/// One compound value being built
struct Frame {
    kind: Kind,
    items: Vec<Val>,
    fields: Vec<&'static str>,
}

/// Builds a `Val` from a model's `trace::Visit` calls, which `models!` forwards here
#[derive(Default)]
pub struct Builder {
    stack: Vec<Frame>,
    done: Option<Val>,
}

impl Builder {
    fn push(&mut self, v: Val) {
        match self.stack.last_mut() {
            Some(f) => f.items.push(v),
            None => self.done = Some(v),
        }
    }

    pub fn int(&mut self, v: i64) {
        self.push(Val::Int(v));
    }

    pub fn boolean(&mut self, v: bool) {
        self.push(Val::Bool(v));
    }

    pub fn string(&mut self, s: &'static str) {
        self.push(Val::Str(s));
    }

    pub fn model_value(&mut self, s: &'static str) {
        self.push(Val::Model(s));
    }

    pub fn open(&mut self, kind: Kind) {
        self.stack.push(Frame { kind, items: Vec::new(), fields: Vec::new() });
    }

    pub fn field(&mut self, name: &'static str) {
        if let Some(f) = self.stack.last_mut() {
            f.fields.push(name);
        }
    }

    pub fn close(&mut self) {
        let Some(f) = self.stack.pop() else { return };
        let v = match f.kind {
            Kind::Set => Val::Set(f.items),
            Kind::Seq => Val::Seq(f.items),
            Kind::Rec => Val::Rec(f.fields.into_iter().zip(f.items).collect()),
            Kind::Fun => {
                let mut it = f.items.into_iter();
                let mut kv = Vec::new();
                while let (Some(k), Some(v)) = (it.next(), it.next()) {
                    kv.push((k, v));
                }

                Val::Fun(kv)
            }
        };
        self.push(v);
    }

    /// The value the calls built, once every compound value is closed
    pub fn finish(self) -> Result<Val> {
        if !self.stack.is_empty() {
            bail!("decoder left {} values open", self.stack.len());
        }

        self.done.ok_or_else(|| eyre!("decoder produced no value"))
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

/// Where the first failed invariant in a level sits, so trace reconstruction leads to that
/// exact state rather than another state failing the same invariant
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvariantEnd {
    /// A new kept successor with fingerprint `fp` at depth `depth`
    Kept { depth: usize, fp: u64 },
    /// A pruned successor of state `parent` at depth `parent_depth`
    Pruned { parent_depth: usize, parent: usize },
    /// The initial state at index `j` of `SpecMeta::init_pruned`
    PrunedInit(usize),
}

/// What stopped the run, which the trace leads to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A state whose `invariants_hold` code is this nonzero code
    Invariant(u32),
    /// A specific failing state or pruned successor whose invariant code is `code`, chosen
    /// by ordered replay when a level also overflows or fails to evaluate
    InvariantAt { code: u32, end: InvariantEnd },
    /// A state Next generates no successor from
    Deadlock,
    /// A state one of whose successors holds a value outside the state encoding
    Overflow,
    /// A PROPERTY conjunct that is no temporal formula, false on a behavior a simulation
    /// walked: a state predicate on its initial state, or a `[][A]_v` conjunct on its last
    /// step. Only rendered, never searched for
    Property(PropertyKind, &'static str),
}

/// A PROPERTY conjunct a behavior violates outside the temporal checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyKind {
    /// A state predicate, false on the behavior's initial state
    Initial,
    /// A `[][A]_v` conjunct, false on the behavior's last step
    Action,
}

impl PropertyKind {
    /// The `kind` the run's JSON gives the violation, as the liveness pass names it
    pub fn name(self) -> &'static str {
        match self {
            PropertyKind::Initial => "initial",
            PropertyKind::Action => "action",
        }
    }
}

/// A pruned state a path ends in, which no level holds
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrunedEnd {
    /// The successor slot `slot` builds from the path's last state with its cursor at `it`
    Successor { slot: u32, it: Vec<u64> },
    /// The initial state at this index of `SpecMeta::init_pruned`
    Init(usize),
}

/// A shortest path from an initial state to a state that fails as `target` says
#[derive(Debug)]
pub struct Path<St> {
    pub target: Target,
    pub states: Vec<St>,
    /// The slot that takes `states[i]` to `states[i + 1]`
    pub slots: Vec<u32>,
    /// Where the last state sits in its level, in the breadth-first search's order; None for
    /// a path the depth-first search took from its stack
    pub end: Option<usize>,
    /// The pruned state that fails, after `states`, when no kept state does
    pub pruned: Option<PrunedEnd>,
}

impl<St> Path<St> {
    /// The states the trace shows, the pruned one it ends in included
    pub(crate) fn len(&self) -> usize {
        self.states.len() + usize::from(self.pruned.is_some())
    }
}

/// Collects the successors Next emits from one state, whether one overflowed, and the codes
/// of the checks its pruned successors fail
struct Collect<St> {
    kids: Vec<St>,
    overflowed: bool,
    pruned: Vec<u32>,
    /// The successors generated since it was made, as TLC counts them generated
    generated: u64,
}

impl<St> Collect<St> {
    fn new() -> Self {
        Self {
            kids: Vec::new(),
            overflowed: false,
            pruned: Vec::new(),
            generated: 0,
        }
    }

    fn clear(&mut self) {
        self.kids.clear();
        self.overflowed = false;
        self.pruned.clear();
    }
}

impl<St: Copy> GenSink<St> for Collect<St> {
    fn generated(&mut self) {
        self.generated += 1;
    }

    fn emit(&mut self, s: &St) {
        self.kids.push(*s);
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push(code);
    }
}

/// One expanded chunk of a level, in level order: new-looking successors with their
/// fingerprint, invariant code and parent index, the first state with no successor, the
/// first state with a successor outside the encoding, and for each code in `want` the first
/// state with a pruned successor that fails with it
struct ChunkOut<St> {
    kids: Vec<(St, u64, u32, usize)>,
    dead: Option<usize>,
    over: Option<usize>,
    pruned: Vec<(u32, usize)>,
    /// Whether a pruned successor of the chunk's states fails an invariant
    pruned_inv: bool,
    /// The successors the chunk's states generated, as TLC counts them generated
    generated: u64,
}

/// States of one level are expanded in chunks of this many
const CHUNK: usize = 1024;

/// One expanded level, in level order so the trace does not depend on the thread count
struct Expanded<St> {
    chunks: Vec<ChunkOut<St>>,
    /// Whether the chunks held more than the cap of successors, so some were dropped
    full: bool,
}

/// Expands `level` on `threads` workers, keeping at most about `cap` successors so a wide
/// level cannot exhaust memory; past the cap it stops, or with `scan` only looks on for
/// states with no successor or an overflowing one, so every such state of the level is
/// still found. `want` holds the invariant codes a pruned successor may fail with
fn expand<P: Spec>(
    level: &[(P::St, usize)],
    seen: &FpSet,
    threads: usize,
    cap: usize,
    scan: bool,
    want: &[u32],
) -> Expanded<P::St> {
    let n = level.len().div_ceil(CHUNK);
    let idx = AtomicUsize::new(0);
    let held = AtomicUsize::new(0);
    let work = || {
            let mut mine = Vec::new();
            let mut sink = Collect::new();
            loop {
                let c = idx.fetch_add(1, Ordering::Relaxed);
                let full = held.load(Ordering::Relaxed) > cap;
                if c >= n || (full && !scan) {
                    break;
                }

                let mut out = ChunkOut {
                    kids: Vec::new(),
                    dead: None,
                    over: None,
                    pruned: Vec::new(),
                    pruned_inv: false,
                    generated: 0,
                };
                let before = sink.generated;
                for (i, (s, _)) in level.iter().enumerate().skip(c * CHUNK).take(CHUNK) {
                    sink.clear();
                    if P::successors(s, false, &mut sink) == 0
                        && P::meta().check_deadlock
                        && out.dead.is_none()
                    {
                        out.dead = Some(i);
                    }

                    // a sequence a pruned successor cuts short leaves the encoding too
                    if (sink.overflowed || sink.pruned.contains(&P::meta().pruned_truncated)) && out.over.is_none() {
                        out.over = Some(i);
                    }

                    for &code in &sink.pruned {
                        if want.contains(&code) && !out.pruned.iter().any(|&(c, _)| c == code) {
                            out.pruned.push((code, i));
                        }
                        out.pruned_inv |= fails_invariant::<P>(code);
                    }

                    for t in sink.kids.iter().take_while(|_| !full) {
                        let fp = P::fingerprint(t);
                        if !seen.contains(&fp) {
                            out.kids.push((*t, fp, P::invariants_hold(t), i));
                        }
                    }
                }

                out.generated = sink.generated - before;
                held.fetch_add(out.kids.len(), Ordering::Relaxed);
                mine.push((c, out));
            }

            mine
    };
    let workers = threads.clamp(1, n.max(1));
    // a level of one chunk runs on this thread: a deep, narrow search would otherwise start
    // a thread for every level it replays
    let mut outs: Vec<(usize, ChunkOut<P::St>)> = if workers == 1 {
        work()
    } else {
        std::thread::scope(|sc| {
            let handles: Vec<_> = (0..workers).map(|_| sc.spawn(work)).collect();
            handles.into_iter().flat_map(|h| h.join().expect("trace worker panicked")).collect()
        })
    };
    outs.sort_by_key(|(c, _)| *c);
    Expanded { chunks: outs.into_iter().map(|(_, o)| o).collect(), full: held.into_inner() > cap }
}

/// Whether the run a trace explains checked the states CONSTRAINT or ACTION_CONSTRAINT prunes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrunedChecks {
    /// It checked them as TLC does, so its failure may be on one
    Checked,
    /// It never did (a GPU build without `--cfg warpspec_gpu_pruned_checks`), so its failure
    /// is on a kept state, even where a pruned one fails first
    Unchecked,
}

impl PrunedChecks {
    /// The GPU kernels': they check pruned states only when built with
    /// `--cfg warpspec_gpu_pruned_checks`, with the PTX built the same way
    pub const GPU: Self = if cfg!(warpspec_gpu_pruned_checks) { Self::Checked } else { Self::Unchecked };
}

/// Where a target's path ends
#[derive(Clone, Copy, Debug)]
enum End {
    /// At the state at (level, index)
    Kept(usize, usize),
    /// At a pruned successor of the state at (level, index) that fails with this code
    PrunedOf(usize, usize, u32),
    /// At the initial state at this index of `SpecMeta::init_pruned`
    PrunedInit(usize),
}

/// The sink of `expand_in_order`: each successor not seen before, with its invariants checked
/// as Next generates it
struct InOrder<'a, P: Spec> {
    /// The successors generated so far, as TLC counts them generated
    generated: u64,
    seen: &'a FpSet,
    here: FpSet,
    kids: Vec<(P::St, u64, u32, usize)>,
    parent: usize,
    overflowed: bool,
    cap: usize,
    /// The codes the current state's pruned successors fail with
    pruned: Vec<u32>,
}

impl<P: Spec> GenSink<P::St> for InOrder<'_, P> {
    fn generated(&mut self) {
        self.generated += 1;
    }

    fn emit(&mut self, t: &P::St) {
        if self.kids.len() > self.cap {
            return;
        }

        let fp = P::fingerprint(t);
        if !self.seen.contains(&fp) && self.here.insert(fp) {
            self.kids.push((*t, fp, P::invariants_hold(t), self.parent));
        }
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }

    fn pruned(&mut self, code: u32) {
        self.pruned.push(code);
    }
}

/// `expand` for a model that writes TLC's registers: on one worker, in the search's order,
/// checking each new successor's invariants as Next generates it, as the search does, so
/// every state reads the registers the search read; `regs` gets the registers each state
/// of the level was expanded with. `want` holds the invariant codes a pruned successor may
/// fail with, as for `expand`
fn expand_in_order<P: Spec>(level: &[(P::St, usize)], seen: &FpSet, cap: usize, scan: bool, want: &[u32], regs: &mut Vec<BTreeMap<i64, i64>>) -> Expanded<P::St> {
    let mut sink = InOrder::<P> { generated: 0, seen, here: FpSet::default(), kids: Vec::new(), parent: 0, overflowed: false, cap, pruned: Vec::new() };
    let mut out = ChunkOut { kids: Vec::new(), dead: None, over: None, pruned: Vec::new(), pruned_inv: false, generated: 0 };
    for (i, (s, _)) in level.iter().enumerate() {
        if sink.kids.len() > cap && !scan {
            break;
        }

        regs.push(crate::rt::snapshot());
        sink.parent = i;
        sink.overflowed = false;
        sink.pruned.clear();
        if P::successors(s, false, &mut sink) == 0 && P::meta().check_deadlock && out.dead.is_none() {
            out.dead = Some(i);
        }

        // a sequence a pruned successor cuts short leaves the encoding too
        if (sink.overflowed || sink.pruned.contains(&P::meta().pruned_truncated)) && out.over.is_none() {
            out.over = Some(i);
        }

        for &code in &sink.pruned {
            if want.contains(&code) && !out.pruned.iter().any(|&(c, _)| c == code) {
                out.pruned.push((code, i));
            }
            out.pruned_inv |= fails_invariant::<P>(code);
        }
    }

    let full = sink.kids.len() > cap;
    out.kids = sink.kids;
    out.generated = sink.generated;
    Expanded { chunks: vec![out], full }
}

/// Finds a shortest path to a state that fails as `target` says, keeping at most `limit`
/// states, and buffering at most `limit` successors of a level, on `threads` workers.
/// A state failing the reported invariant ends the path even when another invariant fails
/// at the same depth: the run may have stopped on it before it saw the rest of its level
pub fn reconstruct<P: Spec>(target: Target, checks: PrunedChecks, threads: usize, limit: u64) -> Result<Path<P::St>> {
    reconstruct_all::<P>(&[target], checks, threads, limit).pop().expect("one path per target")
}

/// `reconstruct` for each of `targets` in one search, which runs to the depth of the
/// deepest; a path per target, in order, or why that target has none
pub fn reconstruct_all<P: Spec>(targets: &[Target], checks: PrunedChecks, threads: usize, limit: u64) -> Vec<Result<Path<P::St>>> {
    // no progress report shows the stopped search as running while its trace is built
    crate::progress::pause();
    let over = || eyre!("the trace search passed --trace-limit ({limit} states)");
    let cap = usize::try_from(limit).unwrap_or(usize::MAX);
    let mut seen = FpSet::default();
    // each level's states with the index of their parent in the level before
    let mut levels: Vec<Vec<(P::St, usize)>> = Vec::new();
    let mut ends: Vec<Option<End>> = vec![None; targets.len()];
    // ends each invariant target not yet ended at the first of level `d`'s states, given as
    // (invariant code, index), that fails as it says; a level counts only once it fits the limit
    let hit = |ends: &mut [Option<End>], d: usize, failing: &[(u32, usize)]| {
        for (t, end) in targets.iter().zip(ends.iter_mut()) {
            if let (None, Target::Invariant(want)) = (*end, t) {
                *end = failing.iter().find(|(code, _)| code == want).map(|&(_, i)| End::Kept(d, i));
            }
        }
    };
    // the invariant codes of targets not yet ended that a pruned state may end, if the run
    // looked at pruned states
    let open_pruned = |ends: &[Option<End>]| -> Vec<u32> {
        if checks == PrunedChecks::Unchecked {
            return Vec::new();
        }
        targets
            .iter()
            .zip(ends)
            .filter_map(|(t, e)| match (t, e) {
                (Target::Invariant(c), None) => Some(*c),
                _ => None,
            })
            .collect()
    };
    // a model that writes registers explores in the search's order, which the caller started
    // from the registers the search started with
    let in_order = P::meta().runtime.is_some_and(|r| r.one_worker);
    // the registers each expanded state was expanded with, by level, for naming the slots
    let mut regs: Vec<Vec<BTreeMap<i64, i64>>> = Vec::new();
    let mut first = Vec::new();
    let mut first_fps = Vec::new();
    let mut failing = Vec::new();
    // TLCGet("level") evaluates as the search did: at each level's depth, on every worker
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    for s in P::init() {
        let fp = P::fingerprint(s);
        if seen.insert(fp) {
            // an initial state ends a trace for each invariant it fails, as `--continue` notes
            // every one there
            let i = first.len();
            P::invariant_failures(s, &mut |code| failing.push((code, i)));

            first_fps.push((fp, i));
            first.push((*s, usize::MAX));
        }
    }

    levels.push(first);
    let mut total = levels[0].len() as u64;
    // why the targets still without an end have none
    let failed: Option<color_eyre::Report> = 'search: {
        if total > limit {
            break 'search Some(over());
        }

        hit(&mut ends, 0, &failing);
        for (t, end) in targets.iter().zip(ends.iter_mut()) {
            match (*end, t) {
                (None, Target::InvariantAt { end: InvariantEnd::Kept { depth: 0, fp }, .. }) => {
                    *end = first_fps.iter().find(|(f, _)| f == fp).map(|&(_, i)| End::Kept(0, i));
                }
                (None, Target::InvariantAt { end: InvariantEnd::PrunedInit(j), .. }) => {
                    *end = Some(End::PrunedInit(*j));
                }
                _ => {}
            }
        }
        // TLC checks Init's pruned states with the rest, so a kept one failing the same way
        // makes as short a trace
        for want in open_pruned(&ends) {
            if let Some(j) = P::meta().init_pruned.iter().position(|&c| c == want) {
                let k = targets.iter().zip(&ends).position(|(t, e)| *t == Target::Invariant(want) && e.is_none()).expect("an open target");
                ends[k] = Some(End::PrunedInit(j));
            }
        }

        loop {
            if ends.iter().all(Option::is_some) {
                break 'search None;
            }

            let d = levels.len() - 1;
            if levels[d].is_empty() {
                break 'search Some(eyre!("the trace search explored {total} states without reaching the failure the run reported"));
            }

            let wants = |k: Target| targets.iter().zip(&ends).any(|(t, e)| *t == k && e.is_none());
            let (dead, overflow) = (wants(Target::Deadlock), wants(Target::Overflow));
            let want_pruned = open_pruned(&ends);
            crate::rt::set_level(d as u64 + 1);
            let level = if in_order {
                regs.push(Vec::new());
                expand_in_order::<P>(&levels[d], &seen, cap, dead || overflow, &want_pruned, &mut regs[d])
            } else {
                expand::<P>(&levels[d], &seen, threads, cap, dead || overflow, &want_pruned)
            };
            // the run reports a deadlock only when the level's successors hold every invariant,
            // so a deadlocked state in this level already ends the path
            for (t, end) in targets.iter().zip(ends.iter_mut()) {
                match (*end, t) {
                    (None, Target::Deadlock) if dead => {
                        if let Some(i) = level.chunks.iter().find_map(|o| o.dead) {
                            *end = Some(End::Kept(d, i));
                        }
                    }
                    (None, Target::Overflow) if overflow => {
                        if let Some(i) = level.chunks.iter().find_map(|o| o.over) {
                            *end = Some(End::Kept(d, i));
                        }
                    }
                    (
                        None,
                        Target::InvariantAt {
                            code,
                            end: InvariantEnd::Pruned { parent_depth, parent },
                        },
                    ) if *parent_depth == d && *parent < levels[d].len() => {
                        *end = Some(End::PrunedOf(d, *parent, *code));
                    }
                    _ => {}
                }
            }

            if ends.iter().all(Option::is_some) {
                break 'search None;
            }

            if level.full {
                break 'search Some(over());
            }

            let pruned_at: Vec<(u32, usize)> = want_pruned.iter().filter_map(|&w| level.chunks.iter().find_map(|o| o.pruned.iter().find(|&&(c, _)| c == w).copied())).collect();
            let want_kept_at = targets.iter().zip(&ends).any(|(t, e)| {
                matches!(
                    (t, e),
                    (Target::InvariantAt { end: InvariantEnd::Kept { depth, .. }, .. }, None)
                        if *depth == d + 1
                )
            });
            let (mut next, mut failing, mut next_fps) = (Vec::new(), Vec::new(), Vec::new());
            for o in level.chunks {
                for (t, fp, code, parent) in o.kids {
                    if seen.insert(fp) {
                        if code != 0 {
                            failing.push((code, next.len()));
                        }
                        if want_kept_at {
                            next_fps.push((fp, next.len()));
                        }

                        next.push((t, parent));
                    }
                }
            }

            // a kept successor that fails ends a path as short as a pruned one does
            for (t, end) in targets.iter().zip(ends.iter_mut()) {
                if let (None, Target::Invariant(want)) = (*end, t)
                    && !failing.iter().any(|(c, _)| c == want)
                    && let Some(&(_, i)) = pruned_at.iter().find(|(c, _)| c == want)
                {
                    *end = Some(End::PrunedOf(d, i, *want));
                }
            }

            total += next.len() as u64;
            levels.push(next);
            if total > limit {
                break 'search Some(over());
            }

            hit(&mut ends, d + 1, &failing);
            if want_kept_at {
                for (t, end) in targets.iter().zip(ends.iter_mut()) {
                    if let (None, Target::InvariantAt { end: InvariantEnd::Kept { depth, fp }, .. }) = (*end, t)
                        && *depth == d + 1
                    {
                        *end = next_fps.iter().find(|(f, _)| f == fp).map(|&(_, i)| End::Kept(d + 1, i));
                    }
                }
            }
        }
    };

    let failed = failed.map(|e| format!("{e}"));
    targets
        .iter()
        .zip(ends)
        .map(|(&target, end)| match (end, &failed) {
            (Some(End::Kept(d, i)), _) => path_to::<P>(&levels, &regs, target, (d, i)),
            (Some(End::PrunedOf(d, i, code)), _) => path_to::<P>(&levels, &regs, target, (d, i)).and_then(|p| ends_pruned::<P>(p, code)),
            (Some(End::PrunedInit(j)), _) => Ok(pruned_init(target, j)),
            (None, Some(why)) => Err(eyre!("{why}")),
            (None, None) => unreachable!("the search ends early only once every target has an end"),
        })
        .collect()
}

/// How the first state the search reaches with a successor that overflows or fails to
/// evaluate fails, found as `reconstruct` finds it but keeping only the level it expands, so a
/// run that prints no trace, or whose trace passes `--trace-limit`, still tells a false Assert
/// and another evaluation error from an overflow; None when the model does not say which
/// slot failed, or the search never reaches such a state
pub fn overflow_fault<P: Spec>(threads: usize, checks: PrunedChecks) -> Option<Failed> {
    let in_order = P::meta().runtime.is_some_and(|r| r.one_worker);
    let mut seen = FpSet::default();
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let mut level: Vec<(P::St, usize)> = P::init().iter().filter(|s| seen.insert(P::fingerprint(s))).map(|s| (*s, usize::MAX)).collect();
    let mut d = 0u64;
    while !level.is_empty() {
        crate::rt::set_level(d + 1);
        let mut regs = Vec::new();
        let expanded = if in_order { expand_in_order::<P>(&level, &seen, usize::MAX, true, &[], &mut regs) } else { expand::<P>(&level, &seen, threads, usize::MAX, true, &[]) };
        if let Some(i) = expanded.chunks.iter().find_map(|o| o.over) {
            // the slot that fails reads the registers the search expanded the state with
            if let Some(r) = regs.get(i) {
                crate::rt::restore(r);
            }
            crate::rt::expand_begin();
            return P::overflow_action(&level[i].0, checks)?.failed();
        }
        let mut next = Vec::new();
        for o in expanded.chunks {
            for (t, fp, _, parent) in o.kids {
                if seen.insert(fp) {
                    next.push((t, parent));
                }
            }
        }
        level = next;
        d += 1;
    }
    None
}

/// The first initial state that fails an invariant in TLC's Init order, when any does: TLC
/// checks each distinct initial state as Init finds it (skipping duplicate fingerprints under
/// VIEW or SYMMETRY) and stops at the first that fails any invariant, whereas parallel and GPU
/// searches fold level 0 by lowest invariant code
pub fn init_first<P: Spec>(checks: PrunedChecks) -> Option<(u32, InvariantEnd)> {
    let mut seen = FpSet::default();
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    for s in P::init() {
        let fp = P::fingerprint(s);
        if seen.insert(fp) {
            let code = P::invariants_hold(s);
            if code != 0 {
                return Some((code, InvariantEnd::Kept { depth: 0, fp }));
            }
        }
    }
    if checks == PrunedChecks::Checked {
        for (j, &c) in P::meta().init_pruned.iter().enumerate() {
            if let crate::generated::PrunedFail::Invariant(code) = crate::generated::PrunedFail::parse::<P>(c) {
                return Some((code, InvariantEnd::PrunedInit(j)));
            }
        }
    }
    None
}

/// Whether a pruned successor's check code `code` is an invariant's
fn fails_invariant<P: Spec>(code: u32) -> bool {
    matches!(crate::generated::PrunedFail::parse::<P>(code), crate::generated::PrunedFail::Invariant(_))
}

/// The failures [`level_first`] weighs beside invariants and errors computing a successor
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Weigh {
    /// A state with no successor, where the run checks deadlock, which TLC meets after the
    /// successors of the states before it
    pub dead: bool,
    /// A step that fails a PROPERTY's `[][A]_v` conjunct, which TLC meets after the
    /// successor's invariants and before the next successor: `Some(d)` where the liveness
    /// pass, which stops at the first level such a step is in, found one expanding the
    /// states at depth `d` (the initial ones at 0), whose level is scanned even when nothing
    /// else fails there
    pub steps: Option<u64>,
}

/// What TLC meets first in the level where a breadth-first search stops: the first level where
/// a new successor fails an invariant, or one overflows or fails to evaluate. TLC's one
/// worker takes the level's states in the order the search found them, the order `expand`
/// keeps, and stops at the first failure it meets in the order each state's slots build its
/// successors, whereas parallel and GPU searches fold a level by lowest invariant code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelFirst {
    /// A new successor that fails an invariant with `code` at `end`, with the search's
    /// totals where TLC stops on it
    Invariant { code: u32, end: InvariantEnd, at: StopCounts },
    /// An error TLC raises too, such as a false Assert, which every layout raises, with the
    /// search's totals where TLC stops on it and how it failed
    Error { at: StopCounts, fault: Failed },
    /// A state with no successor, which the search checks deadlock on, with the search's
    /// totals where TLC stops on it
    Deadlock { at: StopCounts },
    /// A step that fails a PROPERTY's `[][A]_v` conjunct or cannot evaluate one, which the
    /// liveness pass reports, with the search's totals where TLC stops on it
    Step { at: StopCounts },
    /// A value outside the state encoding, which a wider layout may hold and TLC carries on
    /// past, or a failure the level's ranking does not weigh, so a wider run settles it
    Unsettled,
}

/// The first failure one state's expansion meets, in the order its slots build
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Met {
    KeptInvariant { code: u32, fp: u64 },
    PrunedInvariant { code: u32 },
    Fault,
    /// A step that fails a PROPERTY's `[][A]_v` conjunct, which TLC checks on each successor
    /// after its invariants; `kept` where its successor is a new state the CONSTRAINT keeps,
    /// which TLC counts before it checks the step
    Step { kept: bool },
    /// A failure the level's ranking does not weigh here, such as a PROPERTY conjunct a
    /// pruned step fails, or a sequence a pruned successor cut short
    Other,
}

/// Records the first failure a state's successors meet, in the order `successors` builds them,
/// and what TLC counts up to it
struct FirstMet<'a, P: Spec> {
    met: Option<Met>,
    /// Whether a pruned step failing a PROPERTY conjunct stops the scan unsettled: in a level
    /// that also overflowed, a wider run settles it, while elsewhere the safety search leaves
    /// it to the liveness pass, so the scan looks past it
    weigh_property: bool,
    /// The successors generated before the first failure and with it, as TLC counts them
    generated: u64,
    /// The new successors kept before the first failure, and the failing one where kept
    new: u64,
    checks: PrunedChecks,
    /// With [`Weigh::steps`], the state whose successors these are and the step atoms' bits
    steps: Option<(P::St, Vec<u64>)>,
    /// The states of the levels before, whose invariants TLC does not check again
    seen: &'a FpSet,
    /// The successors the level's states built so far, which TLC checks once, as it finds
    /// them, so under SYMMETRY or VIEW an alike state built later is not checked
    here: &'a mut FpSet,
    spec: std::marker::PhantomData<P>,
}

impl<P: Spec> FirstMet<'_, P> {
    fn meet(&mut self, m: Met) {
        self.met.get_or_insert(m);
    }
}

impl<P: Spec> GenSink<P::St> for FirstMet<'_, P> {
    // TLC counts each successor as it generates it, so nothing after its stop counts
    fn generated(&mut self) {
        if self.met.is_none() {
            self.generated += 1;
        }
    }

    fn emit(&mut self, t: &P::St) {
        let fp = P::fingerprint(t);
        let new = !self.seen.contains(&fp) && self.here.insert(fp);
        if new && self.met.is_none() {
            self.new += 1;
        }
        if new {
            let code = P::invariants_hold(t);
            if code != 0 {
                self.meet(Met::KeptInvariant { code, fp });
            }
        }
        if let Some((cur, bits)) = &mut self.steps
            && self.met.is_none()
            && crate::generated::fails_action::<P>(cur, t, bits)
        {
            self.meet(Met::Step { kept: new });
        }
    }

    fn overflow(&mut self) {
        if self.met.is_none() {
            // an evaluation error or overflow while building a successor produces no state
            self.generated = self.generated.saturating_sub(1);
        }
        self.meet(Met::Fault);
    }

    fn pruned(&mut self, code: u32) {
        // a run that never checked pruned states failed on a kept one
        if self.checks == PrunedChecks::Unchecked {
            return;
        }
        match crate::generated::PrunedFail::parse::<P>(code) {
            crate::generated::PrunedFail::Invariant(code) => self.meet(Met::PrunedInvariant { code }),
            crate::generated::PrunedFail::Truncated => self.meet(Met::Other),
            crate::generated::PrunedFail::Property { .. } => {
                if self.steps.is_some() {
                    self.meet(Met::Step { kept: false });
                } else if self.weigh_property {
                    self.meet(Met::Other);
                }
            }
        }
    }
}

/// What TLC meets first in the level where a breadth-first search stops ([`LevelFirst`]),
/// with its totals there, so a run that stops on an invariant names the failure, endpoint
/// and counts TLC does whether or not it prints a trace. None when the search never reaches
/// such a level past the initial one, whose states [`init_first`] checks in Init's order
pub fn level_first<P: Spec>(threads: usize, checks: PrunedChecks, weigh: Weigh) -> Option<LevelFirst> {
    let Weigh { dead, steps: step_level } = weigh;
    let steps = step_level.is_some();
    let in_order = P::meta().runtime.is_some_and(|r| r.one_worker);
    let mut seen = FpSet::default();
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let mut level: Vec<(P::St, usize)> = P::init().iter().filter(|s| seen.insert(P::fingerprint(s))).map(|s| (*s, usize::MAX)).collect();
    let mut d = 0u64;
    // the states generated before the level being expanded, Init's as TLC counts them included
    let mut generated = P::meta().init_generated;
    while !level.is_empty() {
        crate::rt::set_level(d + 1);
        let mut regs = Vec::new();
        let expanded = if in_order { expand_in_order::<P>(&level, &seen, usize::MAX, true, &[], &mut regs) } else { expand::<P>(&level, &seen, threads, usize::MAX, true, &[]) };
        let over = expanded.chunks.iter().any(|o| o.over.is_some());
        let fails = expanded.chunks.iter().any(|o| o.kids.iter().any(|&(_, _, code, _)| code != 0) || (checks == PrunedChecks::Checked && o.pruned_inv));
        let dies = dead && expanded.chunks.iter().any(|o| o.dead.is_some());
        if over || fails || dies || step_level == Some(d) {
            let mut here = FpSet::default();
            // the new states the level's successors found before the one the search stops on
            let mut found = 0u64;
            let mut level_generated = generated;
            for (i, (s, _)) in level.iter().enumerate() {
                // each state's slots read the registers the search expanded it with
                let restore = || {
                    if let Some(r) = regs.get(i) {
                        crate::rt::restore(r);
                    }
                    crate::rt::expand_begin();
                };
                restore();
                let step_words = P::meta().live.step_atoms.div_ceil(64).max(1);
                let steps = steps.then(|| (*s, vec![0u64; step_words]));
                let mut first = FirstMet::<P> { met: None, weigh_property: over, generated: 0, new: 0, checks, steps, seen: &seen, here: &mut here, spec: std::marker::PhantomData };
                let n = P::successors(s, false, &mut first);
                level_generated = level_generated.saturating_add(first.generated);
                found += first.new;
                // TLC's totals where it stops on a successor of the level's state `i`: the
                // states found so far, the failing one if kept, the depth of states actually
                // admitted to the graph (a pruned failing successor never enters it), and on
                // its queue the level's states after `i` and the new ones before the failing one
                let at = |failing_kept: bool| StopCounts {
                    depth: if found > 0 { d + 2 } else { d + 1 },
                    generated: level_generated,
                    distinct: seen.len() as u64 + found,
                    queue: (level.len() - i - 1) as u64 + found - u64::from(failing_kept),
                };
                match first.met {
                    // TLC checks deadlock once a state's successors are all generated
                    None if dead && n == 0 && P::meta().check_deadlock => return Some(LevelFirst::Deadlock { at: at(false) }),
                    None => {}
                    Some(Met::KeptInvariant { code, fp }) => {
                        return Some(LevelFirst::Invariant {
                            code,
                            end: InvariantEnd::Kept { depth: d as usize + 1, fp },
                            at: at(true),
                        });
                    }
                    Some(Met::PrunedInvariant { code }) => {
                        return Some(LevelFirst::Invariant {
                            code,
                            end: InvariantEnd::Pruned { parent_depth: d as usize, parent: i },
                            at: at(false),
                        });
                    }
                    Some(Met::Other) => return Some(LevelFirst::Unsettled),
                    Some(Met::Step { kept }) => return Some(LevelFirst::Step { at: at(kept) }),
                    Some(Met::Fault) => {
                        restore();
                        // the first slot that fails is the one its first fault came from
                        return Some(match P::overflow_action(s, checks).and_then(|a| a.failed()) {
                            // a CONSTRAINT's error comes once TLC generated the successor
                            Some(fault) if fault.fault != Fault::Overflow => LevelFirst::Error { at: StopCounts { generated: at(false).generated + fault.at.generated(), ..at(false) }, fault },
                            _ => LevelFirst::Unsettled,
                        });
                    }
                }
            }
            // every candidate failure disappeared after representative deduplication (e.g. a
            // duplicate SYMMETRY orbit or VIEW in the same level), so continue to the next level
        }
        let mut next = Vec::new();
        for o in expanded.chunks {
            generated = generated.saturating_add(o.generated);
            for (t, fp, _, parent) in o.kids {
                if seen.insert(fp) {
                    next.push((t, parent));
                }
            }
        }
        level = next;
        d += 1;
    }
    None
}

/// The path through `levels` that ends at `(level, index)`, with the slot of each step; with
/// `regs`, each step's slot is named under the registers its state was expanded with
fn path_to<P: Spec>(levels: &[Vec<(P::St, usize)>], regs: &[Vec<BTreeMap<i64, i64>>], target: Target, (mut d, mut i): (usize, usize)) -> Result<Path<P::St>> {
    let end = i;
    let mut states = vec![levels[d][i].0];
    let mut at = vec![i];
    while d > 0 {
        i = levels[d][i].1;
        d -= 1;
        states.push(levels[d][i].0);
        at.push(i);
    }

    states.reverse();
    at.reverse();
    let writes = crate::generated::writes_registers::<P>();
    path_through_with::<P>(target, states, Some(end), writes, |j| {
        if let Some(r) = regs.get(j).and_then(|l| l.get(at[j])) {
            crate::rt::restore(r);
        }
    })
}

/// The path through `states`, each a successor of the one before, ending in a state that fails
/// as `target` says, with the slot of each step and the last state's place `end` in its level
pub fn path_through<P: Spec>(target: Target, states: Vec<P::St>, end: Option<usize>) -> Result<Path<P::St>> {
    path_through_with::<P>(target, states, end, false, |_| {})
}

/// `path_through` for a walk that saved `regs[j]`, the registers as state `j`'s expansion
/// started, for each state it expanded: each step is named under the registers the walk read
/// there, and the registers are left as the last state's expansion started
pub fn path_through_regs<P: Spec>(target: Target, states: Vec<P::St>, regs: &[BTreeMap<i64, i64>]) -> Result<Path<P::St>> {
    if regs.is_empty() {
        return path_through::<P>(target, states, None);
    }
    path_through_with::<P>(target, states, None, true, |j| {
        if let Some(r) = regs.get(j) {
            crate::rt::restore(r);
        }
    })
}

/// `path_through`, calling `before(j)` before naming the slot that leaves state `j`; with
/// `writes`, `before` puts the registers back as the search had them at state `j`, and the
/// slots write them as they are named
fn path_through_with<P: Spec>(target: Target, states: Vec<P::St>, end: Option<usize>, writes: bool, mut before: impl FnMut(usize)) -> Result<Path<P::St>> {
    crate::progress::pause();
    let mut slots = Vec::with_capacity(states.len().saturating_sub(1));
    // naming a step's slot evaluates Next again, which prints nothing a second time; with the
    // registers put back for each step, a slot reads what a sibling before it wrote, as in the
    // search
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    let named = states.windows(2).enumerate().try_for_each(|(j, w)| {
        crate::rt::set_level(j as u64 + 1);
        before(j);
        crate::rt::expand_begin();
        let k = slot_between::<P>(&w[0], &w[1]).ok_or_else(|| eyre!("no slot builds trace state {} from state {}", j + 2, j + 1))?;
        slots.push(k);
        Ok::<(), color_eyre::Report>(())
    });
    // the last state is expanded again to name an action that fails from it, under the
    // registers the search expanded it with
    if let (Ok(()), Some(last)) = (&named, states.len().checked_sub(1)) {
        before(last);
    }
    crate::rt::mute(was);
    named?;

    Ok(Path { target, states, slots, end, pruned: None })
}

/// `path` extended past its last state to the first pruned successor that fails with `code`
pub fn ends_pruned<P: Spec>(mut path: Path<P::St>, code: u32) -> Result<Path<P::St>> {
    let last = path.states.last().ok_or_else(|| eyre!("a pruned successor with no state before it"))?;
    let mut found = None;
    // Next runs again from the registers `path_to` left as the search expanded `last` with,
    // printing nothing a second time and leaving them as they were
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_level(path.states.len() as u64);
    crate::rt::expand_begin();
    P::traced_pruned(last, &mut |k, c, it| {
        if found.is_none() && c == code {
            found = Some(PrunedEnd::Successor { slot: k, it: it.to_vec() });
        }
    });
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    path.pruned = Some(found.ok_or_else(|| eyre!("no slot builds the pruned successor of trace state {}", path.states.len()))?);
    Ok(path)
}

/// The path to the initial state at index `j` of `SpecMeta::init_pruned`, which fails as `target` says
pub fn pruned_init<St>(target: Target, j: usize) -> Path<St> {
    Path {
        target,
        states: Vec::new(),
        slots: Vec::new(),
        end: None,
        pruned: Some(PrunedEnd::Init(j)),
    }
}

/// The first slot that builds `to` from `from`, or None when no action of Next does
fn slot_between<P: Spec>(from: &P::St, to: &P::St) -> Option<u32> {
    let mut slot = None;
    P::traced_successors(from, &mut |k, t| {
        if slot.is_none() && t.as_ref() == to.as_ref() {
            slot = Some(k);
        }
    });
    slot
}

/// The first slot whose successor of `from` has fingerprint `fp`, and that successor
fn successor_with<P: Spec>(from: &P::St, fp: u64) -> Option<(u32, P::St)> {
    let mut found = None;
    P::traced_successors(from, &mut |k, t| {
        if found.is_none() && P::fingerprint(t) == fp {
            found = Some((k, *t));
        }
    });
    found
}

/// The step of a lasso from the state shown before it, `from`, to graph state `to`, and the
/// state it shows. Under VIEW the graph has a node per view, standing for every state with
/// it, so as TLC does the lasso goes from each state shown to the first successor in `to`'s
/// view, which may not be `to` itself
fn lasso_step<P: Spec>(from: &P::St, to: &P::St) -> Option<(u32, P::St)> {
    if P::meta().view {
        successor_with::<P>(from, P::fingerprint(to))
    } else {
        slot_between::<P>(from, to).map(|k| (k, *to))
    }
}

/// Under VIEW, the first successor of `from` in `to`'s view, as TLC recovers a trace step
pub(crate) fn first_of_view_step<P: Spec>(from: &P::St, to: &P::St) -> Option<(u32, P::St)> {
    successor_with::<P>(from, P::fingerprint(to))
}

/// Kept state `s` as TLC prints a state
pub(crate) fn state_text<P: Spec>(s: &P::St) -> Result<String> {
    Shown::Kept(s).text::<P>()
}

/// The values of every variable of kept state `s`, by name, as JSON and as TLA+ text
pub(crate) fn vars_json<P: Spec>(s: &P::St) -> Result<(Value, Value)> {
    Shown::Kept(s).vars_json::<P>()
}

/// A state of a trace: one the search keeps, or the pruned state it ends in
enum Shown<'a, St> {
    Kept(&'a St),
    Pruned {
        from: &'a St,
        slot: u32,
        it: &'a [u64],
    },
    Init(usize),
}

impl<St> Shown<'_, St> {
    fn decode<P: Spec<St = St>>(&self, i: usize) -> Result<Val> {
        match *self {
            Shown::Kept(s) => P::decode_var(s, i),
            // the generator leaves a value it cannot print undecoded, so its decoder visits nothing
            Shown::Pruned { from, slot, it } => P::decode_pruned_var(from, slot, it, i)
                .wrap_err_with(|| {
                    format!(
                        "the pruned successor's {} cannot be printed",
                        P::meta().var_names[i]
                    )
                }),
            Shown::Init(j) => P::decode_init_pruned_var(j, i),
        }
    }

    fn fmt<P: Spec<St = St>>(&self, i: usize, out: &mut String) -> Result<()> {
        match *self {
            Shown::Kept(s) => P::fmt_var(s, i, out),
            Shown::Pruned { from, slot, it } => {
                // its text would be empty rather than fail
                self.decode::<P>(i)?;
                P::fmt_pruned_var(from, slot, it, i, out)
            }
            Shown::Init(j) => P::fmt_init_pruned_var(j, i, out),
        }
    }

    /// The state as TLC prints it, one `/\ name = value` line per variable, or just
    /// `name = value` for a lone variable
    fn text<P: Spec<St = St>>(&self) -> Result<String> {
        let n = P::meta().var_names.len();
        let mut out = String::new();
        for (i, name) in P::meta().var_names.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            if n > 1 {
                out.push_str("/\\ ");
            }
            out.push_str(name);
            out.push_str(" = ");
            self.fmt::<P>(i, &mut out)?;
        }

        Ok(out)
    }

    /// The values of every variable, by name
    fn vars_json<P: Spec<St = St>>(&self) -> Result<(Value, Value)> {
        let (mut vars, mut tla) = (Map::new(), Map::new());
        for (i, name) in P::meta().var_names.iter().enumerate() {
            vars.insert(name.to_string(), self.decode::<P>(i)?.to_json());
            let mut text = String::new();
            self.fmt::<P>(i, &mut text)?;
            tla.insert(name.to_string(), Value::String(text));
        }

        Ok((Value::Object(vars), Value::Object(tla)))
    }
}

/// A trace ready to print: TLC's text and the JSON the run prints
#[derive(Debug)]
pub struct Rendered {
    pub text: String,
    pub json: Value,
}

/// The action into a trace state, as TLC names it: none for an initial state, else its slot's
/// name, the call with its constant arguments (`Send(p1,0)`) where TLC splits Next into one
fn action<P: Spec>(slot: Option<u32>) -> &'static str {
    match slot {
        None => "Initial predicate",
        Some(k) => P::meta().slot_names.get(k as usize).copied().unwrap_or("Next"),
    }
}

/// The action that overflows from `last`, the `n`th state of a behavior, expanded again at
/// its level as the search expanded it
fn overflow_from<P: Spec>(last: &P::St, n: usize, checks: PrunedChecks) -> Option<OverflowAction> {
    // naming the action expands the last state again, which prints nothing a second time,
    // from the registers the search expanded it with; a slot reads what a sibling before it
    // wrote, as in the search, so its Assert fails as it did there, and the registers are
    // left as they were
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    crate::rt::set_level(n as u64);
    crate::rt::expand_begin();
    let action = P::overflow_action(last, checks);
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    action
}

/// `path`, an overflow's, extended to the successor its last state's failing slot built where
/// a CONSTRAINT or ACTION_CONSTRAINT raised the error: TLC generated that successor and shows
/// it last. An error where the model cannot decode it, as the trace would leave it out
pub fn ends_raised<P: Spec>(mut path: Path<P::St>, checks: PrunedChecks) -> Result<Path<P::St>> {
    let last = path.states.last().ok_or_else(|| eyre!("an empty trace"))?;
    if let Some(OverflowAction::Slot { slot, at: crate::generated::FaultAt::Generated { shown }, .. }) = overflow_from::<P>(last, path.states.len(), checks) {
        if !shown {
            bail!("action {} generated the successor its CONSTRAINT or ACTION_CONSTRAINT failed on, which the model cannot decode for the trace", op_name(slot_name::<P>(slot)));
        }
        path.pruned = Some(PrunedEnd::Successor { slot, it: Vec::new() });
    }
    Ok(path)
}

/// How the successor of the last of `states` failed, for a behavior that stopped on an
/// overflow and printed no trace naming it
pub fn behavior_fault<P: Spec>(states: &[P::St], checks: PrunedChecks) -> Option<Failed> {
    crate::progress::pause();
    overflow_from::<P>(states.last()?, states.len(), checks)?.failed()
}

/// A state a trace shows, with the slot into it
type ShownStep<'a, St> = (Shown<'a, St>, Option<u32>);

/// Each state `path` shows with the slot into it, the pruned one it ends in included
fn shown_of<P: Spec>(path: &Path<P::St>) -> Result<Vec<ShownStep<'_, P::St>>> {
    let mut shown: Vec<ShownStep<P::St>> = path
        .states
        .iter()
        .enumerate()
        .map(|(i, s)| (Shown::Kept(s), i.checked_sub(1).map(|j| path.slots[j])))
        .collect();
    match &path.pruned {
        Some(PrunedEnd::Successor { slot, it }) => {
            let from = path
                .states
                .last()
                .ok_or_else(|| eyre!("a pruned successor with no state before it"))?;
            shown.push((
                Shown::Pruned {
                    from,
                    slot: *slot,
                    it,
                },
                Some(*slot),
            ));
        }
        Some(PrunedEnd::Init(j)) => shown.push((Shown::Init(*j), None)),
        None => {}
    }
    Ok(shown)
}

/// `path` as TLC prints a counterexample, and as JSON; `inv` is the failure the run reported
/// for an invariant target. An overflow's trace names the action that overflowed from its
/// last state
pub fn render<P: Spec>(path: &Path<P::St>, inv: Option<InvFailure>, checks: PrunedChecks) -> Result<Rendered> {
    crate::progress::pause();
    // an overflow's site: what its failed check was, when the model names it
    let mut site = None;
    // a standard module's error, which TLC gives its own exit code
    let mut module = false;
    let (kind, name, head) = match (path.target, inv) {
        (Target::Deadlock, _) => ("deadlock", None, "Error: Deadlock reached.".to_string()),
        (Target::Overflow, _) => {
            let last = path.states.last().ok_or_else(|| eyre!("an empty trace"))?;
            let n = path.states.len();
            match overflow_from::<P>(last, n, checks).ok_or_else(|| eyre!("no action overflows from the trace's last state"))? {
                OverflowAction::Slot { slot, fault, site: s, .. } => {
                    site = s;
                    module = fault == Fault::Module;
                    let a = op_name(slot_name::<P>(slot));
                    let head = match fault {
                        Fault::Overflow => format!("Error: Encoding overflow computing a successor of state {n} with action {a}"),
                        // TLC's words, without the message, which the model does not keep
                        Fault::Assert => format!("Error: The first argument of Assert evaluated to FALSE computing a successor of state {n} with action {a}"),
                        Fault::Eval | Fault::Module => format!("Error: Evaluating action {a} failed computing a successor of state {n}"),
                    };
                    (fault.kind(), Some(a), head)
                }
                OverflowAction::Unnamed => ("encoding overflow", None, format!("Error: Encoding overflow computing a successor of state {n}")),
            }
        }
        (Target::Invariant(_) | Target::InvariantAt { .. }, Some(InvFailure::Violated(n))) => ("invariant", Some(n), format!("Error: Invariant {n} is violated")),
        (Target::Invariant(_) | Target::InvariantAt { .. }, Some(InvFailure::EvalError(n))) => ("invariant evaluation error", Some(n), format!("Error: Evaluating invariant {n} failed")),
        (Target::Invariant(_) | Target::InvariantAt { .. }, Some(InvFailure::Overflow(n))) => ("invariant encoding overflow", Some(n), format!("Error: Encoding overflow evaluating invariant {n}")),
        (Target::Invariant(c) | Target::InvariantAt { code: c, .. }, None) => bail!("invariant code {c:#x} with no failure to name"),
        (Target::Property(PropertyKind::Initial, n), _) => ("initial property", Some(n), format!("Error: Property {n} is violated")),
        (Target::Property(PropertyKind::Action, n), _) => ("action property", Some(n), format!("Error: Action property {n} is violated")),
    };
    // TLC words a false invariant or initial-state property on an initial state apart
    let lone_initial = matches!(inv, Some(InvFailure::Violated(_))) || matches!(path.target, Target::Property(PropertyKind::Initial, _));
    let shown = shown_of::<P>(path)?;
    let n = shown.len();
    // TLC reports an initial state's error evaluating an invariant as one computing the
    // initial states
    let head = if matches!(inv, Some(InvFailure::EvalError(_))) && n == 1 { head + crate::generated::INIT_SUFFIX } else { head };
    let mut text = head;
    let mut steps = Vec::new();
    for (i, (s, slot)) in shown.iter().enumerate() {
        let state = s.text::<P>()?;
        if lone_initial && n == 1 {
            text.push_str(" by the initial state:\n");
        } else {
            if i == 0 {
                text.push_str(if matches!(path.target, Target::Deadlock) { "\n" } else { ".\n" });
                text.push_str("Error: The behavior up to this point is:\n");
            }

            text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action::<P>(*slot))));
        }

        text.push_str(&state);
        text.push_str("\n\n");
        steps.push(step_json::<P>(s, i + 1, action::<P>(*slot), *slot)?);
    }

    let mut violation = json!({"kind": kind, "name": name});
    if module {
        violation["raised"] = json!("module");
    }
    if let Some(s) = site {
        violation["site"] = json!(s);
    }
    Ok(Rendered { text, json: json!({"violation": violation, "trace": steps}) })
}

/// A liveness counterexample: a behavior that runs from an initial state through `stem` into
/// `cycle` and then repeats `cycle` forever. Neither part holds a stuttering step, so a cycle of
/// one state that no action of Next maps to itself is the behavior stuttering there
#[derive(Debug)]
pub struct Lasso<St> {
    /// The states before the cycle, starting with an initial state when not empty
    pub stem: Vec<St>,
    /// The states of the cycle, never empty: the last steps back to the first
    pub cycle: Vec<St>,
    /// What the cycle's last step reaches
    pub back: Back,
}

/// The state a lasso's cycle closes on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Back {
    /// Its first state
    First,
    /// A state with its first state's fingerprint: under SYMMETRY, one of its orbit, which TLC
    /// still prints as going back to it
    Orbit,
}

impl<St: AsRef<[u64]>> Lasso<St> {
    /// The lasso through the states of a behavior's path: `stem` leads into `cycle`, whose last
    /// state steps back to its first. Stuttering steps (a state repeated) are dropped, as a TLA+
    /// property cannot tell a behavior from one with stuttering steps added or removed
    pub fn new(stem: Vec<St>, cycle: Vec<St>) -> Result<Self> {
        let same = |a: &St, b: &St| a.as_ref() == b.as_ref();
        let mut cycle = cycle;
        cycle.dedup_by(|b, a| same(a, b));
        while cycle.len() > 1 && same(&cycle[0], &cycle[cycle.len() - 1]) {
            cycle.pop();
        }

        let Some(first) = cycle.first() else { bail!("a lasso needs a cycle") };
        let mut stem = stem;
        stem.dedup_by(|b, a| same(a, b));
        if stem.last().is_some_and(|s| same(s, first)) {
            stem.pop();
        }

        Ok(Self { stem, cycle, back: Back::First })
    }

    /// The behavior this lasso of graph states stands for, when the graph keeps one state per
    /// orbit, so consecutive states need not be steps of Next. As TLC rebuilds its trace, each
    /// state after the initial one becomes the first successor of the state before it with its
    /// fingerprint, and the cycle closes on a state of its first state's orbit
    pub fn behavior<P: Spec<St = St>>(&self) -> Result<Self>
    where
        St: Copy,
    {
        let all: Vec<St> = self.stem.iter().chain(&self.cycle).copied().collect();
        let mut out = Vec::with_capacity(all.len());
        let mut cur = all[0];
        out.push(cur);
        for (i, next) in all.iter().enumerate().skip(1) {
            let (_, t) = successor_with::<P>(&cur, P::fingerprint(next)).ok_or_else(|| eyre!("no successor of lasso state {i} has the fingerprint of state {}", i + 1))?;
            cur = t;
            out.push(cur);
        }

        let cycle = out.split_off(self.stem.len());
        Ok(Self { stem: out, cycle, back: Back::Orbit })
    }

    /// Steps from an initial state to the first state of the cycle
    pub fn stem_steps(&self) -> u64 {
        self.stem.len() as u64
    }

    /// Steps once around the cycle, 1 for a state that stutters forever
    pub fn cycle_steps(&self) -> u64 {
        self.cycle.len() as u64
    }
}

/// One decoded state of a counterexample as JSON, `number` counting from 1 as TLC does
fn step_json<P: Spec>(
    s: &Shown<P::St>,
    number: usize,
    action: &str,
    slot: Option<u32>,
) -> Result<Value> {
    let (vars, tla) = s.vars_json::<P>()?;
    let mut step = json!({"state": number, "vars": vars, "tla": tla});
    named(&mut step, action);
    if let Some(k) = slot {
        step["slot"] = json!(k);
    }
    if !matches!(s, Shown::Kept(_)) {
        // the search never keeps this state, so no further step leaves it
        step["pruned"] = json!(true);
    }

    Ok(step)
}

/// Names a step by its action's operator, as TLC 1.7 prints it, and by its `call` too where
/// the action is one with constant arguments
fn named(step: &mut Value, action: &str) {
    step["action"] = json!(op_name(action));
    if action.contains('(') {
        step["call"] = json!(action);
    }
}

/// The operator an action names: `Send` for the call `Send(p1,0)`
pub(crate) fn op_name(action: &str) -> &str {
    action.split_once('(').map_or(action, |(op, _)| op)
}

/// Slot `k`'s action (see `action`)
fn slot_name<P: Spec>(k: u32) -> &'static str {
    P::meta().slot_names.get(k as usize).copied().unwrap_or("Next")
}

/// `lasso`, a counterexample to the temporal property `property`, as TLC prints it and as
/// JSON: `{"stem": [state], "cycle": [state], "back_to": {"state", "action", "slot"}}` where
/// each state is shaped like a safety trace's and `back_to` is the step that closes the cycle,
/// with `"action": "Stuttering"` and no slot when the last state stutters forever
///
/// Under VIEW the lasso is replayed strictly as TLC replays it, from each state shown to the
/// first successor in the next node's view; it fails when that concrete state has no step to
/// the next view, never substituting another state of the view
pub fn render_lasso<P: Spec>(property: &str, lasso: &Lasso<P::St>) -> Result<Rendered> {
    crate::progress::pause();
    let mut text = format!("Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n");
    let all: Vec<&P::St> = lasso.stem.iter().chain(&lasso.cycle).collect();
    let (mut stem, mut cycle) = (Vec::new(), Vec::new());
    // the states shown, each the step's from the one before
    let mut shown_states: Vec<P::St> = Vec::new();
    for (i, s) in all.iter().enumerate() {
        let (slot, s) = match i {
            0 => (None, **s),
            _ => {
                let (k, t) = lasso_step::<P>(&shown_states[i - 1], s).ok_or_else(|| eyre!("no slot builds lasso state {} from state {i}", i + 1))?;
                (Some(k), t)
            }
        };
        shown_states.push(s);
        let action = slot.map_or("Initial predicate", slot_name::<P>);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        let shown = Shown::Kept(&s);
        text.push_str(&shown.text::<P>()?);
        text.push_str("\n\n");
        let step = step_json::<P>(&shown, i + 1, action, slot)?;
        if i < lasso.stem.len() {
            stem.push(step)
        } else {
            cycle.push(step)
        }
    }

    let (first, last) = (lasso.stem.len() + 1, all.len());
    // a one-state cycle repeats that state, which TLC prints as stuttering even when an
    // action of Next leaves it unchanged
    let back = match lasso.back {
        // the closing step only returns to the first state's view, as TLC's `Back to state`
        Back::First => lasso_step::<P>(&shown_states[last - 1], &lasso.cycle[0]).map(|(k, _)| k),
        Back::Orbit => successor_with::<P>(&shown_states[last - 1], P::fingerprint(&lasso.cycle[0])).map(|(k, _)| k),
    };
    let back_to = match (lasso.cycle.len(), back) {
        (1, _) => {
            text.push_str(&format!("State {}: Stuttering\n", last + 1));
            json!({"state": last, "action": "Stuttering"})
        }
        (_, None) => bail!("no slot builds lasso state {first} from state {last}"),
        (_, Some(k)) => {
            text.push_str(&format!("Back to state {first}: <{}>\n\n", op_name(slot_name::<P>(k))));
            let mut back = json!({"state": first, "slot": k});
            named(&mut back, slot_name::<P>(k));
            back
        }
    };

    Ok(Rendered { text, json: json!({"stem": stem, "cycle": cycle, "back_to": back_to}) })
}

/// `path`, a behavior from an initial state whose last step violates the `[][A]_v` PROPERTY
/// `property`, as TLC prints it, and its states as a safety trace's JSON
pub fn render_action<P: Spec>(property: &str, path: &Path<P::St>) -> Result<Rendered> {
    render_step_failure::<P>(&format!("Error: Action property {property} is violated."), path)
}

/// `path` as TLC prints the behavior up to a step that failed an action property, the
/// trace's message `head` first; a step to a successor CONSTRAINT prunes ends in that state
pub fn render_step_failure<P: Spec>(head: &str, path: &Path<P::St>) -> Result<Rendered> {
    crate::progress::pause();
    let mut text = format!("{head}\nError: The behavior up to this point is:\n");
    let mut steps = Vec::new();
    for (i, (s, slot)) in shown_of::<P>(path)?.iter().enumerate() {
        let action = action::<P>(*slot);
        text.push_str(&format!("State {}: <{action}>\n", i + 1));
        text.push_str(&s.text::<P>()?);
        text.push_str("\n\n");
        steps.push(step_json::<P>(s, i + 1, action, *slot)?);
    }

    Ok(Rendered { text, json: Value::Array(steps) })
}

/// The initial state `state` that falsifies the state-predicate conjunct of PROPERTY
/// `property`, as TLC prints it inside its message, and its one-state trace
pub fn render_initial_property<P: Spec>(property: &str, state: &P::St) -> Result<Rendered> {
    render_initial_property_shown::<P>(property, Shown::Kept(state))
}

/// The pruned initial state at index `j` of `SpecMeta::init_pruned` that falsifies the
/// state-predicate conjunct of PROPERTY `property`, as TLC prints it, and its one-state trace
pub fn render_initial_property_pruned<P: Spec>(property: &str, j: usize) -> Result<Rendered> {
    render_initial_property_shown::<P>(property, Shown::Init(j))
}

fn render_initial_property_shown<P: Spec>(property: &str, shown: Shown<'_, P::St>) -> Result<Rendered> {
    crate::progress::pause();
    let text = format!(
        "Error: Property {property} is violated by the initial state:\n{}\n\n",
        shown.text::<P>()?
    );
    let step = step_json::<P>(&shown, 1, "Initial predicate", None)?;
    Ok(Rendered {
        text,
        json: Value::Array(vec![step]),
    })
}

// the tests run the trace fixtures, which a sweep build leaves out
#[cfg(all(test, not(feature = "sweep")))]
pub(crate) mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::generated::{pruned_kept_trace, pruned_unshown, trace_deadinv, trace_deadlock, trace_diehard, trace_hanoi, trace_invdepths, trace_mcdieharder, trace_missionaries, trace_overflow, trace_pruned, trace_pruned_init, trace_rich, trace_samelevel, trace_twoinv, trace_values, trace_wideseq};

    /// One state of a TLC counterexample: the action into it and each variable's value
    #[derive(Debug)]
    pub(crate) struct TlcState {
        pub action: String,
        pub vars: BTreeMap<String, String>,
    }

    /// How a TLC liveness counterexample closes its cycle
    #[derive(Debug, PartialEq, Eq)]
    pub(crate) enum TlcLoop {
        /// `Back to state N: <A>`
        Back(usize, String),
        /// `State N: Stuttering`, the last state repeating forever
        Stuttering,
    }

    /// The text of the TLC log `log` under results/tlc
    fn tlc_log(log: &str) -> String {
        let path = format!("{}/../results/tlc/{log}", env!("CARGO_MANIFEST_DIR"));
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
    }

    /// The counterexample a single-worker TLC log prints
    fn tlc_trace(log: &str) -> Vec<TlcState> {
        tlc_states(&tlc_log(log)).0
    }

    /// The liveness counterexample a single-worker TLC log prints, with how its cycle closes
    pub(crate) fn tlc_lasso(log: &str) -> (Vec<TlcState>, TlcLoop) {
        let (states, back) = tlc_states(&tlc_log(log));
        (states, back.expect("a TLC liveness counterexample closes its cycle"))
    }

    /// The operator an action header names: TLC 1.8 and later add a split action's constant
    /// arguments (`Acquire(Q)`), which TLC 1.7 and a trace's `action` leave off
    fn bare(header: &str) -> String {
        op_name(header).to_string()
    }

    /// The states of a TLC counterexample, and the line that closes a liveness one's cycle
    fn tlc_states(text: &str) -> (Vec<TlcState>, Option<TlcLoop>) {
        let mut out: Vec<TlcState> = Vec::new();
        let mut last: Option<String> = None;
        let mut on = false;
        let mut back = None;
        for line in text.lines() {
            if line.starts_with("Error: The behavior up to this point is:") || line.starts_with("Error: The following behavior constitutes a counter-example:") {
                on = true;
                continue;
            }

            if !on {
                continue;
            }

            // an error in Next follows its trace with where TLC was evaluating
            if line.starts_with(|c: char| c.is_ascii_digit()) || line.starts_with("Finished") || line.starts_with("Error:") {
                break;
            }

            if let Some(rest) = line.strip_prefix("Back to state ") {
                let (n, a) = rest.split_once(": <").unwrap();
                back = Some(TlcLoop::Back(n.parse().unwrap(), bare(a.split(" line ").next().unwrap().trim_end_matches('>'))));
                break;
            }

            if line.starts_with("State ") && line.ends_with(": Stuttering") {
                back = Some(TlcLoop::Stuttering);
                break;
            }

            if let Some(rest) = line.strip_prefix("State ") {
                let inner = rest.split_once('<').unwrap().1.trim_end_matches('>');
                let action = bare(inner.split(" line ").next().unwrap());
                out.push(TlcState { action, vars: BTreeMap::new() });
                last = None;
            } else if line.trim().is_empty() {
                last = None;
            } else if let Some((name, value)) = line.trim_start_matches("/\\ ").split_once(" = ")
                && (line.starts_with("/\\ ") || last.is_none())
            {
                out.last_mut().unwrap().vars.insert(name.to_string(), value.to_string());
                last = Some(name.to_string());
            } else {
                // TLC wraps a long value onto more lines
                let name = last.clone().expect("a value line before any variable");
                let v = out.last_mut().unwrap().vars.get_mut(&name).unwrap();
                v.push(' ');
                v.push_str(line.trim());
            }
        }

        (out, back)
    }

    /// TLA+ value text with set members, record fields and function pairs sorted, so two
    /// printings of one value compare equal whatever order each chose
    pub(crate) fn canon(text: &str) -> String {
        fn list(t: &[char], i: &mut usize, close: &str, sep: &str) -> Vec<String> {
            let mut xs = Vec::new();
            loop {
                skip(t, i);
                if at(t, *i, close) {
                    *i += close.len();
                    return xs;
                }

                xs.push(value(t, i));
                skip(t, i);
                if at(t, *i, sep) {
                    *i += sep.len();
                }
            }
        }

        fn skip(t: &[char], i: &mut usize) {
            while *i < t.len() && t[*i].is_whitespace() {
                *i += 1;
            }
        }

        fn at(t: &[char], i: usize, s: &str) -> bool {
            s.chars().enumerate().all(|(k, c)| t.get(i + k) == Some(&c))
        }

        fn value(t: &[char], i: &mut usize) -> String {
            skip(t, i);
            if at(t, *i, "<<") {
                *i += 2;
                return format!("<<{}>>", list(t, i, ">>", ",").join(", "));
            }

            match t[*i] {
                '{' => {
                    *i += 1;
                    let mut xs = list(t, i, "}", ",");
                    xs.sort();
                    format!("{{{}}}", xs.join(", "))
                }
                '[' => {
                    *i += 1;
                    let mut xs = list(t, i, "]", ",");
                    xs.sort();
                    format!("[{}]", xs.join(", "))
                }
                '(' => {
                    *i += 1;
                    let mut xs = list(t, i, ")", "@@");
                    xs.sort();
                    format!("({})", xs.join(" @@ "))
                }
                _ => {
                    let start = *i;
                    if t[*i] == '"' {
                        // past the closing quote, which no backslash escapes
                        *i += 1;
                        while t[*i] != '"' {
                            *i += if t[*i] == '\\' { 2 } else { 1 };
                        }

                        *i += 1;
                    } else {
                        while *i < t.len() && (t[*i].is_alphanumeric() || t[*i] == '_' || t[*i] == '-') {
                            *i += 1;
                        }
                    }

                    let atom: String = t[start..*i].iter().collect();
                    // a record field or a function pair carries its value along
                    skip(t, i);
                    for arrow in ["|->", ":>"] {
                        if at(t, *i, arrow) {
                            *i += arrow.len();
                            return format!("{atom} {arrow} {}", value(t, i));
                        }
                    }

                    atom
                }
            }
        }

        let t: Vec<char> = text.chars().collect();
        let mut i = 0;
        value(&t, &mut i)
    }

    /// What a fixture's run stops on
    enum Want {
        Invariant(&'static str),
        Deadlock,
        Overflow,
    }

    fn successors_of<P: Spec>(s: &P::St) -> (u32, Vec<P::St>) {
        let mut c = Collect::new();
        let n = P::successors(s, false, &mut c);
        (n, c.kids)
    }

    fn fails<P: Spec>(s: &P::St, target: Target) -> bool {
        match target {
            Target::Invariant(_) | Target::InvariantAt { .. } => P::invariants_hold(s) != 0,
            Target::Deadlock => successors_of::<P>(s).0 == 0,
            Target::Overflow => {
                let mut c = Collect::new();
                P::successors(s, false, &mut c);
                c.overflowed
            }
            Target::Property(..) => unreachable!("no search looks for a property's state"),
        }
    }

    /// The least depth of a failing state, from a plain BFS that keeps no parents
    fn failing_depth<P: Spec>(target: Target) -> usize {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fingerprint(s))).collect();
        for d in 0.. {
            assert!(!level.is_empty(), "no failing state");
            if level.iter().any(|s| fails::<P>(s, target)) {
                return d;
            }

            level = level.iter().flat_map(|s| successors_of::<P>(s).1).filter(|t| seen.insert(P::fingerprint(t))).collect();
        }

        unreachable!()
    }

    /// How many distinct states a BFS reaches up to and including the first failing depth
    fn failing_states<P: Spec>(target: Target) -> usize {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fingerprint(s))).collect();
        while !level.iter().any(|s| fails::<P>(s, target)) {
            level = level.iter().flat_map(|s| successors_of::<P>(s).1).filter(|t| seen.insert(P::fingerprint(t))).collect();
        }

        seen.len()
    }

    /// Reconstructs the fixture's trace and checks it step by step against the model and
    /// against TLC's counterexample in `log`; `same` when that is the only shortest path TLC's
    /// order and ours can pick, so the states must match too
    fn check<P: Spec>(want: Want, log: &str, same: bool) -> Path<P::St> {
        let target = match want {
            Want::Invariant(n) => Target::Invariant(1 + P::meta().invariant_names.iter().position(|x| *x == n).unwrap() as u32),
            Want::Deadlock => Target::Deadlock,
            Want::Overflow => Target::Overflow,
        };
        let path = reconstruct::<P>(target, PrunedChecks::Checked, 1, 1 << 20).unwrap();
        // the trace does not depend on how many threads search
        let par = reconstruct::<P>(target, PrunedChecks::Checked, 4, 1 << 20).unwrap();
        assert_eq!(path.slots, par.slots);
        assert!(path.states.iter().zip(&par.states).all(|(a, b)| a.as_ref() == b.as_ref()));
        assert_eq!(path.states.len(), path.slots.len() + 1);

        // (a) it starts in Init
        assert!(P::init().iter().any(|s| s.as_ref() == path.states[0].as_ref()));
        // (b) each step is a successor Next emits, built by the slot named for it
        for (i, w) in path.states.windows(2).enumerate() {
            assert!(successors_of::<P>(&w[0]).1.iter().any(|t| t.as_ref() == w[1].as_ref()), "step {} is no successor", i + 1);
            let mut built = false;
            P::traced_successors(&w[0], &mut |k, t| built |= k == path.slots[i] && t.as_ref() == w[1].as_ref());
            assert!(built, "slot {} does not build step {}", path.slots[i], i + 1);
        }

        // (c) only the last state fails, as the run reported
        let (last, rest) = path.states.split_last().unwrap();
        assert!(rest.iter().all(|s| !fails::<P>(s, target)));
        match target {
            Target::Invariant(code) | Target::InvariantAt { code, .. } => assert_eq!(P::invariants_hold(last), code),
            Target::Deadlock => assert_eq!(successors_of::<P>(last).0, 0),
            Target::Overflow => assert!(fails::<P>(last, target)),
            Target::Property(..) => unreachable!("no search looks for a property's state"),
        }

        // (d) it is as long as the BFS depth of the first failure
        assert_eq!(path.states.len() - 1, failing_depth::<P>(target));

        // TLC's counterexample has the same length, actions and values
        let tlc = tlc_trace(log);
        assert_eq!(tlc.len(), path.states.len(), "TLC's trace length");
        for (i, (s, t)) in path.states.iter().zip(&tlc).enumerate() {
            let action = if i == 0 { "Initial predicate" } else { op_name(P::meta().slot_names[path.slots[i - 1] as usize]) };
            assert_eq!(action, t.action, "state {}", i + 1);
            assert_eq!(t.vars.len(), P::meta().var_names.len());
            if !same {
                continue;
            }

            for (j, name) in P::meta().var_names.iter().enumerate() {
                let mut ours = String::new();
                P::fmt_var(s, j, &mut ours).unwrap();
                assert_eq!(canon(&ours), canon(&t.vars[*name]), "state {} variable {name}", i + 1);
            }
        }

        let inv = match want {
            Want::Invariant(n) => Some(InvFailure::Violated(P::meta().invariant_names.iter().find(|x| **x == n).unwrap())),
            Want::Deadlock | Want::Overflow => None,
        };
        let r = render::<P>(&path, inv, PrunedChecks::Checked).unwrap();
        assert_eq!(r.json["trace"].as_array().unwrap().len(), path.states.len());
        assert!(r.text.contains(&format!("State {}: <", path.states.len())));
        path
    }

    #[test]
    fn diehard() {
        let p = check::<trace_diehard::Params>(Want::Invariant("NotSolved"), "examples/diehard_diehard-w1.log", true);
        assert_eq!(p.states.len(), 7);
        let r = render::<trace_diehard::Params>(&p, Some(InvFailure::Violated("NotSolved")), PrunedChecks::Checked).unwrap();
        assert!(r.text.starts_with(
            "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ big = 0\n/\\ small = 0\n\nState 2: <FillBigJug>\n/\\ big = 5\n"
        ));
        assert!(r.text.ends_with("State 7: <BigToSmall>\n/\\ big = 4\n/\\ small = 3\n\n"));
        assert_eq!(r.json["trace"][6]["vars"], json!({"big": 4, "small": 3}));
        assert_eq!(r.json["violation"], json!({"kind": "invariant", "name": "NotSolved"}));
    }

    #[test]
    fn mcdieharder() {
        check::<trace_mcdieharder::Params>(Want::Invariant("NotSolved"), "examples/diehard_mcdieharder-w1.log", true);
    }

    #[test]
    fn missionaries() {
        // TLC walks SUBSET of the bank in another order, so it finds another crossing of the
        // same length
        let p = check::<trace_missionaries::Params>(Want::Invariant("Solution"), "examples/missionariesandcannibals_missionariesandcannibals-w1.log", false);
        assert_eq!(p.states.len(), 12);
    }

    #[test]
    fn hanoi() {
        let p = check::<trace_hanoi::Params>(Want::Invariant("NotSolved"), "examples/tower_of_hanoi_hanoi_toolbox_model_1_mc-w1.log", true);
        // 31 moves for 5 disks
        assert_eq!(p.states.len(), 32);
    }

    #[test]
    fn deadlock() {
        let p = check::<trace_deadlock::Params>(Want::Deadlock, "regress/trace_deadlock-w1.log", true);
        let r = render::<trace_deadlock::Params>(&p, None, PrunedChecks::Checked).unwrap();
        assert!(r.text.starts_with("Error: Deadlock reached.\nError: The behavior up to this point is:\n"));
        assert_eq!(r.json["violation"], json!({"kind": "deadlock", "name": null}));
        assert_eq!(r.json["trace"][2]["action"], json!("Acquire"));
        assert_eq!(r.json["trace"][2]["call"], json!("Acquire(Q)"));
        assert_eq!(r.json["trace"][2]["vars"]["owner"], json!({"a": "P", "b": "Q"}));
    }

    #[test]
    fn rich_multiword() {
        type P = trace_rich::Params;
        const { assert!(trace_rich::W > 1) };
        let p = check::<P>(Want::Invariant("Safe"), "regress/trace_rich-w1.log", true);
        let last = p.states.last().unwrap();
        let var = |n: &str| P::decode_var(last, P::meta().var_names.iter().position(|x| *x == n).unwrap()).unwrap().to_json();
        assert_eq!(var("msgs"), json!([{"from": "p1", "val": 0}, {"from": "p2", "val": 1}]));
        assert_eq!(var("trail"), json!([{"n": 0, "who": "p1"}, {"n": 0, "who": "p2"}]));
        assert_eq!(var("hist"), json!({"p1": [0, 7], "p2": [1, 7], "p3": []}));
        assert_eq!(var("pair"), json!([0, "x"]));
        assert_eq!(var("info"), json!({"count": 2, "last": "p2", "ok": true}));
        assert_eq!(var("queue"), json!(["p1", "p2", "p3"]));
        assert_eq!(var("seen"), json!([true, false]));
        let mut text = String::new();
        P::fmt_var(last, P::meta().var_names.iter().position(|x| *x == "trail").unwrap(), &mut text).unwrap();
        assert_eq!(text, "<<[n |-> 0, who |-> p1], [n |-> 0, who |-> p2]>>");
    }

    #[test]
    fn sequences_past_two_words_print_as_tlc() {
        type P = trace_wideseq::Params;
        const { assert!(trace_wideseq::W >= 4) };
        let p = check::<P>(Want::Invariant("Bad"), "regress/trace_wideseq-w1.log", true);
        let last = p.states.last().unwrap();
        let s = P::meta().var_names.iter().position(|x| *x == "s").unwrap();
        let want: Vec<i64> = (4..=19).map(|i| 50 * i).collect();
        assert_eq!(P::decode_var(last, s).unwrap().to_json(), json!(want));
        let mut text = String::new();
        P::fmt_var(last, s, &mut text).unwrap();
        let items: Vec<String> = want.iter().map(i64::to_string).collect();
        assert_eq!(text, format!("<<{}>>", items.join(", ")));
    }

    #[test]
    fn canon_sorts() {
        assert_eq!(canon("{m1, c1}"), canon("{c1,  m1}"));
        assert_eq!(canon("[E |-> {m1, c2}, W |-> {}]"), canon("[W |-> {}, E |-> {c2, m1}]"));
        assert_ne!(canon("<<1, 2>>"), canon("<<2, 1>>"));
        assert_eq!(canon(r#"("ok" :> "a\"," @@ "node-1" :> 0)"#), r#"("node-1" :> 0 @@ "ok" :> "a\",")"#);
    }

    #[test]
    fn values_print_as_tlc() {
        type P = trace_values::Params;
        const { assert!(trace_values::W > 1) };
        let p = check::<P>(Want::Invariant("Inv"), "regress/trace_values-w1.log", true);
        let last = p.states.last().unwrap();
        let ix = |n: &str| P::meta().var_names.iter().position(|x| *x == n).unwrap();
        let text = |n: &str| {
            let mut t = String::new();
            P::fmt_var(last, ix(n), &mut t).unwrap();
            t
        };
        assert_eq!(text("str"), r#""say \"hi\"\n\\""#);
        assert_eq!(text("fn"), r#"("node-1" :> 0 @@ "ok" :> 0)"#);
        assert_eq!(text("sub"), "{{}, {a}}");
        assert_eq!(text("big"), "{1, 70}");
        let var = |n: &str| P::decode_var(last, ix(n)).unwrap().to_json();
        assert_eq!(var("str"), json!("say \"hi\"\n\\"));
        assert_eq!(var("fn"), json!({"node-1": 0, "ok": 0}));
        assert_eq!(var("sub"), json!([[], ["a"]]));
        assert_eq!(var("big"), json!([1, 70]));
    }

    /// `Val::write_tla` over `decode_var` writes what the model's own `fmt_var` writes, on
    /// the first few thousand states a breadth-first search of the model reaches
    fn text_matches_model<P: Spec>() {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().to_vec();
        let mut checked = 0;
        while !level.is_empty() && checked < 5000 {
            let mut next = Vec::new();
            for s in &level {
                if !seen.insert(P::fingerprint(s)) {
                    continue;
                }
                for i in 0..P::meta().var_names.len() {
                    let (mut want, mut got) = (String::new(), String::new());
                    P::fmt_var(s, i, &mut want).unwrap();
                    P::decode_var(s, i).unwrap().write_tla(&mut got);
                    assert_eq!(got, want, "{} variable {}", P::meta().name, P::meta().var_names[i]);
                }
                checked += 1;
                next.extend(successors_of::<P>(s).1);
            }
            level = next;
        }
        assert!(checked > 1, "{}: only {checked} states", P::meta().name);
    }

    #[test]
    fn val_text_matches_generated_text() {
        text_matches_model::<trace_values::Params>();
        text_matches_model::<trace_rich::Params>();
        text_matches_model::<trace_hanoi::Params>();
        text_matches_model::<trace_wideseq::Params>();
    }

    #[test]
    fn json_keys_stay_apart() {
        let f = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Str("p"), Val::Int(2))]);
        assert_eq!(f.to_json(), json!([["p", 1], ["p", 2]]));
        let g = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Model("q"), Val::Int(2))]);
        assert_eq!(g.to_json(), json!({"p": 1, "q": 2}));
    }

    #[test]
    fn trace_ends_in_pruned_successor() {
        // TLC checks Inv on x = 4, which CONSTRAINT prunes, so its trace ends in a state the
        // search never keeps, printed from the slot's own values
        type P = trace_pruned::Params;
        let code = 1 + P::meta().invariant_names.iter().position(|x| *x == "Inv").unwrap() as u32;
        let path =
            reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 1, 1 << 20).unwrap();
        let par =
            reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 4, 1 << 20).unwrap();
        assert_eq!(path.slots, par.slots);
        assert_eq!(path.pruned, par.pruned);
        let Some(PrunedEnd::Successor { slot, .. }) = &path.pruned else {
            panic!(
                "the trace should end in a pruned successor, not {:?}",
                path.pruned
            );
        };
        assert_eq!(P::meta().slot_names[*slot as usize], "Up(2)");
        assert!(path.states.iter().all(|s| P::invariants_hold(s) == 0));

        let r = render::<P>(&path, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap();
        let steps = r.json["trace"].as_array().unwrap();
        let tlc = tlc_trace("regress/trace_pruned-w1.log");
        assert_eq!(steps.len(), 3);
        assert_eq!(tlc.len(), steps.len());
        for (i, (step, t)) in steps.iter().zip(&tlc).enumerate() {
            assert_eq!(step["action"], t.action.as_str(), "state {}", i + 1);
            for name in P::meta().var_names {
                assert_eq!(
                    canon(step["tla"][*name].as_str().unwrap()),
                    canon(&t.vars[*name]),
                    "state {} variable {name}",
                    i + 1
                );
            }
        }
        assert_eq!(steps[2]["pruned"], true);
        assert_eq!(steps[2]["call"], "Up(2)");
        assert_eq!(steps[2]["vars"]["pair"], json!([2, 4]));
        assert_eq!(steps[2]["vars"]["r"], json!({"a": 4, "b": "hi"}));
        assert!(
            r.text.contains(
                "State 3: <Up>\n/\\ x = 4\n/\\ pair = {2, 4}\n/\\ r = [a |-> 4, b |-> \"hi\"]"
            ),
            "{}",
            r.text
        );
    }

    #[test]
    fn trace_of_pruned_initial_state() {
        // TLC checks Low on x = 3, an initial state CONSTRAINT prunes
        type P = trace_pruned_init::Params;
        let path =
            reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 1, 1 << 20).unwrap();
        assert!(path.states.is_empty());
        assert_eq!(path.pruned, Some(PrunedEnd::Init(0)));
        let r = render::<P>(&path, Some(InvFailure::Violated("Low")), PrunedChecks::Checked).unwrap();
        let log = std::fs::read_to_string(format!(
            "{}/../results/tlc/regress/trace_pruned_init-w1.log",
            env!("CARGO_MANIFEST_DIR")
        ))
        .unwrap();
        assert!(log.contains("Error: Invariant Low is violated by the initial state:\nx = 3\n"));
        assert_eq!(
            r.text,
            "Error: Invariant Low is violated by the initial state:\nx = 3\n\n"
        );
        assert_eq!(r.json["trace"][0]["vars"]["x"], json!(3));
    }

    #[test]
    fn trace_ends_where_its_run_stopped() {
        // Inv fails first on the pruned x = 3, which TLC reports, then on the kept x = 2, where
        // a GPU run that skips pruned states stops instead
        type P = pruned_kept_trace::Params;
        let x = |s: &<P as Spec>::St| match P::decode_var(s, 0).unwrap() {
            Val::Int(x) => x,
            v => panic!("x is not an integer: {v:?}"),
        };
        let checked =
            reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 2, 1 << 20).unwrap();
        assert_eq!(checked.states.iter().map(x).collect::<Vec<_>>(), [0]);
        let Some(PrunedEnd::Successor { slot, .. }) = checked.pruned else {
            panic!(
                "the checked run's trace should end in the pruned x = 3, not {:?}",
                checked.pruned
            );
        };
        assert_eq!(P::meta().slot_names[slot as usize], "Jump");
        let r = render::<P>(&checked, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap();
        assert!(r.text.ends_with("State 2: <Jump>\nx = 3\n\n"), "{}", r.text);

        let unchecked =
            reconstruct::<P>(Target::Invariant(1), PrunedChecks::Unchecked, 2, 1 << 20).unwrap();
        assert_eq!(
            unchecked.states.iter().map(x).collect::<Vec<_>>(),
            [0, 1, 2]
        );
        assert_eq!(unchecked.pruned, None);
    }

    #[test]
    fn unprintable_pruned_value_costs_only_the_trace() {
        // Inv fails on the pruned y = 2, whose vals is a set literal over x's 0..10000, which
        // the trace cannot print; the path is still found and the render says why it fails
        type P = pruned_unshown::Params;
        let code = 1 + P::meta().invariant_names.iter().position(|x| *x == "Inv").unwrap() as u32;
        let path =
            reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 1, 1 << 20).unwrap();
        assert_eq!(path.states.len(), 2);
        assert!(
            matches!(path.pruned, Some(PrunedEnd::Successor { .. })),
            "{:?}",
            path.pruned
        );
        let e = render::<P>(&path, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap_err();
        assert!(
            format!("{e:#}").contains("the pruned successor's vals cannot be printed"),
            "{e:#}"
        );
    }

    #[test]
    fn trace_to_reported_invariant() {
        // TLC stops at x = 1 and reports B, though A (the lower code) fails at the same depth
        type P = trace_twoinv::Params;
        let p = check::<P>(Want::Invariant("B"), "regress/trace_twoinv-w1.log", true);
        assert_eq!(p.states.len(), 2);
        let a = reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 1, 16).unwrap();
        let x = |path: &Path<<P as Spec>::St>| P::decode_var(&path.states[1], 0).unwrap();
        assert_eq!(x(&a), Val::Int(2));
        assert_eq!(x(&p), Val::Int(1));
    }

    #[test]
    fn one_search_traces_every_target() {
        type P = trace_twoinv::Params;
        let both = reconstruct_all::<P>(&[Target::Invariant(2), Target::Invariant(1), Target::Deadlock], PrunedChecks::Checked, 2, 16);
        let x = |p: &Path<<P as Spec>::St>| P::decode_var(p.states.last().unwrap(), 0).unwrap();
        assert_eq!(x(both[0].as_ref().unwrap()), Val::Int(1));
        assert_eq!(x(both[1].as_ref().unwrap()), Val::Int(2));
        // TraceTwoInv never deadlocks, which leaves the others their paths
        let e = both[2].as_ref().unwrap_err().to_string();
        assert!(e.contains("without reaching the failure"), "{e}");
    }

    #[test]
    fn overflow_in_next_traces_to_the_state_and_names_the_action() {
        // TLC stops on a division by zero computing a successor of x = 2, after Inc twice
        type P = trace_overflow::Params;
        let p = check::<P>(Want::Overflow, "regress/trace_overflow-w1.log", true);
        assert_eq!(p.states.len(), 3);
        let r = render::<P>(&p, None, PrunedChecks::Checked).unwrap();
        assert!(r.text.starts_with("Error: Evaluating action Div failed computing a successor of state 3.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n"), "{}", r.text);
        assert!(r.text.ends_with("State 3: <Inc>\nx = 2\n\n"), "{}", r.text);
        assert_eq!(r.json["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "module", "site": 0}));
        assert_eq!(r.json["trace"][2]["vars"], json!({"x": 2}));
    }

    #[test]
    fn deadlock_outranks_a_deeper_invariant() {
        // x = 1 deadlocks at depth 1 and x = 3 fails Inv at depth 2, both found expanding
        // depth 1; TLC expands x = 1 first, and the deadlock's trace is the shorter
        let p = check::<trace_deadinv::Params>(Want::Deadlock, "regress/dead_before_inv-w1.log", true);
        assert_eq!(p.states.len(), 2);
    }

    #[test]
    fn shallower_invariant_failure_ends_the_trace() {
        // Inv1 (code 1) fails at depth 3 and Inv2 (code 2) at depth 1: the run stops at depth
        // 1 on Inv2, and the trace for its code ends there
        type P = trace_invdepths::Params;
        let p = check::<P>(Want::Invariant("Inv2"), "regress/trace_inv_depths-w1.log", true);
        assert_eq!(p.states.len(), 2);
        // a trace for Inv1 alone would run to depth 3, which the run never reaches
        assert_eq!(reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 2, 64).unwrap().states.len(), 4);
    }

    #[test]
    fn same_level_failure_across_workers() {
        // level 60 spans two of the search's chunks; the invariant's trace goes through
        // a = 60 whatever the thread count
        let p = check::<trace_samelevel::Params>(Want::Invariant("Inv"), "regress/same_level-w1.log", true);
        assert_eq!(p.states.len(), 62);
    }

    #[test]
    fn trace_limit() {
        type P = trace_deadlock::Params;
        // the deadlock is at depth 2, and its trace needs no state past it
        let kept = |limit| {
            reconstruct::<P>(Target::Deadlock, PrunedChecks::Checked, 2, limit)
                .map(|p| p.states.len())
        };
        let through = failing_states::<P>(Target::Deadlock);
        assert_eq!(kept(through as u64).unwrap(), 3);
        let e = kept(1).unwrap_err().to_string();
        assert!(e.contains("--trace-limit (1 states)"), "{e}");

        // an invariant fails in the level that passes the limit, which yields no trace
        type D = trace_diehard::Params;
        // NotSolved, the second invariant
        let target = Target::Invariant(2);
        let through = failing_states::<D>(target) as u64;
        assert_eq!(reconstruct::<D>(target, PrunedChecks::Checked, 2, through).unwrap().states.len(), 7);
        let e = reconstruct::<D>(target, PrunedChecks::Checked, 2, through - 1).unwrap_err().to_string();
        assert!(e.contains("--trace-limit"), "{e}");
    }

    #[test]
    fn level_first_keeps_first_invariant_identity_and_endpoint() {
        use crate::generated::{Cause, InvFailure, LiveMeta, ModelCode, SpecMeta, Stopped, TraceArgs, traced};

        struct MultiInv;

        static INIT: [[u64; 1]; 1] = [[0]];
        static META: SpecMeta = SpecMeta {
            name: "MultiInv",
            code: ModelCode::Generated(b"MultiInv"),
            check_deadlock: false,
            symmetry: false,
            init_generated: 1,
            init_error: None,
            init_property_first: None,
            view: false,
            invariant_names: &["A", "B"],
            inv_eval_error: 1 << 31,
            inv_overflow: 1 << 30,
            var_names: &["x"],
            slot_names: &["First", "Second", "Crash"],
            pruned_property: 1 << 29,
            pruned_truncated: 1 << 28,
            init_pruned: &[],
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
            },
            intern: None,
            runtime: None,
            labels_each_copy: true,
        };

        impl Spec for MultiInv {
            const W: usize = 1;
            const LIVE: bool = false;
            type St = [u64; 1];
            fn meta() -> &'static SpecMeta {
                &META
            }
            fn init() -> &'static [Self::St] {
                &INIT
            }
            fn load(w: &[u64]) -> Self::St {
                [w[0]]
            }
            fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
                if s[0] != 0 {
                    return 0;
                }
                // First -> x=1 (fails B, code 2), Second -> x=2 (fails A, code 1), Crash -> Assert
                sink.generated();
                sink.emit(&[1]);
                sink.generated();
                sink.emit(&[2]);
                sink.generated();
                sink.overflow();
                2
            }
            fn invariants_hold(s: &Self::St) -> u32 {
                match s[0] {
                    2 => 1, // A
                    1 => 2, // B
                    _ => 0,
                }
            }
            fn fingerprint(s: &Self::St) -> u64 {
                s[0].wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1
            }
            fn slot_of(fp: u64, cap: u64) -> u64 {
                fp % cap
            }
            fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
                0
            }
            fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
                0
            }
            fn decode_var(s: &Self::St, _: usize) -> Result<Val> {
                Ok(Val::Int(s[0] as i64))
            }
            fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
                use std::fmt::Write;
                write!(out, "{}", s[0])?;
                Ok(())
            }
            fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
                if s[0] == 0 {
                    f(0, &[1]);
                    f(1, &[2]);
                }
            }
            fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}
            fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<Val> {
                unreachable!()
            }
            fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> {
                unreachable!()
            }
            fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn overflow_action(s: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
                (s[0] == 0).then_some(OverflowAction::Slot {
                    slot: 2,
                    fault: Fault::Assert,
                    site: None,
                    at: crate::generated::FaultAt::Build,
                })
            }
        }

        let got = level_first::<MultiInv>(1, PrunedChecks::Checked, Weigh::default());
        assert_eq!(
            got,
            Some(LevelFirst::Invariant {
                code: 2,
                end: InvariantEnd::Kept {
                    depth: 1,
                    fp: MultiInv::fingerprint(&[1]),
                },
                // TLC's totals at x = 1: Init's state and x = 1 generated and found, the one
                // initial state expanded and x = 1 never queued
                at: StopCounts { depth: 2, generated: 2, distinct: 2, queue: 0 },
            })
        );

        // search combined failures by lowest invariant code (A, code 1) beside ERR_ENCODING;
        // settlement replaces both the cause and the trace endpoint with B (code 2) at x = 1
        for no_trace in [false, true] {
            let initial_stop = Stopped {
                cause: Cause::Invariant { code: 1, failure: InvFailure::Violated("A") },
                other: crate::ERR_ENCODING,
                trace: None,
                fault: None,
                summary: None,
                initial: false,
                at: None,
                settled_target: None,
            };
            let err = traced::<MultiInv>(
                Err(color_eyre::Report::new(initial_stop)),
                TraceArgs { trace: !no_trace, no_trace, trace_limit: 1024 },
                PrunedChecks::Checked,
                1,
            )
            .unwrap_err();
            let stop = err.downcast::<Stopped>().expect("a Stopped report");
            assert_eq!(stop.cause, Cause::Invariant { code: 2, failure: InvFailure::Violated("B") });
            assert_eq!(stop.other & crate::ERR_ENCODING, 0);
            assert_eq!(stop.at, Some(StopCounts { depth: 2, generated: 2, distinct: 2, queue: 0 }));
            if no_trace {
                assert!(stop.trace.is_none());
            } else {
                let rendered = stop.trace.expect("a trace");
                assert_eq!(rendered.json["violation"], json!({"kind": "invariant", "name": "B"}));
                let xs: Vec<i64> = rendered.json["trace"].as_array().unwrap().iter().map(|s| s["vars"]["x"].as_i64().unwrap()).collect();
                assert_eq!(xs, [0, 1]);
                assert_eq!(rendered.json["trace"][1]["action"], "First");
            }
        }
    }
}
