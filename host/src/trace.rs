//! Shortest counterexample traces for generated models
//!
//! The checking runs record nothing a trace needs, so they stay as fast as before. When a
//! run stops on a failed invariant, a deadlock or an overflow computing a successor,
//! `reconstruct` explores the model again on the CPU, breadth first and only to the depth
//! where it stopped, keeping each level's states with the index of their parent. The first
//! state that fails the way the run reported then leads back to an initial state through its
//! parents, which is a shortest path, and each step's action is the slot `trace::successors`
//! names for it
//!
//! The run stops at the first depth where any state fails, so no state fails the same way at
//! a shallower depth, and the breadth-first search meets the reported failure at that depth
//! first. Within a depth the path ends at the first failing state in level order, which does
//! not depend on the thread count

use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Map, Value, json};

use crate::generated::{GenSink, InvFailure, OverflowAction, Spec};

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

/// What stopped the run, which the trace leads to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A state whose `invariants_hold` code is this nonzero code
    Invariant(u32),
    /// A state Next generates no successor from
    Deadlock,
    /// A state one of whose successors holds a value outside the state encoding
    Overflow,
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
}

/// Collects the successors Next emits from one state, and whether one overflowed
struct Collect<St> {
    kids: Vec<St>,
    overflowed: bool,
}

impl<St> Collect<St> {
    fn new() -> Self {
        Self { kids: Vec::new(), overflowed: false }
    }

    fn clear(&mut self) {
        self.kids.clear();
        self.overflowed = false;
    }
}

impl<St: Copy> GenSink<St> for Collect<St> {
    fn generated(&mut self) {}

    fn emit(&mut self, s: &St) {
        self.kids.push(*s);
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }
}

/// One expanded chunk of a level, in level order: new-looking successors with their
/// fingerprint, invariant code and parent index, the first state with no successor and the
/// first state with a successor outside the encoding
struct ChunkOut<St> {
    kids: Vec<(St, u64, u32, usize)>,
    dead: Option<usize>,
    over: Option<usize>,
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
/// still found
fn expand<P: Spec>(level: &[(P::St, usize)], seen: &FpSet, threads: usize, cap: usize, scan: bool) -> Expanded<P::St> {
    let n = level.len().div_ceil(CHUNK);
    let idx = AtomicUsize::new(0);
    let held = AtomicUsize::new(0);
    let mut outs: Vec<(usize, ChunkOut<P::St>)> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..threads.clamp(1, n.max(1)))
            .map(|_| {
                sc.spawn(|| {
                    let mut mine = Vec::new();
                    let mut sink = Collect::new();
                    loop {
                        let c = idx.fetch_add(1, Ordering::Relaxed);
                        let full = held.load(Ordering::Relaxed) > cap;
                        if c >= n || (full && !scan) {
                            break;
                        }

                        let mut out = ChunkOut { kids: Vec::new(), dead: None, over: None };
                        for (i, (s, _)) in level.iter().enumerate().skip(c * CHUNK).take(CHUNK) {
                            sink.clear();
                            if P::successors(s, false, &mut sink) == 0 && P::meta().check_deadlock && out.dead.is_none() {
                                out.dead = Some(i);
                            }

                            if sink.overflowed && out.over.is_none() {
                                out.over = Some(i);
                            }

                            for t in sink.kids.iter().take_while(|_| !full) {
                                let fp = P::fingerprint(t);
                                if !seen.contains(&fp) {
                                    out.kids.push((*t, fp, P::invariants_hold(t), i));
                                }
                            }
                        }

                        held.fetch_add(out.kids.len(), Ordering::Relaxed);
                        mine.push((c, out));
                    }

                    mine
                })
            })
            .collect();

        handles.into_iter().flat_map(|h| h.join().expect("trace worker panicked")).collect()
    });
    outs.sort_by_key(|(c, _)| *c);
    Expanded { chunks: outs.into_iter().map(|(_, o)| o).collect(), full: held.into_inner() > cap }
}

/// Finds a shortest path to a state that fails as `target` says, keeping at most `limit`
/// states, and buffering at most `limit` successors of a level, on `threads` workers.
/// A state failing the reported invariant ends the path even when another invariant fails
/// at the same depth: the run may have stopped on it before it saw the rest of its level
pub fn reconstruct<P: Spec>(target: Target, threads: usize, limit: u64) -> Result<Path<P::St>> {
    reconstruct_all::<P>(&[target], threads, limit).pop().expect("one path per target")
}

/// `reconstruct` for each of `targets` in one search, which runs to the depth of the
/// deepest; a path per target, in order, or why that target has none
pub fn reconstruct_all<P: Spec>(targets: &[Target], threads: usize, limit: u64) -> Vec<Result<Path<P::St>>> {
    let over = || eyre!("the trace search passed --trace-limit ({limit} states)");
    let cap = usize::try_from(limit).unwrap_or(usize::MAX);
    let mut seen = FpSet::default();
    // each level's states with the index of their parent in the level before
    let mut levels: Vec<Vec<(P::St, usize)>> = Vec::new();
    // (level, index) of the state each target's path ends in
    let mut ends: Vec<Option<(usize, usize)>> = vec![None; targets.len()];
    // ends each invariant target not yet ended at the first of level `d`'s states, given as
    // (invariant code, index), that fails as it says; a level counts only once it fits the limit
    let hit = |ends: &mut [Option<(usize, usize)>], d: usize, failing: &[(u32, usize)]| {
        for (t, end) in targets.iter().zip(ends.iter_mut()) {
            if let (None, Target::Invariant(want)) = (*end, t) {
                *end = failing.iter().find(|(code, _)| code == want).map(|&(_, i)| (d, i));
            }
        }
    };
    let mut first = Vec::new();
    let mut failing = Vec::new();
    for s in P::init() {
        if seen.insert(P::fingerprint(s)) {
            let code = P::invariants_hold(s);
            if code != 0 {
                failing.push((code, first.len()));
            }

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
            let level = expand::<P>(&levels[d], &seen, threads, cap, dead || overflow);
            // the run reports a deadlock only when the level's successors hold every invariant,
            // so a deadlocked state in this level already ends the path
            for (t, end) in targets.iter().zip(ends.iter_mut()) {
                let at = match t {
                    Target::Deadlock if dead => level.chunks.iter().find_map(|o| o.dead),
                    Target::Overflow if overflow => level.chunks.iter().find_map(|o| o.over),
                    _ => None,
                };
                if let (None, Some(i)) = (*end, at) {
                    *end = Some((d, i));
                }
            }

            if ends.iter().all(Option::is_some) {
                break 'search None;
            }

            if level.full {
                break 'search Some(over());
            }

            let (mut next, mut failing) = (Vec::new(), Vec::new());
            for o in level.chunks {
                for (t, fp, code, parent) in o.kids {
                    if seen.insert(fp) {
                        if code != 0 {
                            failing.push((code, next.len()));
                        }

                        next.push((t, parent));
                    }
                }
            }

            total += next.len() as u64;
            levels.push(next);
            if total > limit {
                break 'search Some(over());
            }

            hit(&mut ends, d + 1, &failing);
        }
    };

    let failed = failed.map(|e| format!("{e}"));
    targets
        .iter()
        .zip(ends)
        .map(|(&target, end)| match (end, &failed) {
            (Some(end), _) => path_to::<P>(&levels, target, end),
            (None, Some(why)) => Err(eyre!("{why}")),
            (None, None) => unreachable!("the search ends early only once every target has an end"),
        })
        .collect()
}

/// The path through `levels` that ends at `(level, index)`, with the slot of each step
fn path_to<P: Spec>(levels: &[Vec<(P::St, usize)>], target: Target, (mut d, mut i): (usize, usize)) -> Result<Path<P::St>> {
    let end = i;
    let mut states = vec![levels[d][i].0];
    while d > 0 {
        i = levels[d][i].1;
        d -= 1;
        states.push(levels[d][i].0);
    }

    states.reverse();
    path_through::<P>(target, states, Some(end))
}

/// The path through `states`, each a successor of the one before, ending in a state that fails
/// as `target` says, with the slot of each step and the last state's place `end` in its level
pub fn path_through<P: Spec>(target: Target, states: Vec<P::St>, end: Option<usize>) -> Result<Path<P::St>> {
    let mut slots = Vec::with_capacity(states.len().saturating_sub(1));
    for (j, w) in states.windows(2).enumerate() {
        slots.push(slot_between::<P>(&w[0], &w[1]).ok_or_else(|| eyre!("no slot builds trace state {} from state {}", j + 2, j + 1))?);
    }

    Ok(Path { target, states, slots, end })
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

/// The values of every variable of `s`, by name
fn vars_json<P: Spec>(s: &P::St) -> Result<(Value, Value)> {
    let (mut vars, mut tla) = (Map::new(), Map::new());
    for (i, name) in P::meta().var_names.iter().enumerate() {
        vars.insert(name.to_string(), P::decode_var(s, i)?.to_json());
        let mut text = String::new();
        P::fmt_var(s, i, &mut text)?;
        tla.insert(name.to_string(), Value::String(text));
    }

    Ok((Value::Object(vars), Value::Object(tla)))
}

/// A trace ready to print: TLC's text and the JSON the run prints
#[derive(Debug)]
pub struct Rendered {
    pub text: String,
    pub json: Value,
}

/// The action `path` takes into state `i` (0-based): its slot's name, the call with its
/// constant arguments (`Send(p1,0)`) where TLC splits Next into one
fn action<P: Spec>(path: &Path<P::St>, i: usize) -> &'static str {
    match i {
        0 => "Initial predicate",
        _ => P::meta().slot_names.get(path.slots[i - 1] as usize).copied().unwrap_or("Next"),
    }
}

/// `path` as TLC prints a counterexample, and as JSON; `inv` is the failure the run reported
/// for an invariant target. An overflow's trace names the action that overflowed from its
/// last state
pub fn render<P: Spec>(path: &Path<P::St>, inv: Option<InvFailure>) -> Result<Rendered> {
    let (kind, name, head) = match (path.target, inv) {
        (Target::Deadlock, _) => ("deadlock", None, "Error: Deadlock reached.".to_string()),
        (Target::Overflow, _) => {
            let last = path.states.last().ok_or_else(|| eyre!("an empty trace"))?;
            let n = path.states.len();
            match P::overflow_action(last).ok_or_else(|| eyre!("no action overflows from the trace's last state"))? {
                OverflowAction::Slot(k) => {
                    let a = op_name(slot_name::<P>(k));
                    ("encoding overflow", Some(a), format!("Error: Encoding overflow computing a successor of state {n} with action {a}"))
                }
                OverflowAction::Unnamed => ("encoding overflow", None, format!("Error: Encoding overflow computing a successor of state {n}")),
            }
        }
        (Target::Invariant(_), Some(InvFailure::Violated(n))) => ("invariant", Some(n), format!("Error: Invariant {n} is violated")),
        (Target::Invariant(_), Some(InvFailure::EvalError(n))) => ("invariant evaluation error", Some(n), format!("Error: Evaluating invariant {n} failed")),
        (Target::Invariant(_), Some(InvFailure::Overflow(n))) => ("invariant encoding overflow", Some(n), format!("Error: Encoding overflow evaluating invariant {n}")),
        (Target::Invariant(c), None) => bail!("invariant code {c:#x} with no failure to name"),
    };
    let mut text = head;
    let mut steps = Vec::new();
    for (i, s) in path.states.iter().enumerate() {
        let mut state = String::new();
        P::fmt_state(s, &mut state)?;
        // TLC words a false invariant on an initial state apart
        if matches!(inv, Some(InvFailure::Violated(_))) && path.states.len() == 1 {
            text.push_str(" by the initial state:\n");
        } else {
            if i == 0 {
                text.push_str(if matches!(path.target, Target::Deadlock) { "\n" } else { ".\n" });
                text.push_str("Error: The behavior up to this point is:\n");
            }

            text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action::<P>(path, i))));
        }

        text.push_str(&state);
        text.push_str("\n\n");
        steps.push(step_json::<P>(s, i + 1, action::<P>(path, i), i.checked_sub(1).map(|j| path.slots[j]))?);
    }

    Ok(Rendered { text, json: json!({"violation": {"kind": kind, "name": name}, "trace": steps}) })
}

/// A PROPERTY conjunct a behavior violates outside the liveness checks, as TLC reports it
#[derive(Clone, Copy, Debug)]
pub enum PropertyFailure<'a> {
    /// A state predicate false on an initial state
    Initial(&'a str),
    /// A `[][A]_v` conjunct false on the behavior's last step
    Action(&'a str),
    /// A `[][A]_v` conjunct whose evaluation failed on the behavior's last step
    ActionError(&'a str),
}

/// The behavior `states`, which ends in a state that fails `failure`, as TLC prints the
/// counterexample (`Property P is violated by the initial state:`, `Action property P is
/// violated.` and the behavior up to this point) and as JSON
pub fn render_property<P: Spec>(states: Vec<P::St>, failure: PropertyFailure) -> Result<Rendered> {
    let (kind, name, head) = match failure {
        PropertyFailure::Initial(n) => ("initial property", n, format!("Error: Property {n} is violated by the initial state:\n")),
        PropertyFailure::Action(n) => ("action property", n, format!("Error: Action property {n} is violated.\nError: The behavior up to this point is:\n")),
        PropertyFailure::ActionError(n) => ("action property evaluation error", n, format!("Error: Evaluating action property {n} failed.\nError: The behavior up to this point is:\n")),
    };
    let path = path_through::<P>(Target::Deadlock, states, None)?;
    let mut text = head;
    let mut steps = Vec::new();
    let initial = matches!(failure, PropertyFailure::Initial(_));
    for (i, s) in path.states.iter().enumerate() {
        if !initial {
            text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action::<P>(&path, i))));
        }
        P::fmt_state(s, &mut text)?;
        text.push_str("\n\n");
        steps.push(step_json::<P>(s, i + 1, action::<P>(&path, i), i.checked_sub(1).map(|j| path.slots[j]))?);
    }

    Ok(Rendered { text, json: json!({"violation": {"kind": kind, "name": name}, "trace": steps}) })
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

        Ok(Self { stem, cycle })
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
fn step_json<P: Spec>(s: &P::St, number: usize, action: &str, slot: Option<u32>) -> Result<Value> {
    let (vars, tla) = vars_json::<P>(s)?;
    let mut step = json!({"state": number, "vars": vars, "tla": tla});
    named(&mut step, action);
    if let Some(k) = slot {
        step["slot"] = json!(k);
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
pub fn render_lasso<P: Spec>(property: &str, lasso: &Lasso<P::St>) -> Result<Rendered> {
    let mut text = format!("Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n");
    let all: Vec<&P::St> = lasso.stem.iter().chain(&lasso.cycle).collect();
    let (mut stem, mut cycle) = (Vec::new(), Vec::new());
    for (i, s) in all.iter().enumerate() {
        let slot = match i {
            0 => None,
            _ => Some(slot_between::<P>(all[i - 1], s).ok_or_else(|| eyre!("no slot builds lasso state {} from state {i}", i + 1))?),
        };
        let action = slot.map_or("Initial predicate", slot_name::<P>);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        P::fmt_state(s, &mut text)?;
        text.push_str("\n\n");
        let step = step_json::<P>(s, i + 1, action, slot)?;
        if i < lasso.stem.len() { stem.push(step) } else { cycle.push(step) }
    }

    let (first, last) = (lasso.stem.len() + 1, all.len());
    // a one-state cycle repeats that state, which TLC prints as stuttering even when an
    // action of Next leaves it unchanged
    let back_to = match (lasso.cycle.len(), slot_between::<P>(all[last - 1], &lasso.cycle[0])) {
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

// the tests run the trace fixtures, which a sweep build leaves out
#[cfg(all(test, not(feature = "sweep")))]
pub(crate) mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::generated::{trace_deadinv, trace_deadlock, trace_diehard, trace_hanoi, trace_invdepths, trace_mcdieharder, trace_missionaries, trace_overflow, trace_rich, trace_samelevel, trace_twoinv, trace_values};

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
            Target::Invariant(_) => P::invariants_hold(s) != 0,
            Target::Deadlock => successors_of::<P>(s).0 == 0,
            Target::Overflow => {
                let mut c = Collect::new();
                P::successors(s, false, &mut c);
                c.overflowed
            }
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
        let path = reconstruct::<P>(target, 1, 1 << 20).unwrap();
        // the trace does not depend on how many threads search
        let par = reconstruct::<P>(target, 4, 1 << 20).unwrap();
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
            Target::Invariant(code) => assert_eq!(P::invariants_hold(last), code),
            Target::Deadlock => assert_eq!(successors_of::<P>(last).0, 0),
            Target::Overflow => assert!(fails::<P>(last, target)),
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
        let r = render::<P>(&path, inv).unwrap();
        assert_eq!(r.json["trace"].as_array().unwrap().len(), path.states.len());
        assert!(r.text.contains(&format!("State {}: <", path.states.len())));
        path
    }

    #[test]
    fn diehard() {
        let p = check::<trace_diehard::Params>(Want::Invariant("NotSolved"), "examples/diehard_diehard-w1.log", true);
        assert_eq!(p.states.len(), 7);
        let r = render::<trace_diehard::Params>(&p, Some(InvFailure::Violated("NotSolved"))).unwrap();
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
        let r = render::<trace_deadlock::Params>(&p, None).unwrap();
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
    }

    #[test]
    fn json_keys_stay_apart() {
        let f = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Str("p"), Val::Int(2))]);
        assert_eq!(f.to_json(), json!([["p", 1], ["p", 2]]));
        let g = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Model("q"), Val::Int(2))]);
        assert_eq!(g.to_json(), json!({"p": 1, "q": 2}));
    }

    #[test]
    fn trace_to_reported_invariant() {
        // TLC stops at x = 1 and reports B, though A (the lower code) fails at the same depth
        type P = trace_twoinv::Params;
        let p = check::<P>(Want::Invariant("B"), "regress/trace_twoinv-w1.log", true);
        assert_eq!(p.states.len(), 2);
        let a = reconstruct::<P>(Target::Invariant(1), 1, 16).unwrap();
        let x = |path: &Path<<P as Spec>::St>| P::decode_var(&path.states[1], 0).unwrap();
        assert_eq!(x(&a), Val::Int(2));
        assert_eq!(x(&p), Val::Int(1));
    }

    #[test]
    fn one_search_traces_every_target() {
        type P = trace_twoinv::Params;
        let both = reconstruct_all::<P>(&[Target::Invariant(2), Target::Invariant(1), Target::Deadlock], 2, 16);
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
        let r = render::<P>(&p, None).unwrap();
        assert!(r.text.starts_with("Error: Encoding overflow computing a successor of state 3 with action Div.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n"), "{}", r.text);
        assert!(r.text.ends_with("State 3: <Inc>\nx = 2\n\n"), "{}", r.text);
        assert_eq!(r.json["violation"], json!({"kind": "encoding overflow", "name": "Div"}));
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
        assert_eq!(reconstruct::<P>(Target::Invariant(1), 2, 64).unwrap().states.len(), 4);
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
        let kept = |limit| reconstruct::<P>(Target::Deadlock, 2, limit).map(|p| p.states.len());
        let through = failing_states::<P>(Target::Deadlock);
        assert_eq!(kept(through as u64).unwrap(), 3);
        let e = kept(1).unwrap_err().to_string();
        assert!(e.contains("--trace-limit (1 states)"), "{e}");

        // an invariant fails in the level that passes the limit, which yields no trace
        type D = trace_diehard::Params;
        // NotSolved, the second invariant
        let target = Target::Invariant(2);
        let through = failing_states::<D>(target) as u64;
        assert_eq!(reconstruct::<D>(target, 2, through).unwrap().states.len(), 7);
        let e = reconstruct::<D>(target, 2, through - 1).unwrap_err().to_string();
        assert!(e.contains("--trace-limit"), "{e}");
    }
}
