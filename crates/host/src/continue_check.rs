//! `--continue`: a CPU search of a generated model that notes each state failing an
//! invariant, deadlocking or overflowing the state encoding and keeps going, as TLC's
//! `-continue` does for invariants, then traces the first state of each kind of failure
//!
//! The default search stops at the first failure and keeps none of this bookkeeping, so it
//! pays nothing for this mode. Each kind of failure is one invariant failing in an initial
//! state, where TLC checks every invariant, or failing as the first in the cfg's order that
//! fails in a successor (TLC reports only that one there too), a successor outside the
//! encoding, or a deadlock. A kind counts its states and the least depth one sits at, and
//! one trace search after the run leads to the first such state at that depth

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::marker::PhantomData;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use color_eyre::eyre::{Result, bail};
use serde_json::{Value, json};
use warpspec_abi::trace_recovery::{ContinueGate, StorageMode, gate_continue_emission};
use warpspec_store::packed::{Block, Packer};

use super::{ERR_TABLE_FULL, Totals, check_err};
use crate::check_order::{
    CheckMode, ContinueFailure as Failure, ContinueInitEnd as InitEnd, FirstMet, OrderedStep,
    OrderedStop, PrunedCheck, SafetyStop, StepConfig, is_continue_fatal as fatal,
    rank_continue as rank, scan_invariants, walk_init_continue,
};
use crate::cset;
use crate::generated::{Auto, ExpandFrom, FpKey, FpTable, GenSink, Inserted, InvFailure, Narrow, NoRoom, Owed, RaisedOn, Room, Sizing, Spec, TableRef, TraceArgs, Worker, chunks_of_len, fp128_refused, grown, in_order, over_budget, par_over, parse_inv_failure, spill_order, summary};
use crate::spill::cpu::{Cpu, ExpandWork, SpillSink};
use crate::spill::{Counts, Engine, Expanded, Faults, Handed, Misses};
use crate::trace::{self, FpSet, PrunedChecks, Target};
use crate::generated::OverflowAction;

fn failure_target(f: Failure, origin: RaisedOn) -> Target {
    match f {
        Failure::Invariant(code) => match origin {
            RaisedOn::Pruned => Target::PrunedInvariant(code),
            RaisedOn::Kept => Target::KeptInvariant(code),
            RaisedOn::Initial | RaisedOn::Unknown => Target::Invariant(code),
        },
        Failure::Overflow => Target::Overflow,
        Failure::Deadlock => Target::Deadlock,
    }
}

/// How often a kind of failure occurred
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Seen<St> {
    /// Distinct states that failed this way
    states: u64,
    /// The least depth of one, counting an initial state as 1 as TLC counts a trace's states
    depth: u64,
    /// The greatest depth of one: past 1, TLC's -continue recovers its trace through Init
    /// and Next as it meets it, running their runtime operators again
    deepest: u64,
    /// Where the search first met one
    first: Met,
    /// Whether the first one met was an initial, kept or pruned state, `Unknown` where the
    /// search cannot order two met in one level and they differ
    origin: RaisedOn,
    /// For a first one that is a pruned successor, the state that generated it and its code
    pruned: Option<(St, u32)>,
}

impl<St: Copy + AsRef<[u64]>> Seen<St> {
    /// Takes the failure met at `first` as the first one where the search met it earlier
    fn take_first(&mut self, first: Met, origin: RaisedOn, pruned: Option<(St, u32)>) {
        match self.first.order(first) {
            Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal) => {}
            Some(std::cmp::Ordering::Greater) => (self.origin, self.pruned) = (origin, pruned),
            // neither is known to come first, as for two the spill tier met in one level: what
            // both share still holds of the first
            None => {
                if self.origin != origin {
                    self.origin = RaisedOn::Unknown;
                }
                let same = match (&self.pruned, &pruned) {
                    (Some((a, ca)), Some((b, cb))) => ca == cb && a.as_ref() == b.as_ref(),
                    _ => false,
                };
                if !same {
                    self.pruned = None;
                }
            }
        }
        self.first = self.first.earlier(first);
    }
}

/// Where the search met a failure: the level it expanded, 0 for the initial states, the
/// place in that level of the state it expanded, which orders failures in one level as a
/// search by one worker meets them, and the place among that state's successors, kept and
/// pruned, in the order Next generates them. The spill tier checks states apart from the ones
/// that generated them, so it knows no place
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Met {
    level: u64,
    place: Option<u64>,
    seq: u64,
}

impl Met {
    /// At `place` of `level`
    fn at(level: u64, place: u64) -> Self {
        Self { level, place: Some(place), seq: 0 }
    }

    /// Somewhere in `level`
    fn somewhere(level: u64) -> Self {
        Self { level, place: None, seq: 0 }
    }

    /// The same state's `seq`th successor
    fn nth(self, seq: u64) -> Self {
        Self { seq, ..self }
    }

    /// How `self` orders against `o` in one worker's search, None where a place is unknown
    fn order(self, o: Met) -> Option<std::cmp::Ordering> {
        match self.level.cmp(&o.level) {
            std::cmp::Ordering::Equal => Some((self.place?, self.seq).cmp(&(o.place?, o.seq))),
            ord => Some(ord),
        }
    }

    /// The earlier of `self` and `o`; in one level, a failure met at an unknown place may come
    /// first, so the place is known only when both are
    fn earlier(self, o: Met) -> Met {
        match self.level.cmp(&o.level) {
            std::cmp::Ordering::Less => self,
            std::cmp::Ordering::Greater => o,
            std::cmp::Ordering::Equal => match self.order(o) {
                Some(std::cmp::Ordering::Greater) => o,
                Some(_) => self,
                None => Met { level: self.level, place: None, seq: 0 },
            },
        }
    }
}

/// What the search knows of the overflow site a failed build stopped at
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BuildSite {
    /// The site the model names for a parent's first failed build
    Known(u64),
    /// A failed build the search cannot name a site for: any build of a model with runtime
    /// operators, which the search cannot repeat, a build the model names no slot or site
    /// for, and every failed build of a parent after its first, which only the ordered replay
    /// places. Such a build may have reached a runtime effect
    Unknown,
}

impl BuildSite {
    fn of(site: Option<u64>) -> Self {
        site.map_or(Self::Unknown, Self::Known)
    }

    /// The summary's entry for it, `null` where it is unknown
    fn json(self) -> Value {
        match self {
            Self::Known(id) => json!(id),
            Self::Unknown => Value::Null,
        }
    }
}

/// The failures one worker saw
struct Found<St> {
    failures: BTreeMap<Failure, Seen<St>>,
    /// The sites of the failed builds, grouped. A single trace cannot identify all the sites
    /// a spilled search reached, or establish their order
    sites: BTreeSet<BuildSite>,
    /// The most successors Next generated from one state, kept and pruned
    most: u64,
    /// Whether CONSTRAINT or ACTION_CONSTRAINT pruned a successor, whose fingerprint the
    /// search never took
    pruned: bool,
}

impl<St> Default for Found<St> {
    fn default() -> Self {
        Self { failures: BTreeMap::new(), sites: BTreeSet::new(), most: 0, pruned: false }
    }
}

impl<St: Copy + AsRef<[u64]>> Found<St> {
    fn note(&mut self, f: Failure, depth: u64, at: Met, origin: RaisedOn, pruned: Option<(St, u32)>) {
        self.add(f, Seen { states: 1, depth, deepest: depth, first: at, origin, pruned });
    }

    fn merge(&mut self, other: Found<St>) {
        self.sites.extend(other.sites);
        self.most = self.most.max(other.most);
        self.pruned |= other.pruned;
        for (f, o) in other.failures {
            self.add(f, o);
        }
    }

    /// Adds `o`'s failures of kind `f`; the first of a kind seen keeps its origin whole, as it
    /// orders against no other
    fn add(&mut self, f: Failure, o: Seen<St>) {
        match self.failures.entry(f) {
            Entry::Vacant(v) => {
                v.insert(o);
            }
            Entry::Occupied(mut s) => {
                let s = s.get_mut();
                s.states += o.states;
                s.depth = s.depth.min(o.depth);
                s.deepest = s.deepest.max(o.deepest);
                s.take_first(o.first, o.origin, o.pruned);
            }
        }
    }
}

/// Notes the invariants a new state at `depth`, met `at`, fails according to the authoritative
/// `--continue` scan policy (`CheckMode::Continue.invariant_scan`).
fn note_invariants<P: Spec>(found: &mut Found<P::St>, s: &P::St, depth: u64, at: Met) {
    let origin = if depth == 1 { RaisedOn::Initial } else { RaisedOn::Kept };
    scan_invariants::<P>(s, CheckMode::Continue.invariant_scan(depth == 1), |code, _| {
        found.note(Failure::Invariant(code), depth, at, origin, None);
        halt_if_fatal::<P>(Failure::Invariant(code));
    });
}

/// Halts a model with TLC's runtime operators at a failure TLC's `-continue` stops on, as TLC
/// stops there, so no later state prints or writes a register; the search goes on muted to
/// place the failures it ranks
fn halt_if_fatal<P: Spec>(f: Failure) {
    if P::meta().runtime.is_some() && fatal(f) {
        crate::rt::halt();
    }
}

/// Hands a state's successors to `inner` and notes the failures TLC's -continue notes on them:
/// a successor outside the encoding against the state at `depth`, and a pruned successor that
/// fails an invariant at its own depth, each time it is generated, as TLC checks it then; a
/// sequence cut short there leaves the encoding
struct Noting<'k, P: Spec, K> {
    inner: &'k mut K,
    found: Found<P::St>,
    depth: u64,
    /// The state being expanded
    parent: P::St,
    /// Where the state being expanded sits, and the place among its successors of the next
    at: Met,
    /// The builds of the state being expanded that failed, Next's or its checks'
    failed: u64,
    /// The successors Next generated from it, kept and pruned
    generated: u64,
    /// The successors Next kept from it
    kept: u64,
    _p: PhantomData<P>,
}

impl<P: Spec, K: GenSink<P::St>> GenSink<P::St> for Noting<'_, P, K> {
    fn generated(&mut self) {
        self.generated = self.generated.saturating_add(1);
        self.inner.generated();
    }

    fn emit(&mut self, s: &P::St) {
        self.kept = self.kept.saturating_add(1);
        self.inner.ordinal(self.at.seq);
        self.inner.emit(s);
        self.at.seq += 1;
    }

    fn overflow(&mut self) {
        self.failed = self.failed.saturating_add(1);
        halt_if_fatal::<P>(Failure::Overflow);
    }

    fn pruned(&mut self, code: u32) {
        let at = self.at;
        self.at.seq += 1;
        self.found.pruned = true;
        match PrunedCheck::parse(code) {
            PrunedCheck::Invariant { code: c, .. } => {
                self.found.note(Failure::Invariant(c), self.depth + 1, at, RaisedOn::Pruned, Some((self.parent, c)));
                halt_if_fatal::<P>(Failure::Invariant(c));
            }
            PrunedCheck::Truncated => {
                self.failed = self.failed.saturating_add(1);
                halt_if_fatal::<P>(Failure::Overflow);
            }
            PrunedCheck::Property { .. } => {}
        }
    }
}

/// Expands `s`, a state of the level at `depth` met `at`, into `sink`; the failures it shows: a
/// deadlock when `deadlock`, a successor outside the encoding, and the pruned successors that
/// fail an invariant. A failing state is explored on, as TLC's -continue explores it
fn expand_noting<P: Spec, K: GenSink<P::St>>(s: &P::St, inline: bool, deadlock: bool, depth: u64, at: Met, sink: &mut K) -> Found<P::St> {
    let mut n = Noting::<P, K> { inner: sink, found: Found::default(), depth, parent: *s, at, failed: 0, generated: 0, kept: 0, _p: PhantomData };
    if P::successors(s, inline, &mut n) == 0 && deadlock {
        n.found.note(Failure::Deadlock, depth, at, RaisedOn::Kept, None);
        halt_if_fatal::<P>(Failure::Deadlock);
    }
    n.found.most = n.generated;
    n.found.pruned |= n.generated.saturating_sub(n.failed).saturating_sub(n.kept) > 0;

    // TLC meets the state's successors' invariant failures before an error computing one of
    // them, as `-continue`'s report ranks them
    if n.failed > 0 {
        // only pure builds can be inspected again on a worker. The ordered replay
        // restores the registers for a runtime model, where this scan cannot
        let site = if P::meta().runtime.is_none() {
            P::overflow_action(s, PrunedChecks::Checked).and_then(|a| a.failed()?.site)
        } else {
            None
        };
        n.found.sites.insert(BuildSite::of(site));
        // the model names only the first failed build, so a later one, such as a runtime
        // effect after an ordinary overflow, is one whose site the search does not know
        if n.failed > 1 {
            n.found.sites.insert(BuildSite::Unknown);
        }
        n.found.note(Failure::Overflow, depth, at.nth(u64::MAX), RaisedOn::Kept, None);
    }

    n.found
}

/// A level's sink: dedups successors in the table, checks the new ones and notes failures
struct Sink<'a, P: Spec> {
    table: TableRef<'a, P::Fp>,
    /// Probes after which an insert finds no room
    probes: u64,
    room: NoRoom,
    /// Whether an earlier chunk already left states waiting in `pending`, so later inserts
    /// must queue behind them instead of overtaking them in the table
    defer: bool,
    next: Vec<P::St>,
    /// Successors the table had no room for, not yet known to be new (`NoRoom::Wait`), with
    /// where the state that generated them sits so a grown table keeps TLC's ordering
    pending: Vec<(P::St, Met)>,
    /// New successors the table had no room for, noted already (`NoRoom::Owe`)
    owed: Owed<P::St, P::Fp>,
    gen_all: u64,
    gen_in: u64,
    added: u64,
    /// The table had no free slot for a new state
    full: bool,
    /// Depth of the states this sink takes in
    depth: u64,
    /// Where the state being expanded, or for Init the initial state taken in, sits, with the
    /// place among its successors of the one being taken in
    at: Met,
    found: Found<P::St>,
}

impl<'a, P: Spec> Sink<'a, P> {
    fn shared(table: &'a FpTable<P::Fp>, depth: u64, room: NoRoom, defer: bool) -> Self {
        Self::with_table(TableRef::Shared(table), depth, room, defer)
    }

    fn with_table(table: TableRef<'a, P::Fp>, depth: u64, room: NoRoom, defer: bool) -> Self {
        // the caller sets the place of each state it expands
        let at = Met::somewhere(depth - 1);
        let probes = room.probes(table.table());
        Self { table, probes, room, defer, next: Vec::new(), pending: Vec::new(), owed: Owed::default(), gen_all: 0, gen_in: 0, added: 0, full: false, depth, at, found: Found::default() }
    }

    /// Adds `s` to the table and, when it is new, checks it and keeps it for the next level
    fn admit(&mut self, s: &P::St) {
        if self.table.failed() {
            return;
        }
        // once a state waits for room in `pending`, queue every later state behind it so
        // table growth preserves exact FIFO order
        if self.room == NoRoom::Wait && (self.defer || !self.pending.is_empty()) {
            self.pending.push((*s, self.at));
            return;
        }
        let fp = P::fp(s);
        self.admit_fp_inner(s, fp);
    }

    fn admit_fp(&mut self, s: &P::St, fp: P::Fp) {
        if self.table.failed() {
            return;
        }
        if self.room == NoRoom::Wait && (self.defer || !self.pending.is_empty()) {
            self.pending.push((*s, self.at));
            return;
        }
        self.admit_fp_inner(s, fp);
    }

    fn admit_fp_inner(&mut self, s: &P::St, fp: P::Fp) {
        loop {
            match self.table.table().insert_within::<P>(fp, self.probes) {
                Inserted::Present(_) => return,
                Inserted::Added(_) => {
                    self.fresh(s);
                    if self.table.should_proactive_grow(self.added) {
                        let front = self.front();
                        let _ = self.table.try_grow::<P>(self.added, front, &mut self.probes, self.room);
                    }
                    return;
                }
                _ => {
                    let front = self.front();
                    if self.table.try_grow::<P>(self.added, front, &mut self.probes, self.room) {
                        continue;
                    }
                    if self.table.failed() {
                        return;
                    }
                    match self.room {
                        // a full table stops the run on capacity: a model with runtime
                        // operators halts here, so no later state of the level prints or
                        // writes a register
                        NoRoom::Stop => {
                            self.full = true;
                            if P::meta().runtime.is_some() {
                                crate::rt::halt();
                            }
                        }
                        NoRoom::Wait => self.pending.push((*s, self.at)),
                        NoRoom::Owe => {
                            if self.owed.take(s, fp) {
                                self.fresh(s);
                            }
                        }
                    }
                    return;
                }
            }
        }
    }

    /// Bytes of frontier the sink holds, its new and waiting states whole
    fn front(&self) -> u64 {
        self.added.saturating_add(self.pending.len() as u64).saturating_mul(std::mem::size_of::<P::St>() as u64)
    }

    /// Counts the new state `s`, notes its invariants and keeps it for the next level; the walk
    /// over Init ([`walk_init`]) noted the initial states'
    fn fresh(&mut self, s: &P::St) {
        self.added += 1;
        if self.depth > 1 {
            note_invariants::<P>(&mut self.found, s, self.depth, self.at);
        }
        self.next.push(*s);
    }
}

impl<P: Spec> GenSink<P::St> for Sink<'_, P> {

    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: &P::St) {
        self.gen_in += 1;
        self.admit(s);
    }

    // `Noting` takes a successor's overflow and pruned failures, and the walk over Init takes
    // Init's
    fn overflow(&mut self) {}

    fn pruned(&mut self, _: u32) {}

    fn ordinal(&mut self, seq: u64) {
        self.at = self.at.nth(seq);
    }
}

impl<P: Spec> Worker for Sink<'_, P> {
    fn added(&self) -> u64 {
        self.added
    }

    fn waiting(&self) -> bool {
        !self.pending.is_empty() || !self.owed.is_empty()
    }
}

/// What expanding part of a level found
struct Part<P: Spec> {
    gen_all: u64,
    gen_in: u64,
    added: u64,
    next: Vec<Vec<P::St>>,
    /// Successors the table had no room for, not yet known to be new, with their places
    pending: Vec<(P::St, Met)>,
    /// New successors the table had no room for, noted already
    owed: Owed<P::St, P::Fp>,
    found: Found<P::St>,
}

impl<P: Spec> Default for Part<P> {
    fn default() -> Self {
        Self { gen_all: 0, gen_in: 0, added: 0, next: Vec::new(), pending: Vec::new(), owed: Owed::default(), found: Found::default() }
    }
}

impl<P: Spec> Part<P> {
    fn take(&mut self, s: Sink<'_, P>) -> Result<()> {
        if s.full {
            check_err(ERR_TABLE_FULL)?;
        }

        self.gen_all += s.gen_all;
        self.gen_in += s.gen_in;
        self.added += s.added;
        if !s.next.is_empty() {
            self.next.push(s.next);
        }

        self.pending.extend(s.pending);
        self.owed.extend(s.owed);
        self.found.merge(s.found);
        Ok(())
    }

    /// Whether a state waits for room in the table, new or not yet known to be
    fn waiting(&self) -> bool {
        !self.pending.is_empty() || !self.owed.is_empty()
    }
}

/// The search: every reachable state, whatever fails in it, and then the failures found
/// with a trace to the first state of each kind unless `t` asks for none. An auto-sized table
/// grows as the plain search's does, and past its memory budget the search goes on in the
/// compact set and the spill tier, noting failures there as here
pub fn run<P: Spec>(inline: bool, threads: usize, sizing: &Sizing, t: TraceArgs, deadlock: bool) -> Result<Value> {
    let start = Instant::now();
    let (tot, mut found, extra, end) = search::<P>(inline, threads, sizing, deadlock)?;
    let sites = std::mem::take(&mut found.sites);
    let most = found.most;
    // under VIEW or SYMMETRY, TLC recovering a trace may meet a state the CONSTRAINT pruned,
    // initial or a successor, whose fingerprint the search never took
    let meta = P::meta();
    let unsure_recovery = (meta.view || meta.symmetry) && (found.pruned || meta.init_generated > P::init().len() as u64);
    let secs = start.elapsed().as_secs_f64();
    let spilled = extra["auto"]["spilled"] == json!(true);
    let storage = if spilled { StorageMode::Spill } else { StorageMode::Exact };
    let mut shown = BTreeMap::new();
    let mut recovery_gate = ContinueGate::EmitAll;
    if !found.failures.is_empty() {
        let uncertain = found.most > t.max_set_size
            || unsure_recovery
            || found.failures.contains_key(&Failure::Overflow)
            || crate::generated::writes_registers::<P>();
        // a representative cannot prove recovery of a second state with a different path
        if uncertain && found.failures.iter().any(|(f, s)| !fatal(*f) && s.states > 1) {
            return Err(crate::HostStop::trace_recovery("cannot verify every trace TLC recovers for repeated failures during --continue").into());
        }
        let targets: Vec<_> = found.failures.iter().map(|(&f, s)| failure_target(f, s.origin)).collect();
        let decisions = crate::generated::exploring_again::<P, _>(threads, |n| -> Result<_> {
            let budget = trace::recovery_limit::<P>(t.trace_limit);
            let limit = if t.no_trace { budget } else { t.trace_limit };
            let paths = trace::reconstruct_all::<P>(&targets, PrunedChecks::Checked, n, limit);
            let limited = |e: &color_eyre::Report| {
                limit < budget && matches!(e.downcast_ref::<trace::SearchFailure>(), Some(trace::SearchFailure::Limit(_)))
            };
            let missing: Vec<_> = targets.iter().zip(&paths)
                .filter_map(|(&target, path)| path.as_ref().is_err_and(limited).then_some(target))
                .collect();
            // one bounded second search for every target beyond the display limit
            let mut retries = if missing.is_empty() {
                Vec::new()
            } else {
                trace::reconstruct_all::<P>(&missing, PrunedChecks::Checked, n, budget)
            }.into_iter();
            let mut decisions = Vec::with_capacity(targets.len());
            for (&f, path) in found.failures.keys().zip(paths) {
                let inv = match f {
                    Failure::Invariant(c) => Some(parse_inv_failure::<P>(c)?),
                    _ => None,
                };
                let (p, limited) = match path {
                    Ok(p) => (p, false),
                    Err(e) if limited(&e) => {
                        (retries.next().expect("one result per missing target").map_err(trace::unsupported)?, true)
                    }
                    Err(e) => return Err(trace::unsupported(e).into()),
                };
                let decision = trace::decide::<P>(&p, inv, t, trace::SearchRecovery::Continue(storage));
                decisions.push(decision);
                if !t.no_trace {
                    shown.insert(f, if limited { Err(color_eyre::Report::new(trace::SearchFailure::Limit(limit))) } else { Ok(p) });
                }
            }
            Ok(decisions)
        })?;
        recovery_gate = gate_continue_emission(&decisions);
    }
    let kinds = kinds::<P>(found)?;
    // TLC prints a trace at each failure, and fails recovering one through a state an action
    // of which generates more than -maxSetSize successors, which stops -continue with an error
    // of its own there; the search does not tell which action generated them or where TLC
    // meets that state against its stop
    if !kinds.is_empty() && most > t.max_set_size {
        return Err(color_eyre::Report::new(crate::HostStop::unsettled(format!(
            "the --continue search cannot tell where TLC's -continue stops: a state has {most} successors, more than -maxSetSize ({}), and TLC fails recovering any counterexample trace through an action of it that generates that many, which stops -continue with an error of its own",
            t.max_set_size
        ))));
    }
    let mut candidates = Vec::new();
    let (mut violations, printed): (Vec<Value>, Vec<(Option<String>, Printed)>) =
        report::<P>(&kinds, threads, shown, &mut candidates)?.into_iter().map(|r| (r.v, (r.stderr, r.printed))).unzip();
    // where TLC's -continue meets each kind against its stop
    let mut reached = vec![Reached::Before; kinds.len()];
    // TLC's -continue stops at its first error, and its totals are the ones there; a spilled
    // search held more states than memory does, so it gives none, and `warpspec tlc` stops
    // rather than print the whole search's. Init that stopped or raised stops TLC there,
    // before any successor. The replay in one worker's order places each kind against the
    // stop by the order Next emits successors in, which the search's places, one per state
    // expanded, cannot tell apart
    let placed = match !spilled && end == InitEnd::Done && kinds.iter().any(|k| k.failures.iter().any(|&(f, _)| fatal(f))) {
        true => crate::generated::exploring_again::<P, _>(1, |_| stopping_totals::<P>(inline, deadlock, t.trace_limit, t.max_set_size, &mut candidates))?,
        false => None,
    };
    let mut encoding_overflow = false;
    if let Some(stop) = placed
        && kinds.iter().any(|k| k.failures.iter().any(|(f, _)| *f == stop.failure))
    {
        encoding_overflow = stop.encoding_overflow;
        for (i, (k, v)) in kinds.iter().zip(violations.iter_mut()).enumerate() {
            let placed = if k.failures.iter().any(|(f, _)| *f == stop.failure) {
                v["stopped_bfs"] = stop.totals.clone();
                if !t.no_trace {
                    v["stop_trace"] = json!(stop.traced);
                }
                if let Some(build) = &stop.build {
                    v["stop_build"] = json!({"violation": build});
                }
                if let Some(state) = &stop.state {
                    v["stop_state"] = state.clone();
                }
                if let Some(state) = &stop.pruned {
                    v["stop_pruned"] = state.clone();
                }
                if let Some(replay) = &stop.replay {
                    v["replay"] = replay.clone();
                }
                if stop.deadlock_after_raise {
                    v["stop_deadlock"] = json!(true);
                }
                reached[i] = Reached::Stop { traced: stop.traced };
                "stop"
            } else if k.failures.iter().any(|(f, _)| stop.before.contains(f)) {
                if !t.no_trace && stop.traced_before.contains(&i) {
                    v["before_trace"] = json!(true);
                }
                "before"
            } else {
                reached[i] = Reached::After;
                "after"
            };
            v["tlc_cutoff"] = json!(placed);
        }
        // TLC reports the false invariants before its stop in the order it met them, which
        // the kinds' rank order need not be, so those take their slots in that order
        let met = |k: &Kind<P::St>| k.failures.iter().filter_map(|(f, _)| stop.before.position(f)).min();
        let slots: Vec<usize> = (0..kinds.len()).filter(|&i| violations[i]["tlc_cutoff"] == "before").collect();
        let mut ordered: Vec<(usize, Value)> = slots.iter().map(|&i| (met(&kinds[i]).unwrap_or(usize::MAX), violations[i].take())).collect();
        ordered.sort_by_key(|(at, _)| *at);
        for (&i, (_, v)) in slots.iter().zip(ordered) {
            violations[i] = v;
        }
    }
    // TLC prints each trace as it meets the failure, so none is printed before the run is
    // known to stand; when the search stopped on a narrow-encoding overflow (not a TLC error),
    // the CLI discards this narrow run's violations and traces to widen or report the overflow
    if !encoding_overflow {
        if let ContinueGate::StopBeforeEmitting { reason, .. } = recovery_gate {
            return Err(crate::HostStop::trace_recovery(format!("cannot verify TLC’s trace recovery during --continue ({reason:?})")).into());
        }
        unsettled_print::<P>(&kinds, &reached, &printed, unsure_recovery)?;
        for text in printed.into_iter().filter_map(|(text, _)| text) {
            eprint!("{text}");
        }
    }
    let mut out = summary::<P>("cpu", &tot, secs, extra);
    if matches!(end, InitEnd::Fatal(_) | InitEnd::Raised(_)) {
        crate::check_order::Cutoff { generated: tot.gen_all, distinct: tot.distinct }.write_initial_counts(&mut out);
    }
    out["status"] = json!(if kinds.is_empty() { "ok" } else { "violations" });
    out["violations"] = Value::Array(violations);
    if !sites.is_empty() {
        out["successor_sites"] = Value::Array(sites.iter().map(|s| s.json()).collect());
    }
    if matches!(end, InitEnd::Fatal(_)) {
        out["stopped_in_init"] = json!(true);
    }
    if let InitEnd::Raised(m) = end {
        out["status"] = json!("violations");
        out["init_error"] = json!(m);
    }
    Ok(out)
}

/// Where TLC's -continue meets a kind of failure against its stop
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reached {
    /// Before its stop, or where no stop is placed
    Before,
    /// At its stop, where the ordered replay found the trace TLC prints there among the
    /// kind's checked traces (`traced`)
    Stop { traced: bool },
    /// Past its stop, which TLC never meets
    After,
}

/// What the search shows of how TLC prints a kind's traces as it meets them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Printed {
    /// TLC prints the trace to the kind's one failing state as the search found it
    /// ([`trace::decide`])
    AsFound,
    /// Only one representative of several failing states was checked
    Unchecked,
}

/// An error where what TLC's -continue does at a failure it meets, `reached` before its
/// stop or at it, hangs on what the search does not record. TLC prints each failure's trace
/// as it meets it, recovering every state past the first from its fingerprint by running Init
/// and Next again: where the search cannot tell that the recovery finds the trace it found
/// (`printed`), TLC may fail it, which stops -continue with an error of its own, or print
/// another, and where the recovery may meet a pruned state (`unsure_recovery`), every trace
/// TLC meets must be checked; and where the model writes TLC's registers, the recovery's
/// writes are TLC's as it searches on, past a false invariant it goes on from, which the
/// search never made
fn unsettled_print<P: Spec>(kinds: &[Kind<P::St>], reached: &[Reached], printed: &[(Option<String>, Printed)], unsure_recovery: bool) -> Result<()> {
    for ((k, &reached), &(_, printed)) in kinds.iter().zip(reached).zip(printed) {
        if reached == Reached::After {
            continue;
        }
        let checked = printed == Printed::AsFound || reached == (Reached::Stop { traced: true });
        if unsure_recovery && !checked {
            return Err(color_eyre::Report::new(crate::HostStop::unsettled(
                "the --continue search cannot tell whether TLC's -continue prints every trace it meets as found: under VIEW or SYMMETRY, TLC recovering a trace's states from their fingerprints may meet a state the CONSTRAINT pruned, and fail or print another, and the search checked no trace to some failure TLC meets",
            )));
        }
        if crate::generated::writes_registers::<P>() && k.seen.deepest > 1 && k.failures.iter().any(|&(f, _)| !fatal(f)) {
            return Err(color_eyre::Report::new(crate::HostStop::unsettled(
                "the --continue search cannot tell what TLC's -continue does past a false invariant: TLC recovers its trace by running Init and Next again as it meets it, and keeps the registers they write there as it searches on",
            )));
        }
    }
    Ok(())
}

/// Where TLC's -continue stops, with one worker: the first failure of a kind it stops at, met
/// past Init's states, and its totals there as TLC prints them (`stopped_bfs`)
struct StopTotals {
    failure: Failure,
    /// The stop is warpspec's own narrow-encoding overflow (`Fault::Overflow`), not a TLC error
    encoding_overflow: bool,
    /// Ordered replay verified every edge of the trace and its terminal check
    traced: bool,
    /// The first failing build's own site, independent of the grouped overflow trace
    build: Option<Value>,
    totals: Value,
    /// The false invariants TLC's -continue met before it stopped, which it reports in the
    /// order it met them
    before: FirstMet<Failure>,
    /// The kinds, by their place in the report, whose trace to one of `before` the replay
    /// walked in TLC's order to the first state that broke it
    traced_before: Vec<usize>,
    /// The kept successor whose invariant raised the error it stopped at
    /// (`{"tla", "level"}`), if that is how it stopped
    state: Option<Value>,
    /// The exact pruned successor that raised, independent of any grouped trace
    pruned: Option<Value>,
    /// What TLC's replay of the state it expanded met, where an invariant's error stopped it
    replay: Option<Value>,
    /// A failed build stopped the state's expansion before Next generated any successor, with
    /// deadlock checking, so TLC finds the state deadlocked too where the build raised
    deadlock_after_raise: bool,
}

/// The first failure TLC's -continue stops at past Init's states, found by exploring again
/// in one worker's order through [`OrderedStep`], with TLC's totals there: the states
/// generated and distinct so far, the ones still on the queue, and the depth of the last new
/// state, and the false invariants it met before. None where no such failure comes before the
/// search holds `limit` states, or Init's states fail first, where TLC stops computing them
/// and the search's own totals stand. An error where the replay cannot tell how TLC prints
/// a false invariant met before an error building a successor, which may fail TLC's print
/// and stop it at that invariant instead
fn stopping_totals<P: Spec>(inline: bool, deadlock: bool, limit: u64, cap: u64, candidates: &mut [Candidate<P::St>]) -> Result<Option<StopTotals>> {
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let mut seen = FpSet::default();
    let mut cur = Vec::new();
    // TLC's -continue checks every invariant on an initial state in Init's order, kept or
    // pruned, and any that fails to evaluate stops it inside Init
    let mut before = FirstMet::default();
    let mut traced_before = Vec::new();
    for (at, item) in crate::init_order::items::<P>() {
        crate::init_order::start_through::<P>(at);
        let mut init_fatal = false;
        match item {
            crate::init_order::Item::Kept(i) => {
                let s = &P::init()[i];
                if seen.insert(P::fp(s)) {
                    cur.push(*s);
                    scan_invariants::<P>(s, CheckMode::Continue.invariant_scan(true), |c, _| {
                        let f = Failure::Invariant(c);
                        init_fatal |= fatal(f);
                        before.insert(f);
                    });
                }
            }
            crate::init_order::Item::Pruned(j) => {
                if let PrunedCheck::Invariant { code, .. } =
                    PrunedCheck::parse(P::meta().init_pruned[j])
                {
                    let f = Failure::Invariant(code);
                    init_fatal |= fatal(f);
                    before.insert(f);
                }
            }
        }
        if init_fatal {
            return Ok(None);
        }
    }
    crate::rt::start_rest();
    let init = cur.len() as u64;
    let mut generated = P::meta().init_generated;
    let mut depth = 1u64;
    while !cur.is_empty() {
        crate::rt::set_level(depth);
        // TLC's depth is that of the last new state it found, so one found in this level
        // before the stop, queued or not, puts it a level deeper
        let known = seen.len() as u64;
        let mut step = OrderedStep::<P, _, _, _>::new(
            StepConfig::continue_fatal(deadlock),
            cur[0],
            |fp| seen.insert(fp),
            P::fp,
            |_, fp| fp,
        );
        for (p, s) in cur.iter().enumerate() {
            step.begin_state(*s, p as u32);
            let from = ExpandFrom::now::<P>();
            let start = step.next.len();
            let kept_from = step.nonfatal_kept.len();
            let n = P::successors(s, inline, &mut step);
            if step.uncounted_fork {
                return Ok(None);
            }
            let action = step.continue_build(s, &from);
            step.finish_state(s, n, &from);
            // a trace to a false invariant is TLC's where its states were each first found
            // from the one before, ending at the first state in TLC's order to break it
            for (code, t) in &step.nonfatal_kept[kept_from..] {
                let f = Failure::Invariant(*code);
                if !before.contains(&f) {
                    traced_before.extend(candidates.iter().filter(|c| c.matches(depth, s, f, Some(t), None)).map(|c| c.kind));
                }
            }
            if let Some(OrderedStop::Safety(sstop)) = step.stop {
                let failure = match sstop {
                    SafetyStop::Invariant(c) => Failure::Invariant(c),
                    SafetyStop::Overflow | SafetyStop::Raised => Failure::Overflow,
                    SafetyStop::Deadlock => Failure::Deadlock,
                };
                // a build the model names no slot for may be in any action; only an error TLC
                // raises too stops TLC's trace rebuild, whereas a narrow-encoding overflow
                // (`Fault::Overflow`) lets auto-widen retry in a wider layout
                let raised_build = match action {
                    Some(OverflowAction::Slot { fault, .. }) => crate::generated::Raised::of(Some(fault)).is_some(),
                    Some(OverflowAction::Unnamed) | None => true,
                };
                let failed_slot = action.and_then(|a| match a {
                    OverflowAction::Slot { slot, .. } if slot != warpspec_abi::NO_SLOT => Some(slot),
                    OverflowAction::Slot { .. } | OverflowAction::Unnamed => None,
                });
                if failure == Failure::Overflow
                    && raised_build
                    && false_before_failed_build::<P>(s, &from, failed_slot, &step.next[start..])
                {
                    return Err(color_eyre::Report::new(crate::HostStop::unsettled(
                        "the --continue search cannot tell where TLC's -continue stops: a false invariant it met on a successor comes before an error building another in what may be the same action, and TLC's print of that invariant's trace rebuilds the whole action, which meets the error and stops -continue at the invariant; the model does not say how TLC splits Next into actions",
                    )));
                }
                if let SafetyStop::Invariant(c) = sstop
                    && c & warpspec_abi::INV_EVAL_ERROR != 0
                    && !rebuilds_raised_step::<P>(s, &from, depth, c, step.stop_state.as_ref(), cap)
                {
                    return Err(color_eyre::Report::new(crate::HostStop::unsettled(
                        "the --continue search cannot tell where TLC's -continue stops: TLC prints the trace to a successor an invariant failed to evaluate on by rebuilding the whole of the successor's action, which may meet an error building another successor or pass -maxSetSize and stop -continue with that error instead; the model does not say how TLC splits Next into actions",
                    )));
                }
                before.extend(step.nonfatal_invs.iter().map(|&c| Failure::Invariant(c)));
                let t = step.totals_at_stop(depth, generated, known, (cur.len() - p - 1) as u64);
                let totals = json!({"depth": t.depth, "generated": t.generated, "distinct": t.distinct, "queue": t.queue, "init": init, "init_generated": P::meta().init_generated});
                // the state whose invariant raised, which TLC's -continue records the error's
                // own class for, and what its replay of the state it expanded then met
                let state = step.stop_state.as_ref().and_then(|t| trace::kept_state_tla::<P>(t, depth + 1));
                let pruned = match sstop {
                    SafetyStop::Invariant(c) if c & warpspec_abi::INV_EVAL_ERROR != 0
                        && step.stop_state.is_none() && P::meta().runtime.is_none() =>
                    {
                        trace::pruned_state_tla::<P>(s, c, depth + 1)
                    }
                    _ => None,
                };
                let replay = step.replay_seen(s, &from, depth + 1).map(|r| r.json());
                let traced = candidates.iter().any(|c| c.matches(depth, s, failure, step.stop_state.as_ref(), action));
                let build = action.and_then(OverflowAction::failed).map(|f| f.violation());
                let deadlock_after_raise = step.deadlock_after_raise;
                let encoding_overflow = failure == Failure::Overflow && !raised_build;
                return Ok(Some(StopTotals { failure, encoding_overflow, traced, build, totals, before, traced_before, state, pruned, replay, deadlock_after_raise }));
            }
            for c in candidates.iter_mut() {
                c.advance(depth, s, &step.next[start..]);
            }
            if known + step.added > limit {
                return Ok(None);
            }
        }
        generated += step.gen_all;
        before.extend(step.nonfatal_invs.iter().map(|&c| Failure::Invariant(c)));
        cur = step.next;
        depth += 1;
    }
    Ok(None)
}

/// Whether TLC surely rebuilds the step from `s`, at TLC level `level`, to the successor an
/// invariant failed to evaluate on with `code` ([`trace::rebuilds_last_step`]): `kept`, or
/// where none is kept, the first pruned successor that failed with it. It expands `s` again
/// from the registers `from` its expansion started with
fn rebuilds_raised_step<P: Spec>(s: &P::St, from: &ExpandFrom, level: u64, code: u32, kept: Option<&P::St>, cap: u64) -> bool {
    let mut slot = None;
    match kept {
        Some(t) => {
            let fp = P::fp(t);
            from.again(|| P::traced_successors(s, &mut |k, u| {
                if slot.is_none() && P::fp(u) == fp {
                    slot = Some(k);
                }
            }));
        }
        None => from.again(|| P::traced_pruned(s, &mut |k, c, _| {
            if slot.is_none() && c == code {
                slot = Some(k);
            }
        })),
    }
    slot.is_some_and(|k| trace::rebuilds_last_step::<P>(s, from, level, k, cap))
}

/// Whether a false invariant TLC's -continue met expanding `s`, on a successor of `new`, the
/// states the expansion found first, or on a pruned one, may be in the action of the build of
/// slot `failed` that raised (any slot, where the model does not name it). TLC prints that
/// invariant's trace before it meets the error, rebuilding the trace's last step from the
/// whole of its action ([`trace::rebuilds_last_step`]), which meets the error there and stops
/// -continue at the invariant instead. It expands `s` again from the registers `from` its
/// expansion started with
fn false_before_failed_build<P: Spec>(s: &P::St, from: &ExpandFrom, failed: Option<u32>, new: &[P::St]) -> bool {
    let reached = |slot: u32| failed.is_none_or(|f| slot <= f && trace::Reach::in_model(P::meta(), f, slot) != trace::Reach::Skipped);
    let new: FpSet<P::Fp> = new.iter().map(P::fp).collect();
    let mut kept = Vec::new();
    from.again(|| P::traced_successors(s, &mut |slot, t| {
        if reached(slot) && new.contains(&P::fp(t)) {
            kept.push(*t);
        }
    }));
    let mut hit = from.again(|| {
        kept.iter().any(|t| {
            let mut false_here = false;
            scan_invariants::<P>(t, CheckMode::Continue.invariant_scan(false), |c, _| false_here |= !fatal(Failure::Invariant(c)));
            false_here
        })
    });
    from.again(|| P::traced_pruned(s, &mut |slot, code, _| {
        hit |= reached(slot)
            && matches!(PrunedCheck::parse(code), PrunedCheck::Invariant { code: c, .. } if !fatal(Failure::Invariant(c)));
    }));
    hit
}

/// What the walk over Init's states found
struct InitWalk<St> {
    end: InitEnd,
    /// Init's distinct kept states up to where the walk ended, in Init's order
    kept: Vec<St>,
    /// Init's kept states the walk generated, repeats too
    gen_in: u64,
    found: Found<St>,
}

/// Walks Init's states in TLC's order through [`walk_init_continue`].
fn walk_init<P: Spec>(table: Option<&FpTable<P::Fp>>) -> InitWalk<P::St> {
    let mut found = Found::default();
    let w = walk_init_continue::<P>(table, |at, code| {
        found.note(Failure::Invariant(code), 1, Met::at(0, u64::from(at)), RaisedOn::Initial, None);
    });
    InitWalk { end: w.end, kept: w.kept, gen_in: w.gen_in, found }
}

/// The search `run` reports: the totals, the failures, the summary's extra fields and how
/// Init ended. The table's memory goes back before it returns, as the trace search keeps
/// states of its own
fn search<P: Spec>(inline: bool, threads: usize, sizing: &Sizing, deadlock: bool) -> Result<(Totals, Found<P::St>, Value, InitEnd)> {
    let slot_bytes = FpTable::<P::Fp>::SLOT_BYTES;
    let (slots, auto) = match sizing {
        Sizing::Fixed(s) => (*s, None),
        Sizing::Auto(a) => (a.start_for(slot_bytes), Some(a)),
        // `gen-cpu-bfs --continue` sizes its own table and asks for no bitmap
        Sizing::Dense(..) => bail!("checker error: the --continue search keeps a fingerprint table, not a dense bitmap"),
    };
    let room = NoRoom::of::<P>(auto.is_some(), threads);
    let st_bytes = std::mem::size_of::<P::St>() as u64;
    let t_alloc = Instant::now();
    let mut table = FpTable::new(slots)?;
    let alloc_s = t_alloc.elapsed().as_secs_f64();
    let (mut grows, mut grow_s) = (0u32, 0.0);
    let extra = |table: &FpTable<P::Fp>, grows: u32, grow_s: f64| {
        let mut x = json!({"threads": threads, "slots": table.cap(), "alloc_s": alloc_s, "inline": inline, "continue": true});
        if let Some(a) = auto {
            x["auto"] = json!({"start_slots": a.start_for(slot_bytes), "grows": grows, "grow_s": grow_s, "ram_budget": a.ram, "spilled": false});
        }
        x
    };

    let mut tot = Totals::default();
    let walk = walk_init::<P>(auto.is_none().then_some(&table));
    if let InitEnd::Full(_) = walk.end {
        check_err(ERR_TABLE_FULL)?;
    }
    // Init's states the CONSTRAINT rejects still count as generated, as in TLC; an error that
    // stopped Init leaves those after it ungenerated
    tot.gen_all += match walk.end {
        InitEnd::Fatal(at) | InitEnd::Full(at) => (u64::from(at) + 1).min(P::meta().init_generated),
        InitEnd::Done | InitEnd::Raised(_) => P::meta().init_generated,
    };
    tot.gen_in += walk.gen_in;
    let (end, mut found) = (walk.end, walk.found);
    let (mut cur, mut seed): (Vec<Vec<P::St>>, bool) = match end {
        // TLC stops inside Init, with its states counted and none expanded
        InitEnd::Fatal(_) | InitEnd::Raised(_) | InitEnd::Full(_) => {
            tot.init = walk.kept.len() as u64;
            tot.distinct = tot.init;
            if tot.gen_all > 0 {
                tot.depth = 1;
            }
            (Vec::new(), false)
        }
        // a fixed table holds Init's states already, so the search goes on from them
        InitEnd::Done if auto.is_none() => {
            tot.init = walk.kept.len() as u64;
            tot.distinct = tot.init;
            (vec![walk.kept], false)
        }
        // an auto-sized table takes them as level 0, put through the emit site, whose new
        // states are at depth 1, as it may grow or spill on the way
        InitEnd::Done => (vec![walk.kept], true),
    };
    loop {
        let width: u64 = cur.iter().map(|v| v.len() as u64).sum();
        if width == 0 {
            break;
        }

        if !seed {
            tot.depth += 1;
            tot.widest = tot.widest.max(width);
        }
        crate::rt::set_level(tot.depth);
        crate::progress::level(tot.depth, tot.gen_all, tot.distinct, width);
        let depth = tot.depth;
        // `--continue` orders equal-depth failures by TLC's single-worker BFS discovery
        // position, so parallel expansion commits chunks in exact frontier order (and
        // runtime-effect specs run single-threaded to preserve effect order too)
        let single = seed || threads == 1 || P::meta().runtime.is_some();
        const PAR_CHUNK: usize = 256;
        let chunks = if single { Vec::new() } else { chunks_of_len(&cur, PAR_CHUNK) };
        let seg_base: Vec<usize> = if single {
            Vec::new()
        } else {
            cur.iter()
                .scan(0usize, |at, v| {
                    let b = *at;
                    *at += v.len();
                    Some(b)
                })
                .collect()
        };
        let mut part = Part::<P>::default();
        let mut from = 0;
        let mut cursor = (0usize, 0usize);
        let mut place = 0u64;
        loop {
            let done = if single { cursor.0 == cur.len() } else { from == chunks.len() };
            // the last parent or worker chunk may take both frontiers past the budget after its
            // last check, so a finished level still spills or stops on it
            if done && !part.waiting() && !over_budget(auto, &table, (width + part.added).saturating_mul(st_bytes)) {
                break;
            }

            let mut trip = u64::MAX;
            if let Some(a) = auto {
                // the level being expanded stays in memory until it ends
                let frontier = (width + part.added + part.pending.len() as u64).saturating_mul(st_bytes);
                let held = tot.distinct + part.added;
                match Room::of(a, &table, held, frontier, part.waiting()) {
                    Room::Spill(why) => {
                        if let Some(order) = in_order::<P>(threads) {
                            bail!("checker error: {why} at depth {} with {held} states; {order}, which the compact set and spilling do not, so the search stops here", tot.depth);
                        }
                        if let Some(order) = spill_order::<P>(threads) {
                            bail!("{why} at depth {} with {held} states; {order}, so the search stops here; set a fixed table large enough with --slots, or free memory for the budget, half of what is available", tot.depth);
                        }
                        // the spill tier holds 64-bit keys
                        if P::Fp::BITS != 64 {
                            bail!("{why} at depth {} with {held} states, and a --fp128 run cannot move to the compact set and spill, which hold 64-bit keys; set a fixed table large enough with --slots, or free memory for the budget, half of what is available", tot.depth);
                        }

                        eprintln!("{why} at depth {} with {held} states; moving to the compact set and spilling to {}", tot.depth, a.dir.display());
                        let mut x = extra(&table, grows, grow_s);
                        x["auto"]["spilled"] = json!(true);
                        x["auto"]["spill_depth"] = json!(tot.depth);
                        x["auto"]["spill_states"] = json!(held);
                        found.merge(part.found);
                        let at = if single { cursor } else { chunks.get(from).copied().unwrap_or((cur.len(), 0)) };
                        let acc = Counts { gen_all: part.gen_all, gen_in: part.gen_in, ..Default::default() };
                        // the walk over Init noted Init's states, and a growth notes the
                        // waiting successors, so none waits here noted. The level's states
                        // not yet expanded and the next level's go over packed, as the plain
                        // search hands its blocks over
                        let (cur, next) = (packed_from::<P>(cur, at, threads), packed_from::<P>(part.next, (0, 0), threads));
                        let r = Handed::<P> { tot, seed, cur, next, pending: part.pending.into_iter().map(|(s, _)| s).collect(), checked: Vec::new(), acc, deadlock, held: 0 };
                        let (tot, notes) = P::narrow(Spilled { inline, threads, table, handed: r, auto: a, deadlock, extra: &mut x }).unwrap_or_else(|| Err(fp128_refused("the spill tier")))?;
                        found.merge(notes);
                        return Ok((tot, found, x, end));
                    }
                    Room::Grow => {
                        let t = Instant::now();
                        table = grown::<P>(&table, threads, held, tot.depth)?;
                        grow_s += t.elapsed().as_secs_f64();
                        grows += 1;
                        // the states that found no room go in now, as if their inserts had waited
                        std::mem::take(&mut part.owed).pay::<P>(&table)?;
                        let mut sink = Sink::<P>::shared(&table, depth + 1, room, false);
                        for (s, met) in std::mem::take(&mut part.pending) {
                            sink.at = met;
                            sink.admit(&s);
                        }
                        part.take(sink)?;
                        continue;
                    }
                    // its states are whole
                    Room::Fill { states, bytes } => trip = states.min(bytes / st_bytes.max(1)),
                }
            }

            if done {
                break;
            }

            if single {
                let base_bytes = (width + part.added + part.pending.len() as u64).saturating_mul(st_bytes);
                let t_ref = TableRef::unique(&mut table, auto, tot.distinct + part.added, base_bytes, tot.depth, &mut grows, &mut grow_s);
                let mut sink = Sink::<P>::with_table(t_ref, depth + 1, room, !part.pending.is_empty());
                let (mut g, mut j) = cursor;
                let mut stop_now = false;
                while g < cur.len() {
                    let seg = &cur[g];
                    while j < seg.len() {
                        let s = &seg[j];
                        if seed {
                            // the walk over Init counted and noted them
                            sink.at = Met::at(0, place);
                            sink.admit(s);
                        } else {
                            sink.at = Met::at(depth, place);
                            let notes = expand_noting::<P, _>(s, inline, deadlock, depth, sink.at, &mut sink);
                            sink.found.merge(notes);
                        }
                        j += 1;
                        place += 1;
                        let front = sink.front();
                        if sink.table.failed() || sink.waiting() || sink.table.must_spill::<P>(sink.added, front, sink.waiting(), &mut sink.probes, sink.room) {
                            stop_now = true;
                            break;
                        }
                    }
                    if j == seg.len() {
                        g += 1;
                        j = 0;
                    }
                    if stop_now {
                        break;
                    }
                }
                cursor = (g, j);
                let grow_err = sink.table.take_err();
                part.take(sink)?;
                grow_err?;
            } else {
                // Expand a batch of chunks in parallel against the read-only table, then
                // commit in exact frontier order so orbit representatives, discovery places,
                // and `--continue` violation order match 1-worker TLC.
                struct ParContChunk<St, K> {
                    cands: Vec<(St, K, Met)>,
                    gen_all: u64,
                    gen_in: u64,
                    found: Found<St>,
                    overflowed: bool,
                }
                struct ParContSink<'a, P: Spec> {
                    table: &'a FpTable<P::Fp>,
                    probes: u64,
                    seen: &'a mut FpSet<P::Fp>,
                    cap: usize,
                    overflowed: bool,
                    at: Met,
                    cands: Vec<(P::St, P::Fp, Met)>,
                    gen_all: u64,
                    gen_in: u64,
                }
                impl<P: Spec> GenSink<P::St> for ParContSink<'_, P> {
                    fn generated(&mut self) {
                        self.gen_all += 1;
                    }
                    fn emit(&mut self, s: &P::St) {
                        self.gen_in += 1;
                        if self.overflowed {
                            return;
                        }
                        let fp = P::fp(s);
                        if self.table.contains_within::<P>(fp, self.probes) {
                            return;
                        }
                        if self.seen.contains(&fp) {
                            return;
                        }
                        if self.cands.len() >= self.cap {
                            self.overflowed = true;
                            return;
                        }
                        self.seen.insert(fp);
                        self.cands.push((*s, fp, self.at));
                    }
                    fn overflow(&mut self) {}
                    fn pruned(&mut self, _: u32) {}
                    fn ordinal(&mut self, seq: u64) {
                        self.at = self.at.nth(seq);
                    }
                }
                let probes = room.probes(&table);
                let fixed_cap = if auto.is_none() { table.cap() as usize } else { usize::MAX };
                let max_chunks = (threads * 4).max(16);
                let batch_end = (from + max_chunks).min(chunks.len());
                let cand_bytes = std::mem::size_of::<(P::St, P::Fp, Met)>().max(1) as u64;
                let cand_budget = trip.min((64 << 20) / cand_bytes).max(1);
                let idx = std::sync::atomic::AtomicUsize::new(from);
                let held = std::sync::atomic::AtomicU64::new(0);
                let workers = threads.min(batch_end - from).max(1);
                let mut batch: crate::generated::Placed<ParContChunk<P::St, P::Fp>> = std::thread::scope(|sc| {
                    let table = &table;
                    let cur = &cur;
                    let chunks = &chunks;
                    let seg_base = &seg_base;
                    let handles: Vec<_> = (0..workers)
                        .map(|_| {
                            sc.spawn(|| {
                                let mut seen = FpSet::default();
                                let mut mine = Vec::new();
                                while held.load(std::sync::atomic::Ordering::Relaxed) < cand_budget {
                                    let k = idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                    if k >= batch_end {
                                        break;
                                    }
                                    let (g, a) = chunks[k];
                                    let seg = &cur[g];
                                    let slice = &seg[a..(a + PAR_CHUNK).min(seg.len())];
                                    seen.clear();
                                    let mut sink = ParContSink::<P> {
                                        table,
                                        probes,
                                        seen: &mut seen,
                                        cap: fixed_cap,
                                        overflowed: false,
                                        at: Met::somewhere(depth),
                                        cands: Vec::new(),
                                        gen_all: 0,
                                        gen_in: 0,
                                    };
                                    let mut local_found = Found::default();
                                    for (j, s) in slice.iter().enumerate() {
                                        if sink.overflowed {
                                            break;
                                        }
                                        let at = Met::at(depth, (seg_base[g] + a + j) as u64);
                                        sink.at = at;
                                        let notes = expand_noting::<P, _>(s, inline, deadlock, depth, at, &mut sink);
                                        local_found.merge(notes);
                                    }
                                    held.fetch_add(sink.cands.len() as u64, std::sync::atomic::Ordering::Relaxed);
                                    mine.push((
                                        k,
                                        ParContChunk {
                                            cands: sink.cands,
                                            gen_all: sink.gen_all,
                                            gen_in: sink.gen_in,
                                            found: local_found,
                                            overflowed: sink.overflowed,
                                        },
                                    ));
                                }
                                mine
                            })
                        })
                        .collect();
                    handles
                        .into_iter()
                        .flat_map(|h| h.join().expect("continue worker panicked"))
                        .collect()
                });
                batch.sort_by_key(|(k, _)| *k);

                let base_bytes = (width + part.added + part.pending.len() as u64).saturating_mul(st_bytes);
                let t_ref = TableRef::unique(&mut table, auto, tot.distinct + part.added, base_bytes, tot.depth, &mut grows, &mut grow_s);
                let mut sink = Sink::<P>::with_table(t_ref, depth + 1, room, !part.pending.is_empty());
                for (k, chunk) in batch {
                    sink.gen_all += chunk.gen_all;
                    sink.gen_in += chunk.gen_in;
                    sink.found.merge(chunk.found);
                    for (t, fp, met) in chunk.cands {
                        sink.at = met;
                        sink.admit_fp(&t, fp);
                        if sink.table.failed() || sink.full {
                            break;
                        }
                    }
                    if chunk.overflowed {
                        sink.full = true;
                    }
                    from = k + 1;
                    let front = sink.front();
                    if sink.table.failed()
                        || sink.full
                        || sink.waiting()
                        || sink.table.must_spill::<P>(sink.added, front, sink.waiting(), &mut sink.probes, sink.room)
                    {
                        break;
                    }
                }
                let grow_err = sink.table.take_err();
                part.take(sink)?;
                grow_err?;
            }
        }

        tot.gen_all += part.gen_all;
        tot.gen_in += part.gen_in;
        tot.distinct += part.added;
        found.merge(part.found);
        if seed {
            tot.init = part.added;
        }
        cur = part.next;
        seed = false;
    }

    let x = extra(&table, grows, grow_s);
    Ok((tot, found, x, end))
}

/// The states of the segments `segs` from (segment, index) `at` on, packed in order, each
/// segment packed on one of `threads` workers and freed once packed
fn packed_from<P: Spec>(segs: Vec<Vec<P::St>>, at: (usize, usize), threads: usize) -> Vec<Block> {
    let (g0, a0) = at;
    let segs: Vec<Mutex<Vec<P::St>>> = segs.into_iter().skip(g0).map(Mutex::new).collect();
    let packed: Vec<Mutex<Vec<Block>>> = segs.iter().map(|_| Mutex::new(Vec::new())).collect();
    let idx = AtomicUsize::new(0);
    let run = || {
        loop {
            let g = idx.fetch_add(1, Ordering::Relaxed);
            let Some(seg) = segs.get(g) else { break };
            let seg = std::mem::take(&mut *seg.lock().unwrap_or_else(|e| e.into_inner()));
            let mut p = Packer::new(P::W);
            for s in &seg[if g == 0 { a0.min(seg.len()) } else { 0 }..] {
                p.push(s.as_ref());
            }
            drop(seg);
            *packed[g].lock().unwrap_or_else(|e| e.into_inner()) = p.finish().0;
        }
    };
    std::thread::scope(|sc| {
        for _ in 0..threads.min(segs.len()).max(1) {
            sc.spawn(run);
        }
    });
    packed.into_iter().flat_map(|m| m.into_inner().unwrap_or_else(|e| e.into_inner())).collect()
}

/// The spill tier's CPU engine for `--continue`: the plain engine, noting the failures of
/// the states it expands and of the new states the tier finds rather than stopping at them
struct NotingCpu<P: Spec<Fp = u64>> {
    cpu: Cpu<P>,
    inline: bool,
    deadlock: bool,
    threads: usize,
    /// The level being expanded, 0 for Init's states put through the emit site
    depth: u64,
    found: Found<P::St>,
}

impl<P: Spec<Fp = u64>> Engine for NotingCpu<P> {
    fn chunk(&self) -> usize {
        self.cpu.chunk()
    }

    fn geo(&self) -> cset::Geo {
        self.cpu.geo()
    }

    fn begin_level(&mut self, depth: u64) {
        self.depth = depth;
        self.cpu.begin_level(depth);
    }

    fn expand(&mut self, words: &[u64], seed: bool, out: &mut Misses) -> Result<Expanded> {
        struct NotingWork {
            inline: bool,
            deadlock: bool,
            depth: u64,
        }
        impl<P: Spec<Fp = u64>> ExpandWork<P> for NotingWork {
            type Extra = Found<P::St>;
            fn expand<S: SpillSink<P::St>>(&self, sink: &mut S, found: &mut Found<P::St>, s: &P::St) {
                // the tier's chunks keep no place in the level
                let at = Met::somewhere(self.depth);
                found.merge(expand_noting::<P, _>(s, self.inline, self.deadlock, self.depth, at, sink));
            }
        }
        let work = NotingWork { inline: self.inline, deadlock: self.deadlock, depth: self.depth };
        let (e, notes) = self.cpu.expand_by(words, seed, out, &work)?;
        // a chunk that overflowed runs again, and notes its failures then
        if let Expanded::Done(_) = e {
            for n in notes {
                self.found.merge(n);
            }
        }
        Ok(e)
    }

    fn check_new(&mut self, words: &[u64]) -> Result<Faults> {
        let depth = self.depth + 1;
        let states = [words.chunks_exact(P::W).collect::<Vec<_>>()];
        let at = Met::somewhere(self.depth);
        for n in par_over(&states, self.threads, Found::default, |f, w| note_invariants::<P>(f, &P::load(w), depth, at)) {
            self.found.merge(n);
        }
        Ok(Faults::default())
    }

    fn checks_new(&self) -> bool {
        true
    }

    fn grow_level(&mut self) -> Result<bool> {
        self.cpu.grow_level()
    }

    fn end_level(&mut self) -> Result<()> {
        self.cpu.end_level()
    }

    fn insert(&mut self, words: &[u64], fps: &[u64]) -> Result<u64> {
        self.cpu.insert(words, fps)
    }

    fn flush_hot(&mut self, piece: u64, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<()> {
        self.cpu.flush_hot(piece, f)
    }

    fn grow_hot(&mut self, f: &mut dyn FnMut(Vec<u64>) -> Result<()>) -> Result<bool> {
        self.cpu.grow_hot(f)
    }
}

/// [`spilled`] as the search hands it over, which only a 64-bit key runs
struct Spilled<'a, P: Spec> {
    inline: bool,
    threads: usize,
    table: FpTable<P::Fp>,
    handed: Handed<P>,
    auto: &'a Auto,
    deadlock: bool,
    extra: &'a mut Value,
}

impl<P: Spec> Narrow<P> for Spilled<'_, P> {
    type Out = Result<(Totals, Found<P::St>)>;

    fn run(self) -> Self::Out
    where
        P: Spec<Fp = u64>,
    {
        let Self { inline, threads, table, handed, auto, deadlock, extra } = self;
        spilled::<P>(inline, threads, table, handed, auto, deadlock, extra)
    }
}

/// Carries on in the compact set and the spill tier the search `r` hands over once `table`
/// can grow no further within `a.ram`, as `spill::cpu::resume` carries on the plain search;
/// the totals and the failures found from there, with the tier's fields added to `extra`
fn spilled<P: Spec<Fp = u64>>(inline: bool, threads: usize, table: FpTable<u64>, mut r: Handed<P>, a: &Auto, deadlock: bool, extra: &mut Value) -> Result<(Totals, Found<P::St>)> {
    let (cpu, store, ram) = crate::spill::cpu::tier_of::<P>(inline, threads, table, &mut r, a, extra)?;
    let mut eng = NotingCpu { cpu, inline, deadlock, threads, depth: 0, found: Found::default() };
    let (tot, spill, _) = crate::spill::resume::<P, _>(&mut eng, store, ram, threads, r, None)?;
    crate::spill::cpu::tier_extra(&eng.cpu, spill, extra);
    Ok((tot, eng.found))
}

/// A kind of failure as the report lists it. Invariant codes that name the same failure count
/// as one kind: a PROPERTY of several `[]P` clauses checks each clause as an invariant of its
/// own under the property's name
struct Kind<St> {
    /// The invariant failure it names; `None` for a successor overflow or a deadlock
    inv: Option<InvFailure>,
    /// The failures it gathers, in rank order, each with where the search first met it
    failures: Vec<(Failure, RaisedOn)>,
    seen: Seen<St>,
}

/// The failures found, gathered into kinds and in rank order
fn kinds<P: Spec>(found: Found<P::St>) -> Result<Vec<Kind<P::St>>> {
    let mut failures: Vec<(Failure, Seen<P::St>)> = found.failures.into_iter().collect();
    failures.sort_by_key(|(f, _)| rank(*f));
    let mut kinds: Vec<Kind<P::St>> = Vec::new();
    for (f, seen) in failures {
        let inv = match f {
            Failure::Invariant(code) => Some(parse_inv_failure::<P>(code)?),
            Failure::Overflow | Failure::Deadlock => None,
        };
        // a successor overflow and a deadlock are one failure each
        match kinds.iter_mut().find(|k| inv.is_some() && k.inv == inv) {
            Some(k) => {
                k.failures.push((f, seen.origin));
                k.seen.states += seen.states;
                k.seen.depth = k.seen.depth.min(seen.depth);
                k.seen.deepest = k.seen.deepest.max(seen.deepest);
                k.seen.take_first(seen.first, seen.origin, seen.pruned);
            }
            None => kinds.push(Kind { inv, failures: vec![(f, seen.origin)], seen }),
        }
    }

    Ok(kinds)
}

/// A trace may be the shortest of its kind yet end at a different error. Follow it only
/// through states newly queued by its own parent in the one-worker replay
struct Candidate<St> {
    path: trace::Path<St>,
    matched: usize,
    action: Option<OverflowAction>,
    /// The kind whose rendered trace this is, by its place in the report
    kind: usize,
}

impl<St: AsRef<[u64]>> Candidate<St> {
    fn at(&self, depth: u64, s: &St) -> bool {
        self.matched as u64 == depth && self.path.states[self.matched - 1].as_ref() == s.as_ref()
    }

    fn advance(&mut self, depth: u64, s: &St, queued: &[St]) {
        if self.at(depth, s) && let Some(next) = self.path.states.get(self.matched)
            && queued.iter().any(|t| t.as_ref() == next.as_ref())
        {
            self.matched += 1;
        }
    }

    fn matches(&self, depth: u64, s: &St, failure: Failure, kept: Option<&St>, action: Option<OverflowAction>) -> bool {
        if !self.at(depth, s) {
            return false;
        }
        let tail = &self.path.states[self.matched..];
        match (failure, self.path.target, kept, tail) {
            (Failure::Invariant(code), Target::KeptInvariant(k) | Target::Invariant(k), Some(t), [last]) => {
                code == k && self.path.pruned.is_none() && last.as_ref() == t.as_ref()
            }
            (Failure::Invariant(code), Target::PrunedInvariant(k) | Target::Invariant(k), None, []) => {
                code == k && self.path.pruned.is_some()
            }
            (Failure::Overflow, Target::Overflow, None, []) => {
                matches!(action, Some(OverflowAction::Slot { .. })) && self.action == action
            }
            // the trace ends at the state the replay found no successor of
            (Failure::Deadlock, Target::Deadlock, None, []) => true,
            _ => false,
        }
    }
}

/// Whether the ordered replay checks a trace to `target`, of the invariant failure `inv`
/// where it is one: a trace to where TLC's -continue stops, or to a false invariant it reports
/// before then. The report keeps either beside a stop it cannot pass, such as a runtime
/// effect, only once the replay confirms it is TLC's
fn replay_checks(target: Target, inv: Option<InvFailure>) -> bool {
    match target {
        Target::Overflow | Target::Deadlock => true,
        Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_) => {
            matches!(inv, Some(InvFailure::EvalError(_) | InvFailure::Violated(_)))
        }
        // only rendered, never searched for
        Target::Property(..) | Target::Atom(_) => false,
    }
}

/// A kind of failure as the report lists it, with what it prints on stderr once the run is
/// known to stand
struct Reported {
    v: Value,
    /// Its trace as TLC prints a counterexample, or why it has none
    stderr: Option<String>,
    /// What the search shows of how TLC prints the kind's traces
    printed: Printed,
}

/// Each kind of failure as the report lists it, with its trace when `t` asks for one
fn report<P: Spec>(kinds: &[Kind<P::St>], threads: usize, mut paths: BTreeMap<Failure, Result<trace::Path<P::St>>>, candidates: &mut Vec<Candidate<P::St>>) -> Result<Vec<Reported>> {
    let mut out = Vec::with_capacity(kinds.len());
    for k in kinds {
        let (kind, name) = match (k.inv, k.failures[0].0) {
            (Some(InvFailure::Violated(n)), _) => ("invariant", Some(n)),
            (Some(InvFailure::EvalError(n)), _) => ("evaluation", Some(n)),
            (Some(InvFailure::Overflow(n)), _) => ("encoding_overflow", Some(n)),
            (None, Failure::Deadlock) => ("deadlock", None),
            (None, _) => ("encoding_overflow", None),
        };
        // the path to the first of the kind's states in the search's order, else why the first
        // failure has none
        let path = k.failures.iter().filter_map(|(f,_)| paths.remove(f)).reduce(|best, p| match (&best, &p) {
            (Ok(b), Ok(q)) if (q.len(), q.end) < (b.len(), b.end) => p,
            (Err(_), Ok(_)) => p,
            _ => best,
        });
        let mut v = json!({"kind": kind, "name": name, "states": k.seen.states, "depth": k.seen.depth, "trace": null, "text": null});
        if let Some(place) = k.seen.first.place {
            v["first"] = json!([k.seen.first.level, place, k.seen.first.seq]);
        }
        // the origin comes from the search itself, apart from `--trace-limit` and `--no-trace`
        if matches!(k.inv, Some(InvFailure::EvalError(_))) && k.seen.origin == RaisedOn::Pruned {
            v["raised_on"] = json!("pruned");
            if let Some((parent, code)) = k.seen.pruned
                && let Some(ps) = crate::generated::exploring_again::<P, _>(threads, |_| trace::pruned_state_tla::<P>(&parent, code, k.seen.depth))
            {
                v["pruned_state"] = ps;
            }
        }
        // a trace TLC recovers as the search found it, ending at a value warpspec cannot
        // print, so there is none to show
        let mut unprintable = false;
        let mut stderr = None;
        match path.map(|p| p.and_then(|p| {
            let r = match trace::render::<P>(&p, k.inv, PrunedChecks::Checked) {
                Ok(r) => r,
                Err(e) => {
                    unprintable = e.downcast_ref::<trace::Unprintable>().is_some();
                    return Err(e);
                }
            };
            // a state path alone cannot prove the register history of a model that writes
            // registers as it runs; one that only prints or reads leaves none to prove
            if P::meta().runtime.as_ref().is_none_or(|r| !r.one_worker) && !p.states.is_empty()
                && replay_checks(p.target, k.inv)
            {
                let action = match (p.target, p.states.last()) {
                    // Next runs again at the last state's level, printing nothing and leaving
                    // the registers as they are
                    (Target::Overflow, Some(last)) => {
                        crate::rt::set_thread_level(None);
                        crate::rt::set_level(p.states.len() as u64);
                        ExpandFrom::now::<P>().again(|| P::overflow_action(last, PrunedChecks::Checked))
                    }
                    _ => None,
                };
                candidates.push(Candidate { path: p, matched: 1, action, kind: out.len() });
            }
            Ok(r)
        })) {
            Some(Ok(r)) => {
                stderr = Some(r.text.clone());
                // what the trace leads to, which tells a false Assert computing a successor
                // from an overflow
                v["violation"] = r.json["violation"].clone();
                v["trace"] = r.json["trace"].clone();
                v["text"] = json!(r.text);
            }
            Some(Err(e)) if !unprintable && !matches!(e.downcast_ref::<trace::SearchFailure>(), Some(trace::SearchFailure::Limit(_))) => return Err(trace::unsupported(e).into()),
            Some(Err(e)) => {
                let what = name.map_or_else(|| kind.replace('_', " "), |n| format!("{kind} {n}"));
                stderr = Some(format!("no counterexample trace for {what}: {e}\n"));
                v["trace_error"] = json!(e.to_string());
                if unprintable {
                    v["trace_unprintable"] = json!(true);
                }
            }
            None => {}
        }
        // a successor overflow with no trace to name it still tells a false Assert or an
        // evaluation error apart, which picks TLC's exit code
        if kind == "encoding_overflow"
            && name.is_none()
            && v["violation"].is_null()
            && let Some(f) = crate::generated::exploring_again::<P, _>(threads, |t| trace::overflow_fault::<P>(t, PrunedChecks::Checked))
        {
            v["violation"] = f.violation();
        }

        let printed = if k.seen.states > 1 { Printed::Unchecked } else { Printed::AsFound };
        out.push(Reported { v, stderr, printed });
    }

    Ok(out)
}

// the tests run the trace fixtures, which only a non-sweep build in the repository lists
#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use super::*;
    use crate::generated::{continue_all, trace_deadlock, trace_pruned, trace_pruned_init, trace_twoinv};

    fn args(no_trace: bool) -> TraceArgs {
        TraceArgs { trace: !no_trace, no_trace, trace_limit: 1 << 20, max_set_size: crate::generated::TLC_MAX_SET_SIZE }
    }

    /// (kind, name, states, depth, the trace's last `x` or `pc`) of each failure
    fn failures(v: &Value, var: &str) -> Vec<(String, Value, u64, u64, Value)> {
        v["violations"]
            .as_array()
            .expect("violations")
            .iter()
            .map(|f| {
                let last = f["trace"].as_array().and_then(|t| t.last()).map_or(Value::Null, |s| s["vars"][var].clone());
                (f["kind"].as_str().unwrap().to_string(), f["name"].clone(), f["states"].as_u64().unwrap(), f["depth"].as_u64().unwrap(), last)
            })
            .collect()
    }

    /// The spill tier meets failures at no place in their level: the first and only one keeps
    /// its origin and state, two it cannot order keep only what they share, and a merge into
    /// a worker that saw none keeps a failure whole
    #[test]
    fn a_failure_met_at_no_place_keeps_what_is_known() {
        let inv = Failure::Invariant(7);
        let pruned = |x: u64| Some(([x], 7));
        let seen = |f: &Found<[u64; 1]>| f.failures[&inv];
        let mut f = Found::<[u64; 1]>::default();
        f.note(inv, 3, Met::somewhere(2), RaisedOn::Pruned, pruned(1));
        assert_eq!((seen(&f).states, seen(&f).origin, seen(&f).pruned), (1, RaisedOn::Pruned, pruned(1)));
        // the same state's failure again keeps it
        f.note(inv, 3, Met::somewhere(2), RaisedOn::Pruned, pruned(1));
        assert_eq!((seen(&f).states, seen(&f).origin, seen(&f).pruned), (2, RaisedOn::Pruned, pruned(1)));
        // another pruned state's: still a pruned failure, of a state unknown
        f.note(inv, 3, Met::somewhere(2), RaisedOn::Pruned, pruned(2));
        assert_eq!((seen(&f).states, seen(&f).origin, seen(&f).pruned), (3, RaisedOn::Pruned, None));
        // a kept one in the level leaves the origin unknown
        f.note(inv, 3, Met::somewhere(2), RaisedOn::Kept, None);
        assert_eq!((seen(&f).states, seen(&f).origin), (4, RaisedOn::Unknown));
        // an earlier level's failure is first whatever its place
        f.note(inv, 2, Met::at(1, 4), RaisedOn::Kept, None);
        assert_eq!((seen(&f).states, seen(&f).depth, seen(&f).origin, seen(&f).first), (5, 2, RaisedOn::Kept, Met::at(1, 4)));

        let mut merged = Found::<[u64; 1]>::default();
        let mut worker = Found::default();
        worker.note(inv, 6, Met::somewhere(5), RaisedOn::Pruned, pruned(9));
        merged.merge(worker);
        assert_eq!((seen(&merged).states, seen(&merged).origin, seen(&merged).pruned), (1, RaisedOn::Pruned, pruned(9)));
    }

    #[test]
    fn every_invariant_with_tlc_totals() {
        // TLC -continue on TraceTwoInv: 7 generated, 3 distinct, depth 2, A and B violated once
        // each, at x = 2 and x = 1
        let v = run::<trace_twoinv::Params>(false, 4, &Sizing::Fixed(1 << 10), args(false), true).unwrap();
        assert_eq!((v["generated_all"].as_u64(), v["distinct"].as_u64(), v["depth"].as_u64()), (Some(7), Some(3), Some(2)));
        assert_eq!(v["status"], "violations");
        assert_eq!(failures(&v, "x"), vec![("invariant".into(), json!("A"), 1, 2, json!(2)), ("invariant".into(), json!("B"), 1, 2, json!(1))]);
        assert!(v["violations"][1]["text"].as_str().unwrap().starts_with("Error: Invariant B is violated.\n"));

        let bare = run::<trace_twoinv::Params>(false, 1, &Sizing::Fixed(1 << 10), args(true), true).unwrap();
        assert!(bare["violations"].as_array().unwrap().iter().all(|f| f["trace"].is_null() && f["text"].is_null()));
        assert_eq!(bare["violations"][0]["states"], 1);
    }

    #[test]
    fn every_invariant_an_initial_state_fails() {
        // TLC -continue on ContinueAll: the one initial state violates Inv1 and Inv2, and each
        // is reported with that state as its trace
        let v = run::<continue_all::Params>(false, 2, &Sizing::Fixed(1 << 10), args(false), continue_all::Params::meta().check_deadlock).unwrap();
        assert_eq!((v["distinct"].as_u64(), v["depth"].as_u64()), (Some(1), Some(1)));
        assert_eq!(v["status"], "violations");
        assert_eq!(failures(&v, "s"), vec![("invariant".into(), json!("Inv1"), 1, 1, json!(0)), ("invariant".into(), json!("Inv2"), 1, 1, json!(0))]);
        for (f, name) in v["violations"].as_array().unwrap().iter().zip(["Inv1", "Inv2"]) {
            assert_eq!(f["trace"].as_array().map(Vec::len), Some(1));
            let text = f["text"].as_str().unwrap();
            assert!(text.starts_with(&format!("Error: Invariant {name} is violated by the initial state:\n")), "{text}");
        }
    }

    #[test]
    fn deadlocks_are_counted_and_the_search_goes_on() {
        // TLC -continue -deadlock on TraceDeadlock explores 13 distinct states to depth 7; TLC
        // -continue with deadlock checking stops at the first of the two deadlocks
        let v = run::<trace_deadlock::Params>(false, 3, &Sizing::Fixed(1 << 10), args(false), true).unwrap();
        assert_eq!((v["generated_all"].as_u64(), v["distinct"].as_u64(), v["depth"].as_u64()), (Some(15), Some(13), Some(7)));
        let f = failures(&v, "owner");
        assert_eq!(f.len(), 1);
        assert_eq!((f[0].0.as_str(), &f[0].1, f[0].2, f[0].3), ("deadlock", &Value::Null, 2, 3));
        assert_eq!(f[0].4, json!({"a": "P", "b": "Q"}));
    }

    #[test]
    fn pruned_states_fail_each_time_generated() {
        // TLC -continue on TracePruned: 13 generated, 6 distinct, depth 3, and Inv violated 6
        // times, all by CONSTRAINT-pruned states, the first at x = 4 after 0 -> 2
        let v = run::<trace_pruned::Params>(false, 4, &Sizing::Fixed(1 << 10), args(false), trace_pruned::Params::meta().check_deadlock).unwrap();
        assert_eq!((v["generated_all"].as_u64(), v["distinct"].as_u64(), v["depth"].as_u64()), (Some(13), Some(6), Some(3)));
        assert_eq!(v["status"], "violations");
        assert_eq!(failures(&v, "x"), vec![("invariant".into(), json!("Inv"), 6, 3, json!(4))]);
        let xs: Vec<Value> = v["violations"][0]["trace"].as_array().unwrap().iter().map(|s| s["vars"]["x"].clone()).collect();
        assert_eq!(xs, vec![json!(0), json!(2), json!(4)]);

        // TLC -continue on PrunedStart with PrunedStartInv.cfg: Low is violated by the pruned
        // initial state x = 3; 6 generated, 3 distinct, depth 1
        let v = run::<trace_pruned_init::Params>(false, 4, &Sizing::Fixed(1 << 10), args(false), trace_pruned_init::Params::meta().check_deadlock).unwrap();
        assert_eq!((v["generated_all"].as_u64(), v["distinct"].as_u64(), v["depth"].as_u64()), (Some(6), Some(3), Some(1)));
        assert_eq!(failures(&v, "x"), vec![("invariant".into(), json!("Low"), 1, 1, json!(3))]);
        assert!(v["violations"][0]["text"].as_str().unwrap().starts_with("Error: Invariant Low is violated by the initial state:\n"), "{}", v["violations"][0]["text"]);
    }

    #[test]
    fn ranks_failures_for_the_exit_code() {
        let mut fs = vec![Failure::Deadlock, Failure::Overflow, Failure::Invariant(2 | warpspec_abi::INV_EVAL_ERROR), Failure::Invariant(2), Failure::Invariant(1 | warpspec_abi::INV_OVERFLOW), Failure::Invariant(1)];
        fs.sort_by_key(|f| rank(*f));
        assert_eq!(fs, vec![Failure::Invariant(1), Failure::Invariant(2), Failure::Invariant(2 | warpspec_abi::INV_EVAL_ERROR), Failure::Invariant(1 | warpspec_abi::INV_OVERFLOW), Failure::Overflow, Failure::Deadlock]);
    }
}
