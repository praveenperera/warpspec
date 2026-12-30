//! Expansion of a window of parents on the worker pool, committed in one worker's order
//!
//! A window goes through four stages: its parents are encoded for the workers, the pool expands
//! them, the invariants a worker could not check are checked on the states that are new, and the
//! results are committed parent by parent. A stage that finds a worker interned a string the
//! coordinator lacks hands the window back, and one worker expands it instead

use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::ops::Range;
use std::rc::Rc;

use crate::action::Label;
use crate::check::failure::{At, Broken, Failure};
use crate::check::judge::{Breach, Checks};
use crate::check::recovery::RecoverFrom;
use crate::check::recovery::step::Diagnostic;
use crate::check::report::Trace;
use crate::check::search::Search;
use crate::check::store::{Node, Seen};
use crate::check::verdict::{PropertyKind, Verdict};
use crate::check::witness::Evidence;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::list::List;
use crate::live::StepRow;
use crate::memory::BudgetedVec;
use crate::par::{
    self, ActionId, Encoded, InvResult, ParPool, ParentResult, SendFault, SuccEntry, Successors,
};
use crate::value::{self, Atom, Budget, Interner, Value};
use warpspec_tlc_value::Prehashed;

/// Outcome of committing one parallel BFS window
pub(super) enum ParStep {
    Continue,
    Done(Box<(Verdict, Option<Trace>)>),
    FallbackSeq,
}

/// The parents `level[start..end]`, at `depth`, which `pool` expands
#[derive(Clone, Copy)]
pub(super) struct Window<'a> {
    pub(super) pool: &'a ParPool,
    pub(super) level: &'a [u32],
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) depth: u64,
    /// Whether the workers check the invariants of each successor they keep
    pub(super) check_invs_on_kept: bool,
}

/// The workers' results by parent, from the window's first, none past the one they stopped at
type Results = Vec<Option<ParentResult>>;

/// The invariants checked on the window's new states, by parent and successor
type DeferredInvs = Words<(usize, usize), InvResult>;

/// A map keyed by machine words, a state's key hash or a place in the window, which need no
/// keyed hash
type Words<K, V> = HashMap<K, V, BuildHasherDefault<Prehashed>>;

/// Why a commit ended before the window did
enum EarlyStop {
    /// The failure met expanding this parent
    Failure(Box<Failure>, u32),
    /// The check, by what TLC's liveness step on an expanded parent met
    Ended(Box<(Verdict, Option<Trace>)>),
    Fault(Fault),
}

/// A successor the CONSTRAINT keeps, as its worker encoded it
struct KeptEntry {
    state: Range<usize>,
    derived_key: Option<Range<usize>>,
    hash: u64,
    action: ActionId,
    inv_breach: Option<(usize, Breach)>,
    act_prop: Result<Option<(usize, Breach)>, SendFault>,
    ahead: StepRow,
}

/// How to read what a worker encoded of one parent's successors
struct Wire<'a, 'p> {
    m: &'a Machine<'p>,
    buf: &'a [u8],
    parent: &'a List<Value>,
    vars: usize,
    atoms: &'a [Atom],
    interner: &'a Interner,
    budget: Budget<'a>,
}

impl Wire<'_, '_> {
    fn state(&self, at: &Range<usize>) -> R<List<Value>> {
        par::decode_state(
            &self.buf[at.clone()],
            Some(self.parent),
            self.vars,
            self.atoms,
            self.interner,
            self.budget,
        )
    }

    fn partial(&self, vars: &[Option<Range<usize>>]) -> R<Rc<[Option<Value>]>> {
        Ok(vars
            .iter()
            .map(|opt| {
                opt.as_ref()
                    .map(|r| {
                        par::decode_value(
                            &self.buf[r.clone()],
                            self.atoms,
                            self.interner,
                            self.budget,
                        )
                    })
                    .transpose()
            })
            .collect::<R<Vec<_>>>()?
            .into())
    }

    fn label(&self, action: ActionId) -> R<Label> {
        Ok(action.act(self.m)?.label())
    }

    fn key_is(&self, key: &Range<usize>, state: &Range<usize>, other: &Value) -> R<bool> {
        par::wire_eq_key(
            &self.buf[key.clone()],
            &self.buf[state.clone()],
            self.parent,
            other,
            self.atoms,
            self.interner,
            self.budget,
        )
    }

    /// The encoded successor as its step built it, where that is not the representation of
    /// `kept`, the equal state it is taken for
    fn unlike(&self, state: &Range<usize>, kept: &[Value]) -> R<Option<List<Value>>> {
        par::decode_unlike(
            &self.buf[state.clone()],
            self.parent,
            kept,
            self.atoms,
            self.interner,
            self.budget,
        )
    }

    fn state_is(&self, state: &Range<usize>, other: &[Value]) -> R<bool> {
        par::wire_eq_state(
            &self.buf[state.clone()],
            self.parent,
            other,
            self.atoms,
            self.interner,
            self.budget,
        )
    }
}

/// A new state in the results of a parent: that parent, the state's key and the state
type Keyed = (usize, Range<usize>, Range<usize>);

/// The window's own new states, by key hash, which the seen set does not hold yet
#[derive(Default)]
struct WindowSeen {
    keyed: Words<u64, Vec<Keyed>>,
    whole: Words<u64, Vec<(usize, Range<usize>)>>,
}

/// Whether TLC stops at parent result `r`, so no later parent is reached
fn stops(r: &ParentResult, check_deadlock: bool) -> bool {
    r.next_error.is_some()
        || r.fault.is_some()
        || (r.count == 0 && check_deadlock)
        || r.out.entries.iter().any(|e| match e {
            SuccEntry::Kept { act_prop, .. } => !matches!(act_prop, Ok(None)),
            SuccEntry::Pruned {
                inv_breach,
                act_prop,
                ..
            } => inv_breach.is_some() || !matches!(act_prop, Ok(None)),
            SuccEntry::ConstraintBroken { .. } => true,
        })
}

/// The failure of action property `k` on a step met at `at`
fn action_failure(k: usize, at: At, breach: Breach) -> Failure {
    match breach {
        Breach::False => Failure::Property(PropertyKind::Action, k, at),
        Breach::Error { message, raised } => Failure::ActionPropertyError {
            k,
            at,
            message,
            raised,
        },
    }
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// Expands window `w` in parallel and commits results in exact 1-worker parent/successor
    /// order using zero-allocation wire deduplication so already-seen duplicates are never
    /// deserialized.
    pub(super) fn expand_window_par(
        &mut self,
        w: Window<'_>,
        next_level: &mut BudgetedVec<u32>,
        buf: &mut Vec<Option<Value>>,
    ) -> R<ParStep> {
        let Some(parents) = self.encode_parents(w) else {
            return Ok(ParStep::FallbackSeq);
        };
        let Some(results) = self.run_window(w, parents)? else {
            return Ok(ParStep::FallbackSeq);
        };
        let deferred = if !w.check_invs_on_kept && !self.props.invariants.is_empty() {
            match self.deferred_invariants(w, &results)? {
                Some(deferred) => deferred,
                None => return Ok(ParStep::FallbackSeq),
            }
        } else {
            DeferredInvs::default()
        };
        match self.commit_window(w, results, deferred, next_level)? {
            None => Ok(ParStep::Continue),
            Some(stop) => self.settle_stop(w, stop, buf),
        }
    }

    /// The window's parents as the workers read them, or None where one holds a string the
    /// workers lack or can change in a liveness step before its own expansion
    fn encode_parents(&self, w: Window<'_>) -> Option<Encoded> {
        let mut fresh = false;
        let mut parents = w.pool.encoded();
        let level = &w.level[w.start..w.end];
        if let Some(g) = &self.live
            && !level.iter().all(|&id| g.is_settled(id))
        {
            return None;
        }
        for &id in level {
            parents.ranges.push(par::encode_state(
                &mut parents.buf,
                &self.nodes[id as usize].state,
                w.pool.base_ranked,
                &mut fresh,
            ));
        }
        (!fresh).then_some(parents)
    }

    /// The workers' expansion of the window, or None where they hand back a parent the commit
    /// would reach
    fn run_window(&self, w: Window<'_>, parents: Encoded) -> R<Option<Results>> {
        let results = w
            .pool
            .expand_window(parents, w.depth, w.check_invs_on_kept)?;
        for r in results.iter().flatten() {
            if r.hand_back {
                return Ok(None);
            }
            if stops(r, self.prog.check_deadlock) {
                break;
            }
        }
        Ok(Some(results))
    }

    fn wire<'a>(&self, w: Window<'a>, buf: &'a [u8], parent: &'a List<Value>) -> Wire<'a, 'p>
    where
        'm: 'a,
    {
        Wire {
            m: self.m,
            buf,
            parent,
            vars: self.prog.hir.vars.len(),
            atoms: &w.pool.base_atoms,
            interner: &self.prog.interner,
            budget: self.m.budget(),
        }
    }

    /// The kept state an encoded successor is, by its key or else as a whole, without
    /// deserializing it
    fn find_wire(
        &self,
        wire: &Wire<'_, '_>,
        hash: u64,
        state: &Range<usize>,
        key: Option<&Range<usize>>,
    ) -> R<Option<u32>> {
        let mut err: Option<Fault> = None;
        let mut noted = |same: R<bool>| match same {
            Ok(b) => b,
            Err(e) => {
                err = Some(e);
                false
            }
        };
        let (nodes, seen) = (&self.nodes, &self.seen);
        let found = match key {
            Some(key) => seen.table.find(hash, |&j| {
                noted(wire.key_is(key, state, &seen.keys[j as usize]))
            }),
            None => seen.table.find(hash, |&j| {
                noted(wire.state_is(state, &nodes[j as usize].state))
            }),
        }
        .copied();
        match err {
            Some(e) => Err(e),
            None => Ok(found),
        }
    }

    /// The invariants of the window's new states under a VIEW, a SYMMETRY or an invariant that
    /// reads the level, where a worker cannot tell which are new: probes the successors in exact
    /// order with zero deserialization, then checks the new ones in parallel. None where a value
    /// interned a string
    fn deferred_invariants(&self, w: Window<'_>, results: &Results) -> R<Option<DeferredInvs>> {
        let vars = self.prog.hir.vars.len();
        let mut window_seen = WindowSeen::default();
        let mut to_check: Vec<(usize, usize)> = Vec::new();
        let mut states = w.pool.encoded();
        let mut fresh = false;

        'probe: for (off, pr_opt) in results.iter().enumerate() {
            let Some(pr) = pr_opt else { break };
            let parent = &self.nodes[w.level[w.start + off] as usize].state;
            let wire = self.wire(w, &pr.out.buf, parent);
            for (ei, entry) in pr.out.entries.iter().enumerate() {
                match entry {
                    SuccEntry::Kept {
                        state,
                        derived_key,
                        hash,
                        act_prop,
                        ..
                    } => {
                        let key = derived_key.as_ref();
                        if self.find_wire(&wire, *hash, state, key)?.is_none()
                            && !self.repeats_in_window(
                                w,
                                results,
                                &mut window_seen,
                                &wire,
                                (off, *hash),
                                state,
                                key,
                            )?
                        {
                            to_check.push((off, ei));
                            states.ranges.push(par::materialize_wire_state(
                                &pr.out.buf[state.clone()],
                                parent,
                                vars,
                                w.pool.base_ranked,
                                &mut fresh,
                                &mut states.buf,
                            ));
                        }
                        if !matches!(act_prop, Ok(None)) {
                            break 'probe;
                        }
                    }
                    SuccEntry::Pruned {
                        inv_breach,
                        act_prop,
                        ..
                    } => {
                        if inv_breach.is_some() || !matches!(act_prop, Ok(None)) {
                            break 'probe;
                        }
                    }
                    SuccEntry::ConstraintBroken { .. } => break 'probe,
                }
            }
            if pr.next_error.is_some()
                || pr.fault.is_some()
                || (pr.count == 0 && self.prog.check_deadlock)
            {
                break;
            }
        }
        if fresh {
            return Ok(None);
        }
        let mut deferred = DeferredInvs::default();
        if !to_check.is_empty() {
            let checked = w.pool.check_invs(states, w.depth + 1)?;
            for (at, res) in to_check.into_iter().zip(checked) {
                let Some(res) = res else { break };
                if matches!(res, InvResult::InternedFresh) {
                    return Ok(None);
                }
                let stop_here = !matches!(res, InvResult::Ok(None));
                deferred.insert(at, res);
                if stop_here {
                    break;
                }
            }
        }
        Ok(Some(deferred))
    }

    /// Whether an earlier successor of the window is the one encoded at `state` in the results
    /// of parent `off`, which is added to `seen` otherwise
    #[allow(clippy::too_many_arguments)]
    fn repeats_in_window(
        &self,
        w: Window<'_>,
        results: &Results,
        seen: &mut WindowSeen,
        wire: &Wire<'_, '_>,
        (off, hash): (usize, u64),
        state: &Range<usize>,
        key: Option<&Range<usize>>,
    ) -> R<bool> {
        let earlier = |parent: usize| {
            let prev = results[parent].as_ref().expect("probed");
            let from = &self.nodes[w.level[w.start + parent] as usize].state;
            self.wire(w, &prev.out.buf, from)
        };
        match key {
            Some(key) => {
                let bucket = seen.keyed.entry(hash).or_default();
                for (parent, prev_key, prev_state) in bucket.iter() {
                    let prev = earlier(*parent);
                    let prev_key = par::decode_key_pooled(
                        &prev.buf[prev_key.clone()],
                        &prev.state(prev_state)?,
                        prev.atoms,
                        prev.interner,
                        prev.budget,
                        &mut |v: Value| Ok(v),
                    )?;
                    if wire.key_is(key, state, &prev_key)? {
                        return Ok(true);
                    }
                }
                bucket.push((off, key.clone(), state.clone()));
            }
            None => {
                let bucket = seen.whole.entry(hash).or_default();
                for (parent, prev_state) in bucket.iter() {
                    if wire.state_is(state, &earlier(*parent).state(prev_state)?)? {
                        return Ok(true);
                    }
                }
                bucket.push((off, state.clone()));
            }
        }
        Ok(false)
    }

    /// Commits the window's results in exact 1-worker parent/successor order, up to what stops
    /// the search in it, if anything does
    fn commit_window(
        &mut self,
        w: Window<'_>,
        mut results: Results,
        mut deferred: DeferredInvs,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<EarlyStop>> {
        // close the previous parent at the next boundary, including an early stop
        let mut parent_start = None;
        let mut stop = None;
        for (off, slot) in results.iter_mut().enumerate().take(w.end - w.start) {
            let Some(pr) = slot.take() else {
                break;
            };
            if let Some(start) = parent_start.replace(self.nodes.len()) {
                self.record_outdegree(start);
            }
            stop = self.commit_parent(w, off, pr, &mut deferred, next_level)?;
            if stop.is_some() {
                break;
            }
        }
        if let Some(start) = parent_start {
            self.record_outdegree(start);
        }
        Ok(stop)
    }

    /// Commits what the workers found of the window's parent `off`
    fn commit_parent(
        &mut self,
        w: Window<'_>,
        off: usize,
        pr: ParentResult,
        deferred: &mut DeferredInvs,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<EarlyStop>> {
        let at = w.start + off;
        let i = w.level[at];
        let _level = self.m.at_level(w.depth);
        let waiting = w.level.len() - at - 1;
        let parent = self.nodes[i as usize].state.clone();
        let Successors {
            buf,
            mut entries,
            ahead,
        } = pr.out;
        let ahead = match &mut self.live {
            Some(g) => g.read_ahead(ahead),
            None => ahead,
        };
        let wire = self.wire(w, &buf, &parent);

        for (ei, entry) in entries.drain(..).enumerate() {
            let failed = match entry {
                SuccEntry::ConstraintBroken {
                    action,
                    message,
                    cause,
                    vars,
                } => {
                    let label = wire.label(action)?;
                    let name = label.name.clone();
                    let successor = Some((wire.partial(&vars)?, label));
                    Some(EarlyStop::Failure(
                        Box::new(Failure::Next(Broken {
                            from: i,
                            in_compose: false,
                            action: Some(name),
                            message,
                            cause,
                            successor,
                            then_deadlocked: false,
                        })),
                        i,
                    ))
                }
                SuccEntry::Kept {
                    state,
                    derived_key,
                    hash,
                    action,
                    inv_breach,
                    act_prop,
                    ahead,
                } => {
                    let kept = KeptEntry {
                        state,
                        derived_key,
                        hash,
                        action,
                        inv_breach,
                        act_prop,
                        ahead,
                    };
                    let deferred = || deferred.remove(&(off, ei));
                    self.commit_kept(w, i, &wire, kept, deferred, next_level)?
                }
                SuccEntry::Pruned {
                    state,
                    action,
                    inv_breach,
                    act_prop,
                } => self.commit_pruned(i, &wire, (&state, action), inv_breach, act_prop)?,
            };
            match failed {
                None => self.within_limits()?,
                Some(stop) => {
                    if let EarlyStop::Failure(f, _) = &stop {
                        self.stats.credit(ei as u64 + 1)?;
                        // a kept successor that failed is one TLC never queues
                        let queued = next_level.len() - usize::from(f.kept().is_some());
                        self.stats.queue((waiting + queued) as u64);
                    }
                    return Ok(Some(stop));
                }
            }
        }

        if let Some(sf) = pr.fault {
            return self.stop_on(sf).map(Some);
        }
        self.stats.credit(pr.count)?;
        self.stats.queue((waiting + next_level.len()) as u64);
        if let Some(b) = pr.next_error {
            let successor = match b.partial {
                Some((vars, action)) => Some((wire.partial(&vars)?, wire.label(action)?)),
                None => None,
            };
            let action = b.action.map(|a| wire.label(a)).transpose()?;
            let then_deadlocked = self.raised_first(pr.count, b.cause);
            return Ok(Some(EarlyStop::Failure(
                Box::new(Failure::Next(Broken {
                    from: i,
                    in_compose: b.in_compose,
                    action: action.map(|a| a.name),
                    message: b.message,
                    cause: b.cause,
                    successor,
                    then_deadlocked,
                })),
                i,
            )));
        }
        if pr.count == 0 && self.prog.check_deadlock && self.checks == Checks::All {
            return Ok(Some(EarlyStop::Failure(Box::new(Failure::Deadlock(i)), i)));
        }
        let met = self.liveness_step(i, true)?;
        if let Some(ended) = self.settle_expansion(i, met)? {
            return Ok(Some(EarlyStop::Ended(Box::new(ended))));
        }
        self.within_limits()?;
        w.pool.reuse(Successors {
            buf,
            entries,
            ahead,
        });
        Ok(None)
    }

    /// Commits a successor the CONSTRAINT keeps, which `deferred` holds the invariants of where
    /// the worker did not check them. A duplicate is matched against the seen set as encoded
    fn commit_kept(
        &mut self,
        w: Window<'_>,
        parent: u32,
        wire: &Wire<'_, '_>,
        entry: KeptEntry,
        deferred: impl FnOnce() -> Option<InvResult>,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<EarlyStop>> {
        let KeptEntry {
            state,
            derived_key,
            hash,
            action,
            inv_breach,
            act_prop,
            ahead,
        } = entry;
        let new = match self.find_wire(wire, hash, &state, derived_key.as_ref()) {
            Ok(Some(seen)) => {
                if let Some(g) = &mut self.live {
                    let reached = wire.unlike(&state, &self.nodes[seen as usize].state)?;
                    g.edge(self.m, parent, seen, wire.label(action)?, reached, ahead)?;
                }
                None
            }
            Ok(None) => {
                let key = derived_key.as_ref();
                let id =
                    self.keep_wire(w, parent, wire, (&state, key, hash), action, next_level)?;
                if let Some(g) = &mut self.live {
                    g.admit_state(self.m, id, &self.nodes[id as usize].state, false)?;
                    g.edge(self.m, parent, id, wire.label(action)?, None, ahead)?;
                }
                Some(id)
            }
            Err(e) if self.m.limits.memory.stopped().is_some() || self.out_of_time() => {
                return Err(e);
            }
            Err(e) => return Ok(Some(EarlyStop::Fault(e))),
        };
        if let Some(id) = new {
            let breach = if w.check_invs_on_kept {
                inv_breach
            } else {
                match deferred() {
                    Some(InvResult::Ok(breach)) => breach,
                    Some(InvResult::Fault(sf)) => return self.stop_on(sf).map(Some),
                    Some(InvResult::InternedFresh) => {
                        return Err(Fault::unsupported(
                            "unexpected fresh string in deferred invariant check",
                        ));
                    }
                    None => None,
                }
            };
            if let Some((k, breach)) = breach {
                let failure = Failure::Invariant(k, At::Kept(id), breach);
                return Ok(Some(EarlyStop::Failure(Box::new(failure), parent)));
            }
        }
        match act_prop {
            Ok(None) => Ok(None),
            Ok(Some((k, breach))) => {
                let at = match new {
                    Some(id) => At::Kept(id),
                    None => At::Seen {
                        parent,
                        state: wire.state(&state)?,
                        action: wire.label(action)?,
                    },
                };
                let failure = action_failure(k, at, breach);
                Ok(Some(EarlyStop::Failure(Box::new(failure), parent)))
            }
            Err(sf) => self.stop_on(sf).map(Some),
        }
    }

    /// Keeps a newly found successor, only now decoded and pooled
    fn keep_wire(
        &mut self,
        w: Window<'_>,
        parent: u32,
        wire: &Wire<'_, '_>,
        (state, key, hash): (&Range<usize>, Option<&Range<usize>>, u64),
        action: ActionId,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<u32> {
        let gate = &self.m.limits.memory;
        let pool = &mut self.pool;
        let mut intern = |v: Value| pool.intern_budgeted(v, gate);
        let pooled = par::decode_state_pooled(
            &wire.buf[state.clone()],
            Some(wire.parent),
            wire.vars,
            wire.atoms,
            wire.interner,
            wire.budget,
            &mut intern,
        )?;
        // restore TLC's `Listed` marker on filters held inside a kept state only when no VIEW is
        // active; under VIEW, TLC does not fingerprint state variables outside the VIEW key (and
        // any state holding a filter under VIEW falls back to sequential expansion)
        let view = self.prog.plan.view.is_some();
        if !view {
            pooled.iter().for_each(value::fingerprinted);
        }
        let key = match key {
            Some(key) => {
                let key = par::decode_key_pooled(
                    &wire.buf[key.clone()],
                    &pooled,
                    wire.atoms,
                    wire.interner,
                    wire.budget,
                    &mut intern,
                )?;
                if view {
                    value::fingerprinted(&key);
                }
                Some(key)
            }
            None => None,
        };
        let action = wire.label(action)?;
        self.room(Some(next_level))?;
        let id = self.keep(Node {
            state: pooled,
            parent: Some(parent),
            action: Some(action),
            level: w.depth + 1,
        })?;
        if let Some(key) = key {
            self.seen.keys.push_within_capacity(key);
        }
        let Search { nodes, seen, .. } = self;
        let Seen { table, keys } = seen;
        table.insert_unique(hash, id, |&j| Seen::hash_of(keys, nodes, j));
        next_level.push_within_capacity(id);
        Ok(id)
    }

    /// Commits a successor the CONSTRAINT prunes, which is still checked
    fn commit_pruned(
        &mut self,
        parent: u32,
        wire: &Wire<'_, '_>,
        (state, action): (&Range<usize>, ActionId),
        inv_breach: Option<(usize, Breach)>,
        act_prop: Result<Option<(usize, Breach)>, SendFault>,
    ) -> R<Option<EarlyStop>> {
        let at = || -> R<At> {
            Ok(At::Pruned {
                parent: Some(parent),
                state: wire.state(state)?,
                action: Some(wire.label(action)?),
            })
        };
        let failure = match (inv_breach, act_prop) {
            (Some((k, breach)), _) => Failure::Invariant(k, at()?, breach),
            (None, Ok(Some((k, breach)))) => action_failure(k, at()?, breach),
            (None, Ok(None)) => return Ok(None),
            (None, Err(sf)) => return self.stop_on(sf).map(Some),
        };
        Ok(Some(EarlyStop::Failure(Box::new(failure), parent)))
    }

    /// What a worker's fault stops: the run at once where a limit was passed, or else the commit
    fn stop_on(&mut self, sf: SendFault) -> R<EarlyStop> {
        let at_once = matches!(sf, SendFault::Memory(_) | SendFault::Limit);
        let fault = self.apply_send_fault(sf);
        if at_once {
            Err(fault)
        } else {
            Ok(EarlyStop::Fault(fault))
        }
    }

    /// The verdict and trace of the failure the commit stopped at
    fn settle_stop(
        &mut self,
        w: Window<'_>,
        stop: EarlyStop,
        buf: &mut Vec<Option<Value>>,
    ) -> R<ParStep> {
        let (failure, parent) = match stop {
            EarlyStop::Fault(err) => return Err(err),
            EarlyStop::Ended(ended) => return Ok(ParStep::Done(ended)),
            EarlyStop::Failure(failure, parent) => (*failure, parent),
        };
        let state = self.nodes[parent as usize].state.clone();
        let failure = E::accept(self, failure)?;
        let decision = self.recover(RecoverFrom::Verified(&failure))?;
        let stack = self.liveness_replay(&failure, parent)?;
        let replay = self.replay(
            parent,
            &state,
            w.depth,
            buf,
            Diagnostic {
                failure: &failure,
                decision: &decision.decided,
                stack,
            },
        )?;
        Ok(ParStep::Done(Box::new(
            self.failed_after(failure, replay, decision)?,
        )))
    }

    fn apply_send_fault(&mut self, sf: SendFault) -> Fault {
        match sf {
            SendFault::Memory(why) => self.m.limits.memory.refuse(why),
            SendFault::Limit => {
                let why = self.limits.passed();
                self.limit = Some(why.clone());
                Fault::Unsupported(why)
            }
            SendFault::Unsupported(w) => Fault::Unsupported(w),
            SendFault::MaybeEval(w) => Fault::MaybeEval(w),
        }
    }
}
