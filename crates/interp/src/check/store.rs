//! The states the search keeps, told apart by their keys, and the memory they may take

use std::num::NonZeroU64;

use warpspec_abi::CapacityKind;
use warpspec_abi::wire::claim;

use crate::action::{Label, LabelArgs};
use crate::error::{Fault, R};
use crate::eval::{KeptValues, SearchClosures, TemporalRoots};
use crate::fingerprint::{self, State, StateKey};
use crate::list::List;
use crate::load::OnFull;
use crate::memory::{BudgetedTable, BudgetedVec, Gate};
use crate::value::{Budget, Dom, Items, Value};
use warpspec_tlc_value::order;

use crate::check::judge::Checks;
use crate::check::limits::{Room, Slots};
use crate::check::liveness_step::Unrecorded;
use crate::check::search::Search;
use crate::check::witness::Evidence;

/// States kept between two readings of the memory the process holds; a reading also comes
/// before each of the search's tables grows
const MEASURE_EVERY: u32 = 1024;

/// A kept state, with how the search reached it
pub(super) struct Node {
    pub(super) state: List<Value>,
    /// The state it was generated from, none for an initial state
    pub(super) parent: Option<u32>,
    pub(super) action: Option<Label>,
    /// Its level, 1 for an initial state
    pub(super) level: u64,
}

/// The compound values of the kept states, each held once: a kept state takes the value
/// held already in place of its own where the two are built alike ([`Value::identical`]),
/// so states share their parts, and comparing a successor with a kept state finds shared
/// parts equal at once. Values equal but built differently (a domain's form, a set TLC
/// holds unlisted) are never merged, as they behave differently. Every state and key the
/// search keeps comes from here, so nothing it holds for long escapes the sharing
#[derive(Default)]
pub(super) struct Pool {
    pub(super) table: BudgetedTable<Value>,
}

impl Pool {
    /// The value held built alike to `v`, which is held from now on when none was
    pub(super) fn intern(&mut self, v: Value, gate: &Gate) -> R<Value> {
        if matches!(
            v,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
        ) {
            return Ok(v);
        }
        let h = v.hash64();
        if let Some(x) = self.table.find(h, |x| x.identical(&v)) {
            return Ok(x.clone());
        }
        self.table
            .reserve(1, Value::hash64, Some(gate), || "value pool".into())?;
        self.table.insert_unique(h, v.clone(), Value::hash64);
        Ok(v)
    }

    /// The settled state `t` as the search keeps it: each value in its kept form
    /// ([`order::kept_form`]), and the one held
    pub(super) fn state(&mut self, t: State<'_>, b: Budget<'_>, gate: &Gate) -> R<List<Value>> {
        let values = t.values().map(|v| {
            let kept = order::kept_form(v, b, &mut |part| self.intern(part, gate))?;
            match kept {
                Some(kept) => Ok(kept),
                None => self.intern(v.clone(), gate),
            }
        });
        Ok(List::from(values.collect::<R<Vec<_>>>()?))
    }

    /// The key `k` with each entry the one held: a VIEW's tuple and a permuted state repeat
    /// the states' own values, while no two keys are one value
    pub(super) fn key(&mut self, k: Value, gate: &Gate) -> R<Value> {
        let Value::Seq(xs, Dom::Tuple) = &k else {
            return Ok(k);
        };
        let held = xs.iter().map(|x| self.intern(x.clone(), gate));
        let held = List::from(held.collect::<R<Vec<_>>>()?);
        Ok(Value::tuple(Items::small_shared(held)))
    }
}

/// The settled state `t` as the search would keep it, sharing nothing, to compare with a kept
/// state or stand in for one
pub(super) fn kept_state(t: &List<Value>, b: Budget<'_>) -> R<List<Value>> {
    let values = t.iter().map(|v| {
        let kept = order::kept_form(v, b, &mut |part| Ok(part))?;
        Ok(kept.unwrap_or_else(|| v.clone()))
    });
    Ok(List::from(values.collect::<R<Vec<_>>>()?))
}

/// How many of the kept states share the last one's level and its parent
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Newest {
    level: u64,
    parent: Option<u32>,
    on_level: u64,
    from_parent: u64,
}

impl Newest {
    /// The states kept so far on the level of `node`
    fn on_level(&self, node: &Node) -> u64 {
        match node.level == self.level {
            true => self.on_level,
            false => 0,
        }
    }

    /// The states kept so far from the parent of `node`
    fn from_parent(&self, node: &Node) -> u64 {
        match node.level == self.level && node.parent == self.parent {
            true => self.from_parent,
            false => 0,
        }
    }

    fn keep(&mut self, node: &Node) {
        *self = Newest {
            level: node.level,
            parent: node.parent,
            on_level: self.on_level(node) + 1,
            from_parent: self.from_parent(node) + 1,
        };
    }
}

/// Where [`Search::admit`] put a state: kept as the state with this id, or seen before as it
pub(super) enum Admitted {
    New(u32),
    Seen(u32),
}

impl Admitted {
    pub(super) fn disposition(&self) -> claim::Admission {
        match self {
            Self::New(_) => claim::Admission::New,
            Self::Seen(j) => claim::Admission::Seen {
                discovery: u64::from(*j),
            },
        }
    }
}

/// The kept states, told apart by their keys: a table of their ids, by key hash
#[derive(Default)]
pub(super) struct Seen {
    pub(super) table: BudgetedTable<u32>,
    /// Each kept state's key, by id, under a VIEW or SYMMETRY; empty when the key is the
    /// state itself
    pub(super) keys: BudgetedVec<Value>,
}

impl Seen {
    /// The hash the table keys node `j` by
    pub(super) fn hash_of(keys: &[Value], nodes: &[Node], j: u32) -> u64 {
        match keys.get(j as usize) {
            Some(k) => k.hash64(),
            None => Value::seq_hash(nodes[j as usize].state.iter()),
        }
    }
}

/// The id of the node at `index` of the search's nodes, refused past what a `u32` numbers
/// rather than wrapped onto a node already kept
pub(super) fn node_id(index: usize) -> R<u32> {
    u32::try_from(index).map_err(|_| {
        Fault::unsupported(format!(
            "more than {} distinct states, past the interpreter's node ids",
            u64::from(u32::MAX) + 1
        ))
    })
}

/// The kept states with their keys, each holding its values, its key and its action's arguments
struct Kept<'a>(&'a [Node], &'a [Value]);

impl KeptValues for Kept<'_> {
    fn kept_values(&self, id: usize) -> impl Iterator<Item = &Value> {
        let node = &self.0[id];
        let args = match node.action.as_ref().and_then(|a| a.args.as_ref()) {
            Some(LabelArgs::Values(xs)) => Some(xs),
            Some(LabelArgs::WithOperator(_)) | None => None,
        };
        node.state
            .iter()
            .chain(self.1.get(id))
            .chain(args.into_iter().flat_map(|xs| xs.iter()))
    }
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// Collects the closures no kept state, check or evaluator cache holds, between two rows.
    /// A replayed claim keeps rows of its own and a continued search keeps traces, so neither
    /// collects
    pub(super) fn collect_closures(&self, closures: &mut SearchClosures) -> R<()> {
        if !E::LIVE || self.cont.is_some() {
            return Ok(());
        }
        let temporal = match (&self.live, &self.unrecorded) {
            (Some(recorder), _) => TemporalRoots::Plan(&recorder.plan),
            (None, Some(Unrecorded::Symmetry(plan) | Unrecorded::Claimed(plan))) => {
                TemporalRoots::Plan(plan)
            }
            (None, None) => TemporalRoots::Unread,
        };
        let kept = Kept(&self.nodes, &self.seen.keys);
        closures.collect(self.m, &kept, self.nodes.len(), self.props, temporal)
    }

    /// The key state `t`, at TLC level `level`, is told apart by, and the state TLC keeps
    /// ([`fingerprint::state_key`])
    pub(super) fn derived_key(&self, t: State<'_>, level: u64) -> R<StateKey> {
        fingerprint::state_key(self.m, self.prog, &self.perms, t, level)
    }

    /// The whole key built state `t` at TLC level `level` is told apart by (its
    /// [`Self::derived_key`] or the state itself), together with the effective
    /// (fingerprint-normalized) state stored by [`Self::admit`] when fingerprinting normalized
    /// lazy values inside `t`
    pub(super) fn key_and_state(
        &self,
        t: &List<Value>,
        level: u64,
    ) -> R<(Value, Option<List<Value>>)> {
        let dk = self.derived_key(State::Built(t), level)?;
        let key = match dk.key {
            Some(k) => k.into_value(),
            // one entry a variable
            None => Value::tuple(Items::small_shared(
                dk.state.clone().unwrap_or_else(|| t.clone()),
            )),
        };
        Ok((key, dk.state))
    }

    /// The kept state `t`, at TLC level `level`, is by its key, or None where the search
    /// kept none with its key
    pub(super) fn kept_id(&self, t: &List<Value>, level: u64) -> R<Option<u32>> {
        let held = State::Built(t);
        let derived = self.derived_key(held, level)?;
        let effective = derived.effective(held);
        let hash = derived.hash(held);
        let (nodes, seen) = (&self.nodes, &self.seen);
        let found = match &derived.key {
            Some(k) => seen.table.find(hash, |&j| seen.keys[j as usize] == **k),
            None => seen
                .table
                .find(hash, |&j| effective.same_as(&nodes[j as usize].state)),
        };
        Ok(found.copied())
    }

    /// Keeps state `t` at TLC level `level`, keyed by `derived` ([`Self::derived_key`]),
    /// reached from `parent` by the action `action` gives, unless a state with its key is
    /// kept already. [`Self::room`] has made room for it
    pub(super) fn admit(
        &mut self,
        t: State<'_>,
        derived: StateKey,
        parent: Option<u32>,
        action: impl FnOnce() -> Option<Label>,
        level: u64,
    ) -> R<Admitted> {
        let effective = derived.effective(t);
        let hash = derived.hash(t);
        let (nodes, seen) = (&self.nodes, &self.seen);
        let found = match &derived.key {
            Some(k) => seen.table.find(hash, |&j| seen.keys[j as usize] == **k),
            None => seen
                .table
                .find(hash, |&j| effective.same_as(&nodes[j as usize].state)),
        };
        if let Some(&j) = found {
            if self.dfid.is_some()
                && self.prog.plan.view.is_some()
                && !effective.same_as(&nodes[j as usize].state)
            {
                return Err(Fault::unsupported(
                    "--dfid under the cfg's VIEW merged distinct states, whose representative depends on TLC's discovery order",
                ));
            }
            return Ok(Admitted::Seen(j));
        }
        let (budget, gate) = (self.m.budget(), &self.m.limits.memory);
        let state = self.pool.state(effective, budget, gate)?;
        let key = match derived.key {
            Some(k) => Some(self.pool.key(k.into_value(), gate)?),
            None => None,
        };
        let id = self.keep(Node {
            state,
            parent,
            action: action(),
            level,
        })?;
        if let Some(k) = key {
            self.seen.keys.push_within_capacity(k);
        }
        let Search { nodes, seen, .. } = self;
        let Seen { table, keys } = seen;
        table.insert_unique(hash, id, |&j| Seen::hash_of(keys, nodes, j));
        if self.prog.uses_pick_successor
            && self.prog.plan.view.is_none()
            && self.prog.plan.symmetry.is_none()
        {
            let n = self.nodes[id as usize].state.len();
            let bytes = n
                .saturating_mul(std::mem::size_of::<Value>())
                .saturating_add(64) as u64;
            self.m
                .limits
                .memory
                .admit(bytes, || "PickSuccessor seen-state set".into())?;
            let vals: Vec<Value> = self.nodes[id as usize].state.iter().cloned().collect();
            self.m.seen_states.borrow_mut().insert(vals);
            self.m.limits.memory.record_growth(bytes);
        }
        Ok(Admitted::New(id))
    }

    /// The bound of the search's [`Room`] that has no place left for `node`, if one has none
    fn no_place(&self, node: &Node) -> Option<CapacityKind> {
        let Room {
            slots,
            compact,
            frontier,
            growth: _,
        } = self.limits.room;
        let full = |most: Option<NonZeroU64>, kept| most.is_some_and(|most| kept >= most.get());
        let on_level = self.newest.on_level(node);
        let slots = match slots {
            None => false,
            Some(Slots::Search(n)) => {
                self.props.bounded_by_slots() && full(Some(n), self.stats.distinct)
            }
            Some(Slots::Level(n)) => full(Some(n), on_level),
            // Init has no parent: its states reach the spilled table in parts
            Some(Slots::Expansion(n)) => {
                node.parent.is_some() && full(Some(n), self.newest.from_parent(node))
            }
        };
        if slots {
            Some(CapacityKind::TableFull)
        } else if full(compact, self.stats.distinct) {
            Some(CapacityKind::CompactSetFull)
        } else if full(frontier, on_level) {
            Some(CapacityKind::FrontierFull)
        } else {
            None
        }
    }

    /// Keeps `node`, a distinct state. Where the search's [`Room`] has no place left for it, the
    /// compiled checker's table is full: the search stops at once ([`OnFull::Stop`]), or keeps
    /// the state, which the level's end never expands, to check the level in TLC's order
    /// ([`OnFull::EndOfLevel`])
    pub(super) fn keep(&mut self, node: Node) -> R<u32> {
        let index = self.nodes.len();
        if E::LIVE
            && let Some(bound) = self.no_place(&node)
        {
            // the table the search by orbits filled no further is the compiled checker's,
            // whose liveness pass keeps the states of every orbit apart from it
            if self.checks == Checks::Temporal && bound == CapacityKind::TableFull {
                return Err(Fault::unsupported(
                    "--slots with temporal PROPERTIES under a SYMMETRY, whose search over every \
                     state keeps more states than the table holds",
                ));
            }
            match self.prog.on_full {
                OnFull::Stop => return Err(self.stop_full(bound)),
                OnFull::EndOfLevel => self.past = self.past.or(Some(bound)),
            }
        }
        let id = node_id(index)?;
        self.stats.admit(self.m, self.checks, node.level)?;
        self.newest.keep(&node);
        self.nodes.push_within_capacity(node);
        Ok(id)
    }

    /// Stops the search at `bound`
    fn stop_full(&mut self, bound: CapacityKind) -> Fault {
        self.full = Some(bound);
        Fault::Unsupported("the search found more states than it may keep".into())
    }

    /// Stops the search at the end of a level, Init's included, that kept a state past a bound
    /// of its [`Room`] and found no failure
    pub(super) fn end_of_level(&mut self) -> R<()> {
        match self.past {
            Some(bound) => Err(self.stop_full(bound)),
            None => Ok(()),
        }
    }

    /// Makes room to keep one more state in the search's budgeted tables and in `queue`, where
    /// the state is queued, or stops the search where that would pass the memory it may hold:
    /// it reads what the process holds every [`MEASURE_EVERY`] states and before any budgeted
    /// container grows, leaving an eighth of each limit for what evaluating the states between
    /// two readings allocates, and stops on an allocation that fails rather than abort
    pub(super) fn room(&mut self, mut queue: Option<&mut BudgetedVec<u32>>) -> R<()> {
        let keyed = self.prog.plan.view.is_some() || !self.perms.is_empty();
        let vars = self.prog.hir.vars.len();
        let growth = self
            .nodes
            .projected_growth(1)
            .saturating_add(self.seen.table.projected_growth(1))
            .saturating_add(if keyed {
                self.seen.keys.projected_growth(1)
            } else {
                0
            })
            .saturating_add(self.pool.table.projected_growth(vars))
            .saturating_add(queue.as_ref().map_or(0, |q| q.projected_growth(1)));
        self.since_measured += 1;
        let kept = self.nodes.len();
        if growth > 0 || self.since_measured >= MEASURE_EVERY {
            self.since_measured = 0;
            self.m
                .limits
                .memory
                .admit(growth, || format!("{kept} distinct states kept"))?;
        }
        let Search {
            nodes,
            seen,
            pool,
            m,
            ..
        } = self;
        let Seen { table, keys } = seen;
        let gate = &m.limits.memory;
        if nodes.try_reserve_admitted(1, gate).is_err()
            || table
                .try_reserve_admitted(1, |&j| Seen::hash_of(keys, nodes, j), gate)
                .is_err()
            || (keyed && keys.try_reserve_admitted(1, gate).is_err())
            || pool
                .table
                .try_reserve_admitted(vars, Value::hash64, gate)
                .is_err()
            || queue
                .as_mut()
                .is_some_and(|q| q.try_reserve_admitted(1, gate).is_err())
        {
            return Err(gate.refuse(format!(
                "allocating its tables for {} distinct states failed",
                kept + 1
            )));
        }
        Ok(())
    }

    /// The depth TLC reports: 0 when nothing was generated, else the level of the last state
    /// kept, the deepest in a breadth-first search, and at least 1
    pub(super) fn depth(&self) -> u64 {
        if self.stats.generated == 0 {
            return 0;
        }
        self.nodes.last().map_or(1, |n| n.level.max(1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_node_id_past_u32_is_refused_rather_than_wrapped() {
        let last = u32::MAX as usize;
        assert_eq!(node_id(last).ok(), Some(u32::MAX));
        assert_eq!(node_id(0).ok(), Some(0));
        match node_id(last + 1) {
            Err(Fault::Unsupported(m)) => assert!(m.contains("4294967296"), "{m}"),
            other => panic!("expected a refusal, got {other:?}"),
        }
    }
}
