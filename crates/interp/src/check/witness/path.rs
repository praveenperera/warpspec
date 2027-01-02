//! The path a claim gives to its failure, walked again by Init and Next

use std::collections::{HashMap, HashSet};

use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::claim;

use crate::action::{Label, NextFault, Sink, Succ, enumerate_init, enumerate_named};
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{Effects, St};
use crate::fingerprint::{State, StateKey};
use crate::list::List;
use crate::live::{self, Nodes, Plan, Recorder, Violation};
use crate::memory::BudgetedVec;
use crate::value::Value;

use crate::check::judge::{Checks, InModel};
use crate::check::liveness_step::Unrecorded;
use crate::check::report::Trace;
use crate::check::search::Search;
use crate::check::store::{Admitted, node_id};
use crate::check::symmetry::Permutations;
use crate::check::verdict::Verdict;
use crate::check::witness::claim::{ClaimedRow, ExpansionSource, Terminal, WireReplay};
use crate::check::witness::claimed::Claimed;
use crate::check::witness::cursor::Cursor;
use crate::check::witness::words::replay_matches;
use crate::check::witness::{WitnessMismatch, check};

/// The part of the discovery chain before the failing expansion
pub(in crate::check) struct Stem {
    pub(super) ordinal: usize,
    pub(in crate::check) states: Vec<Vec<Value>>,
    edges: Vec<claim::Occurrence>,
}

/// The turns of a claimed cycle that its counterexample shows
struct Turns<'c> {
    /// The node the cycle starts at
    close: usize,
    /// One past its last node
    end: usize,
    /// The state its last step reaches
    arrival: &'c [u64],
    /// Nodes from one state in the view the cycle starts in to the next
    turn: usize,
    /// Whether the cycle goes on for ever. A walk that does not close is checked in full before
    /// it is refused, since a claim wrong in its steps is a fault and no refusal
    closed: bool,
}

/// A matched occurrence, with the values TLC kept after fingerprinting
struct WitnessState {
    values: List<Value>,
    key: StateKey,
}

impl WireReplay {
    pub(in crate::check) fn stem(&self) -> R<Stem> {
        match self.stopped_source()? {
            ExpansionSource::History(h) => {
                let mut row = h
                    .rows
                    .len()
                    .checked_sub(1)
                    .ok_or_else(|| WitnessMismatch::EmptyExpansionHistory.into_fault())?;
                let mut states = Vec::new();
                let mut edges = Vec::new();
                let ordinal = loop {
                    // iterative deepening can expand a discovery in several rows
                    let parent = h
                        .rows
                        .get(row)
                        .ok_or_else(|| WitnessMismatch::InvalidStemParent { row }.into_fault())?
                        .parent;
                    let id = usize::try_from(parent)
                        .map_err(|_| WitnessMismatch::InvalidStemParent { row }.into_fault())?;
                    match self.claim.discovery(id).ok_or_else(|| {
                        WitnessMismatch::UnknownDiscovery { discovery: parent }.into_fault()
                    })? {
                        claim::Discovery::Root(i) => {
                            states.push(self.decode(&h.roots[i].state)?);
                            break i;
                        }
                        claim::Discovery::Successor {
                            row: parent,
                            emission,
                        } => {
                            let step = &h.rows[parent].emissions[emission];
                            states.push(self.decode(&step.candidate.state)?);
                            edges.push(step.occurrence.clone());
                            row = parent;
                        }
                    }
                };
                states.reverse();
                edges.reverse();
                Ok(Stem {
                    ordinal,
                    states,
                    edges,
                })
            }
            ExpansionSource::StopPath(sp) => {
                let mut states = Vec::with_capacity(sp.steps.len() + 1);
                states.push(self.decode(&sp.root_state)?);
                let mut edges = Vec::with_capacity(sp.steps.len());
                for step in &sp.steps {
                    states.push(self.decode(&step.state)?);
                    edges.push(step.occurrence.clone());
                }
                Ok(Stem {
                    ordinal: usize::try_from(sp.root).map_err(|_| {
                        WitnessMismatch::InvalidStopPathRoot { root: sp.root }.into_fault()
                    })?,
                    states,
                    edges,
                })
            }
        }
    }

    pub(super) fn cycle<'p>(
        &self,
        s: &Search<'_, 'p, Claimed>,
        plan: &Plan<'p>,
        source: ExpansionSource<'_>,
        l: &claim::Lasso,
        status: claim::TemporalStatus,
        full_states: bool,
    ) -> R<ClaimedLasso> {
        use warpspec_tableau::product::{Literal, Site};
        self.same_registers(s.exec.writes_registers())?;
        let prop_idx = l.property.index as usize;
        let check_entry = plan.checks.get(prop_idx).ok_or_else(|| {
            WitnessMismatch::MissingCycleProperty {
                index: prop_idx,
                count: plan.checks.len(),
            }
            .into_fault()
        })?;
        let t = &check_entry.tableau;
        check(status == claim::TemporalStatus::Complete, || {
            WitnessMismatch::IncompleteCycleStatus
        })?;
        check(
            matches!(self.claim.unverified_totals(), ClosingTotals::Bfs(t) if t.finished()),
            || WitnessMismatch::UnfinishedCycleTotals,
        )?;
        check(l.property.name.as_str() == check_entry.property, || {
            WitnessMismatch::CyclePropertyName {
                expected: l.property.name.as_str().to_owned(),
                actual: check_entry.property.clone(),
            }
        })?;
        let root_ok = match source {
            ExpansionSource::History(h) => {
                let root = h.roots.get(l.initial as usize).ok_or_else(|| {
                    WitnessMismatch::CycleInitialRoot { ordinal: l.initial }.into_fault()
                })?;
                if full_states {
                    root.admission.kept()
                } else {
                    root.admission == claim::Admission::New
                }
            }
            ExpansionSource::StopPath(sp) => l.initial < sp.before.level.initial,
        };
        check(root_ok, || WitnessMismatch::CycleInitialRoot {
            ordinal: l.initial,
        })?;
        let close = usize::try_from(l.close_to).map_err(|_| {
            WitnessMismatch::InvalidCycleClose {
                close_to: l.close_to,
            }
            .into_fault()
        })?;
        let Turns {
            close,
            end,
            arrival,
            turn,
            closed,
        } = self.turns(s, plan, l, close)?;
        let claimed = &l.nodes[..end];
        let mut ids = HashMap::new();
        let mut expected = Vec::new();
        let mut walk = Vec::new();
        let steps = claimed.iter().map(|node| node.state.as_slice());
        for words in steps.chain([arrival]) {
            let state = self.decode(words)?;
            let id = node_id(expected.len())?;
            walk.push(*ids.entry(words).or_insert_with(|| {
                expected.push(state);
                id
            }));
        }
        let back = walk
            .pop()
            .ok_or_else(|| WitnessMismatch::EmptyCycleNodes.into_fault())?;
        // the search kept one state of each view the walk went through
        if !full_states && l.views.is_none() {
            check(expected.len() as u64 <= self.expected.distinct, || {
                WitnessMismatch::CycleDistinctOverflow {
                    nodes: expected.len(),
                    distinct: self.expected.distinct,
                }
            })?;
        }
        let root = s.witness_root(
            l.initial as usize,
            expected
                .first()
                .ok_or_else(|| WitnessMismatch::EmptyCycleNodes.into_fault())?,
        )?;
        let mut keys = vec![root.key];
        let mut states = vec![root.values];
        let mut labels = HashMap::new();
        let mut cycle = Vec::new();
        let bit = |bits: &[u64], k: usize| bits[k / 64] & (1 << (k % 64)) != 0;
        for (i, node) in claimed.iter().enumerate() {
            let next = if i + 1 == end { close } else { i + 1 };
            let (a, b) = (walk[i], walk.get(i + 1).copied().unwrap_or(back));
            match &node.edge {
                claim::Edge::Stutter {} => {
                    check(a == b, || WitnessMismatch::CycleStutterStateMismatch {
                        step: i,
                    })?;
                }
                claim::Edge::Real { occurrence } => {
                    let (label, target) = s.witness_edge(
                        &states[a as usize],
                        &expected[b as usize],
                        occurrence,
                        i as u64 + 1,
                        s.checks,
                        None,
                    )?;
                    // a closing edge must not replace the first occurrence of an equal state
                    if b as usize == states.len() {
                        keys.push(target.key);
                        states.push(target.values);
                    }
                    labels.entry((a, b)).or_insert(label);
                }
            }
            let (from, to) = (&states[a as usize], &states[b as usize]);
            if i >= close && (i + 1 - close).is_multiple_of(turn) {
                let first = walk[close] as usize;
                let stays =
                    keys[b as usize].same_state(State::Built(to), &keys[first], &states[first]);
                check(stays, || WitnessMismatch::CycleTurnLeavesView { step: i })?;
            }
            let q = t.nodes.get(node.tableau as usize).ok_or_else(|| {
                WitnessMismatch::MissingCycleTableauNode {
                    step: i,
                    tableau: node.tableau,
                }
                .into_fault()
            })?;
            check(
                (i != 0 || q.init) && q.succ.contains(&(l.nodes[next].tableau as usize)),
                || WitnessMismatch::InvalidCycleTableauTransition {
                    step: i,
                    tableau: node.tableau,
                    next_tableau: l.nodes[next].tableau,
                },
            )?;
            let state = Recorder::witness_state_bits(s.m, plan, &q.lits, from)?;
            let step = Recorder::eval_step_bits(s.m, plan, from, to)?;
            for &raw in &q.lits {
                let lit = Literal::decode(raw);
                check(
                    lit.holds(|k| match lit.site(false, |_| false) {
                        Site::State | Site::Reached => bit(&state, k as usize),
                        Site::Step => bit(&step, k as usize),
                    }),
                    || WitnessMismatch::CycleTableauLiteralFailed {
                        step: i,
                        tableau: node.tableau,
                    },
                )?;
            }
            if i >= close {
                cycle.push((state, step));
            }
        }
        for fair in &plan.fair {
            let taken = cycle.iter().any(|(_, e)| bit(e, fair.step));
            let mut enabled = cycle.iter().map(|(state, _)| bit(state, fair.enabled));
            check(
                taken
                    || !(if fair.strong {
                        enabled.any(|v| v)
                    } else {
                        enabled.all(|v| v)
                    }),
                || WitnessMismatch::CycleFairnessUnmet,
            )?;
        }
        match &l.acceptance {
            claim::Acceptance::Unconditional {} => check(t.accept.is_empty(), || {
                WitnessMismatch::CycleAcceptanceCount {
                    expected: 0,
                    actual: t.accept.len(),
                }
            })?,
            claim::Acceptance::Sets { witnesses } => {
                check(witnesses.len() == t.accept.len(), || {
                    WitnessMismatch::CycleAcceptanceCount {
                        expected: witnesses.len(),
                        actual: t.accept.len(),
                    }
                })?;
                for (&i, set) in witnesses.iter().zip(&t.accept) {
                    check(
                        i >= l.close_to && set.contains(&(l.nodes[i as usize].tableau as usize)),
                        || WitnessMismatch::CycleAcceptanceWitness {
                            witness: i,
                            close_to: l.close_to,
                        },
                    )?;
                }
            }
        }
        if !closed {
            return Err(live::never_closed());
        }
        self.confirm_lookups(s)?;
        // TLC's recovery of the lasso runs Init, Next and the PROPERTIES again, which the check
        // does over the claim's states where that can be observed
        let rerun = match s.exec.unwalked_recovery() {
            Ok(()) => false,
            Err(_) if s.prog.plan.view.is_none() && !full_states => true,
            Err(r) => return Err(Fault::unsupported(r.to_string())),
        };
        let mut cycle = walk.split_off(close);
        live::normalize_walk(&mut walk, &mut cycle, back);
        let stem = walk.len();
        walk.extend(cycle);
        let (lasso, behavior) =
            live::render_walk(s.m, &states, &walk, stem, back, |a, b| labels.get(&(a, b)))?;
        Ok(ClaimedLasso {
            violation: Violation {
                property: check_entry.property.clone(),
                lasso,
                states: behavior,
                walk: rerun.then_some(walk),
            },
            states,
        })
    }

    /// Where the walk of `l`, whose cycle starts at node `first`, closes. Under a VIEW that is
    /// the first turn that returns to the state an earlier one started from, or from which every
    /// later turn goes the same way ([`live::Growth`]), as where the interpreter follows the walk
    /// itself
    fn turns<'c, 'p>(
        &self,
        s: &Search<'_, 'p, Claimed>,
        plan: &Plan<'p>,
        l: &'c claim::Lasso,
        first: usize,
    ) -> R<Turns<'c>> {
        check(l.views.is_some() == s.prog.plan.view.is_some(), || {
            WitnessMismatch::CycleWithoutViewTurns
        })?;
        let end = l.nodes.len();
        let Some(views) = &l.views else {
            let arrival = &l.nodes[first].state;
            return Ok(Turns {
                close: first,
                end,
                arrival,
                turn: end - first,
                closed: true,
            });
        };
        let turn = usize::try_from(views.nodes).unwrap_or(usize::MAX);
        let starts: Vec<(usize, &[u64])> = (first..end)
            .step_by(turn)
            .map(|at| (at, l.nodes[at].state.as_slice()))
            .chain([(end, views.arrival.as_slice())])
            .collect();
        let growth = live::Growth::new(s.m, plan);
        let mut decoded: Vec<Vec<Value>> = Vec::with_capacity(starts.len());
        for &(end, arrival) in &starts {
            let to = self.decode(arrival)?;
            for (&(close, state), from) in starts.iter().zip(&decoded) {
                if state == arrival || growth.repeats(from, &to) {
                    return Ok(Turns {
                        close,
                        end,
                        arrival,
                        turn,
                        closed: true,
                    });
                }
            }
            decoded.push(to);
        }
        Ok(Turns {
            close: first,
            end,
            arrival: &views.arrival,
            turn,
            closed: false,
        })
    }
}

/// A lasso a claim gave, every step of it confirmed
pub(super) struct ClaimedLasso {
    pub(super) violation: Violation,
    /// The states the violation's walk names
    pub(super) states: Vec<List<Value>>,
}

/// Why a walk along a claim's path ended before the state it looked for: a refusal says so itself,
/// and any other error is one the claimed search did not meet
fn unmatched(f: NextFault) -> Fault {
    match f.fault.is_refusal() {
        true => f.fault,
        false => WitnessMismatch::WitnessPathEvalError {
            detail: f.fault.message().to_owned(),
        }
        .into_fault(),
    }
}

impl Search<'_, '_, Claimed> {
    // decoded values establish equality, but only the matched emission retains TLC's form
    fn witness_state(&self, t: Succ<'_>, level: u64) -> R<WitnessState> {
        let mut key = self.derived_key(State::Held(t), level)?;
        let values = key.state.take().unwrap_or_else(|| t.to_list());
        Ok(WitnessState { values, key })
    }

    fn witness_root(&self, ordinal: usize, want: &[Value]) -> R<WitnessState> {
        let mut next = vec![None; want.len()];
        let mut found = None;
        let mut pos = 0;
        // TLC checks each initial state as Init makes it, which may write what a later one reads
        let mut checked = self.exec.writes_registers().then(HashSet::new);
        let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| {
            if pos == ordinal {
                check(replay_matches(self.m.budget(), t.iter(), want)?, || {
                    WitnessMismatch::WitnessRootStateMismatch { ordinal }
                })?;
                check(
                    matches!(self.in_model(None, t.st(), 1, &Known::NONE)?, InModel::Kept),
                    || WitnessMismatch::WitnessRootNotKept { ordinal },
                )?;
                found = Some(self.witness_state(t, 1)?);
                return Ok(false);
            }
            pos += 1;
            if let Some(checked) = &mut checked
                && matches!(self.in_model(None, t.st(), 1, &Known::NONE)?, InModel::Kept)
            {
                let state = self.witness_state(t, 1)?;
                if self.checks == Checks::All
                    && checked.insert(state.key.hash(State::Built(&state.values)))
                {
                    let t = St::Full(&state.values);
                    self.invariants(t, 1)?;
                    self.init_properties(t)?;
                }
            }
            Ok(true)
        };
        enumerate_init(
            self.m,
            self.init,
            &mut next,
            &mut Sink::new(&mut emit),
            None,
        )
        .map_err(unmatched)?;
        let state = found.ok_or_else(|| {
            WitnessMismatch::WitnessRootNotFound {
                ordinal,
                generated: pos,
            }
            .into_fault()
        })?;
        if self.checks == Checks::All {
            let t = St::Full(&state.values);
            check(
                self.invariants(t, 1)?.is_none() && self.init_properties(t)?.is_none(),
                || WitnessMismatch::WitnessRootFailedChecks { ordinal },
            )?;
        }
        Ok(state)
    }

    fn witness_edge(
        &self,
        from: &[Value],
        want: &[Value],
        occurrence: &claim::Occurrence,
        level: u64,
        checks: Checks,
        row: Option<&ClaimedRow>,
    ) -> R<(Label, WitnessState)> {
        let mut next = vec![None; from.len()];
        let mut cursor = Cursor::default();
        let mut found = None;
        let rechecked = row.filter(|_| self.exec.writes_registers());
        let mut kept = 0u64;
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| {
            if !cursor.matches(act.split(), occurrence)? {
                // what TLC evaluates for the successors before this one may write registers
                if let Some(row) = rechecked
                    && matches!(
                        self.in_model(Some(from), t.st(), level + 1, known)?,
                        InModel::Kept
                    )
                {
                    let state = self.witness_state(t, level + 1)?;
                    let state = St::Full(&state.values);
                    if row.earlier.binary_search(&kept).is_ok() {
                        self.invariants(state, level + 1)?;
                    }
                    self.action_properties(from, state, level)?;
                    kept += 1;
                }
                return Ok(true);
            }
            check(replay_matches(self.m.budget(), t.iter(), want)?, || {
                WitnessMismatch::WitnessEdgeStateMismatch {
                    action: occurrence.action,
                    emission: occurrence.emission,
                }
            })?;
            check(
                matches!(
                    self.in_model(Some(from), t.st(), level + 1, known)?,
                    InModel::Kept
                ),
                || WitnessMismatch::WitnessEdgeNotKept {
                    action: occurrence.action,
                    emission: occurrence.emission,
                },
            )?;
            let state = self.witness_state(t, level + 1)?;
            if checks == Checks::All {
                let kept = St::Full(&state.values);
                check(
                    self.invariants(kept, level + 1)?.is_none()
                        && self.action_properties(from, kept, level)?.is_none(),
                    || WitnessMismatch::WitnessEdgeFailedChecks {
                        action: occurrence.action,
                        emission: occurrence.emission,
                    },
                )?;
            }
            found = Some((act.label(), state));
            Ok(false)
        };
        let _level = self.m.at_level(level);
        enumerate_named(self.m, from, &mut next, &mut Sink::new(&mut emit)).map_err(unmatched)?;
        found.ok_or_else(|| {
            WitnessMismatch::WitnessEdgeNotFound {
                action: occurrence.action,
                emission: occurrence.emission,
            }
            .into_fault()
        })
    }

    /// Puts the registers to what the claimed search held as it started `row`
    fn start_row(&self, row: Option<&ClaimedRow>) {
        if let Some(row) = row {
            self.m
                .registers
                .values
                .borrow_mut()
                .clone_from(&row.registers);
        }
    }

    pub(in crate::check) fn witness_expansion(
        &mut self,
        stem: Stem,
    ) -> R<(Verdict, Option<Trace>)> {
        let rows = (self.evidence.0).rows(stem.states.len(), self.exec.writes_registers())?;
        let row = |i: usize| rows.as_ref().map(|rows| &rows[i]);
        let mut parent = None;
        for (i, expected) in stem.states.into_iter().enumerate() {
            let (label, state) = if let Some(id) = parent {
                let from = &self.nodes[id as usize].state;
                let occurrence = stem
                    .edges
                    .get(i - 1)
                    .ok_or_else(|| WitnessMismatch::MissingStemEdge { step: i - 1 }.into_fault())?;
                self.start_row(row(i - 1));
                let (label, state) = self.witness_edge(
                    from,
                    &expected,
                    occurrence,
                    i as u64,
                    self.checks,
                    row(i - 1),
                )?;
                (Some(label), state)
            } else {
                (None, self.witness_root(stem.ordinal, &expected)?)
            };
            parent = Some(self.witness_node(state, parent.zip(label))?);
        }
        let id = parent.ok_or_else(|| WitnessMismatch::EmptyStem.into_fault())?;
        let depth = self.nodes[id as usize].level;
        self.start_row(rows.as_ref().and_then(|rows| rows.last()));
        self.stats.generated(depth);
        *self.m.registers.after_init.borrow_mut() = Some(self.m.registers.values.borrow().clone());
        if let claim::Search::Dfid { bound, .. } = self.evidence.0.claim.request().search {
            return self
                .dfid_parent(id, depth, depth + 1 < bound.get())?
                .ok_or_else(|| WitnessMismatch::WitnessExpansionDidNotStop.into_fault());
        }
        self.expand_parent_seq(
            0,
            1,
            id,
            depth,
            &mut vec![None; self.prog.hir.vars.len()],
            &mut BudgetedVec::new(),
        )?
        .ok_or_else(|| WitnessMismatch::WitnessExpansionDidNotStop.into_fault())
    }
}

/// A claimed finite temporal counterexample, walked by Init and Next
struct FiniteWalk {
    /// The property TLC names
    property: String,
    root: WitnessState,
    steps: Vec<(Label, WitnessState)>,
}

/// The path of a finite temporal counterexample, over the witness's own nodes
struct FinitePath {
    property: String,
    nodes: Vec<u32>,
    /// The action of each step
    actions: Vec<Label>,
}

impl<'p> Search<'_, 'p, Claimed> {
    /// The claimed finite counterexample to a temporal PROPERTY, checked step by step against
    /// Init, Next and the tableau of its safety part
    pub(in crate::check) fn witness_safety(&mut self) -> R<(Verdict, Option<Trace>)> {
        let orbits = self.live.take_if(|g| g.orbits()).map(|g| g.plan);
        let unrecorded = self
            .unrecorded
            .take_if(|u| matches!(u, Unrecorded::Symmetry { .. }));
        let undecided = match unrecorded {
            Some(Unrecorded::Symmetry { plan, .. }) => Some(*plan),
            Some(Unrecorded::Claimed(_)) | None => None,
        };
        if let Some(plan) = orbits.or(undecided) {
            // the search over every state met it, on states that need not stand for their orbits
            // and that the check's safety properties were not asked about
            self.live = Some(Recorder::new(plan, Nodes::States, &self.exec));
            self.perms = Permutations::default();
            self.checks = Checks::Temporal;
        }
        let path = self.finite_path()?;
        self.m.set_effects(Effects::Run);
        self.safety_temporal(path.property, &path.nodes, Some(&path.actions))
    }

    fn finite_path(&mut self) -> R<FinitePath> {
        // the stop's path is another than this one
        self.evidence
            .0
            .same_registers(self.exec.writes_registers())?;
        let Terminal::SafetyTemporal { property, path, .. } = self.evidence.0.terminal()? else {
            return Err(WitnessMismatch::ExpectedSafetyTemporalTerminal.into_fault());
        };
        // the walk below keeps states in the search the claim is held by
        let path = path.clone();
        let plan = &self
            .live
            .as_ref()
            .ok_or_else(|| WitnessMismatch::MissingLivenessPlan.into_fault())?
            .plan;
        let walk = self.finite_walk(plan, property, &path, self.checks)?;
        let mut ids = HashMap::new();
        let mut nodes = Vec::with_capacity(path.steps.len() + 1);
        let mut actions = Vec::with_capacity(path.steps.len());
        let id = self.witness_node(walk.root, None)?;
        ids.insert(path.initial.state.as_slice(), id);
        nodes.push(id);
        for (i, (step, (label, state))) in path.steps.iter().zip(walk.steps).enumerate() {
            let id = match ids.entry(step.state.as_slice()) {
                std::collections::hash_map::Entry::Occupied(known) => *known.get(),
                std::collections::hash_map::Entry::Vacant(new) => {
                    *new.insert(self.witness_node(state, Some((nodes[i], label.clone())))?)
                }
            };
            nodes.push(id);
            actions.push(label);
        }
        self.install_claim();
        *self.m.registers.after_init.borrow_mut() = Some(self.m.registers.values.borrow().clone());
        self.evidence.0.confirm_lookups(self)?;
        Ok(FinitePath {
            property: walk.property,
            nodes,
            actions,
        })
    }

    /// The property TLC names for the claimed finite counterexample `path` to `claimed` that
    /// its liveness step met after the search stopped. Any step of it may be the one whose check
    /// stopped the search, so the walk asks for no safety check. It repeats evaluations of the
    /// search, so it refuses one with an effect
    pub(super) fn second_violation(
        &self,
        plan: &Plan<'p>,
        claimed: &claim::Check,
        path: &claim::Path,
    ) -> R<String> {
        let _effects = self.m.defer(crate::eval::Deferral::Verification);
        Ok(self
            .finite_walk(plan, claimed, path, Checks::Temporal)?
            .property)
    }

    fn finite_walk(
        &self,
        plan: &Plan<'p>,
        claimed: &claim::Check,
        path: &claim::Path,
        checks: Checks,
    ) -> R<FiniteWalk> {
        // the live step reaches the sink through concrete successors, which a graph of views
        // does not keep
        check(self.prog.plan.view.is_none(), || {
            WitnessMismatch::SafetyTemporalWithView
        })?;
        let ordinal = usize::try_from(path.initial.ordinal).map_err(|_| {
            WitnessMismatch::InvalidSafetyTemporalInitial {
                ordinal: path.initial.ordinal,
            }
            .into_fault()
        })?;
        let root = self.witness_root(ordinal, &self.evidence.0.decode(&path.initial.state)?)?;
        let mut steps: Vec<(Label, WitnessState)> = Vec::with_capacity(path.steps.len());
        for (i, step) in path.steps.iter().enumerate() {
            let (label, state) = self.witness_edge(
                &steps.last().map_or(&root, |(_, s)| s).values,
                &self.evidence.0.decode(&step.state)?,
                &step.occurrence,
                i as u64 + 1,
                checks,
                None,
            )?;
            steps.push((label, state));
        }
        let index = claimed.index as usize;
        let check_entry = plan.checks.get(index).ok_or_else(|| {
            WitnessMismatch::MissingSafetyTemporalProperty {
                index,
                count: plan.checks.len(),
            }
            .into_fault()
        })?;
        check(claimed.name.as_str() == check_entry.property, || {
            WitnessMismatch::SafetyTemporalPropertyName {
                expected: claimed.name.as_str().to_owned(),
                actual: check_entry.property.clone(),
            }
        })?;
        let states: Vec<&[Value]> = std::iter::once(&root)
            .chain(steps.iter().map(|(_, s)| s))
            .map(|s| &*s.values)
            .collect();
        check(plan.ends_badly(self.m, index, &states), || {
            WitnessMismatch::SafetyTemporalDidNotFail {
                property: check_entry.property.clone(),
            }
        })?;
        // TLC names the first safety part of the solution that met the violation
        let property = plan
            .schedule
            .solutions
            .iter()
            .find(|s| s.safety_checks.contains(&index))
            .and_then(|s| plan.checks.get(*s.safety_checks.first()?))
            .ok_or_else(|| WitnessMismatch::MissingSafetyTemporalSchedule { index }.into_fault())?
            .property
            .clone();
        Ok(FiniteWalk {
            property,
            root,
            steps,
        })
    }

    /// Keeps a new state of a witness, found from `parent` by its action
    fn witness_node(&mut self, state: WitnessState, parent: Option<(u32, Label)>) -> R<u32> {
        let level = parent
            .as_ref()
            .map_or(1, |(id, _)| self.nodes[*id as usize].level + 1);
        let (parent, action) = parent.unzip();
        self.room(None)?;
        match self.admit(
            State::Built(&state.values),
            state.key,
            parent,
            || action,
            level,
        )? {
            Admitted::New(id) => Ok(id),
            Admitted::Seen(_) => {
                Err(WitnessMismatch::WitnessNodeAlreadySeen { level }.into_fault())
            }
        }
    }
}
