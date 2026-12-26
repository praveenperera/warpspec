//! The temporal checks of a claim's search: the state graph recorded beside the original
//! breadth-first search, TLC's liveness step on each state once its successors passed their
//! checks, and the products of the finished graph with the tableaux
//!
//! The recorder numbers states as the search numbers discoveries, so every result names
//! states by their discovery. The search turns a result into the evidence its claim carries;
//! nothing here reports a verdict

use std::collections::HashSet;
use std::time::Instant;

use color_eyre::eyre::{Result, bail, eyre};
use warpspec_abi::wire::{ArrayBytes, LivenessStats, ProductStats};
use warpspec_tableau::product::ViewAgreement;

use super::product::Pair;
use super::store::Mem;
use super::{LiveSpill, Rec, SafetyCheckers, observe_alias, pack, product, replay_view, view_error};
use crate::check_order::{AtomOn, AtomRaised, NextStateOutcome, state_key, walk_next_state_solutions};
use crate::generated::{AtomAt, FpKey, Spec, SpecMeta};

type ReplayCycleFn = fn(&super::Graph, usize, &[Pair], &[Pair], Generated) -> Result<()>;

/// Non-generic core of a claimed search's liveness graph
struct RecorderCore {
    meta: &'static SpecMeta,
    graph: Rec,
    mem: Mem,
    trackers: SafetyCheckers,
    agreement: ViewAgreement,
    /// Whether each edge keeps the atoms of the state its step reached (VIEW with a tableau)
    reached: bool,
    /// Whether each edge keeps the hash of the state its step reached (VIEW)
    hashes: bool,
    /// Whether this recorder runs the unreduced concrete-state pass under SYMMETRY (skipping
    /// initial-only PROPERTY atoms that belong to the reduced orbit search)
    full_states: bool,
    /// The states whose atoms raised where TLC evaluates them only later, as it expands the
    /// state or one that steps to it
    raised: HashSet<u32>,
    /// The atoms of a row the search did not evaluate already
    steps: Steps,
    found: Found,
}

/// The liveness graph of one claimed search
pub(crate) struct Recorder<P: Spec> {
    core: RecorderCore,
    state: std::marker::PhantomData<P>,
}

/// The step atoms of expanded states, a state's stuttering step ahead of the steps to its kept
/// successors. Evaluating them changes nothing, so any worker may
#[derive(Default)]
pub(crate) struct Steps {
    atoms: Vec<u64>,
    /// The state atoms of the state each step reached (VIEW with a tableau)
    arrived: Vec<u64>,
    /// The hash of the state each step reached (VIEW)
    hashes: Vec<u64>,
    len: usize,
    /// Whether a step atom raised, and an atom of a state reached
    stepped: bool,
    reached: bool,
}

impl Steps {
    pub(crate) fn clear(&mut self) {
        self.atoms.clear();
        self.arrived.clear();
        self.hashes.clear();
        (self.len, self.stepped, self.reached) = (0, false, false);
    }

    /// Steps evaluated
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Whether an atom raised, which leaves its bits undefined
    pub(crate) fn raised(&self) -> bool {
        self.stepped || self.reached
    }

    /// Notes that no step in use is one whose atom raised
    pub(crate) fn settle(&mut self) {
        (self.stepped, self.reached) = (false, false);
    }

    /// Evaluates the step from `s` to `t`
    pub(crate) fn push<P: Spec>(&mut self, s: &P::St, t: &P::St) {
        fn more(words: &mut Vec<u64>, n: usize) -> &mut [u64] {
            let at = words.len();
            words.resize(at + n, 0);
            &mut words[at..]
        }
        let m = P::meta();
        self.stepped |= P::live_step(s, t, false, more(&mut self.atoms, words(m.live.step_atoms))) != 0;
        if reaches(m) {
            self.reached |= P::live_tableau(t, more(&mut self.arrived, words(m.live.state_atoms))) != 0;
        }
        if m.view {
            state_key::<P::Fp>(t.as_ref()).put(more(&mut self.hashes, P::Fp::WORDS));
        }
        self.len += 1;
    }
}

/// The state atoms of new states, in the order their row generated them
#[derive(Default)]
pub(crate) struct Found {
    atoms: Vec<u64>,
    /// What evaluating each state's atoms returned
    codes: Vec<u32>,
}

impl Found {
    pub(crate) fn clear(&mut self) {
        self.atoms.clear();
        self.codes.clear();
    }

    /// Evaluates the atoms of `s`, `initial` where Init generated it
    pub(crate) fn push<P: Spec>(&mut self, s: &P::St, initial: bool) {
        let at = self.atoms.len();
        self.atoms.resize(at + words(P::meta().live.state_atoms), 0);
        self.codes.push(P::live_state(s, initial, &mut self.atoms[at..]));
    }
}

/// Words that hold `atoms` bits
fn words(atoms: usize) -> usize {
    atoms.div_ceil(64).max(1)
}

/// Whether the graph's edges keep the atoms of the states their steps reached
fn reaches(m: &'static SpecMeta) -> bool {
    m.view && m.live.tableau.is_some_and(|t| !t.is_empty())
}

/// What TLC's liveness step on an expanded state found
pub(crate) enum Next<St> {
    /// Every atom evaluated and no finite counterexample ends here
    Passed,
    /// An atom raised
    Atom(AtomRaised<St>),
    /// The path from an initial state violates the temporal check of this index in finitely
    /// many steps
    Safety { check: usize, path: Vec<u32> },
}

/// A fair accepting cycle of the product of the graph with a check's tableau
pub(crate) struct Cycle {
    /// The check's index in `live.checks`
    pub check: usize,
    /// Each node's discovery and tableau node, the stem followed by one turn of the cycle
    pub nodes: Vec<(u32, u32)>,
    /// Where the cycle starts
    pub close: usize,
    /// For each acceptance set, a node of the cycle in it
    pub witnesses: Vec<usize>,
}

/// How many successors the search generated, for a VIEW whose counterexample TLC replays
/// through states a constraint pruned
#[derive(Clone, Copy)]
pub(crate) struct Generated {
    /// Initial states and successors, the pruned included
    pub all: u64,
    /// Those the constraints kept
    pub kept: u64,
}

impl RecorderCore {
    fn build(m: &'static SpecMeta, state_words: usize, fp_words: usize, spill: &LiveSpill, track_view: bool, full_states: bool) -> Result<Self> {
        if track_view && m.live.has_safety_temporal() {
            return Err(crate::HostStop::unsupported(
                "liveness under the cfg's VIEW: safety-temporal PROPERTIES are checked on concrete successors in TLC's tableau and may disagree under aliased views",
            )
            .into());
        }
        let bytes = |atoms: usize| atoms.div_ceil(8).max(1);
        let reached = track_view && reaches(m);
        let sbw = bytes(m.live.state_atoms);
        let mem = Mem::new(spill);
        let mut graph = Rec::new(state_words, fp_words, sbw, bytes(m.live.step_atoms), if reached { sbw } else { 0 });
        if mem.budget == 0 {
            mem.start_spilling();
            graph.flush(&mem)?;
        }
        Ok(Self {
            meta: m,
            graph,
            mem,
            trackers: SafetyCheckers::empty(),
            agreement: ViewAgreement::default(),
            reached,
            hashes: track_view,
            full_states,
            raised: HashSet::new(),
            steps: Steps::default(),
            found: Found::default(),
        })
    }

    fn admit_words(&mut self, state_words: &[u64], initial: bool, found: &Found, n: usize) -> Result<Option<u32>> {
        let id = u32::try_from(self.graph.states())
            .ok()
            .filter(|&id| id != u32::MAX)
            .ok_or_else(|| eyre!("checker error: the liveness graph has over 2^32 states"))?;
        let (code, width) = (found.codes[n], words(self.meta.live.state_atoms));
        let bits = &found.atoms[n * width..(n + 1) * width];
        let at = self.meta.live.atom_at(code, initial && !self.full_states, |a| bits[a as usize / 64] >> (a % 64) & 1 == 1);
        self.graph.states.extend_from_slice(state_words);
        pack(bits, self.graph.sbw, &mut self.graph.sb);
        if initial {
            self.graph.init.push(id);
        }
        match at {
            None => {}
            Some(AtomAt::Found) if initial => return Ok(Some(code)),
            // the initial-state PROPERTY itself stops the search after the invariants
            Some(AtomAt::Found | AtomAt::Initial | AtomAt::Expanded) => {
                self.raised.insert(id);
            }
        }
        Ok(None)
    }

    fn start(&mut self) -> Result<()> {
        self.trackers = SafetyCheckers::new(&self.meta.live, &self.graph)?;
        self.keep_budget()
    }

    fn keep_budget(&mut self) -> Result<()> {
        if self.mem.spilling() {
            self.graph.flush_if_full(&self.mem)
        } else if self.graph.ram_bytes() as u64 > self.mem.budget {
            self.mem.start_spilling();
            self.graph.flush(&self.mem)
        } else {
            Ok(())
        }
    }

    /// Records the sorted, deduplicated edges for `src` and returns whether TLC's liveness step
    /// must re-evaluate atoms on this row
    fn record_edges(&mut self, src: u32, edge_ids: &[u32], fp_words: usize, steps: &Steps, first: usize) -> Result<bool> {
        if src as usize + 1 != self.graph.off.len() {
            bail!("checker error: state {src} was expanded out of order in the liveness graph");
        }
        let live = &self.meta.live;
        let (ew, sw, kw) = (words(live.step_atoms), words(live.state_atoms), fp_words);
        let row = |width: usize| first * width..(first + edge_ids.len()) * width;
        let step = &steps.atoms[row(ew)];
        let arrived = if self.reached { &steps.arrived[row(sw)] } else { &[] };
        let hash = if self.hashes { &steps.hashes[row(kw)] } else { &[] };
        let evaluate = steps.reached || edge_ids.iter().any(|id| self.raised.contains(id));

        let mut run: Vec<(u32, usize)> = edge_ids.iter().enumerate().map(|(e, &id)| (id, e)).collect();
        if self.trackers.active() {
            self.trackers.record_gen_succs(src, &run[1..]);
        }
        // the graph keeps an edge per successor and distinct atoms, the stutter after the
        // generated ones, and under a VIEW per concrete state a tableau or a replay tells apart
        let bits = |e: usize| {
            let own = self.reached || self.hashes && edge_ids[e] == src;
            (
                &step[e * ew..(e + 1) * ew],
                if self.reached { &arrived[e * sw..(e + 1) * sw] } else { &[][..] },
                if own { &hash[e * kw..(e + 1) * kw] } else { &[][..] },
            )
        };
        run.sort_by_key(|&(id, e)| (id, e == 0));
        let mut listed: Vec<(u32, usize)> = Vec::with_capacity(run.len());
        let mut group = 0;
        for &(id, e) in &run {
            if listed.last().is_some_and(|&(last, _)| last != id) {
                group = listed.len();
            }
            if !listed[group..].iter().any(|&(_, f)| bits(f) == bits(e)) {
                listed.push((id, e));
            }
        }
        for &(id, e) in &listed {
            self.graph.dst.push(id);
            pack(&step[e * ew..(e + 1) * ew], self.graph.ebw, &mut self.graph.eb);
            if self.reached {
                pack(&arrived[e * sw..(e + 1) * sw], self.graph.dbw, &mut self.graph.db);
            }
            if self.hashes {
                self.graph.ch.extend_from_slice(&hash[e * kw..(e + 1) * kw]);
            }
        }
        self.graph.off.push(self.graph.dst.len() as u64);
        Ok(steps.stepped || evaluate || self.trackers.active())
    }

    fn stats(&self) -> LivenessStats {
        stats(self.meta, &self.mem, self.graph.states(), self.graph.edges(), None)
    }

    fn finish(
        self,
        threads: usize,
        generated: Generated,
        replay: ReplayCycleFn,
    ) -> Result<(Option<Cycle>, LivenessStats)> {
        let Self { meta, graph, mem, agreement, .. } = self;
        if graph.off.len() != graph.states() + 1 {
            bail!("checker error: the liveness graph holds a state that was never expanded");
        }
        let start = Instant::now();
        let (states, edges) = (graph.states(), graph.edges());
        let graph = graph.finish(&mem)?;
        let live = &meta.live;
        let view = graph.view(meta);
        let (outcomes, workers) = product::check_all(&view, live.checks, live.fair, graph.ram_bytes() as u64, threads, &mem);
        let mut product_nodes = 0;
        let mut found = None;
        for (check, outcome) in outcomes.into_iter().enumerate() {
            let outcome = outcome?;
            product_nodes = product_nodes.max(outcome.nodes as u64);
            if let Some((stem, cycle)) = outcome.lasso {
                if meta.view {
                    replay(&graph, check, &stem, &cycle, generated)?;
                }
                found = Some(witness(meta, check, stem, cycle)?);
                break;
            }
        }
        if found.is_none() {
            agreement.require_pass().map_err(view_error)?;
        }
        let (requested, allocated) = mem.array_bytes();
        let checked = ProductStats {
            check_s: start.elapsed().as_secs_f64(),
            product_nodes,
            check_workers: workers as u64,
            array_bytes: ArrayBytes { requested, allocated },
        };
        Ok((found, stats(meta, &mem, states, edges, Some(checked))))
    }
}

impl<P: Spec> Recorder<P> {
    /// An empty graph kept within `spill`, or why the model's temporal checks cannot run on
    /// the graph this search records
    pub(crate) fn new(spill: &LiveSpill) -> Result<Self> {
        use warpspec_abi::check_order::TemporalGraph;
        let m = P::meta();
        if TemporalGraph::select(m.symmetry, m.view).map_err(crate::HostStop::unsupported)? != TemporalGraph::Direct {
            return Err(crate::HostStop::unsupported(
                "temporal PROPERTIES under SYMMETRY, which need the graph of every state rather than of orbits",
            )
            .into());
        }
        Ok(Self {
            core: RecorderCore::build(m, P::W, P::Fp::WORDS, spill, m.view, false)?,
            state: std::marker::PhantomData,
        })
    }

    /// An empty full-state graph kept within `spill`, for temporal checks under SYMMETRY
    pub(crate) fn new_full_states(spill: &LiveSpill) -> Result<Self> {
        use warpspec_abi::check_order::TemporalGraph;
        let m = P::meta();
        if TemporalGraph::select(m.symmetry, m.view).map_err(crate::HostStop::unsupported)? != TemporalGraph::FullStates {
            return Err(crate::HostStop::unsupported(
                "full-state liveness graph requires SYMMETRY without VIEW",
            )
            .into());
        }
        Ok(Self {
            core: RecorderCore::build(m, P::W, P::Fp::WORDS, spill, false, true)?,
            state: std::marker::PhantomData,
        })
    }

    /// Adds a newly found state, `initial` where Init generated it. Returns the atom of an
    /// initial tableau node that raised, which TLC evaluates before the state's invariants
    pub(crate) fn admit(&mut self, s: &P::St, initial: bool) -> Result<Option<AtomRaised<P::St>>> {
        let mut found = std::mem::take(&mut self.core.found);
        found.clear();
        found.push::<P>(s, initial && !self.core.full_states);
        let raised = self.admit_with(s, initial, &found, 0);
        self.core.found = found;
        raised
    }

    /// [`Self::admit`] of a state whose atoms are the ones `found` holds at `n`
    pub(crate) fn admit_with(&mut self, s: &P::St, initial: bool, found: &Found, n: usize) -> Result<Option<AtomRaised<P::St>>> {
        Ok(self.core.admit_words(s.as_ref(), initial, found, n)?.map(|code| AtomRaised { code, on: AtomOn::State(*s) }))
    }

    /// An initial state or successor `s` of the view discovery `id` stands for
    pub(crate) fn alias(&mut self, id: u32, s: &P::St) -> Result<()> {
        if self.core.hashes {
            let at = id as usize * P::W;
            let rep = P::load(&self.core.graph.states.range(at, at + P::W)?);
            observe_alias::<P>(&mut self.core.agreement, &rep, s);
        }
        Ok(())
    }

    /// Starts the finite checks once every initial state passed
    pub(crate) fn start(&mut self) -> Result<()> {
        self.core.start()
    }

    /// Records the expansion of `src`, the next state in discovery order, into `kept`, its
    /// kept successors in generation order with their discoveries, then makes TLC's liveness
    /// step on it (`LiveCheck.addNextState`)
    pub(crate) fn expanded(&mut self, src: u32, s: &P::St, initial: bool, kept: &[(u32, P::St)]) -> Result<Next<P::St>> {
        let mut steps = std::mem::take(&mut self.core.steps);
        steps.clear();
        steps.push::<P>(s, s);
        for (_, t) in kept {
            steps.push::<P>(s, t);
        }
        let next = self.expanded_with(src, s, initial, kept, &steps, 0);
        self.core.steps = steps;
        next
    }

    /// [`Self::expanded`] with the steps already evaluated, the ones of `steps` from `first` on
    pub(crate) fn expanded_with(&mut self, src: u32, s: &P::St, initial: bool, kept: &[(u32, P::St)], steps: &Steps, first: usize) -> Result<Next<P::St>> {
        let edge_ids: Vec<u32> = std::iter::once(src).chain(kept.iter().map(|(id, _)| *id)).collect();
        let need_walk = self.core.record_edges(src, &edge_ids, P::Fp::WORDS, steps, first)?;

        // the walk evaluates the atoms again in TLC's order, which only an error or a finite
        // check can observe
        if need_walk {
            let mut seen = HashSet::with_capacity(edge_ids.len());
            let distinct = |t: &P::St, id: u32| if P::meta().view { Ok(state_key::<P::Fp>(t.as_ref())) } else { Err(id) };
            let mut next: Vec<P::St> = Vec::with_capacity(edge_ids.len());
            for (id, t) in kept {
                if seen.insert(distinct(t, *id)) {
                    next.push(*t);
                }
            }
            if seen.insert(distinct(s, src)) {
                next.push(*s);
            }
            let (graph, trackers) = (&self.core.graph, &mut self.core.trackers);
            // TLC reports a finite counterexample once the step's other solutions ran
            let mut found: Option<(usize, Vec<u32>)> = None;
            let outcome = walk_next_state_solutions::<P, ()>(s, initial, &next, |k| {
                match (trackers.step_checks(graph, src, k)?, &found) {
                    (None, _) => Ok(None),
                    (Some(hit), None) => {
                        found = Some(hit);
                        Ok(None)
                    }
                    (Some(_), Some(_)) => Err(second_error()),
                }
            })?;
            match (outcome, found) {
                (NextStateOutcome::Atom(raised), None) => return Ok(Next::Atom(raised)),
                (NextStateOutcome::Atom(_), Some(_)) => return Err(second_error()),
                (_, Some((check, path))) => return Ok(Next::Safety { check, path }),
                (NextStateOutcome::Ok | NextStateOutcome::Early(()), None) => {}
            }
            // TLC's step reads every atom a state's own expansion can raise, so an error it
            // never reached would leave a bit of the graph undefined
            if steps.stepped || self.core.raised.contains(&src) {
                bail!("checker error: an atom of {} raised where TLC's liveness step does not evaluate it", P::meta().live.checks.first().map_or("fairness", |c| c.0));
            }
        }
        self.core.keep_budget()?;
        Ok(Next::Passed)
    }

    /// What the pass recorded so far, for a search that stopped before the checks
    pub(crate) fn stats(&self) -> LivenessStats {
        self.core.stats()
    }

    /// Checks the finished graph on up to `threads` workers: the first check a fair accepting
    /// cycle violates, in cfg order
    pub(crate) fn finish(self, threads: usize, generated: Generated) -> Result<(Option<Cycle>, LivenessStats)> {
        self.core.finish(threads, generated, replays::<P>)
    }
}

/// A liveness step with two errors, both of which TLC reports
fn second_error() -> color_eyre::eyre::Report {
    crate::HostStop::unsupported(
        "a liveness step that meets a safety-temporal violation and another error, both of which TLC reports",
    )
    .into()
}

fn stats(meta: &'static SpecMeta, mem: &Mem, states: usize, edges: usize, checked: Option<ProductStats>) -> LivenessStats {
    let live = &meta.live;
    let spilled = mem.spilling();
    LivenessStats {
        states: states as u64,
        edges: edges as u64,
        checks: live.checks.len() as u64,
        fairness: live.fair.len() as u64,
        spilled,
        spill_bytes: spilled.then(|| mem.written()),
        ram_budget: spilled.then_some(mem.budget),
        checked,
    }
}

/// Requires TLC's replay of a VIEW's counterexample from the states its views stand for, and
/// every step of the walk to reach such a state itself, as the claim names concrete states
fn replays<P: Spec>(graph: &super::Graph, check: usize, stem: &[Pair], cycle: &[Pair], generated: Generated) -> Result<()> {
    let property = P::meta().live.checks[check].0;
    // TLC's replay walks Init and Next with no CONSTRAINT or ACTION_CONSTRAINT, so it may step
    // to a state they prune ahead of a kept one in its view
    if generated.all > generated.kept {
        return Err(crate::HostStop::unsupported(format!(
            "liveness under the cfg's VIEW: {property} is violated, but TLC's replay of its counterexample walks Init and Next with no CONSTRAINT or ACTION_CONSTRAINT, through states they prune that the compiled model does not generate (--cpu-backend interp replays them)"
        ))
        .into());
    }
    let states = |walk: &[Pair]| walk.iter().map(|p| p.state).collect();
    replay_view::<P>(graph, states(stem), states(cycle))?;
    let view = graph.view(P::meta());
    let back = cycle.first().map(|p| p.state);
    let walk: Vec<u32> = stem.iter().chain(cycle).map(|p| p.state).chain(back).collect();
    for step in walk.windows(2) {
        if step[0] != step[1] && !view.edges(step[0]).any(|e| view.dst[e] == step[1] && view.reaches_own(e, step[1])) {
            return Err(crate::HostStop::unsupported(format!(
                "liveness under VIEW: replay of the counterexample to {property} reaches a state other than the one its view stands for"
            ))
            .into());
        }
    }
    Ok(())
}

/// The walk with a node of the cycle in each acceptance set of the check's tableau
fn witness(meta: &'static SpecMeta, check: usize, stem: Vec<Pair>, cycle: Vec<Pair>) -> Result<Cycle> {
    let (property, _, accept) = meta.live.checks[check];
    let close = stem.len();
    let witnesses = accept
        .iter()
        .map(|set| cycle.iter().position(|p| set.contains(&p.tableau)).map(|i| close + i))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| eyre!("checker error: the cycle violating {property} misses an acceptance set"))?;
    let nodes = stem.into_iter().chain(cycle).map(|p| (p.state, p.tableau)).collect();
    Ok(Cycle { check, nodes, close, witnesses })
}
