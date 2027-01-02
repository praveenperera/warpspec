//! The temporal checks of a claim's search: the state graph recorded beside the original
//! breadth-first search, TLC's liveness step on each state once its successors passed their
//! checks, and the products of the finished graph with the tableaux
//!
//! The recorder numbers states as the search numbers discoveries, so every result names
//! states by their discovery. The search turns a result into the evidence its claim carries;
//! nothing here reports a verdict

use std::collections::{HashSet, VecDeque};
use std::time::Instant;

use color_eyre::eyre::{Result, bail, eyre};
use warpspec_abi::wire::claim::{Edge, Node, Occurrence, ViewTurns};
use warpspec_abi::wire::{ArrayBytes, LivenessStats, ProductStats};
use warpspec_tableau::product::ViewAgreement;

use super::product::Pair;
use super::store::{Column, Mem};
use super::{LiveSpill, Rec, SafetyCheckers, follow_views, observe_alias, pack, product, view_error};
use crate::check_order::{AtomOn, AtomRaised, NextStateOutcome, state_key, walk_next_state_solutions};
use crate::generated::{AtomAt, FpKey, Spec, SpecMeta};
use crate::search::evidence::first_successor;

type ReplayCycleFn = fn(&super::Graph, usize, Vec<Pair>, Vec<Pair>, Generated) -> Result<Cycle>;

/// Non-generic core of a claimed search's liveness graph
struct RecorderCore {
    meta: &'static SpecMeta,
    graph: Rec,
    mem: Mem,
    trackers: SafetyCheckers,
    agreement: ViewAgreement,
    layout: EdgeLayout,
    prepared: Prepared,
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

#[derive(Clone, Copy)]
pub(crate) struct EdgeLayout {
    step: usize,
    arrived: usize,
    hash: usize,
}

impl EdgeLayout {
    fn of(graph: &Rec, view: bool) -> Self {
        Self { step: graph.ebw, arrived: graph.dbw, hash: if view { graph.chw } else { 0 } }
    }
}

/// The graph columns of a worker's rows, in that worker's expansion order.
/// A failed preparation is observed only if the ordered search reaches its row.
pub(crate) struct Prepared {
    rows: VecDeque<Result<PreparedRow>>,
    run: Vec<(u32, usize)>,
    labels: Vec<u64>,
    dst: Vec<u32>,
    eb: Column<u8>,
    db: Column<u8>,
    ch: Vec<u64>,
}

struct PreparedRow {
    src: u32,
    edges: std::ops::Range<usize>,
}

impl Prepared {
    pub(crate) fn new() -> Self {
        Self {
            rows: VecDeque::new(), run: Vec::new(), labels: Vec::new(), dst: Vec::new(),
            eb: Column::new(), db: Column::new(), ch: Vec::new(),
        }
    }

    pub(crate) fn clear(&mut self) {
        self.rows.clear();
        self.dst.clear();
        self.eb.clear();
        self.db.clear();
        self.ch.clear();
    }

    pub(crate) fn push(&mut self, layout: EdgeLayout, src: usize, ids: impl Iterator<Item = Result<u32>>, steps: &Steps, first: usize) {
        let row = self.build(layout, src, ids, steps, first);
        self.rows.push_back(row);
    }

    fn build(&mut self, layout: EdgeLayout, src: usize, ids: impl Iterator<Item = Result<u32>>, steps: &Steps, first: usize) -> Result<PreparedRow> {
        let src = u32::try_from(src)?;
        self.run.clear();
        for (i, id) in ids.enumerate() {
            self.run.push((id?, first + i + 1));
        }
        self.run.push((src, first));
        Ok(self.prepare(layout, src, steps, first))
    }

    fn prepare(&mut self, layout: EdgeLayout, src: u32, steps: &Steps, first: usize) -> PreparedRow {
        let begin = self.dst.len();
        let EdgeLayout { step, arrived, hash } = layout;
        // Rank generated steps from zero. The preceding stutter gets usize::MAX.
        self.run.sort_unstable_by_key(|&(id, e)| (id, e.wrapping_sub(first + 1)));
        if hash == 0 && step <= 8 {
            let mut last = None;
            for &(id, e) in &self.run {
                let label = steps.atoms[e];
                if last != Some(id) {
                    self.labels.clear();
                    last = Some(id);
                } else if self.labels.contains(&label) {
                    continue;
                }
                self.labels.push(label);
                self.dst.push(id);
                pack(&[label], step, &mut self.eb);
            }
            return PreparedRow { src, edges: begin..self.dst.len() };
        }
        let ew = step.div_ceil(8);
        let sw = arrived.div_ceil(8);
        let bits = |e: usize, own: bool| (
            &steps.atoms[e * ew..(e + 1) * ew],
            &steps.arrived[e * sw..(e + 1) * sw],
            if own { &steps.hashes[e * hash..(e + 1) * hash] } else { &[][..] },
        );
        let mut group = 0;
        let mut unique = 0;
        for i in 0..self.run.len() {
            let (id, e) = self.run[i];
            if unique != 0 && self.run[unique - 1].0 != id {
                group = unique;
            }
            let own = arrived != 0 || id == src;
            let label = bits(e, own);
            if self.run[group..unique].iter().any(|&(_, f)| bits(f, own) == label) {
                continue;
            }
            self.run[unique] = (id, e);
            unique += 1;
            self.dst.push(id);
            pack(label.0, step, &mut self.eb);
            if arrived != 0 {
                pack(label.1, arrived, &mut self.db);
            }
            if hash != 0 {
                self.ch.extend_from_slice(&steps.hashes[e * hash..(e + 1) * hash]);
            }
        }
        PreparedRow { src, edges: begin..self.dst.len() }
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

/// The atom of an initial tableau node that raised on initial state `s`, which TLC evaluates
/// before the state's invariants
pub(crate) fn initial_atom<P: Spec>(s: &P::St) -> Option<AtomRaised<P::St>> {
    let live = &P::meta().live;
    let mut bits = vec![0; words(live.state_atoms)];
    let code = P::live_state(s, true, &mut bits);
    match live.atom_at(code, true, |a| bits[a as usize / 64] >> (a % 64) & 1 == 1) {
        Some(AtomAt::Found) => Some(AtomRaised { code, on: AtomOn::State(*s) }),
        Some(AtomAt::Initial | AtomAt::Expanded) | None => None,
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
    /// The stem followed by one turn of the cycle
    pub walk: CycleWalk,
    /// Where the cycle starts
    pub close: usize,
    /// For each acceptance set, a node of the cycle in it
    pub witnesses: Vec<usize>,
}

/// The nodes of a [`Cycle`]
pub(crate) enum CycleWalk {
    /// Each node's discovery and tableau node
    Found(Vec<(u32, u32)>),
    /// The concrete walk that replays a VIEW's cycle from discovery `root`, as often as the replay
    /// went round it. Whether its turns go on for ever is for the interpreter to prove
    Replayed { root: u32, nodes: Vec<Node>, turns: ViewTurns },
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
            layout: EdgeLayout::of(&graph, track_view),
            prepared: Prepared::new(),
            graph,
            mem,
            trackers: SafetyCheckers::empty(),
            agreement: ViewAgreement::default(),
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

    fn record_edges(&mut self, src: u32, prepared: &mut Prepared, steps: &Steps) -> Result<bool> {
        let PreparedRow { src: from, edges: row } = prepared.rows.pop_front().ok_or_else(|| eyre!("checker error: missing liveness row"))??;
        if from != src || src as usize + 1 != self.graph.off.len() {
            bail!("checker error: state {src} was expanded out of order in the liveness graph");
        }
        let dst = &prepared.dst[row.clone()];
        let evaluate = steps.raised() || self.trackers.active() || (!self.raised.is_empty() && dst.iter().any(|id| self.raised.contains(id)));
        let EdgeLayout { step, arrived, hash } = self.layout;
        self.graph.dst.extend_from_slice(dst);
        self.graph.eb.extend_from_slice(&prepared.eb.range(row.start * step, row.end * step)?);
        if arrived != 0 {
            self.graph.db.extend_from_slice(&prepared.db.range(row.start * arrived, row.end * arrived)?);
        }
        if hash != 0 {
            self.graph.ch.extend_from_slice(&prepared.ch[row.start * hash..row.end * hash]);
        }
        self.graph.off.push(self.graph.dst.len() as u64);
        Ok(evaluate)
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
                found = Some(if meta.view {
                    replay(&graph, check, stem, cycle, generated)?
                } else {
                    let close = stem.len();
                    let witnesses = witnesses(meta, check, &cycle, close)?;
                    let walk = stem.into_iter().chain(cycle).map(|p| (p.state, p.tableau)).collect();
                    Cycle { check, walk: CycleWalk::Found(walk), close, witnesses }
                });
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
        use warpspec_abi::check_order::{CycleSearch, TemporalGraph};
        let m = P::meta();
        if TemporalGraph::select(CycleSearch::Run, m.symmetry, m.view).map_err(crate::HostStop::unsupported)? != TemporalGraph::Direct {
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
        use warpspec_abi::check_order::{CycleSearch, TemporalGraph};
        let m = P::meta();
        if TemporalGraph::select(CycleSearch::Run, m.symmetry, m.view).map_err(crate::HostStop::unsupported)? != TemporalGraph::FullStates {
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
        if self.core.layout.hash != 0 {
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
        let mut prepared = std::mem::replace(&mut self.core.prepared, Prepared::new());
        prepared.clear();
        prepared.push(self.layout(), src as usize, kept.iter().map(|&(id, _)| Ok(id)), &steps, 0);
        let next = self.expanded_with(src, s, initial, kept.iter().copied().map(Ok), &steps, &mut prepared);
        self.core.prepared = prepared;
        self.core.steps = steps;
        next
    }

    pub(crate) fn layout(&self) -> EdgeLayout {
        self.core.layout
    }

    pub(crate) fn expanded_with(
        &mut self, src: u32, s: &P::St, initial: bool,
        kept: impl ExactSizeIterator<Item = Result<(u32, P::St)>>, steps: &Steps, prepared: &mut Prepared,
    ) -> Result<Next<P::St>> {
        let need_walk = self.core.record_edges(src, prepared, steps)?;
        // the walk evaluates the atoms again in TLC's order, which only an error or a finite
        // check can observe
        if need_walk {
            let mut seen = HashSet::with_capacity(kept.len() + 1);
            let distinct = |t: &P::St, id: u32| if P::meta().view { Ok(state_key::<P::Fp>(t.as_ref())) } else { Err(id) };
            let mut next = Vec::with_capacity(kept.len() + 1);
            let generated = &mut prepared.run;
            generated.clear();
            for (i, edge) in kept.enumerate() {
                let (id, t) = edge?;
                if self.core.trackers.active() {
                    generated.push((id, i + 1));
                }
                if seen.insert(distinct(&t, id)) {
                    next.push(t);
                }
            }
            self.core.trackers.record_gen_succs(src, generated);
            if seen.insert(distinct(s, src)) {
                next.push(*s);
            }
            let (graph, trackers) = (&self.core.graph, &mut self.core.trackers);
            // TLC throws once it reported a finite counterexample, so no later solution runs
            match walk_next_state_solutions::<P, _>(s, initial, &next, |k| trackers.step_checks(graph, src, k))? {
                NextStateOutcome::Atom(raised) => return Ok(Next::Atom(raised)),
                NextStateOutcome::Early((check, path)) => return Ok(Next::Safety { check, path }),
                NextStateOutcome::Ok => {}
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
        self.core.finish(threads, generated, replayed::<P>)
    }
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

/// The cycle TLC replays from the first state of `stem`'s VIEW, by the first successor in each
/// next view, or why it has not one whole turn. A view stands for every state with it, so the
/// replay may pass states the search merged into others, and may go round the views several times
/// before it repeats a state or not repeat one at all
fn replayed<P: Spec>(graph: &super::Graph, check: usize, stem: Vec<Pair>, cycle: Vec<Pair>, generated: Generated) -> Result<Cycle> {
    let property = P::meta().live.checks[check].0;
    // TLC's replay walks Init and Next with no CONSTRAINT or ACTION_CONSTRAINT, so it may step
    // to a state they prune ahead of a kept one in its view
    let pruned = || {
        crate::HostStop::unsupported(format!(
            "liveness under the cfg's VIEW: {property} is violated, but TLC's replay of its counterexample walks Init and Next with no CONSTRAINT or ACTION_CONSTRAINT, through states they prune that the compiled model does not generate (--cpu-backend interp replays them)"
        ))
    };
    if generated.all > generated.kept {
        return Err(pruned().into());
    }
    let views = |walk: &[Pair]| walk.iter().map(|p| p.state).collect::<Vec<_>>();
    let level = std::cell::Cell::new(0);
    let past_pruned = std::cell::Cell::new(false);
    let was = crate::rt::mute(crate::rt::Mute::All);
    let walk = follow_views::<P, _>(graph, views(&stem), views(&cycle), |from, to| {
        level.set(level.get() + 1);
        let view = P::fp(to);
        let met = first_successor::<P>(from, level.get(), |s| P::fp(s) == view)?;
        if met.past_pruned {
            past_pruned.set(true);
            return Err(pruned().into());
        }
        Ok(met.found)
    });
    crate::rt::mute(was);
    let path: Vec<(P::St, Option<Occurrence>)> = match walk {
        Ok(closed) => {
            let back = closed.back.map(|step| (closed.path[closed.first].0, Some(step)));
            closed.path.into_iter().chain(back).collect()
        }
        Err(open) if !past_pruned.get() && open.path.len() > open.first => open.path,
        Err(open) => return Err(open.why),
    };
    let (spread, arrival) = spread(&stem, &cycle, path.len());
    if arrival + 1 != path.len() {
        bail!("checker error: the replay of the counterexample to {property} is not its walk");
    }
    let words = |at: usize| path[at].0.as_ref()[..P::words()].to_vec();
    let targets = spread.iter().skip(1).map(|&(_, at)| at).chain([arrival]);
    let nodes = spread
        .iter()
        .zip(targets)
        .map(|(&(tableau, at), to)| {
            let edge = if at == to {
                Edge::Stutter {}
            } else {
                let step = path[to].1.clone();
                Edge::Real { occurrence: step.ok_or_else(|| eyre!("checker error: a replayed step to {property} has no occurrence"))? }
            };
            Ok(Node { state: words(at), tableau, edge })
        })
        .collect::<Result<_>>()?;
    let root = stem.first().unwrap_or(&cycle[0]).state;
    let close = stem.len();
    let turns = ViewTurns { nodes: cycle.len() as u64, arrival: words(arrival) };
    Ok(Cycle { check, witnesses: witnesses(P::meta(), check, &cycle, close)?, walk: CycleWalk::Replayed { root, nodes, turns }, close })
}

/// The tableau node and the state of each node of a walk, the stem and then whole turns of the
/// cycle, and the state it arrives at. A state is an index into a path of `len` states, which
/// has one for consecutive nodes of one view
fn spread(stem: &[Pair], cycle: &[Pair], len: usize) -> (Vec<(u32, usize)>, usize) {
    let (mut at, mut view) = (0, None);
    let mut enter = |p: &Pair| {
        if view.replace(p.state).is_some_and(|last| last != p.state) {
            at += 1;
        }
        at
    };
    let mut nodes: Vec<_> = stem.iter().map(|p| (p.tableau, enter(p))).collect();
    loop {
        nodes.extend(cycle.iter().map(|p| (p.tableau, enter(p))));
        let arrival = enter(&cycle[0]);
        if arrival + 1 >= len {
            return (nodes, arrival);
        }
    }
}

/// A node of the turn of `cycle` from `close` in each acceptance set of the check's tableau
fn witnesses(meta: &'static SpecMeta, check: usize, cycle: &[Pair], close: usize) -> Result<Vec<usize>> {
    let (property, _, accept) = meta.live.checks[check];
    accept
        .iter()
        .map(|set| cycle.iter().position(|p| set.contains(&p.tableau)).map(|i| close + i))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| eyre!("checker error: the cycle violating {property} misses an acceptance set"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_walk_shares_a_path_state_among_consecutive_nodes_of_a_view() {
        let pairs = |walk: &[(u32, u32)]| walk.iter().map(|&(state, tableau)| Pair { state, tableau }).collect::<Vec<_>>();
        // two whole turns through three views, the stem ending and the cycle closing in the
        // view the cycle starts in
        let (stem, cycle) = (pairs(&[(4, 0), (5, 1)]), pairs(&[(5, 2), (6, 3), (6, 4), (5, 5)]));
        let turn = |at| [(2, at), (3, at + 1), (4, at + 1), (5, at + 2)];
        let nodes: Vec<_> = [(0, 0), (1, 1)].into_iter().chain(turn(1)).chain(turn(3)).collect();
        assert_eq!(spread(&stem, &cycle, 6), (nodes, 5));
        // a cycle in one view stutters
        let cycle = pairs(&[(5, 2), (5, 3)]);
        assert_eq!(spread(&stem, &cycle, 2), (vec![(0, 0), (1, 1), (2, 1), (3, 1)], 1));
        // a step within a view stays where it is, in the stem too
        let (stem, cycle) = (pairs(&[(0, 0), (0, 1)]), pairs(&[(1, 2), (1, 3), (2, 4)]));
        assert_eq!(spread(&stem, &cycle, 4), (vec![(0, 0), (1, 0), (2, 1), (3, 1), (4, 2)], 3));
        // a walk with no stem starts at the cycle's first state
        let cycle = pairs(&[(1, 0), (2, 1)]);
        assert_eq!(spread(&[], &cycle, 5), (vec![(0, 0), (1, 1), (0, 2), (1, 3)], 4));
    }

    #[test]
    fn single_word_labels_are_distinct_per_destination_and_row() {
        let mut prepared = Prepared::new();
        let steps = Steps { atoms: vec![8, 7, 4, 7, 9, 7, 7, 7], len: 8, ..Steps::default() };
        let layout = EdgeLayout { step: 1, arrived: 0, hash: 0 };
        prepared.push(layout, 2, [2, 1, 1, 2, 2].into_iter().map(Ok), &steps, 0);
        prepared.push(layout, 3, [2].into_iter().map(Ok), &steps, 6);
        assert_eq!(prepared.dst, [1, 1, 2, 2, 2, 2, 3]);
        assert_eq!(&*prepared.eb.range(0, 7).unwrap(), &[4, 7, 7, 9, 8, 7, 7]);
    }

    #[test]
    fn keep_distinct_labels_in_generation_order_before_stutter() {
        let mut prepared = Prepared::new();
        let steps = Steps {
            atoms: vec![0, 0, 0, 9, 4, 1, 4, 2, 4, 1, 4, 1, 4, 1],
            arrived: vec![0, 7, 3, 3, 3, 5, 3],
            hashes: [0, 9, 4, 4, 4, 4, 6].into_iter().flat_map(|v| [8, v]).collect(),
            len: 7,
            ..Steps::default()
        };
        let layout = EdgeLayout { step: 9, arrived: 1, hash: 2 };
        let ids = [2, 2, 2, 2, 2];
        prepared.push(layout, 2, ids.into_iter().map(Ok), &steps, 1);
        assert_eq!(prepared.dst, [2; 5]);
        let labels = prepared.eb.range(0, 45).unwrap();
        assert_eq!(labels.as_chunks::<9>().0.iter().map(|b| (b[0], b[8])).collect::<Vec<_>>(), [(4, 1), (4, 2), (4, 1), (4, 1), (0, 9)]);
        assert_eq!(&*prepared.db.range(0, 5).unwrap(), &[3, 3, 5, 3, 7]);
        assert_eq!(prepared.ch, [8, 4, 8, 4, 8, 4, 8, 6, 8, 9]);
    }

    #[test]
    fn view_replay_keeps_the_first_hash_for_other_destinations() {
        let steps = Steps {
            atoms: vec![1; 5],
            hashes: vec![9, 2, 3, 9, 8],
            len: 5,
            ..Steps::default()
        };
        let mut prepared = Prepared::new();
        let layout = EdgeLayout { step: 1, arrived: 0, hash: 1 };
        for _ in 0..2 {
            prepared.clear();
            prepared.push(layout, 3, [3, 1, 3, 1].into_iter().map(Ok), &steps, 0);
            assert_eq!(prepared.dst, [1, 3, 3]);
            assert_eq!(prepared.ch, [3, 2, 9]);
        }
    }
}
