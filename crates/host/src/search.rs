//! The search every CPU run goes through: parallel inside, one worker outside
//!
//! TLC with one worker finds states in a fixed order: by parent, then by place among that
//! parent's successors. Workers generate and check many parents at once, and each state goes to
//! the lowest place that found it, so no answer depends on how many workers there are or which
//! one was faster. The parallel code reports no failure: it settles the rows before the first
//! that may fail, which [`row`] then decides as one worker would have

mod action;
mod bitmap;
mod claims;
mod direct;
mod evidence;
mod frontier;
mod init;
pub(crate) mod lineage;
mod ordered;
pub(crate) mod pace;
pub(crate) mod pool;
mod recover;
mod revisit;
mod roots;
mod route;
pub(crate) mod row;
mod span;
mod orbits;
mod unreduced;
mod visited;

use std::num::NonZeroUsize;
use std::time::{Duration, Instant};

use color_eyre::eyre::{Result, eyre};
use warpspec_abi::check_order::{CheckMode, InitBatch};
use warpspec_abi::effect::NO_DFID_WORKER;
use warpspec_abi::search_counts::{InitPrefix, WalkStats};
use warpspec_abi::wire::claim::{Dispatch, History, Progress, Request, Search, SearchExit, SimulationExit, WalkEnd};
<<<<<<< HEAD
use warpspec_abi::wire::graph::{GraphDetail, GraphWriter};
use warpspec_abi::wire::{LivenessStats, VisitedIndex};
||||||| 3e86a7b80
use warpspec_abi::wire::{LivenessStats, VisitedIndex};
=======
use warpspec_abi::wire::envelope::WalkFound;
use warpspec_abi::wire::{CheckpointRefusal, KeyWidth, LivenessStats, VisitedIndex};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

pub(crate) use frontier::Discovered;
pub(crate) use route::RouteRefusal;
pub(crate) use row::EncodingOrigin;
pub(crate) use span::Sizes;
pub(crate) use visited::{Numbering, Visited};

use crate::ResolvedStorage;
use crate::check_order::walk;
use crate::generated::{InitEffects, LiveMeta, Spec, claim_refusal as refusal, replays_registers, rt_begin};
use crate::init_order::claim_progress;
use crate::liveness::claim::Recorder;
use evidence::refused;
use orbits::OrbitSteps;
use pool::Pool;
use revisit::{Revisited, Revisits};
use route::Route;
use row::{Rows, numbered};
use visited::{Admitted, IndexStop};

/// What a search discovered, in the order one worker finds it, and what it used
pub(crate) struct Discoveries<P: Spec> {
    /// What random walks leave the interpreter
    pub(crate) walks: walk::Left,
    /// The store the visited keys ended in
    pub(crate) index: Option<VisitedIndex>,
    /// What the liveness pass used, where the search recorded a graph for one
    pub(crate) liveness: Option<LivenessStats>,
    /// The search's checkpoints: those the caller opened, else those of the request's claim
    pub(crate) checkpoint: Option<crate::checkpoint::Session>,
    /// What left the compiled encoding when the search ended with `Stop::Encoding`
    pub(crate) encoding: Option<EncodingOrigin>,
    /// Only a search that reached the expansion pool measured worker participation
    pub(crate) dispatch: Option<Dispatch>,
    /// How long the search took, from its first initial state on
    pub(crate) elapsed: Duration,
    pub(crate) tally: Tally,
    /// The steps taken, where the request asks for the state graph
    pub(crate) graph: Option<GraphWriter>,
    states: Discovered<P>,
}

/// Whether Init's passing pruned states must appear in the claim history
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitEvidence {
    /// Every Init occurrence must be carried in the claim
    Strict,
    /// Passing pruned initial states omitted from the model's tables may be represented as
    /// pruned placeholders, for runners that do not emit a claim history
    AllowOmittedPruned,
}

/// What a breadth-first search counts beside TLC's totals
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Tally {
    /// Distinct initial states
    pub(crate) roots: u64,
    /// Initial states and successors the constraints kept
    pub(crate) kept: u64,
    /// States of the widest level
    pub(crate) widest: u64,
}

impl Tally {
    fn keep(&mut self, more: u64) -> Result<()> {
        self.kept = self.kept.checked_add(more).ok_or_else(|| eyre!("generated count overflow"))?;
        Ok(())
    }
}

/// Which of the model's PROPERTIES a search checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Properties {
    Checked,
    /// None of them, for the safety search of a model that has some
    Skipped,
}

impl Properties {
    fn of<P: Spec>(self) -> &'static LiveMeta {
        static NONE: LiveMeta = LiveMeta {
            on: false,
            state_atoms: 0,
            step_atoms: 0,
            atom_names: &[],
            fair: &[],
            init: &[],
            action: &[],
            checks: &[],
            tableau: None,
            solutions: &[],
            safety_sinks: &[],
        };
        match self {
            Self::Checked => &P::meta().live,
            Self::Skipped => &NONE,
        }
    }
}

impl<P: Spec> Discoveries<P> {
    pub(crate) fn new(storage: &ResolvedStorage) -> Result<Self> {
        Ok(Self {
            states: Discovered::new(storage.state_spill().as_ref())?,
            walks: walk::Left::default(),
            index: None,
            liveness: None,
            checkpoint: None,
            encoding: None,
            dispatch: None,
            elapsed: Duration::ZERO,
            tally: Tally::default(),
            graph: storage.graph.map(|detail| GraphWriter::new(detail, P::words())),
        })
    }

    pub(crate) fn into_words(self) -> Result<Vec<Vec<u64>>> {
        (0..self.states.len()).map(|id| self.states.words(id)).collect()
    }

    fn admit(&mut self, table: &mut Visited, mode: CheckMode, state: P::St) -> Result<Admitted, IndexStop> {
        let admitted = table.admit::<P>(self.states.len() as u64, &state)?;
        match admitted {
            // TLC's random depth-first order picks which state stands for a merged class,
            // so no verdict of this search's own representative is TLC's
            Admitted::Repeat(discovery) if mode == CheckMode::Dfid && P::meta().view => {
                let discovery = numbered(discovery)?;
                if self.states.words(discovery as usize)? != state.as_ref()[..P::words()] {
                    return Err(IndexStop::MergedView);
                }
            }
            Admitted::Repeat(_) => {}
            Admitted::New => self.states.push(&state)?,
        }
        Ok(admitted)
    }
}

/// Runs `request` on the installed model, leaving in `seen` what it discovered. No answer
/// depends on the workers `storage` asks for
pub(crate) fn run<P: Spec>(seen: &mut Discoveries<P>, request: &Request, storage: &ResolvedStorage) -> Result<SearchExit> {
    run_sized(seen, request, storage, Properties::Checked, InitEvidence::Strict, None)
}

/// Times a search alone. A model compiled in this process may compile code only once the search
/// calls for it, as the JIT does for its trace walks, and that time is not the search's
#[derive(Clone, Copy, Debug)]
pub(crate) struct SearchClock {
    began: Instant,
    compiled: fn() -> Duration,
    /// What the model had compiled when the search began
    before: Duration,
}

impl SearchClock {
    pub(crate) fn start<P: Spec>() -> Self {
        Self { began: Instant::now(), compiled: P::compiled_on_demand, before: P::compiled_on_demand() }
    }

    pub(crate) fn elapsed(&self) -> Duration {
        let compiling = (self.compiled)().saturating_sub(self.before);
        self.began.elapsed().saturating_sub(compiling)
    }
}

/// [`run`] checking `properties`, with Init evidence as `evidence` asks and the spans of a
/// parallel search sized as `sizes` says
pub(crate) fn run_sized<P: Spec>(
    seen: &mut Discoveries<P>,
    request: &Request,
    storage: &ResolvedStorage,
    properties: Properties,
    evidence: InitEvidence,
    sizes: Option<Sizes>,
) -> Result<SearchExit> {
    seen.encoding = None;
    seen.walks = walk::Left::default();
    let route = Route::of::<P>(request, storage);
<<<<<<< HEAD
    let steps = request.liveness && (!P::meta().symmetry || OrbitSteps::of::<P>() == OrbitSteps::Made);
||||||| 3e86a7b80
    let direct_liveness = request.liveness && !P::meta().symmetry;
=======
    let revisits = Revisits::of::<P>().filter(|_| request.liveness && matches!(request.search, Search::Bfs));
    let numbers_graph = request.liveness
        && P::meta().temporal_graph() == Ok(warpspec_abi::check_order::TemporalGraph::Direct);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    let numbering =
<<<<<<< HEAD
        if steps || storage.graph == Some(GraphDetail::Edges) || route.is_some_and(Route::lists_rows) { Numbering::Numbered } else { Numbering::KeysAlone };
||||||| 3e86a7b80
        if direct_liveness || route.is_some_and(Route::lists_rows) { Numbering::Numbered } else { Numbering::KeysAlone };
=======
        if numbers_graph || revisits.is_some() || route.is_some_and(Route::lists_rows) { Numbering::Numbered } else { Numbering::KeysAlone };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    let mut table = match Visited::new::<P>(storage, numbering) {
        Ok(table) => table,
        Err(e) => return evidence::internal(e),
    };
<<<<<<< HEAD
    let clock = SearchClock::start::<P>();
    let exit = begin(seen, &mut table, request, storage, properties.of::<P>(), evidence, route, sizes, clock)?;
    seen.elapsed = clock.elapsed();
||||||| 3e86a7b80
    let exit = begin(seen, &mut table, request, storage, properties.of::<P>(), evidence, route, sizes)?;
=======
    let exit = begin(seen, &mut table, request, storage, properties.of::<P>(), evidence, route, sizes, revisits)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    seen.index = Some(table.summary());
    Ok(exit)
}

/// Why random walks of a model that calls TLC's runtime are left to the interpreter
fn unwalked_effects(properties: &LiveMeta) -> Option<&'static str> {
    (properties.checks_temporal() || !properties.init.is_empty() || !properties.action.is_empty())
        .then_some("PROPERTIES on random walks of a model that calls TLC's runtime")
}

#[allow(clippy::too_many_arguments)]
fn begin<P: Spec>(
    seen: &mut Discoveries<P>,
    table: &mut Visited,
    request: &Request,
    storage: &ResolvedStorage,
    checked: &'static LiveMeta,
    evidence: InitEvidence,
    route: Option<Route>,
    sizes: Option<Sizes>,
<<<<<<< HEAD
    clock: SearchClock,
||||||| 3e86a7b80
=======
    mut revisits: Option<Revisits>,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
) -> Result<SearchExit> {
    let mode = request.search.mode();
    let meta = P::meta();
<<<<<<< HEAD
    if seen.checkpoint.is_none() {
        seen.checkpoint = crate::checkpoint::Session::claim::<P>(
            &storage.checkpoint,
            request,
            storage.table == crate::StorageTable::Wide,
        )?;
    }
    let resume = seen.checkpoint.as_mut().and_then(|ck| ck.take_resume(clock));
||||||| 3e86a7b80
    if seen.checkpoint.is_none() {
        seen.checkpoint = crate::checkpoint::Session::claim::<P>(
            &storage.checkpoint,
            request,
            storage.table == crate::StorageTable::Wide,
        )?;
    }
    let resume = seen.checkpoint.as_mut().and_then(|ck| ck.take_resume());
=======
    let keys = if storage.table == crate::StorageTable::Wide { KeyWidth::Bits128 } else { KeyWidth::Bits64 };
    seen.checkpoint = match crate::checkpoint::Session::open::<P>(&storage.checkpoint, request, keys) {
        Ok(session) => session,
        Err(e) => return e.downcast::<CheckpointRefusal>().map(|why| refusal(why.to_string(), Progress::BeforeInit)),
    };
    let resume = seen.checkpoint.as_mut().and_then(|ck| ck.take_resume());
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    // recovery installs the saved arena first. A fresh run seeds here, before Init
    if let Some(why) = meta.intern.and_then(|h| (h.unanswered)()) {
        return Ok(why.into_stop(Progress::BeforeInit));
    }
    if request.liveness != checked.checks_temporal() {
        return Err(eyre!("the request and the model disagree about temporal checks"));
    }
    if checked.on
        && let Some(why) = unchecked_properties::<P>(request)
    {
        return Ok(refusal(why, Progress::BeforeInit));
    }
<<<<<<< HEAD
    let (mut live, orbits) = if request.liveness {
        use warpspec_abi::check_order::{CycleSearch, TemporalGraph};
        match TemporalGraph::select(CycleSearch::Run, meta.symmetry, meta.view) {
            Err(why) => return refused(crate::HostStop::unsupported(why).into()),
            Ok(TemporalGraph::Direct) => match storage.live_spill().and_then(|s| Recorder::<P>::new(&s)) {
                Ok(recorder) => (Some(recorder), None),
||||||| 3e86a7b80
    let (mut live, full_states) = if request.liveness {
        use warpspec_abi::check_order::TemporalGraph;
        match TemporalGraph::select(meta.symmetry, meta.view) {
            Err(why) => return refused(crate::HostStop::unsupported(why).into()),
            Ok(TemporalGraph::Direct) => match storage.live_spill().and_then(|s| Recorder::<P>::new(&s)) {
                Ok(recorder) => (Some(recorder), false),
=======
    if request.liveness && meta.runtime.is_some_and(|rt| rt.recovery.is_none()) {
        return Ok(refusal("temporal PROPERTIES of a model that does not say what its actions print", Progress::BeforeInit));
    }
    let walks = match &request.search {
        Search::Simulate(w) | Search::Generate(w) => Some(w),
        Search::Bfs | Search::Dfid { .. } | Search::Continue => None,
    };
    let (mut live, full_states) = if request.liveness && walks.is_none() {
        use warpspec_abi::check_order::TemporalGraph;
        match meta.temporal_graph() {
            Err(why) => return refused(crate::HostStop::unsupported(why.to_string()).into()),
            Ok(TemporalGraph::Direct) => match Recorder::<P>::new(storage.live_spill()) {
                Ok(recorder) => (Some(recorder), false),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                Err(e) => return refused(e),
            },
            Ok(TemporalGraph::FullStates) => (None, Some(OrbitSteps::of::<P>())),
        }
    } else {
        (None, None)
    };
    let batch = mode.init_batch() == InitBatch::Whole;
    if let Some(w) = walks
        && (meta.init_error.is_some() || (P::init().is_empty() && meta.init_generated > 0))
    {
        return Ok(walk::hand_over_init::<P>(w, WalkFound::Undecided, &mut seen.walks));
    }
    if batch && meta.init_error.is_some() {
        return Ok(refusal("incomplete Init batch", Progress::Unavailable));
    }
    let max_set_size = match request.search {
        Search::Dfid { max_set_size, .. } => Some(max_set_size.get()),
        Search::Bfs | Search::Continue | Search::Simulate(_) | Search::Generate(_) => None,
    };
    if max_set_size.is_some_and(|most| meta.init_generated > most) {
        return Ok(refusal("depth-first initial states exceed max-set-size", Progress::Unavailable));
    }
    let init_effects = if mode == CheckMode::Dfid {
        InitEffects::BeforeWorker
    } else if batch {
        InitEffects::InitFirst
    } else {
        InitEffects::InOrder
    };
    rt_begin::<P>(1, init_effects)?;
    if let Some(ck) = &mut seen.checkpoint
        && replays_registers::<P>()
    {
        if resume.is_some() {
            return refused(crate::HostStop::unsupported(crate::checkpoint::REGISTERS).into());
        }
        ck.loses_registers();
    }
    let mut rows = Rows {
        mode,
        deadlock: request.deadlock,
        properties: checked,
<<<<<<< HEAD
        liveness: live.is_some() || orbits == Some(OrbitSteps::Made),
||||||| 3e86a7b80
        liveness: live.is_some(),
=======
        liveness: live.is_some() || revisits.is_some(),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        max_set_size,
        listed: route.is_some_and(Route::lists_rows),
        events: Vec::new(),
        bits: vec![0; checked.state_atoms.max(checked.step_atoms).div_ceil(64).max(1)],
        log: row::RowLog::default(),
    };
    let mut roots = roots::Occurrences::default();
    let mut lineage = lineage::Lineage::new(storage.lineage_spill().as_ref())?;
    let init_target = init::Target { seen, table, lineage: &mut lineage, roots: &mut roots };
<<<<<<< HEAD
    if let Some(exit) = init::admit(init_target, request, evidence, &mut rows, live.as_mut(), orbits)? {
||||||| 3e86a7b80
    if let Some(exit) = init::admit(init_target, request, evidence, &mut rows, live.as_mut())? {
=======
    let stopped = init::admit(init_target, request, evidence, &mut rows, live.as_mut())?;
    if meta.runtime.is_some() && crate::rt::start_worker() {
        return refused(crate::HostStop::unsupported(format!("DFID Init replay: {NO_DFID_WORKER}")).into());
    }
    if let Some(exit) = stopped {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        return Ok(exit);
    }
    if meta.runtime.is_some() {
        crate::rt::start_rest();
        crate::rt::started();
    }
    if let Some(recorder) = &mut live {
        recorder.start()?;
    }
    if let Some(revisits) = &mut revisits {
        for (id, state) in (0..).zip(seen.states.range(0..seen.states.len())) {
            if let Revisited::Refused(why) = revisits.add_init::<P>(table, id, &state?)? {
                return Ok(refusal(why, Progress::Unavailable));
            }
        }
    }
<<<<<<< HEAD
    if let Search::Simulate(w) | Search::Generate(w) = &request.search
        && meta.runtime.is_none()
        && checked.action.is_empty()
        && meta.init_error.is_none()
        && meta.init_generated == (P::init().len() + P::unkeyed_init().len()) as u64
    {
        if P::init().is_empty() {
            return Ok(refusal("random walks from an entirely pruned Init", Progress::Unavailable));
        }
        return walk::search::<P>(w, mode, request.deadlock, &mut seen.walk_fault);
||||||| 3e86a7b80
    if let Search::Simulate(w) | Search::Generate(w) = &request.search
        && meta.runtime.is_none()
        && checked.action.is_empty()
        && meta.init_error.is_none()
        && meta.init_generated == P::init().len() as u64
    {
        return walk::search::<P>(w, mode, request.deadlock, &mut seen.walk_fault);
=======
    if let Some(w) = walks {
        if meta.init_generated == 0 {
            let stats = WalkStats { initial: 0, generated: 0, completed_walks: 0, max_depth_reached: 0, total_depth: 0 };
            return Ok(SearchExit::Simulate(SimulationExit { stats, end: WalkEnd::EmptyInit }));
        }
        if meta.runtime.is_some()
            && let Some(why) = unwalked_effects(checked)
        {
            return Ok(refusal(why, Progress::Unavailable));
        }
        let temporal = request.liveness.then(|| storage.live_spill());
        let checks = walk::Checks { mode, deadlock: request.deadlock, properties: checked, temporal };
        return walk::search::<P>(w, checks, &mut seen.walks);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }
    let progress = claim_progress::<P>(mode, roots.len(), seen.states.len());
    let Some(route) = route.filter(|_| meta.init_error.is_none() && meta.init_generated == roots.len()) else {
        return Ok(refusal("missing search evidence after Init", progress));
    };
    seen.tally = Tally { roots: seen.states.len() as u64, kept: roots.kept(), widest: seen.states.len() as u64 };
    let prefix = InitPrefix { emitted: meta.init_generated, inserted: seen.states.len() as u64 };
    // check the finished prefix only after any earlier failure has won. Continued
    // history replay starts at depth one even for zero emissions
    if let (CheckMode::Continue, InitPrefix { emitted: 0, .. }) = (mode, prefix) {
        return Ok(refusal("continued replay of an empty Init", Progress::BeforeInit));
    }
    if let Some(graph) = &mut seen.graph {
        for root in seen.states.range(0..seen.states.len()) {
            graph.root(&root?.as_ref()[..P::words()]);
        }
    }
    // only a claim that lists its rows lists the roots before them
    let history = History { roots: if route.lists_rows() { roots.into_candidates::<P>()? } else { vec![] }, rows: vec![] };
    let workers = match route {
        Route::Parallel | Route::Ordered { ahead: true } => storage.workers.unwrap_or(NonZeroUsize::MIN),
        Route::Ordered { ahead: false } => NonZeroUsize::MIN,
    };
    std::thread::scope(|scope| {
        let mut pool = Pool::start(scope, workers);
<<<<<<< HEAD
        let search = ordered::Search { seen, table, request, storage, rows, live, orbits, history, lineage, prefix };
||||||| 3e86a7b80
        let search = ordered::Search { seen, table, request, storage, rows, live, full_states, history, lineage, prefix };
=======
        let search = ordered::Search { seen, table, request, storage, rows, live, revisits, full_states, history, lineage, prefix };
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let result = search.run(&mut pool, route, resume, sizes);
        seen.dispatch = Some(pool.dispatch);
        result
    })
}

/// Why this search cannot check the model's PROPERTIES
fn unchecked_properties<P: Spec>(request: &Request) -> Option<&'static str> {
    match request.search {
        Search::Continue => Some("PROPERTIES under --continue"),
        Search::Dfid { .. } if request.liveness => Some("temporal PROPERTIES under --dfid"),
        Search::Simulate(_) | Search::Generate(_) if request.liveness && P::meta().view => Some("temporal PROPERTIES of random walks under VIEW"),
        Search::Bfs | Search::Dfid { .. } | Search::Simulate(_) | Search::Generate(_) => None,
    }
}

#[cfg(test)]
pub(crate) mod test_support;
#[cfg(all(test, warpspec_repo_models))]
mod tests;
