//! A CPU attempt owns its live interpreter until an engine commits to an answer.
use super::policy::{
    AfterDecline, Policy, claim_decline, initial_only, interpret, interpret_only, lower_decline,
    name_symmetry, take_over,
};
use super::warm::keep::{Candidate, Cold, Searched as Kept};
use super::widen::{Compiled, MadeFor, Outgrown, Widening};
use super::{
    CPU_REQUEST, CacheKey, ClaimRequest, ClaimStop, DispatchPlan, Engine, Engines, ExecModel,
    InvariantOverflow, REPLAYS_REGISTERS, Ran, Run, Source, TraceWalks, TrapStage, before_decode,
    invariant_overflow, prepare, prepare_cached_jit, replays_registers, run, startup_registers,
    stats_at, stats_so_far, tier0,
};
use crate::cache::{WarmLookup, key::Key};
use crate::{
    report,
    request::Cpu,
    runner::{
        dfid,
        storage::{Storage, Table as Keys},
    },
};
use interp::{BoundInput, CompilerInput, StartupSnapshot};
use report::{Decline, Fallback, FallbackKind, Route};
use std::{sync::Arc, time::Instant};
use warpspec_abi::wire::claim::{BfsExit, ExitClaim, SearchExit};
use warpspec_abi::wire::graph::GraphDetail;
use warpspec_gen::pipeline::{
    CompileOptions, DeclineReason,
    control::{ControlledError, Halt},
};
use warpspec_host::{HostExit, Registers, SeenStates};
use warpspec_interp::{
    self as interp, CompiledSeenStates, DumpedSets, GraphWritten, LiveEffects, NodeLabels,
    PackedModel, ReadyRun, Stop,
};

type Outcome = Result<report::Completion, Stop>;

/// What came of one compiled search
enum Searched<'a, 'run> {
    /// The check's result
    Done(report::Completion),
    /// A value outgrew its layout, and this model of a wider one searches from the start
    Again(Box<Again<'a, 'run>>),
}

struct Again<'a, 'run> {
    attempt: Attempt<'a, 'run>,
    compiled: Compiled<'a>,
}

type Launched<'a, 'run> = Result<Searched<'a, 'run>, Stop>;

struct Attempt<'a, 'run> {
    ready: ReadyRun<'run, LiveEffects>,
    plan: &'a DispatchPlan<'a>,
    policy: Policy,
    layout: Widening,
    engines: Engines<'a>,
    output: &'a mut report::Output,
}

struct Search<'run, 's> {
    bound: BoundInput<'run, 's>,
    input: &'s CompilerInput<'s>,
    request: ClaimRequest,
    warm_code_key: Option<Key>,
    model: ExecModel,
    traces: TraceWalks,
    storage: Storage,
}

pub(super) fn execute<'a>(
    ready: ReadyRun<'_, LiveEffects>,
    cpu: Cpu,
    plan: &'a DispatchPlan<'a>,
    opts: CompileOptions,
    engines: Engines<'a>,
    output: &'a mut report::Output,
) -> Outcome {
    let Some(policy) = Policy::of(cpu, plan.interpreter(), engines.tier0.is_comparing()) else {
        output.record_fallback(FallbackKind::Routed(Route::Interpreter));
        return interpret_only(ready, plan.interpreter(), output);
    };

    let fixed = (plan.options.storage.checkpoint.active())
        .then_some("a checkpoint keeps the layout its states are saved in");
    Attempt {
        layout: Widening::new(opts, fixed),
        ready,
        plan,
        policy,
        engines,
        output,
    }
    .select()
}

impl<'a, 'run> Attempt<'a, 'run> {
    fn engine(&self) -> Engine {
        self.policy.engine()
    }

    fn decline(self, cause: Fallback) -> Outcome {
        self.policy
            .decline(self.ready, cause, self.engines.tier0, self.output)
    }

    fn select(self) -> Outcome {
        if self.ready.continue_needs_interpreter() {
            return self.decline(Fallback::new(
                FallbackKind::Routed(Route::Continue),
                "continued checks with properties or runtime effects require the interpreter"
                    .into(),
            ));
        }
        // the interpreter labels each node as its search finds the state. A compiled search gives
        // its states once it ended, with no more of it for the ALIAS to read, and each set of one
        // without the notation TLC may print it in
        let labels = match (self.ready.node_labels(), self.policy.may_interpret()) {
            (NodeLabels::Variables, _) | (NodeLabels::OfState, None) => None,
            (NodeLabels::OfState, Some(_)) => {
                Some("TLC labels each node of a DOT state graph with the value of the cfg's ALIAS")
            }
            (NodeLabels::OfSearch, _) => Some(
                "the cfg's ALIAS labels each node of a DOT state graph, and prints, writes or \
                 reads more of the running search than its state",
            ),
        };
        if let Some(why) = labels {
            return self.decline(Fallback::new(
                FallbackKind::Routed(Route::Graph),
                why.into(),
            ));
        }
        let tlc = self.output.tlc.is_some()
            && self.plan.options.depth.is_none()
            && self.ready.needs_tlc_runtime();
        let snap = match self.ready.snapshot() {
            Ok(s) => s.clone(),
            Err(e) => {
                let why = Fallback::startup(e);
                return self.decline(why);
            }
        };
        if tlc {
            return self.decline(Fallback::new(FallbackKind::Routed(Route::TlcRuntime),
                "TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter".into()));
        }
        match snap.compiler_input(CPU_REQUEST) {
            Ok(input) => self.generate(&snap, &input),
            Err(e) => self.decline(Fallback::startup(&e)),
        }
    }

    fn generate(mut self, snap: &Arc<StartupSnapshot>, input: &CompilerInput<'_>) -> Outcome {
        let engine = self.engine();
        let opts = self.layout.options();
        let compilation = engine.compilation(opts);
        let cache_key = match std::mem::replace(&mut self.engines.cpu_key, CacheKey::Uncomputed) {
            CacheKey::Computed(key) => key,
            CacheKey::Uncomputed => engine.input_key(self.engines.cache, &self.ready, input, opts),
        };
        let tier0 = &mut *self.engines.tier0;
        let output = &mut *self.output;
        match engine.warm(cache_key.as_ref(), input, opts) {
            WarmLookup::Hit(warm) => {
                tier0.give_up_for_warm_cache();
                output.generated_cached(&warm.model);
                let source = Source::Cached(warm);
                return self.search(snap, input, Compiled { cache_key, source });
            }
            WarmLookup::Miss
                if matches!(engine, Engine::Jit)
                    && tier0.is_running()
                    && cache_key
                        .as_ref()
                        .is_some_and(|key| key.has_cached_image(opts)) =>
            {
                tier0.give_up_for_warm_cache()
            }
            WarmLookup::Miss | WarmLookup::BudgetExceeded => {}
        }
        #[cfg(test)]
        let compile_counter = super::test_support::current_counter();
        let mut generating = Instant::now();
        let watch = tier0::CompileWatch::new(tier0, output);
        #[cfg(test)]
        super::test_support::record(&compile_counter);
        let mut compiled = compilation.compile_under(input, &watch);
        if let Some(settled) = watch.into_settled() {
            return settled;
        }
        if matches!(compiled, Err(ControlledError::Halted(Halt::Deadline))) {
            match tier0.wait_after_deadline(output) {
                tier0::DeadlineOutcome::Settled(settled) => return *settled,
                tier0::DeadlineOutcome::FallbackToInterp(may) => {
                    let why = Fallback::compile_deadline();
                    return interpret(self.ready, may, Some(why), output);
                }
                tier0::DeadlineOutcome::RetryCompiled => {
                    generating = Instant::now();
                    #[cfg(test)]
                    super::test_support::record(&compile_counter);
                    compiled = compilation.compile(input).map_err(ControlledError::Lower);
                }
            }
        }
        let package = match compiled {
            Ok(p) => p,
            Err(ControlledError::Halted(Halt::Answered)) => {
                return Err(Stop::Fault(
                    "compilation halted as answered without a tier-0 answer".into(),
                ));
            }
            Err(ControlledError::Halted(Halt::Deadline)) => {
                return Err(Stop::Fault(
                    "compilation halted on a deadline after deadline handling".into(),
                ));
            }
            Err(ControlledError::Lower(error)) => return self.declined(&lower_decline(error)?),
        };
        output.generated(&package, generating.elapsed());
        if package.lir().is_none() {
            return Err(Stop::Fault("probe in verdict search".into()));
        }
        let source = Source::Generated(Box::new(package));
        self.search(snap, input, Compiled { cache_key, source })
    }

    /// Searches with `compiled`, then with each wider layout its values need. A search given up
    /// is dropped with all it holds before the next one starts
    fn search(
        self,
        snap: &Arc<StartupSnapshot>,
        input: &CompilerInput<'_>,
        compiled: Compiled<'a>,
    ) -> Outcome {
        let mut next = Again {
            attempt: self,
            compiled,
        };
        loop {
            match next.attempt.launch(snap, input, next.compiled)? {
                Searched::Done(completion) => return Ok(completion),
                Searched::Again(again) => next = *again,
            }
        }
    }

    /// The model of a wider layout for the value that `outgrown` the one of `model`, none where
    /// the stop stands
    fn wider(
        &mut self,
        outgrown: Outgrown,
        model: &ExecModel,
        input: &CompilerInput<'_>,
    ) -> Result<Option<Compiled<'a>>, Stop> {
        let made_for = MadeFor {
            engine: self.engine(),
            cache: self.engines.cache,
            ready: &self.ready,
            input,
        };
        self.layout
            .search_again(outgrown, model, &made_for, self.output)
    }

    fn declined(self, reason: &DeclineReason) -> Outcome {
        let Self {
            ready,
            policy,
            engines: Engines { tier0, .. },
            output,
            ..
        } = self;
        output.record_decline(reason);
        match policy.after_decline(reason, ready.checks_initial_registers()) {
            AfterDecline::FallBack(may, Some(fallback)) => {
                take_over(ready, may, fallback, tier0, output)
            }
            AfterDecline::FallBack(may, None) => {
                tier0.give_up();
                interpret(ready, may, None, output)
            }
            AfterDecline::CheckInitialOnly { why } => initial_only(ready, why, output),
            AfterDecline::Stop(stop) => stop,
        }
    }

    fn runner_stop(self, stop: Run) -> Outcome {
        match stop {
            Run::Declined(why) => self.decline(Fallback::runner(why)),
            Run::Failed(why) => Err(Stop::Fault(why)),
            Run::NoCargo => Ok(report::Completion::NoCargo),
        }
    }

    fn launch(
        self,
        snap: &Arc<StartupSnapshot>,
        input: &CompilerInput<'_>,
        Compiled { cache_key, source }: Compiled<'a>,
    ) -> Launched<'a, 'run> {
        let engine = self.engine();
        if source.has_view() && self.ready.prove_unused::<interp::SeenStates>().is_none() {
            let why = Fallback::new(
                FallbackKind::Declined(Decline::ViewMembership),
                "a finalizer that queries VIEW membership".into(),
            );
            return self.decline(why).map(Searched::Done);
        }
        let bound = self
            .ready
            .bind_input(input)
            .ok_or_else(|| Stop::Fault("the compiler input is not this run's".into()))?;
        let request = self.ready.packed_request(&bound, source.model())?;
        let options = self.plan.options;
        let request = match options.depth {
            Some(depth) => dfid::request(request, depth, self.ready.max_set_size())
                .map_err(|e| Stop::Unsupported(e.to_string()))?,
            None => request,
        };
        let warm_code_key = engine.image(cache_key.as_ref());
        let mut storage = options.storage.clone();
        if !matches!(storage.table, Keys::Compact(_)) && !self.ready.bounded_by_slots() {
            storage.slots = None;
        }
        if storage.graph.is_some() && self.ready.counts_revisits() {
            storage.graph = Some(GraphDetail::Edges);
        }
        let tier0 = &mut *self.engines.tier0;
        let output = &mut *self.output;
        let cache = self.engines.cache;
        let (model, ran) = match source {
            Source::Cached(warm) => {
                let prepared = prepare_cached_jit(
                    &warm.model,
                    warm.artifact,
                    warm.code,
                    &request,
                    snap,
                    engine.compilation(self.layout.options()),
                );
                let prepared = match prepared {
                    Ok(p) => p,
                    Err(e) => return self.runner_stop(e).map(Searched::Done),
                };
                if let Some(settled) = tier0.before_search(output) {
                    return settled.map(Searched::Done);
                }
                (
                    ExecModel::Cached(Box::new(warm.model)),
                    run(prepared, &storage, cache, None, output),
                )
            }
            Source::Generated(package) => {
                let keyed = cache_key.and_then(|key| key.bind(input, &package));
                let warm = match engine {
                    Engine::Jit => keyed.as_ref().and_then(crate::cache::Keyed::cached),
                    Engine::Rustc => None,
                };
                if warm.is_some() {
                    tier0.give_up_for_warm_cache();
                } else if let Some(settled) = tier0.cold(output) {
                    return settled.map(Searched::Done);
                }
                let prepared = match prepare(
                    engine,
                    &package,
                    &request,
                    warm,
                    keyed.as_ref(),
                    TraceWalks::OnDemand,
                    output,
                ) {
                    Ok(p) => p,
                    Err(e) => return self.runner_stop(e).map(Searched::Done),
                };
                if let Some(settled) = tier0.before_search(output) {
                    return settled.map(Searched::Done);
                }
                let ran = run(prepared, &storage, cache, keyed.as_ref(), output);
                drop(keyed);
                (ExecModel::Compiled(package), ran)
            }
        };
        let Ran { exit, traces } = match ran {
            Ok(ran) => ran,
            Err(e) => return self.runner_stop(e).map(Searched::Done),
        };
        self.accept(
            Search {
                bound,
                input,
                request,
                warm_code_key,
                model,
                traces,
                storage,
            },
            exit,
        )
    }

    fn accept(mut self, mut search: Search<'run, '_>, mut exit: HostExit) -> Launched<'a, 'run> {
        if let SearchExit::Bfs(BfsExit::Paused(at)) = exit.claim().outcome() {
            return match exit.checkpoint() {
                Some(saved) if self.plan.options.storage.checkpoint.active() => Ok(Searched::Done(
                    report::Completion::Paused(Box::new(report::Paused {
                        totals: stats_so_far(at, saved, exit.claim().dispatch()),
                        saved: saved.clone(),
                    })),
                )),
                Some(_) | None => Err(Stop::Fault("missing checkpoint evidence".into())),
            };
        }
        let arena = exit.take_arena();
        let claim = exit.claim();
        if let SearchExit::Stopped(stop) = claim.outcome() {
            if let Some(outgrown) = Outgrown::of(&stop.reason)
                && let Some(compiled) = self.wider(outgrown, &search.model, search.input)?
            {
                let attempt = self;
                return Ok(Searched::Again(Box::new(Again { attempt, compiled })));
            }
            return (self.stopped(search, claim, &stop.reason, arena.as_deref()))
                .map(Searched::Done);
        }
        search
            .model
            .install_arena(arena.as_deref())
            .map_err(Stop::Fault)?;
        if let Some(overflow) = invariant_overflow(claim, &search.model)? {
            if let Some(outgrown) = Outgrown::in_invariant(overflow.reason)
                && let Some(compiled) = self.wider(outgrown, &search.model, search.input)?
            {
                let attempt = self;
                return Ok(Searched::Again(Box::new(Again { attempt, compiled })));
            }
            return (self.overflow(search, claim, overflow, arena.as_deref())).map(Searched::Done);
        }
        self.verify(search, exit).map(Searched::Done)
    }

    fn stopped(
        self,
        mut search: Search<'run, '_>,
        claim: &ExitClaim,
        reason: &ClaimStop,
        arena: Option<&[u8]>,
    ) -> Outcome {
        if let ClaimStop::Fork { path } = reason {
            if !search.model.matches_slots(claim) {
                return Err(Stop::Fault("invalid fork path slots".into()));
            }
            search.model.install_arena(arena).map_err(Stop::Fault)?;
            if self.policy.may_interpret().is_none() {
                self.output
                    .record_fallback(FallbackKind::Encoding(Some(TrapStage::Next)));
                return match &search.model {
                    ExecModel::Compiled(p) => {
                        report::fork_overflow(p.layout(), &|id| p.resolve_handle(id), path)
                    }
                    ExecModel::Cached(c) => {
                        report::fork_overflow(&c.layout, &|id| c.resolve_handle(id), path)
                    }
                };
            }
        }
        let reason = claim_decline(self.engine(), reason, &search.storage, self.output)?;
        let reason = name_symmetry(&self.ready, reason);
        self.decline(reason)
    }

    fn overflow(
        self,
        search: Search<'run, '_>,
        claim: &ExitClaim,
        overflow: InvariantOverflow<'_>,
        arena: Option<&[u8]>,
    ) -> Outcome {
        let InvariantOverflow {
            which,
            reason,
            path,
        } = overflow;
        let kind = FallbackKind::encoding(reason, Some(TrapStage::Invariant));
        self.output.record_fallback(kind);
        if self.policy.may_interpret().is_some() {
            let message = match reason {
                Some(trap) => format!(
                    "Encoding overflow evaluating invariant {} ({trap})",
                    which.name.as_str()
                ),
                None => "invariant encoding overflow".into(),
            };
            let why = Fallback::new(kind, message);
            return self.decline(why);
        }
        if matches!(claim.outcome(), SearchExit::Dfid(_)) {
            let message = match reason {
                Some(trap) => format!(
                    "Encoding overflow evaluating invariant {} ({trap})",
                    which.name.as_str()
                ),
                None => format!(
                    "Encoding overflow evaluating invariant {}",
                    which.name.as_str()
                ),
            };
            return Ok(report::Completion::RunnerEncoding { message, reason });
        }
        let package = match search.model {
            ExecModel::Compiled(package) => package,
            ExecModel::Cached(_) => {
                #[cfg(test)]
                super::test_support::record(&super::test_support::current_counter());
                let mut package = self
                    .engine()
                    .compilation(self.layout.options())
                    .compile(search.input)
                    .map_err(|e| Stop::Fault(format!("compile model for overflow trace: {e:?}")))?;
                package.install_arena(arena).map_err(Stop::Fault)?;
                Box::new(package)
            }
        };
        report::overflow(&package, which, reason, path, stats_at(claim)?)
    }

    fn verify(self, search: Search<'run, '_>, mut exit: HostExit) -> Outcome {
        let graph = exit.take_graph();
        let engine = self.engine();
        let ready = &self.ready;
        let input = search.input;
        let exec_model = &search.model;
        let evidence = report::SearchEvidence {
            handles: exec_model.uses_intern(),
            index: exit.index(),
            liveness: exit.liveness().cloned(),
            checkpoint: exit.checkpoint().cloned(),
        };
        let (claim, registers, seen_states) = exit.into_parts();
        if let Some((_, why)) = before_decode(ready, exec_model, self.policy.may_interpret()) {
            return self.decline(why);
        }
        let registers = match registers {
            Registers::Unchanged {} => match startup_registers(ready, input) {
                Ok(registers) => registers,
                Err(why) => {
                    return self.decline(Fallback::new(FallbackKind::Unsupported, why.into()));
                }
            },
            other => {
                return Err(Stop::Fault(format!(
                    "the {} runner changed registers it may not: {other:?}",
                    engine.name()
                )));
            }
        };
        let tree = &input.startup.tree;
        let seen = match (ready.prove_unused(), seen_states) {
            (Some(proof), _) => CompiledSeenStates::Unused(proof),
            (None, SeenStates::Recorded { states }) => CompiledSeenStates::Supplied(
                states
                    .iter()
                    .map(|s| exec_model.decode(tree, s))
                    .collect::<Result<_, _>>()
                    .map_err(|e| Stop::Fault(format!("decode the seen states: {e}")))?,
            ),
            (None, other) => {
                return Err(Stop::Fault(format!(
                    "the {} runner kept no seen states: {other:?}",
                    engine.name()
                )));
            }
        };
        // a pass supplies totals directly. verification of a witness repeats Init
        // with effects deferred, so it cannot read even a register fixed at startup.
        // bind first so malformed claims never turn into interpreter retries
        let needs_registers = replays_registers(exec_model.init_replay(), claim.outcome());
        let cold = Cold {
            ready,
            input,
            request: &search.request,
            model: exec_model,
            image: search.warm_code_key.as_ref(),
            searched: Kept::Bfs {
                plan: self.plan.options,
                traces: search.traces,
            },
        };
        // a warm run answers for the options asked for, and could not say that the check widened
        let warm = (!self.layout.has_widened())
            .then(|| Candidate::of(&cold, &claim, self.output))
            .flatten();
        let mut bound =
            ready.bind_packed_claim(&search.bound, exec_model, claim, registers, seen)?;
        if needs_registers {
            return self.decline(Fallback::new(
                FallbackKind::Unsupported,
                REPLAYS_REGISTERS.into(),
            ));
        }
        if let Some(log) = &graph {
            // the interpreter shows a set as TLC does, where a packed state lists its members
            let sets = match self.policy.may_interpret() {
                Some(_) => DumpedSets::AsTlc,
                None => DumpedSets::Listed,
            };
            match ready.record_graph(&search.bound, exec_model, &mut bound, log, sets)? {
                GraphWritten::Yes => {}
                GraphWritten::SetNotation => {
                    return self.decline(Fallback::new(
                        FallbackKind::Routed(Route::Graph),
                        "the state graph has a set TLC may print as `1..3`, `SUBSET S` or `Permutations(S)`, whose notation a compiled search does not keep".into(),
                    ));
                }
            }
        }
        let (run, verified) = self.ready.accept_claim(bound)?;
        let finished = run.finish(verified)?;
        if let (Some(warm), Some(store)) = (warm, self.engines.cache) {
            warm.keep(
                &finished,
                self.engines.effects,
                store,
                self.layout.options(),
            );
        }
        Ok(report::Completion::searched(finished, evidence))
    }
}
