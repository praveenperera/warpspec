//! A CPU attempt owns its live interpreter until an engine commits to an answer.
<<<<<<< HEAD
||||||| 3e86a7b80
use super::plan::tlc_flag;
=======
use super::effects::{proposed, searched};
use super::plan::tlc_flag;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use super::policy::{
    AfterDecline, Policy, claim_decline, initial_only, interpret, interpret_only, lower_decline,
    name_symmetry, take_over,
};
use super::warm::keep::{Candidate, Cold, Searched};
use super::{
<<<<<<< HEAD
    CPU_REQUEST, CacheKey, ClaimRequest, ClaimStop, DispatchPlan, Engine, Engines, ExecModel,
    InvariantOverflow, Ran, Run, Source, TraceWalks, TrapStage, before_decode, invariant_overflow,
    prepare, prepare_cached_jit, run, stats_at, stats_so_far, tier0,
||||||| 3e86a7b80
    CPU_REQUEST, CacheKey, ClaimRequest, ClaimStop, DispatchPlan, Engine, Engines, ExecModel,
    InvariantOverflow, Ran, Run, Source, TraceWalks, TrapStage, before_decode, invariant_overflow,
    prepare, prepare_cached_jit, run, stats_at, tier0,
=======
    CPU_REQUEST, CacheKey, ClaimRequest, ClaimStop, DispatchPlan, Engines, ExecModel,
    InvariantOverflow, Prepared, Ran, Run, Source, TraceWalks, TrapStage, before_decode, cpu_plan,
    invariant_overflow, prepare_cached_jit, stats_at, tier0,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
};
use crate::cache::{InputKey, WarmLookup, key::Key};
<<<<<<< HEAD
use crate::{
    report,
    request::Cpu,
    runner::{
        dfid,
        storage::{Storage, Table as Keys},
    },
};
||||||| 3e86a7b80
use crate::{
    report,
    request::Cpu,
    runner::{dfid, storage::Table as Keys},
};
=======
use crate::{engine, report, request::Cpu, runner::dfid};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use interp::{BoundInput, CompilerInput, StartupSnapshot};
use report::{Decline, Fallback, FallbackKind, Route};
use std::{sync::Arc, time::Instant};
<<<<<<< HEAD
use warpspec_abi::wire::claim::{BfsExit, DfidExit, ExitClaim, SearchExit};
use warpspec_abi::wire::graph::GraphDetail;
||||||| 3e86a7b80
use warpspec_abi::wire::claim::{BfsExit, DfidExit, ExitClaim, SearchExit};
=======
use warpspec_abi::CapacityKind;
use warpspec_abi::wire::claim::{BfsExit, ExitClaim, SearchExit};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_gen::pipeline::{
    CompileOptions, DeclineReason,
    control::{ControlledError, Halt},
};
use warpspec_host::{HostExit, SeenStates};
use warpspec_interp::{
<<<<<<< HEAD
    self as interp, CompiledRegisters, CompiledSeenStates, DumpedSets, GraphWritten, LiveEffects,
    NodeLabels, PackedModel, ReadyRun, Stop,
||||||| 3e86a7b80
    self as interp, CompiledRegisters, CompiledSeenStates, LiveEffects, PackedModel, ReadyRun, Stop,
=======
    self as interp, CompiledSeenStates, LiveEffects, PackedModel, ReadyRun, Stop,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
};

type Outcome = Result<report::Completion, Stop>;

struct Attempt<'a, 'run> {
    ready: ReadyRun<'run, LiveEffects>,
    plan: &'a DispatchPlan<'a>,
    policy: Policy,
    opts: CompileOptions,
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

    Attempt {
        ready,
        plan,
        policy,
        opts,
        engines,
        output,
    }
    .select()
}

impl<'a, 'run> Attempt<'a, 'run> {
    fn decline(self, cause: Fallback) -> Outcome {
        self.policy
            .decline(self.ready, cause, self.engines.tier0, self.output)
    }

    fn select(self) -> Outcome {
        if self.ready.continue_needs_interpreter() {
            return self.decline(Fallback::new(
                FallbackKind::Routed(Route::Continue),
                "continued checks with properties, host reads, random draws or an ALIAS that writes registers require the interpreter"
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
            && self.ready.transcript_needs_interpreter();
        let snap = match self.ready.snapshot() {
            Ok(s) => s.clone(),
            Err(e) => {
                let why = Fallback::startup(e);
                return self.decline(why);
            }
        };
        if tlc {
            return self.decline(Fallback::new(FallbackKind::Routed(Route::TlcRuntime),
                "TLC's output for temporal properties, host reads and random draws requires the interpreter".into()));
        }
        match snap.compiler_input(CPU_REQUEST) {
            Ok(input) => self.generate(&snap, &input),
            Err(e) => self.decline(Fallback::startup(&e)),
        }
    }

    fn generate(mut self, snap: &Arc<StartupSnapshot>, input: &CompilerInput<'_>) -> Outcome {
        let opts = self.opts;
        let compilation = cpu_plan(opts);
        let cache_key = match std::mem::replace(&mut self.engines.cpu_key, CacheKey::Uncomputed) {
            CacheKey::Computed(key) => key,
            CacheKey::Uncomputed => engine::input_key(self.engines.cache, &self.ready, input, opts),
        };
        let tier0 = &mut *self.engines.tier0;
        let output = &mut *self.output;
        let warm = cache_key
            .as_ref()
            .map_or(WarmLookup::Miss, |key| key.warm_jit(input, opts));
        match warm {
            WarmLookup::Hit(warm) => {
                tier0.give_up_for_warm_cache();
                output.generated_cached(&warm.model);
                return self.launch(snap, input, cache_key, Source::Cached(warm));
            }
            WarmLookup::Miss
                if tier0.is_running()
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
        self.launch(snap, input, cache_key, Source::Generated(Box::new(package)))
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
        }
    }

    fn launch(
        self,
        snap: &Arc<StartupSnapshot>,
        input: &CompilerInput<'_>,
        cache_key: Option<InputKey<'_>>,
        source: Source,
    ) -> Outcome {
        if source.has_view() && self.ready.prove_unused::<interp::SeenStates>().is_none() {
            return self.decline(Fallback::new(
                FallbackKind::Declined(Decline::ViewMembership),
                "a finalizer that queries VIEW membership".into(),
            ));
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
<<<<<<< HEAD
        let warm_code_key = engine.image(cache_key.as_ref());
        let mut storage = options.storage.clone();
        if !matches!(storage.table, Keys::Compact(_)) && !self.ready.bounded_by_slots() {
            storage.slots = None;
        }
        if storage.graph.is_some() && self.ready.counts_revisits() {
            storage.graph = Some(GraphDetail::Edges);
        }
||||||| 3e86a7b80
        let warm_code_key = engine.image(cache_key.as_ref());
        let mut storage = options.storage.clone();
        if !matches!(storage.table, Keys::Compact(_)) && !self.ready.bounded_by_slots() {
            storage.slots = None;
        }
=======
        let warm_code_key = cache_key.as_ref().map(|key| key.key().clone());
        let storage = options.search_storage(self.ready.bounded_by_slots());
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
                    cpu_plan(self.opts),
                );
                let prepared = match prepared {
                    Ok(p) => p,
                    Err(e) => return self.runner_stop(e),
                };
                if let Some(settled) = tier0.before_search(output) {
                    return settled;
                }
                (
                    ExecModel::Cached(Box::new(warm.model)),
                    prepared.run(&storage, cache, None, output),
                )
            }
            Source::Generated(package) => {
                let keyed = cache_key.and_then(|key| key.bind(input, &package));
                let warm = keyed.as_ref().and_then(crate::cache::Keyed::cached);
                if warm.is_some() {
                    tier0.give_up_for_warm_cache();
                } else if let Some(settled) = tier0.cold(output) {
                    return settled;
                }
                let prepared = match Prepared::of(
                    &package,
                    &request,
                    warm,
                    keyed.as_ref(),
                    TraceWalks::OnDemand,
                    output,
                ) {
                    Ok(p) => p,
                    Err(e) => return self.runner_stop(e),
                };
                if let Some(settled) = tier0.before_search(output) {
                    return settled;
                }
                let ran = prepared.run(&storage, cache, keyed.as_ref(), output);
                drop(keyed);
                (ExecModel::Compiled(package), ran)
            }
        };
        let Ran { exit, traces } = match ran {
            Ok(ran) => ran,
            Err(e) => return self.runner_stop(e),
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

    fn accept(self, mut search: Search<'run, '_>, mut exit: HostExit) -> Outcome {
<<<<<<< HEAD
        if let SearchExit::Bfs(BfsExit::Paused(at)) = exit.claim().outcome() {
            return match exit.checkpoint() {
                Some(saved) if self.plan.options.storage.checkpoint.active() => {
                    Ok(report::Completion::Paused(Box::new(report::Paused {
                        totals: stats_so_far(at, saved, exit.claim().dispatch()),
                        saved: saved.clone(),
                    })))
                }
                Some(_) | None => Err(Stop::Fault("missing checkpoint evidence".into())),
            };
||||||| 3e86a7b80
        if matches!(exit.claim().outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
            return match exit.checkpoint() {
                Some(saved) if self.plan.options.storage.checkpoint.active() => {
                    Ok(report::Completion::Paused(saved.clone()))
                }
                Some(_) | None => Err(Stop::Fault("missing checkpoint evidence".into())),
            };
=======
        if matches!(exit.claim().outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
            return self.paused(exit);
        }
        if let SearchExit::Stopped(stop) = exit.claim().outcome()
            && let ClaimStop::Capacity { limit } = stop.reason
        {
            return self.ran_out(limit, search.fixed_slots, exit);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
        let arena = exit.take_arena();
        let claim = exit.claim();
        if let SearchExit::Stopped(stop) = claim.outcome() {
            return self.stopped(search, claim, &stop.reason, arena.as_deref());
        }
        search
            .model
            .install_arena(arena.as_deref())
            .map_err(Stop::Fault)?;
        if let Some(overflow) = invariant_overflow(claim, &search.model)? {
            return self.overflow(search, claim, overflow, arena.as_deref());
        }
        self.verify(search, exit)
    }

    fn paused(self, exit: HostExit) -> Outcome {
        let saved = match exit.checkpoint() {
            Some(saved) if self.plan.options.storage.checkpoint.active() => saved.clone(),
            Some(_) | None => return Err(Stop::Fault("missing checkpoint evidence".into())),
        };
        let (_, registers, _) = exit.into_parts();
        let effects = proposed(registers)?;
        Ok(report::Completion::Paused {
            saved,
            prints: self.ready.pause(effects.prints)?,
        })
    }

    fn ran_out(self, limit: CapacityKind, fixed_slots: bool, exit: HostExit) -> Outcome {
        if fixed_slots {
            self.output.hint = Some("Increase --slots or use a growing table");
        }
        let (_, registers, _) = exit.into_parts();
        let effects = proposed(registers)?;
        let Self { ready, output, .. } = self;
        Err(output.capacity_stop(limit, || ready.full_table(effects.prints)))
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
<<<<<<< HEAD
        let reason = claim_decline(self.engine(), reason, &search.storage, self.output)?;
||||||| 3e86a7b80
        if search.fixed_slots && matches!(reason, ClaimStop::Capacity { .. }) {
            self.output.hint = Some("Increase --slots or use a growing table");
        }
        let reason = claim_decline(self.engine(), reason, self.output)?;
=======
        let reason = claim_decline(reason, search.model.places(), self.output)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
        let stage = Some(TrapStage::Invariant);
        let kind = FallbackKind::encoding(reason, stage);
        let trap = reason.map(|trap| search.model.places().trap(trap, stage));
        self.output.record_fallback(kind);
        let message = || report::invariant_overflow(which.name.as_str(), trap.as_ref());
        if self.policy.may_interpret().is_some() {
            let why = Fallback::new(kind, message());
            return self.decline(why);
        }
        if matches!(claim.outcome(), SearchExit::Dfid(_)) {
            return Ok(report::Completion::RunnerEncoding {
                message: message(),
                cause: reason.map_or(report::EncodingCause::Unnamed, report::EncodingCause::Trap),
            });
        }
        let package = match search.model {
            ExecModel::Compiled(package) => package,
            ExecModel::Cached(_) => {
                #[cfg(test)]
                super::test_support::record(&super::test_support::current_counter());
                let mut package = cpu_plan(self.opts)
                    .compile(search.input)
                    .map_err(|e| Stop::Fault(format!("compile model for overflow trace: {e:?}")))?;
                package.install_arena(arena).map_err(Stop::Fault)?;
                Box::new(package)
            }
        };
        report::overflow(&package, which, trap, path, stats_at(claim)?)
    }

<<<<<<< HEAD
    fn verify(self, search: Search<'run, '_>, mut exit: HostExit) -> Outcome {
        let graph = exit.take_graph();
        let engine = self.engine();
||||||| 3e86a7b80
    fn verify(self, search: Search<'run, '_>, exit: HostExit) -> Outcome {
        let engine = self.engine();
=======
    fn verify(self, search: Search<'run, '_>, exit: HostExit) -> Outcome {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
        let (registers, effects) = match searched(ready, input, registers)? {
            Ok(searched) => searched,
            Err(why) => return self.decline(why),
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
                    engine::RUNNER
                )));
            }
        };
<<<<<<< HEAD
        // a pass supplies totals directly. verification of a witness repeats Init
        // with effects deferred, so it cannot read even a register fixed at startup.
        // bind first so malformed claims never turn into interpreter retries
        let needs_registers = exec_model.init_replay() == InitReplay::LiveRegisters
            && !matches!(
                claim.outcome(),
                SearchExit::Bfs(BfsExit::Finished { .. })
                    | SearchExit::Dfid(DfidExit::Finished { .. })
            );
||||||| 3e86a7b80
        // a pass supplies totals directly. verification of a witness repeats Init
        // with effects deferred, so it cannot read even a register fixed at startup.
        // bind first so malformed claims never turn into interpreter retries
        let needs_registers = exec_model.init_replay() == InitReplay::LiveRegisters
            && !matches!(
                claim.outcome(),
                SearchExit::Bfs(BfsExit::Finished { .. } | BfsExit::Recorded(_))
                    | SearchExit::Dfid(DfidExit::Finished { .. })
            );
=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let cold = Cold {
            ready,
            input,
            request: &search.request,
            model: exec_model,
            image: search.warm_code_key.as_ref(),
            searched: Searched::Bfs {
                plan: self.plan.options,
                traces: search.traces,
            },
        };
        let warm = Candidate::of(&cold, &claim, self.output);
<<<<<<< HEAD
        let mut bound =
            ready.bind_packed_claim(&search.bound, exec_model, claim, registers, seen)?;
        if needs_registers {
            return self.decline(Fallback::new(
                FallbackKind::Unsupported,
                "verifying this witness requires a TLC register read in Init".into(),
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
||||||| 3e86a7b80
        let bound = ready.bind_packed_claim(&search.bound, exec_model, claim, registers, seen)?;
        if needs_registers {
            return self.decline(Fallback::new(
                FallbackKind::Unsupported,
                "verifying this witness requires a TLC register read in Init".into(),
            ));
        }
=======
        let bound =
            ready.bind_packed_claim(&search.bound, exec_model, claim, registers, seen, effects)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let (run, verified) = self.ready.accept_claim(bound)?;
        let finished = run.finish(verified)?;
        if let (Some(warm), Some(store)) = (warm, self.engines.cache) {
            warm.keep(&finished, self.engines.effects, store, self.opts);
        }
        Ok(report::Completion::searched(finished, evidence))
    }
}
