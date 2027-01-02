//! A CPU attempt owns its live interpreter until an engine commits to an answer.
use super::plan::tlc_flag;
use super::policy::{
    AfterDecline, Policy, claim_decline, initial_only, interpret, interpret_only, lower_decline,
    take_over,
};
use super::warm::keep::{Candidate, Cold, Searched as Kept};
use super::widen::{Outgrown, Widening};
use super::{
    CPU_REQUEST, CacheKey, ClaimRequest, ClaimStop, DispatchPlan, Engine, Engines, ExecModel,
    InvariantOverflow, Ran, Run, Source, TraceWalks, TrapStage, before_decode, invariant_overflow,
    prepare, prepare_cached_jit, run, stats_at, tier0,
};
use crate::cache::{InputKey, WarmLookup, key::Key};
use crate::{
    report,
    request::Cpu,
    runner::{dfid, storage::Table as Keys},
};
use interp::{BoundInput, CompilerInput, StartupSnapshot};
use report::{Decline, Fallback, FallbackKind, Route};
use std::{sync::Arc, time::Instant};
use warpspec_abi::wire::claim::{BfsExit, DfidExit, ExitClaim, SearchExit};
use warpspec_gen::pipeline::{
    CompileOptions, DeclineReason,
    control::{ControlledError, Halt},
};
use warpspec_host::{HostExit, Registers, SeenStates};
use warpspec_interp::{
    self as interp, CompiledRegisters, CompiledSeenStates, LiveEffects, PackedModel, ReadyRun, Stop,
};
use warpspec_lir::ir::InitReplay;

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

/// A model ready to search, with the key its code is cached under
struct Compiled<'a> {
    cache_key: Option<InputKey<'a>>,
    source: Source,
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
    fixed_slots: bool,
}

pub(super) fn execute<'a>(
    ready: ReadyRun<'_, LiveEffects>,
    cpu: Cpu,
    plan: &'a DispatchPlan<'a>,
    opts: CompileOptions,
    engines: Engines<'a>,
    output: &'a mut report::Output,
) -> Outcome {
    let Some(policy) = Policy::of(cpu, plan.interpreter()) else {
        output.record_fallback(FallbackKind::Routed(Route::Interpreter));
        return interpret_only(ready, plan.interpreter(), output);
    };
    // a compiled search hands its whole graph over once it ends, which costs memory for every
    // step, where the interpreter writes each step as it takes it
    if let Some(flag) = plan.options.graph
        && let Some(may) = policy.may_interpret()
    {
        let flag = if output.tlc.is_some() {
            tlc_flag(flag)
        } else {
            flag
        };
        let why = Fallback::new(
            FallbackKind::Routed(Route::Graph),
            format!("{flag} follows each step of the search"),
        );
        return interpret(ready, may, Some(why), output);
    }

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
                tier0.give_up();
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
                tier0.give_up()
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
        let engine = self.engine();
        let (ready, cache) = (&self.ready, self.engines.cache);
        let mut made = None;
        let compiled = self.layout.wider(
            outgrown,
            &model.guesses(),
            input.config.integers,
            self.output,
            |opts| {
                let cache_key = engine.input_key(cache, ready, input, opts);
                if let WarmLookup::Hit(warm) = engine.warm(cache_key.as_ref(), input, opts) {
                    let source = Source::Cached(warm);
                    return Ok(Ok(Compiled { cache_key, source }));
                }
                #[cfg(test)]
                super::test_support::record(&super::test_support::current_counter());
                let generating = Instant::now();
                Ok(match engine.compilation(opts).compile(input) {
                    Ok(package) => {
                        made = Some(generating.elapsed());
                        let source = Source::Generated(Box::new(package));
                        Ok(Compiled { cache_key, source })
                    }
                    Err(error) => Err(lower_decline(error)?),
                })
            },
        )?;
        match compiled.as_ref().map(|c| &c.source) {
            Some(Source::Cached(warm)) => self.output.generated_cached(&warm.model),
            Some(Source::Generated(package)) => {
                self.output.generated(package, made.unwrap_or_default());
            }
            None => {}
        }
        Ok(compiled)
    }

    fn declined(self, reason: &DeclineReason) -> Outcome {
        let Self {
            ready,
            policy,
            engines: Engines { tier0, .. },
            output,
            ..
        } = self;
        output.record_fallback(FallbackKind::from(reason));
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
                    tier0.give_up();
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
                fixed_slots: storage.slots.is_some(),
            },
            exit,
        )
    }

    fn accept(mut self, mut search: Search<'run, '_>, mut exit: HostExit) -> Launched<'a, 'run> {
        if matches!(exit.claim().outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
            return match exit.checkpoint() {
                Some(saved) if self.plan.options.storage.checkpoint.active() => {
                    Ok(Searched::Done(report::Completion::Paused(saved.clone())))
                }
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
        if search.fixed_slots && matches!(reason, ClaimStop::Capacity { .. }) {
            self.output.hint = Some("Increase --slots or use a growing table");
        }
        let reason = claim_decline(self.engine(), reason, self.output)?;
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

    fn verify(self, search: Search<'run, '_>, exit: HostExit) -> Outcome {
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
        let registers = match (registers, ready.prove_unused()) {
            (Registers::Unchanged {}, Some(proof)) => CompiledRegisters::Unused(proof),
            (Registers::Unchanged {}, None) => {
                // the search runs with no effects, so the registers are startup's
                let Ok(entries) = input
                    .startup
                    .registers
                    .iter()
                    .map(|(k, v)| v.clone().map(|v| (k.clone(), v)))
                    .collect::<Result<Vec<_>, _>>()
                else {
                    let why = Fallback::new(
                        FallbackKind::Unsupported,
                        "noncanonical startup register".into(),
                    );
                    return self.decline(why);
                };
                CompiledRegisters::Supplied(entries)
            }
            (other, _) => {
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
        let needs_registers = exec_model.init_replay() == InitReplay::LiveRegisters
            && !matches!(
                claim.outcome(),
                SearchExit::Bfs(BfsExit::Finished { .. } | BfsExit::Recorded(_))
                    | SearchExit::Dfid(DfidExit::Finished { .. })
            );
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
        let bound = ready.bind_packed_claim(&search.bound, exec_model, claim, registers, seen)?;
        if needs_registers {
            return self.decline(Fallback::new(
                FallbackKind::Unsupported,
                "verifying this witness requires a TLC register read in Init".into(),
            ));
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
