//! A CPU attempt owns its live interpreter until an engine commits to an answer.
use super::plan::tlc_flag;
use super::policy::{Policy, claim_decline, initial_only, interpret, lower_decline};
use super::{
    CacheKey, CheckEffects, ClaimRequest, ClaimStop, Engine, Engines, ExecModel, InvariantOverflow,
    Path, Plan, Run, TrapStage, before_decode, invariant_overflow, prepare, prepare_cached_jit,
    run_with_traced_status, stats_at, tier0,
};
use crate::cache::{InputKey, WarmJit, WarmLookup, key::Key};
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
    CompileOptions, CompileRequest, CompileTarget, CompiledPackage, DeclineReason, EffectGrant,
    control::{ControlledError, Halt},
    types::{GenerationLimit, LimitSource},
};
use warpspec_host::{HostExit, Registers, SeenStates};
use warpspec_interp::{
    self as interp, CompiledRegisters, CompiledSeenStates, LiveEffects, PackedModel, ReadyRun, Stop,
};
use warpspec_lir::ir::InitReplay;

type Outcome = Result<report::Completion, Stop>;

struct Attempt<'a, 'run> {
    ready: ReadyRun<'run, LiveEffects>,
    plan: &'a Plan,
    policy: Policy,
    opts: CompileOptions,
    engines: Engines<'a>,
    output: &'a mut report::Output,
}

enum Source {
    Generated(Box<CompiledPackage>),
    Cached(Box<WarmJit>),
}

struct Search<'run, 's> {
    bound: BoundInput<'run, 's>,
    input: &'s CompilerInput<'s>,
    request: ClaimRequest,
    warm_code_key: Option<Key>,
    model: ExecModel,
    traced_cached: bool,
    fixed_slots: bool,
}

pub(super) fn execute<'a>(
    ready: ReadyRun<'_, LiveEffects>,
    cpu: Cpu,
    plan: &'a Plan,
    opts: CompileOptions,
    engines: Engines<'a>,
    output: &'a mut report::Output,
) -> Outcome {
    let policy = match cpu {
        Cpu::Interp => {
            output.record_fallback(FallbackKind::Routed(Route::Interpreter));
            return interpret(ready, plan, None, output);
        }
        // a compiled search hands its whole graph over once it ends, which costs memory for
        // every step, where the interpreter writes each step as it takes it
        Cpu::Auto if plan.graph.is_some() && plan.needs_compiled().is_none() => {
            let why = plan.graph.map(|flag| {
                let flag = if output.tlc.is_some() {
                    tlc_flag(flag)
                } else {
                    flag
                };
                Fallback::new(
                    FallbackKind::Routed(Route::Graph),
                    format!("{flag} follows each step of the search"),
                )
            });
            return interpret(ready, plan, why, output);
        }
        Cpu::Auto => Policy::PreferJit,
        Cpu::Jit => Policy::Require(Engine::Jit),
        Cpu::Rustc => Policy::Require(Engine::Rustc),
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
    fn engine(&self) -> Engine {
        match self.policy {
            Policy::PreferJit => Engine::Jit,
            Policy::Require(engine) => engine,
        }
    }

    fn can_fallback(&self) -> bool {
        self.policy.permits_fallback() && self.plan.needs_compiled().is_none()
    }

    fn decline(self, cause: Fallback) -> Outcome {
        self.policy.decline(
            self.ready,
            self.plan,
            cause,
            self.engines.tier0,
            self.output,
        )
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
            && self.plan.depth.is_none()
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
        let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        match snap.compiler_input(request) {
            Ok(input) => self.generate(&snap, &input),
            Err(e) => self.decline(Fallback::startup(&e)),
        }
    }

    fn generate(mut self, snap: &Arc<StartupSnapshot>, input: &CompilerInput<'_>) -> Outcome {
        let engine = self.engine();
        let can_fallback = self.can_fallback();
        let opts = self.opts;
        let cache = self.engines.cache;
        let cpu_key = std::mem::replace(&mut self.engines.cpu_key, CacheKey::Uncomputed);
        let compilation = engine.compilation(opts);
        let wants_cache_key = cache.is_some_and(|store| match engine {
            Engine::Jit => store.keeps_images(),
            Engine::Rustc => store.keeps_runners(),
        });
        let cache_key = match cpu_key {
            CacheKey::Computed(key) => key,
            CacheKey::Uncomputed if wants_cache_key => cache
                .and_then(|store| store.input_key(self.ready.source_deps(), input, compilation)),
            CacheKey::Uncomputed => None,
        };

        let warm = match engine {
            Engine::Jit => cache_key
                .as_ref()
                .map_or(WarmLookup::Miss, |key| key.warm_jit(input, opts)),
            Engine::Rustc => WarmLookup::Miss,
        };
        let tier0 = &mut *self.engines.tier0;
        let output = &mut *self.output;
        match warm {
            WarmLookup::Hit(warm) => {
                tier0.give_up();
                output.generated_cached(&warm.model);
                return self.launch(snap, input, cache_key, Source::Cached(warm));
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
        let deadline = can_fallback
            .then_some(self.engines.compile_deadline)
            .flatten();
        let mut generating = Instant::now();
        let watch = tier0::CompileWatch::new(tier0, output, Path::Interpreter, deadline);
        #[cfg(test)]
        super::test_support::record(&compile_counter);
        let mut compiled = compilation.compile_under(input, &watch);
        if let Some(settled) = watch.into_settled() {
            return settled;
        }
        if matches!(compiled, Err(ControlledError::Halted(Halt::Deadline))) {
            match tier0.wait_after_deadline(&Fallback::compile_deadline(), output) {
                tier0::DeadlineOutcome::Settled(settled) => {
                    output.compile_deadline(report::CompileDeadline::Fallback);
                    return *settled;
                }
                tier0::DeadlineOutcome::FallbackToInterp => {
                    output.compile_deadline(report::CompileDeadline::Fallback);
                    return interpret(
                        self.ready,
                        self.plan,
                        Some(Fallback::compile_deadline()),
                        output,
                    );
                }
                tier0::DeadlineOutcome::RetryCompiled => {
                    output.compile_deadline(report::CompileDeadline::Retry);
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
            Err(ControlledError::Lower(error)) => return self.lowered_error(lower_decline(error)?),
        };
        output.generated(&package, generating.elapsed());
        if package.lir().is_none() {
            return Err(Stop::Fault("probe in verdict search".into()));
        }
        self.launch(snap, input, cache_key, Source::Generated(Box::new(package)))
    }

    fn lowered_error(self, reason: DeclineReason) -> Outcome {
        let can_fallback = self.can_fallback();
        let kind = FallbackKind::from(&reason);
        self.output.record_fallback(kind);
        match reason {
            DeclineReason::InitialEvaluation => {
                if !can_fallback {
                    let why = self
                        .plan
                        .needs_compiled()
                        .map_or_else(|| reason.to_string(), String::from);
                    return initial_only(self.ready, why);
                }
                self.engines.tier0.give_up();
                interpret(self.ready, self.plan, None, self.output)
            }
            DeclineReason::Encoding { name, limit }
                if !can_fallback || limit.source() != LimitSource::Default =>
            {
                Ok(report::Completion::Encoding { name, limit })
            }
            DeclineReason::Budget { limit, .. } => match limit {
                GenerationLimit::Automatic(_) => {
                    self.decline(Fallback::new(kind, reason.to_string()))
                }
                GenerationLimit::Requested(_) => Err(Stop::Limit(reason.to_string())),
            },
            DeclineReason::ResourceLimit { stop, .. } if !can_fallback => {
                Err(Stop::Limit(stop.to_string()))
            }
            DeclineReason::UnsupportedEffect { .. } | DeclineReason::UnsupportedFeature { .. }
                if !can_fallback && self.ready.checks_initial_registers() =>
            {
                initial_only(self.ready, reason.to_string())
            }
            DeclineReason::UnboundedSet {
                entries: Some(_), ..
            } if !can_fallback => initial_only(self.ready, reason.to_string()),
            DeclineReason::Encoding { .. }
            | DeclineReason::ResourceLimit { .. }
            | DeclineReason::UnsupportedEffect { .. }
            | DeclineReason::UnsupportedFeature { .. }
            | DeclineReason::UnboundedSet { .. }
            | DeclineReason::Expansion(_)
            | DeclineReason::IntegerWidth
            | DeclineReason::StateArithmetic
            | DeclineReason::IdentitySensitive { .. }
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnboundedRecursion { .. }
            | DeclineReason::InternedHandle { .. }
            | DeclineReason::LayoutLimit { .. }
            | DeclineReason::DeviceLiveness(_)
            | DeclineReason::UncompiledTemporal { .. } => {
                self.decline(Fallback::new(kind, reason.to_string()))
            }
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
        cache_key: Option<InputKey<'_>>,
        source: Source,
    ) -> Outcome {
        let engine = self.engine();
        let (model, has_view): (&dyn PackedModel, bool) = match &source {
            Source::Cached(w) => (&w.model, w.model.meta.view),
            Source::Generated(p) => (p.as_ref(), p.lir().is_some_and(|m| m.meta.view)),
        };
        if has_view && self.ready.prove_unused::<interp::SeenStates>().is_none() {
            return self.decline(Fallback::new(
                FallbackKind::Declined(Decline::ViewMembership),
                "a finalizer that queries VIEW membership".into(),
            ));
        }
        let bound = self
            .ready
            .bind_input(input)
            .ok_or_else(|| Stop::Fault("the compiler input is not this run's".into()))?;
        let request = self.ready.packed_request(&bound, model)?;
        let request = match self.plan.depth {
            Some(depth) => dfid::request(request, depth, self.ready.max_set_size())
                .map_err(|e| Stop::Unsupported(e.to_string()))?,
            None => request,
        };
        let warm_code_key = match engine {
            Engine::Jit => cache_key.as_ref().map(|k| k.key().clone()),
            Engine::Rustc => None,
        };
        let mut storage = self.plan.storage.clone();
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
                    engine.compilation(self.opts),
                );
                let prepared = match prepared {
                    Ok(p) => p,
                    Err(e) => return self.runner_stop(e),
                };
                if let Some(settled) = tier0.before_search(output) {
                    return settled;
                }
                (
                    ExecModel::Cached(warm.model),
                    run_with_traced_status(prepared, &storage, cache, None, output),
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
                    return settled;
                }
                let prepared =
                    match prepare(engine, &package, &request, warm, keyed.as_ref(), output) {
                        Ok(p) => p,
                        Err(e) => return self.runner_stop(e),
                    };
                if let Some(settled) = tier0.before_search(output) {
                    return settled;
                }
                let ran = run_with_traced_status(prepared, &storage, cache, keyed.as_ref(), output);
                drop(keyed);
                (ExecModel::Compiled(*package), ran)
            }
        };
        let (exit, traced_cached) = match ran {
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
                traced_cached,
                fixed_slots: storage.slots.is_some(),
            },
            exit,
        )
    }

    fn accept(self, mut search: Search<'run, '_>, mut exit: HostExit) -> Outcome {
        self.output.checkpoint = exit.checkpoint().cloned();
        if matches!(exit.claim().outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
            if !self.plan.storage.checkpoint.active() || self.output.checkpoint.is_none() {
                return Err(Stop::Fault("missing checkpoint evidence".into()));
            }
            return Ok(report::Completion::Paused);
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
        self.output.handles = search.model.uses_intern();
        if let Some(overflow) = invariant_overflow(claim, &search.model)? {
            return self.overflow(search, claim, overflow, arena.as_deref());
        }
        self.verify(search, exit)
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
            if !self.can_fallback() {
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
        if self.can_fallback() {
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
                    .compilation(self.opts)
                    .compile(search.input)
                    .map_err(|e| Stop::Fault(format!("compile model for overflow trace: {e:?}")))?;
                package.install_arena(arena).map_err(Stop::Fault)?;
                package
            }
        };
        report::overflow(&package, which, reason, path, stats_at(claim)?)
    }

    fn verify(self, search: Search<'run, '_>, exit: HostExit) -> Outcome {
        let engine = self.engine();
        let ready = &self.ready;
        let input = search.input;
        let exec_model = &search.model;
        let index = exit.index();
        let liveness = exit.liveness().cloned();
        let (claim, registers, seen_states) = exit.into_parts();
        if let Some(why) = before_decode(ready, exec_model, self.can_fallback()) {
            return self.decline(Fallback::new(FallbackKind::Unsettled, why));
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
        let warm_meta = search.warm_startup(&self, &claim);
        let bound = ready.bind_packed_claim(&search.bound, exec_model, claim, registers, seen)?;
        if needs_registers {
            return self.decline(Fallback::new(
                FallbackKind::Unsupported,
                "verifying this witness requires a TLC register read in Init".into(),
            ));
        }
        let (run, verified) = self.ready.accept_claim(bound)?;
        let output = self.output;
        let Engines { cache, effects, .. } = self.engines;
        output.index = index;
        output.liveness = liveness;
        let finished = run.finish(verified)?;
        if matches!(finished.report.verdict, warpspec_interp::Verdict::Passed)
            && effects.is_some_and(CheckEffects::is_unclaimed)
            && finished.report.possible.is_none()
            && finished.report.finalized.is_none()
            && finished.report.dump.is_none()
            && finished.report.coverage.is_none()
            && finished.report.prints.is_empty()
            && finished.report.regs.is_empty()
            && !finished.report.changed_world
            && finished.report.trace.is_none()
            && finished.report.init_diagnostic.is_none()
            && finished.report.messages.evaluation.is_none()
            && let (Some(store), Some((code_key, source_deps, meta))) = (cache, warm_meta)
        {
            store.write_warm_startup(self.opts, &code_key, &source_deps, meta);
        }
        Ok(report::Completion::finished(finished))
    }
}

impl Search<'_, '_> {
    fn warm_startup(
        &self,
        attempt: &Attempt<'_, '_>,
        claim: &ExitClaim,
    ) -> Option<(Key, Arc<interp::SourceDeps>, crate::cache::WarmStartupMeta)> {
        let SearchExit::Bfs(BfsExit::Finished { totals, .. }) = claim.outcome() else {
            return None;
        };
        let code_key = self.warm_code_key.as_ref()?;
        let ready = &attempt.ready;
        let input = self.input;
        let request = &self.request;
        let exec_model = &self.model;
        let traced_cached = self.traced_cached;
        (matches!(attempt.engine(), Engine::Jit)
            && matches!(request.search, warpspec_abi::wire::claim::Search::Bfs)
            && attempt.output.tlc.is_none()
            && attempt.plan.graph.is_none()
            && !attempt.plan.storage.checkpoint.active()
            && !input.startup.had_effects
            && !ready.startup_observed_run_config()
            && input.output.prints.is_empty()
            && !ready.has_user_finalizers()
            && !exec_model.has_runtime()
            && (!exec_model.has_intern_arena() || traced_cached)
            && ready.prove_unused::<warpspec_interp::Registers>().is_some()
            && ready
                .prove_unused::<warpspec_interp::SeenStates>()
                .is_some())
        .then(|| {
            let messages = ready.startup_messages();
            let init_generated = totals.initial;
            (
                code_key.clone(),
                Arc::clone(ready.source_deps()),
                crate::cache::WarmStartupMeta {
                    code_key: code_key.to_string(),
                    name: input.identity.name.clone(),
                    modules: Vec::new(),
                    absent_shadows: Vec::new(),
                    message_modules: messages.modules,
                    constant_invariants: messages.constant_invariants,
                    state_properties: messages.state_properties,
                    temporal: messages.temporal,
                    notes: input.output.notes.clone(),
                    under_symmetry: input.under_symmetry.map(|u| u.tableau.clone()),
                    bounded_by_slots: ready.bounded_by_slots(),
                    deadlock: request.deadlock,
                    liveness: request.liveness,
                    walk_actions: None,
                    init_generated,
                },
            )
        })
    }
}
