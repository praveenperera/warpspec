//! Which cold compiled pass may be replayed before startup by [`super::try_run`]
//!
//! A warm run evaluates nothing of the spec, so an entry is kept only for a pass whose startup,
//! search and finalizers made no effect and reported nothing a warm run cannot repeat. The two
//! steps are separate types because the claim is spent when the interpreter binds it:
//! [`Candidate::of`] reads the run and its claim, and [`Candidate::keep`] the finished report.
//! Any condition that fails keeps nothing, and the next check starts cold

use std::sync::Arc;

use warpspec_abi::wire::claim::{
    BfsExit, ExitClaim, Request as ClaimRequest, Search, SearchExit, WalkEnd,
};
use warpspec_gen::pipeline::CompileOptions;
use warpspec_interp::{
    CheckMessages, CompilerInput, FinalReport, LiveEffects, ReadyRun, Registers, Report,
    SeenStates, SourceDeps, StartupReport, Verdict,
};

use super::super::{CheckEffects, ExecModel, Plan, TraceWalks};
use crate::{
    cache::{Store, WarmSettledMeta, WarmStartupMeta, key::Key},
    report,
    request::Backend,
};

/// A cold compiled run whose claim is not yet bound
pub(in crate::dispatch) struct Cold<'a, 'run> {
    pub(in crate::dispatch) ready: &'a ReadyRun<'run, LiveEffects>,
    pub(in crate::dispatch) input: &'a CompilerInput<'a>,
    pub(in crate::dispatch) request: &'a ClaimRequest,
    pub(in crate::dispatch) model: &'a ExecModel,
    /// The code image the run used, none off the JIT or without a cache
    pub(in crate::dispatch) image: Option<&'a Key>,
    pub(in crate::dispatch) searched: Searched<'a>,
}

/// What only one kind of search must show before a warm run may repeat it
pub(in crate::dispatch) enum Searched<'a> {
    Bfs {
        plan: &'a Plan,
        traces: TraceWalks,
    },
    /// Random walks, which have no state graph and no checkpoint
    Walks,
}

/// A pass whose run was pure up to its claim
pub(in crate::dispatch) struct Candidate {
    image: Key,
    sources: Arc<SourceDeps>,
    meta: WarmStartupMeta,
}

impl Candidate {
    pub(in crate::dispatch) fn of(
        cold: &Cold<'_, '_>,
        claim: &ExitClaim,
        output: &report::Output,
    ) -> Option<Self> {
        let Cold {
            ready,
            input,
            request,
            model,
            image,
            searched,
        } = cold;
        let image = (*image)?;
        let (init_generated, walk_actions) = match (&request.search, claim.outcome()) {
            (Search::Bfs, SearchExit::Bfs(BfsExit::Finished { totals, .. })) => {
                (totals.initial, None)
            }
            (Search::Simulate(walks) | Search::Generate(walks), SearchExit::Simulate(exit))
                if matches!(exit.end, WalkEnd::Completed) =>
            {
                (exit.stats.initial, Some(walks.actions))
            }
            _ => return None,
        };
        let repeatable = match searched {
            Searched::Bfs { plan, traces } => {
                plan.graph.is_none()
                    && !plan.storage.checkpoint.active()
                    // row 0 of an interned search runs the trace walks, which a warm run
                    // has only from the image
                    && (!model.has_intern_arena() || *traces == TraceWalks::InImage)
            }
            Searched::Walks => true,
        };
        let pure = output.tlc.is_none()
            && !input.startup.had_effects
            && !ready.startup_observed_run_config()
            && input.output.prints.is_empty()
            && !ready.has_user_finalizers()
            && !model.has_runtime()
            && ready.prove_unused::<Registers>().is_some()
            && ready.prove_unused::<SeenStates>().is_some();
        if !(repeatable && pure) {
            return None;
        }
        let messages = ready.startup_messages();
        Some(Self {
            image: image.clone(),
            sources: Arc::clone(ready.source_deps()),
            meta: WarmStartupMeta {
                code_key: image.to_string(),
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
                walk_actions,
                init_generated,
            },
        })
    }

    /// Writes the entry where `finished` is a plain pass and the check's gate saw no effect
    pub(in crate::dispatch) fn keep(
        self,
        finished: &FinalReport,
        effects: &CheckEffects,
        store: &Store,
        opts: CompileOptions,
    ) {
        if effects.is_unclaimed() && plain_pass(&finished.report) {
            store.write_warm_startup(opts, &self.image, &self.sources, self.meta);
        }
    }
}

/// Writes a standalone warm entry when startup settled cleanly with `Verdict::Passed` and no
/// effects, prints, or run-config observations
pub(in crate::dispatch) fn keep_settled(
    done: &StartupReport,
    backend: Backend,
    effects: &CheckEffects,
    store: &Store,
) {
    let StartupReport {
        messages,
        verdict,
        prints,
        notes,
        under_symmetry,
        ..
    } = done;
    if !matches!(verdict, Verdict::Passed)
        || !prints.is_empty()
        || done.had_effects()
        || done.observed_run_config()
        || !effects.is_unclaimed()
        || !plain_settled_messages(messages)
    {
        return;
    }
    store.write_warm_settled(
        backend,
        done.source_deps(),
        WarmSettledMeta {
            modules: Vec::new(),
            absent_shadows: Vec::new(),
            message_modules: messages.modules.clone(),
            constant_invariants: messages.constant_invariants.clone(),
            state_properties: messages.state_properties.clone(),
            temporal: messages.temporal,
            notes: notes.clone(),
            under_symmetry: under_symmetry.as_ref().map(|u| u.tableau.clone()),
        },
    );
}

fn plain_settled_messages(messages: &CheckMessages) -> bool {
    let CheckMessages {
        modules: _,
        constant_invariants: _,
        state_properties: _,
        temporal: _,
        diagnostic_actions,
        initial_action,
        evaluation,
        warn_stuttering,
        outdegree,
    } = messages;
    diagnostic_actions.is_empty()
        && initial_action.is_none()
        && evaluation.is_none()
        && !warn_stuttering
        && outdegree.is_none()
}

/// Whether `report` passed and says nothing beyond its counts and the startup facts an entry
/// holds. Every field is named, so a new one must be placed here
fn plain_pass(report: &Report) -> bool {
    let Report {
        messages,
        verdict,
        trace,
        prints,
        changed_world,
        init_diagnostic,
        coverage,
        dump,
        possible,
        regs,
        finalized,
        pending_writes,
        // an entry holds these, or a warm run counts them again
        stats: _,
        notes: _,
        under_symmetry: _,
        // neither is reported for a pass
        draws: _,
        replay_inputs: _,
    } = report;
    matches!(verdict, Verdict::Passed)
        && trace.is_none()
        && prints.is_empty()
        && !changed_world
        && init_diagnostic.is_none()
        && coverage.is_none()
        && dump.is_none()
        && possible.is_none()
        && regs.is_empty()
        && finalized.is_none()
        && pending_writes.is_empty()
        && messages.evaluation.is_none()
}
