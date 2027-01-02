//! The claimed search of one generated model: [`ClaimSearch`] runs it, lets an unanswered arena
//! operation replace any answer it reached, and admits the exit

use super::*;

pub(crate) fn claim_refusal(
    why: impl Into<String>,
    progress: warpspec_abi::wire::claim::Progress,
) -> warpspec_abi::wire::claim::SearchExit {
    use warpspec_abi::wire::claim::{EngineStop, SearchExit, Stop};
    SearchExit::Stopped(EngineStop {
        reason: Stop::Refusal {
            trap: None,
            stage: None,
            reason: why.into().try_into().expect("nonempty refusal"),
        },
        progress,
    })
}

pub(crate) fn claim_unsettled(
    why: impl Into<String>,
    progress: warpspec_abi::wire::claim::Progress,
) -> warpspec_abi::wire::claim::SearchExit {
    use warpspec_abi::wire::claim::{EngineStop, SearchExit, Stop};
    SearchExit::Stopped(EngineStop {
        reason: Stop::Unsettled {
            trap: None,
            stage: None,
            reason: why.into().try_into().expect("nonempty unsettled reason"),
        },
        progress,
    })
}

pub(crate) fn claim_internal(
    why: impl Into<String>,
    progress: warpspec_abi::wire::claim::Progress,
) -> warpspec_abi::wire::claim::SearchExit {
    use warpspec_abi::wire::claim::{EngineStop, SearchExit, Stop};
    SearchExit::Stopped(EngineStop {
        reason: Stop::Internal {
            message: why.into().try_into().expect("nonempty internal message"),
        },
        progress,
    })
}

/// Original generated search, without the standalone driver's diagnostic passes
pub struct ClaimSearch<'a> {
    /// The installed model the search runs, by name: the request's own model for a runner
    /// built for one run, or the label a cached runner's one model carries
    /// ([`crate::EXIT_MODEL_ENV`]); the claim still answers the request
    pub model: &'a str,
    /// The model and search to run
    pub request: &'a warpspec_abi::wire::claim::Request,
    /// Limits and key representation for this run
    pub storage: &'a crate::ResolvedStorage,
}
impl WithModel for ClaimSearch<'_> {
    type Out = Result<crate::HostExit>;

    fn run<P: Spec>(self) -> Self::Out {
        use crate::search::{Discoveries, RouteRefusal};
        use crate::{HostExit, Registers, SeenStates};
        use warpspec_abi::wire::claim::{BfsExit, ExitClaim, Progress, SearchExit, Stop};
        let request = self.request;
        let meta = P::meta();
        if request.words.get() != P::words() as u64 || self.model != meta.name {
            bail!("request does not identify the installed model");
        }
        let mut seen = Discoveries::<P>::new(self.storage)?;
        let _effects = crate::rt::Ending::guard();
        let outcome = match RouteRefusal::of::<P>() {
            Some(RouteRefusal(why)) => claim_refusal(why, Progress::BeforeInit),
            None => crate::search::run::<P>(&mut seen, request, self.storage)?,
        };
        // any non-unsettled, non-internal outcome reached after a declined value-core operation
        // or invalid handle cannot prove TLC's verdict, counts, or fault; replace it before
        // admitting the claim
        let conclusive_stop = match &outcome {
            SearchExit::Stopped(stop) => match stop.reason {
                Stop::Unsettled { .. } | Stop::Internal { .. } => seen.walks.handoff.is_none(),
                Stop::Capacity { .. } | Stop::Encoding { .. } | Stop::Fork { .. } | Stop::Refusal { .. } => false,
            },
            SearchExit::Startup(_) | SearchExit::Bfs(_) | SearchExit::Dfid(_)
            | SearchExit::Continue(_) | SearchExit::Simulate(_) => false,
        };
        // the states of an answer, a fork and a kept behavior name values by handle, so the arena
        // goes with them
        let carries_arena = match &outcome {
            SearchExit::Stopped(stop) => {
                matches!(stop.reason, Stop::Fork { .. })
                    || (seen.walks.handoff.is_some() && !seen.walks.behaviors.is_empty())
            }
            SearchExit::Bfs(BfsExit::Paused(_)) => false,
            SearchExit::Startup(_) | SearchExit::Bfs(_) | SearchExit::Dfid(_)
            | SearchExit::Continue(_) | SearchExit::Simulate(_) => true,
        };
        let arena = match meta.intern {
            Some(h) if carries_arena => h.checkpoint().map(Some),
            Some(h) if !conclusive_stop => (h.unanswered)().map_or(Ok(None), Err),
            Some(_) | None => Ok(None),
        };
        let (outcome, arena) = match arena {
            Ok(arena) => (outcome, arena),
            Err(why) => {
                seen.walks = Default::default();
                (why.into_stop(Progress::Unavailable), None)
            }
        };
        let mut claim = ExitClaim::new(request.clone(), outcome)?.with_elapsed(seen.elapsed);
        if let Some(dispatch) = seen.dispatch {
            claim = claim.with_dispatch(dispatch);
        }
        let stopped = matches!(claim.outcome(), SearchExit::Stopped(_));
        if stopped && !claim.ran_out() {
            let walks = seen.walks.of_stop();
            return HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {})?
                .with_state(arena, None).with_walks(walks.handoff, walks.behaviors);
        }
        // the search records the index it ended with wherever it opened a checkpoint
<<<<<<< HEAD
        let checkpoint = seen.checkpoint.as_ref().zip(seen.index).map(|(ck, index)| ck.summary(index, seen.elapsed));
        if matches!(claim.outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
            return Ok(HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {})?
||||||| 3e86a7b80
        let checkpoint = seen.checkpoint.as_ref().zip(seen.index).map(|(ck, index)| ck.summary(index));
        if matches!(claim.outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
            return Ok(HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {})?
=======
        let checkpoint = seen.checkpoint.as_ref().zip(seen.index).map(|(ck, index)| ck.summary(index));
        let registers = match crate::rt::finish() {
            Some(effects) if meta.runtime.is_some() => Registers::Recorded(effects),
            Some(_) | None => Registers::Unchanged {},
        };
        if stopped || matches!(claim.outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
            return Ok(HostExit::admit(claim, registers, SeenStates::Unavailable {})?
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                .with_state(arena, checkpoint));
        }
        let index = seen.index;
        let liveness = seen.liveness.take();
<<<<<<< HEAD
        // the interpreter repeats Init to confirm a failure there, and records it itself
        let graph = match claim.outcome() {
            SearchExit::Bfs(BfsExit::InitFailure(_)) => None,
            _ => seen.graph.take().map(warpspec_abi::wire::graph::GraphWriter::finish),
        };
||||||| 3e86a7b80
=======
        let behaviors = std::mem::take(&mut seen.walks.behaviors);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let states = if matches!(claim.outcome(), SearchExit::Simulate(_)) {
            SeenStates::NotTracked {}
        } else if request.seen_states {
            SeenStates::Recorded { states: seen.into_words()? }
        } else {
            SeenStates::Verify {}
        };
        HostExit::admit(claim, registers, states)?
            .with_state(arena, checkpoint)
            .with_index(index)
            .with_liveness(liveness)
<<<<<<< HEAD
            .with_graph(graph))
||||||| 3e86a7b80
            .with_liveness(liveness))
=======
            .with_walks(None, behaviors)
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }
}
