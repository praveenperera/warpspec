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
    pub storage: &'a crate::Storage,
}
impl WithModel for ClaimSearch<'_> {
    type Out = Result<crate::HostExit>;

    fn run<P: Spec>(self) -> Self::Out {
        use crate::search::{Discoveries, RouteRefusal};
        use crate::{HostExit, Registers, SeenStates};
        use warpspec_abi::wire::claim::{ExitClaim, Progress, SearchExit, Stop};
        let request = self.request;
        let meta = P::meta();
        if request.words.get() != P::words() as u64 || self.model != meta.name {
            bail!("request does not identify the installed model");
        }
        let mut seen = Discoveries::<P>::new(self.storage)?;
        let outcome = match RouteRefusal::of::<P>() {
            Some(RouteRefusal(why)) => claim_refusal(why, Progress::BeforeInit),
            None => crate::search::run::<P>(&mut seen, request, self.storage)?,
        };
        // any non-unsettled, non-internal outcome reached after a declined value-core operation
        // or invalid handle cannot prove TLC's verdict, counts, or fault; replace it before
        // admitting the claim
        let conclusive_stop = match &outcome {
            SearchExit::Stopped(stop) => match stop.reason {
                Stop::Unsettled { .. } | Stop::Internal { .. } => seen.walk_fault.is_none(),
                Stop::Capacity { .. } | Stop::Encoding { .. } | Stop::Fork { .. } | Stop::Refusal { .. } => false,
            },
            SearchExit::Startup(_) | SearchExit::Bfs(_) | SearchExit::Dfid(_)
            | SearchExit::Continue(_) | SearchExit::Simulate(_) => false,
        };
        let outcome = if !conclusive_stop && let Some(why) = meta.intern.and_then(|h| (h.unanswered)()) {
            seen.walk_fault = None;
            why.into_stop(Progress::Unavailable)
        } else {
            outcome
        };
        let mut claim = ExitClaim::new(request.clone(), outcome)?;
        if let Some(dispatch) = seen.dispatch {
            claim = claim.with_dispatch(dispatch);
        }
        if let SearchExit::Stopped(stop) = claim.outcome() {
            let arena = match stop.reason {
                Stop::Fork { .. } => meta.intern.map(|h| (h.export)()),
                Stop::Capacity { .. } | Stop::Encoding { .. } | Stop::Refusal { .. }
                | Stop::Internal { .. } | Stop::Unsettled { .. } => None,
            };
            return HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {})?
                .with_state(arena, None).with_walk_fault(seen.walk_fault);
        }
        // the search records the index it ended with wherever it opened a checkpoint
        let checkpoint = seen.checkpoint.as_ref().zip(seen.index).map(|(ck, index)| ck.summary(index));
        if matches!(claim.outcome(), SearchExit::Bfs(warpspec_abi::wire::claim::BfsExit::Paused(_))) {
            return Ok(HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {})?
                .with_state(None, checkpoint));
        }
        let registers = if meta.runtime.is_some() {
            Registers::Recorded {
                entries: crate::rt::snapshot().into_iter().collect(),
            }
        } else {
            Registers::Unchanged {}
        };
        let index = seen.index;
        let liveness = seen.liveness.take();
        let states = if matches!(claim.outcome(), SearchExit::Simulate(_)) {
            SeenStates::NotTracked {}
        } else if request.seen_states {
            SeenStates::Recorded { states: seen.into_words()? }
        } else {
            SeenStates::Verify {}
        };
        let arena = meta.intern.map(|h| (h.export)());
        Ok(HostExit::admit(claim, registers, states)?
            .with_state(arena, checkpoint)
            .with_index(index)
            .with_liveness(liveness))
    }
}
