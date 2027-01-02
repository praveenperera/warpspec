//! What TLC leaves in its registers as it prints a trace in the middle of a search
//!
//! Under `-continue` TLC prints the trace to a false invariant as it meets it, then searches on.
//! It finds the states of the trace by running Init and Next again
//! ([`warpspec_abi::trace_recovery`]), and the rest of the search reads the registers that
//! leaves. The interpreter recovers the trace again as it confirms the claim and prints what TLC
//! prints, so this recovery prints nothing

use warpspec_abi::check_order::CheckMode;
use warpspec_abi::trace_recovery::{ExpandedState, InvariantSite, RecoveryPhase, SpecFeatures, TraceFailure, recovery_requirements};

use super::Discoveries;
use super::action::Action;
use super::lineage::Lineage;
use super::row::RowStop;
use super::visited::{IndexStop, Visited};
use crate::generated::Spec;
use crate::rt;

const INIT: &str = "a continued search after a trace whose recovery runs an Init that reads a TLC register";
const LOST: &str = "a continued search after a trace whose recovery builds other states, as the registers it reads changed";
const UNKNOWN: &str = "a continued search of a model that does not separate Next's register writes from its checks'";

/// Writes what TLC's recovery of the trace to `end` writes, a successor of discovery `parent` at
/// which an invariant is false
pub(super) fn recover<P: Spec>(
    seen: &Discoveries<P>,
    table: &Visited,
    lineage: &Lineage,
    parent: u64,
    end: &P::St,
) -> Result<(), RowStop> {
    let Some(runtime) = P::meta().runtime else { return Ok(()) };
    let writes = match runtime.recovery {
        Some(effects) => runtime.one_worker || rt::init_writes(effects.seeds),
        None => runtime.one_worker,
    };
    if !writes {
        return Ok(());
    }
    let effects = runtime.recovery.ok_or(RowStop::Refusal(UNKNOWN))?;
    let path = lineage.path(parent).map_err(storage)?;
    let from = if path.steps.is_empty() { ExpandedState::Initial } else { ExpandedState::Reached };
    let failure = TraceFailure::Invariant(InvariantSite::Successor(from));
    let takes = recovery_requirements(CheckMode::Continue, failure, SpecFeatures::default());
    let actions = Action::all::<P>(effects.through);
    let state = |id: u64| {
        let id = usize::try_from(id).map_err(|e| storage(e.into()))?;
        seen.states.get(id).map_err(storage)
    };
    let (recovered, _) = rt::capture(|| {
        if takes.takes(RecoveryPhase::PrefixRecovery) {
            if !effects.recover_init() {
                return Err(RowStop::Refusal(INIT));
            }
            let mut from = path.root_id;
            for (level, &(_, id)) in (1..).zip(&path.steps) {
                let key = table.key::<P>(&state(id)?);
                step::<P>(&actions, &state(from)?, level, |built| table.key::<P>(built) == key)?;
                from = id;
            }
        }
        if takes.takes(RecoveryPhase::FinalActionRebuild) {
            let words = |state: &P::St| state.as_ref()[..P::words()].to_vec();
            let end = words(end);
            step::<P>(&actions, &state(parent)?, path.steps.len() as u64 + 1, |built| words(built) == end)?;
        }
        Ok(())
    });
    recovered
}

/// Runs the actions on `state`, whole, up to the first that gives the state TLC looks for
fn step<P: Spec>(actions: &[Action], state: &P::St, level: u64, is: impl Fn(&P::St) -> bool) -> Result<(), RowStop> {
    let outer = rt::nest(level);
    let mut found = false;
    for action in actions {
        // TLC applies no constraint here, so what the compiled ones did is undone
        let built = action.build::<P>(state, |built| {
            found |= is(built.state);
            false
        });
        if found || built.is_none() {
            found &= built.is_some();
            break;
        }
    }
    rt::unnest(outer);
    if found { Ok(()) } else { Err(RowStop::Refusal(LOST)) }
}

fn storage(error: color_eyre::Report) -> RowStop {
    RowStop::Storage(IndexStop::Error(error))
}
