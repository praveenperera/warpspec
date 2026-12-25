//! Unreduced concrete-state temporal search under SYMMETRY (`TemporalGraph::FullStates`)
//!
//! After the reduced orbit search finishes safety checks with TLC's symmetry-reduced counts,
//! this pass explores every concrete state (keyed on raw state words without symmetry
//! canonicalization), checking only temporal properties and fairness while leaving invariants,
//! initial/action properties, deadlock, and runtime effects alone

use color_eyre::eyre::{Result, bail, eyre};
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::wire::LivenessStats;
use warpspec_abi::wire::claim::Lasso;

use super::evidence::lasso_from_lineage;
use super::frontier::Discovered;
use super::lineage::Lineage;
use super::visited::{Admitted, IndexStop, Numbering, Visited};
use crate::Storage;
use crate::check_order::Item;
use crate::generated::{BuildOutcome, OrderedWalk, Spec};
use crate::init_order::{ClaimRoot, claim_roots};
use crate::liveness::claim::{Generated, Next, Recorder};

/// Outcome of the unreduced concrete-state liveness pass
pub(super) enum Outcome {
    Passed { stats: LivenessStats },
    Lasso { lasso: Lasso, stats: LivenessStats },
    Full(IndexStop),
}

struct MuteGuard(Option<crate::rt::Mute>);

impl MuteGuard {
    fn enter<P: Spec>() -> Self {
        if P::meta().runtime.is_some() {
            Self(Some(crate::rt::mute(crate::rt::Mute::All)))
        } else {
            Self(None)
        }
    }
}

impl Drop for MuteGuard {
    fn drop(&mut self) {
        if let Some(prev) = self.0 {
            crate::rt::mute(prev);
        }
    }
}

fn unreduced_stop(what: &str) -> color_eyre::eyre::Report {
    crate::HostStop::unsupported(format!(
        "under the SYMMETRY, the search over every state for the temporal PROPERTIES met an error on a state the search by orbits did not stand for, which TLC never reaches: {what}"
    ))
    .into()
}

/// Checks temporal PROPERTIES over the full concrete state graph
pub(super) fn check<P: Spec>(storage: &Storage) -> Result<Outcome> {
    let meta = P::meta();
    if meta.runtime.is_some_and(|rt| rt.one_worker) {
        return Err(crate::HostStop::unsupported(
            "temporal PROPERTIES under SYMMETRY cannot run a second pass when the model writes TLC registers or random draws",
        )
        .into());
    }
    let _mute = MuteGuard::enter::<P>();
    let spill = storage.live_spill()?;
    let mut recorder = Recorder::<P>::new_full_states(&spill)?;
    let mut table = Visited::new_concrete::<P>(storage, Numbering::Numbered)?;
    let mut states = Discovered::<P>::new(storage.state_spill().as_ref())?;
    let mut lineage = Lineage::new(storage.lineage_spill().as_ref())?;

    let mut gen_all = meta.init_generated;
    let mut gen_kept = 0u64;
    for (at, item) in claim_roots::<P>(CheckMode::Bfs) {
        let ordinal = u64::from(at);
        let (state, init_index) = match item {
            ClaimRoot::Listed(Item::Kept(index)) => (P::init()[index], index),
            ClaimRoot::Listed(Item::Pruned(_)) | ClaimRoot::Unkeyed(_) => continue,
        };
        gen_kept = gen_kept.checked_add(1).ok_or_else(|| eyre!("generated count overflow"))?;
        table.start_row(states.len());
        match table.admit::<P>(states.len() as u64, &state) {
            Ok(Admitted::New) => {
                states.push(&state)?;
                lineage.push_root(ordinal, u32::try_from(init_index)?)?;
                if recorder.admit(&state, true)?.is_some() {
                    return Err(unreduced_stop("evaluating a temporal property on an initial state"));
                }
            }
            Ok(Admitted::Repeat(_)) => {}
            Err(stop) => return Ok(Outcome::Full(stop)),
        }
    }
    recorder.start()?;

    let init_count = states.len() as u64;
    let mut expanded = 0usize;
    let mut level_end = states.len();
    let mut level = 1u64;
    table.start_level(level_end);

    let mut kept: Vec<(u32, P::St)> = Vec::new();
    while expanded < states.len() {
        if expanded == level_end {
            level += 1;
            level_end = states.len();
            table.start_level(level_end);
            states.start_level(true);
            states.drop_before(expanded);
        }
        let index = expanded;
        let state = states.get(index)?;
        if meta.runtime.is_some() {
            crate::rt::set_level(level);
            crate::rt::expand_begin();
        }
        kept.clear();
        table.start_row(states.len());
        let mut row_kept = 0u64;
        let mut build_failed: Option<&'static str> = None;
        let mut storage_stop: Option<IndexStop> = None;
        let mut host_err: Option<color_eyre::eyre::Report> = None;

        let walked = P::ordered_builds(&state, &mut |b| {
            if b.copies == 0 {
                build_failed = Some("malformed build evidence");
                return true;
            }
            match b.outcome {
                BuildOutcome::Kept => {
                    for _ in 0..b.copies {
                        let kept_ord = row_kept;
                        row_kept += 1;
                        gen_all = gen_all.saturating_add(1);
                        gen_kept = gen_kept.saturating_add(1);
                        let t = *b.state;
                        match table.admit::<P>(states.len() as u64, &t) {
                            Ok(Admitted::New) => {
                                let id = match u32::try_from(states.len()) {
                                    Ok(id) => id,
                                    Err(_) => {
                                        host_err = Some(eyre!("checker error: the liveness graph has over 2^32 states"));
                                        return true;
                                    }
                                };
                                if let Err(e) = states.push(&t) {
                                    host_err = Some(e);
                                    return true;
                                }
                                if let Err(e) = lineage.push(index as u64, kept_ord) {
                                    host_err = Some(e);
                                    return true;
                                }
                                match recorder.admit(&t, false) {
                                    Ok(None) => {}
                                    Ok(Some(_)) => {
                                        host_err = Some(unreduced_stop("evaluating a temporal property"));
                                        return true;
                                    }
                                    Err(e) => {
                                        host_err = Some(e);
                                        return true;
                                    }
                                }
                                kept.push((id, t));
                            }
                            Ok(Admitted::Repeat(Some(id))) => match u32::try_from(id) {
                                Ok(id) => kept.push((id, t)),
                                Err(_) => {
                                    host_err = Some(eyre!("checker error: discovery id overflow"));
                                    return true;
                                }
                            },
                            Ok(Admitted::Repeat(None)) => {
                                host_err = Some(eyre!("checker error: unnumbered visited set in liveness"));
                                return true;
                            }
                            Err(stop) => {
                                storage_stop = Some(stop);
                                return true;
                            }
                        }
                    }
                    false
                }
                BuildOutcome::Pruned { .. } => {
                    gen_all = gen_all.saturating_add(u64::from(b.copies));
                    false
                }
                BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                    build_failed = Some("computing a successor");
                    true
                }
            }
        });

        if let Some(stop) = storage_stop {
            return Ok(Outcome::Full(stop));
        }
        if let Some(e) = host_err {
            return Err(e);
        }
        if let Some(why) = build_failed {
            return Err(unreduced_stop(why));
        }
        if matches!(walked, OrderedWalk::Missing | OrderedWalk::Malformed) {
            bail!("checker error: missing original build evidence in unreduced liveness");
        }

        let initial = (index as u64) < init_count;
        match recorder.expanded(index as u32, &state, initial, &kept)? {
            Next::Passed => {}
            Next::Atom(_) => return Err(unreduced_stop("evaluating a temporal property")),
            Next::Safety { .. } => return Err(unreduced_stop("a safety-temporal violation")),
        }
        expanded += 1;
    }

    let threads = storage.workers.map_or(1, std::num::NonZeroUsize::get);
    let generated = Generated { all: gen_all, kept: gen_kept };
    let (cycle, stats) = recorder.finish(threads, generated)?;
    match cycle {
        None => Ok(Outcome::Passed { stats }),
        Some(cycle) => {
            let lasso = lasso_from_lineage::<P>(&lineage, &table, meta.live.checks[cycle.check].0, &cycle)?;
            Ok(Outcome::Lasso { lasso, stats })
        }
    }
}
