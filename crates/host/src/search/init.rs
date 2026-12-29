//! TLC's walk over the initial states: each occurrence admitted and checked in the order Init
//! generated it

use std::collections::HashMap;
use std::mem::take;

use color_eyre::eyre::{Result, eyre};
use warpspec_abi::check_order::{CheckMode, Fate, InitBatch};
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::wire::claim::{
    Admission, BfsExit, Candidate, ContinueExit, DfidExit, Event, FatalEvent, Initial, InitExit, InitFault, InitTail,
    InitialCheck, Predicate, Progress, Request, Search, SearchExit, SimulationExit, UnkeyedInit, WalkEnd, WalkInit,
};

use super::evidence::{damaged, full, stopped};
use super::lineage::Lineage;
use super::row::{Rows, initial_property, kept_candidate, numbered, raised_atom, violations};
use super::visited::{Admitted, Visited};
use super::{Discoveries, InitEvidence, is_walk};
use crate::check_order::Item;
use crate::generated::{InitStop, Spec, claim_refusal as refusal};
use crate::init_order::{ClaimRoot, claim_progress, claim_roots};
use crate::liveness::claim::Recorder;

/// Search state mutated while admitting initial states
pub(super) struct Target<'a, P: Spec> {
    pub(super) seen: &'a mut Discoveries<P>,
    pub(super) table: &'a mut Visited,
    pub(super) lineage: &'a mut Lineage,
    pub(super) roots: &'a mut Vec<Candidate>,
}

/// Admits and checks every initial state, listing each in `target.roots`. None where they all pass
pub(super) fn admit<P: Spec>(
    target: Target<'_, P>,
    request: &Request,
    evidence: InitEvidence,
    rows: &mut Rows,
    mut live: Option<&mut Recorder<P>>,
) -> Result<Option<SearchExit>> {
    let Target { seen, table, lineage, roots } = target;
    let meta = P::meta();
    let mode = rows.mode;
    let batch = mode.init_batch() == InitBatch::Whole;
    let walk = is_walk(request);
    let allow_omitted = evidence == InitEvidence::AllowOmittedPruned && P::unkeyed_init().is_empty();
    let exits = |exit: Result<SearchExit>| exit.map(Some);
    let init_failure = |checked: Vec<Candidate>, earlier: Vec<Event>, failure: InitFault| -> Result<SearchExit> {
        let tail = if batch {
            InitTail::Batch {
                remaining: meta
                    .init_generated
                    .checked_sub(checked.len() as u64)
                    .ok_or_else(|| eyre!("invalid Init batch"))?,
            }
        } else {
            InitTail::Immediate
        };
        let exit = InitExit { checked, tail, failure };
        Ok(if batch {
            SearchExit::Dfid(DfidExit::InitFailure(exit))
        } else if mode == CheckMode::Continue {
            SearchExit::Continue(ContinueExit::Interrupted { earlier, terminal: Box::new(FatalEvent::Init(exit)) })
        } else {
            SearchExit::Bfs(BfsExit::InitFailure(exit))
        })
    };
    let mut root_ids = HashMap::new();
    for (at, item) in claim_roots::<P>(mode) {
        let ordinal = u64::from(at);
        // histories require every root, but a walk names the failing state by its
        // original place in the batch, including any passing pruned states before it
        if !walk {
            let listed = roots.len() as u64;
            if ordinal < listed {
                return Ok(Some(damaged("duplicate or out-of-order Init occurrence")));
            }
            if ordinal > listed {
                if allow_omitted {
                    let placeholder = Candidate { state: vec![0; P::words()], admission: Admission::Pruned };
                    roots.resize(ordinal as usize, placeholder);
                } else {
                    return Ok(Some(refusal(
                        "missing Init occurrence",
                        claim_progress::<P>(mode, listed, seen.states.len()),
                    )));
                }
            }
        }
        let (state, init_index, fate) = match item {
            ClaimRoot::Listed(Item::Kept(index)) => (P::init()[index], Some(index), Fate::Kept),
            ClaimRoot::Listed(Item::Pruned(_)) => return Ok(Some(refusal(
                "missing pruned Init state",
                claim_progress::<P>(mode, roots.len() as u64, seen.states.len()),
            ))),
            ClaimRoot::Unkeyed(UnkeyedInit::Pruned { state, .. }) => {
                if state.len() != P::words() {
                    return Ok(Some(damaged("invalid pruned initial row")));
                }
                let mut padded = vec![0; P::W];
                padded[..P::words()].copy_from_slice(&state);
                roots.push(Candidate { state, admission: Admission::Pruned });
                (P::load(&padded), None, Fate::Pruned)
            }
            ClaimRoot::Unkeyed(UnkeyedInit::Constraint { state, which, fault, .. }) => {
                if !matches!(meta.init_error, Some(InitStop::Constraint(_)))
                    || ordinal + 1 != meta.init_generated || state.len() != P::words()
                {
                    return Ok(Some(damaged("invalid initial constraint failure")));
                }
                roots.push(Candidate { state, admission: Admission::BeforeInsertion });
                return exits(init_failure(take(roots), take(&mut rows.events),
                    InitFault::Check(InitialCheck::Constraint { which, fault })));
            }
            ClaimRoot::Unkeyed(UnkeyedInit::View { state, fault, .. }) => {
                if !meta.view || meta.init_error != Some(InitStop::View) || ordinal + 1 != meta.init_generated {
                    return Ok(Some(damaged("invalid initial VIEW failure")));
                }
                if mode != CheckMode::Bfs {
                    return Ok(Some(refusal("unsupported initial VIEW failure", Progress::Unavailable)));
                }
                roots.push(Candidate { state, admission: Admission::BeforeInsertion });
                return Ok(Some(SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                    checked: take(roots),
                    tail: InitTail::Immediate,
                    failure: InitFault::Check(InitialCheck::View { fault }),
                }))));
            }
        };
        let pending = if !walk && fate == Fate::Kept {
            table.start_row(seen.states.len());
            let slot = match seen.admit_for_check(table, mode, state) {
                Ok(slot) => slot,
                Err(stop) => return exits(full(stop)),
            };
            let mut admitted = slot.admission();
            // a claim always lists every root, so a repeated one needs its number
            let key = table.key::<P>(&state);
            match admitted {
                Admitted::New => {
                    root_ids.insert(key, seen.states.len() as u64 - 1);
                    let init_index = u32::try_from(init_index.ok_or_else(|| eyre!("missing Init state index"))?)?;
                    lineage.push_root(ordinal, init_index)?;
                }
                Admitted::Repeat(None) => admitted = Admitted::Repeat(root_ids.get(&key).copied()),
                Admitted::Repeat(Some(_)) => {}
            }
            roots.push(kept_candidate::<P>(&state, admitted)?);
            if let Admitted::Repeat(discovery) = admitted {
                if let Some(recorder) = live.as_deref_mut() {
                    recorder.alias(u32::try_from(numbered(discovery)?)?, &state)?;
                }
                continue;
            }
            if let Some(recorder) = live.as_deref_mut()
                && let Some(raised) = recorder.admit(&state, true)?
            {
                return exits(match raised_atom::<P>(&raised) {
                    Ok((which, fault)) => init_failure(take(roots), take(&mut rows.events), InitFault::Check(InitialCheck::Atom { which, fault })),
                    Err(stop) => stopped(seen, stop, claim_progress::<P>(mode, ordinal + 1, seen.states.len())),
                });
            }
            Some(slot)
        } else {
            None
        };
        let checks = match violations::<P>(mode, true, &state) {
            Ok(checks) => checks,
            Err(stop) => {
                let progress = if walk {
                    Progress::Unavailable
                } else {
                    claim_progress::<P>(mode, ordinal + 1, seen.states.len())
                };
                return exits(stopped(seen, stop, progress));
            }
        };
        for (which, predicate) in checks {
            let failure = InitialCheck::Invariant {
                which,
                fate,
                predicate,
            };
            match request.search {
                // a continued search records no encoding limit that ends it
                Search::Continue if matches!(predicate, Predicate::EncodingOverflow { .. }) => {
                    return Ok(Some(refusal("missing initial invariant evidence", claim_progress::<P>(mode, ordinal + 1, seen.states.len()))));
                }
                // a walk's replay reads only a false invariant
                Search::Generate(_) | Search::Simulate(_) if predicate == (Predicate::Unclassified {}) => {
                    return Ok(Some(refusal("missing initial invariant evidence", Progress::Unavailable)));
                }
                Search::Continue if predicate == (Predicate::Violated {}) => {
                    rows.events.push(Event::Initial { ordinal, failure });
                }
                Search::Bfs | Search::Dfid { .. } | Search::Continue => return exits(init_failure(take(roots), take(&mut rows.events), InitFault::Check(failure))),
                Search::Generate(_) | Search::Simulate(_) => {
                    return Ok(Some(SearchExit::Simulate(SimulationExit {
                        stats: WalkStats {
                            initial: meta.init_generated,
                            generated: meta.init_generated,
                            completed_walks: 0,
                            max_depth_reached: 0,
                            total_depth: 0,
                        },
                        end: WalkEnd::Init(WalkInit::Check {
                            initial: Initial {
                                ordinal,
                                state: state.as_ref()[..P::words()].to_vec(),
                            },
                            failure,
                        }),
                    })));
                }
            }
        }
        match initial_property::<P>(rows.properties, &state, fate, &mut rows.bits) {
            Ok(None) => {}
            Ok(Some(failure)) => return exits(init_failure(take(roots), take(&mut rows.events), InitFault::Check(failure))),
            Err(stop) => return exits(stopped(seen, stop, claim_progress::<P>(mode, ordinal + 1, seen.states.len()))),
        }
        if let Some(slot) = pending && let Err(stop) = slot.finish() {
            return exits(full(stop));
        }
    }
    // a streamed Init raises only after the whole emitted prefix has passed its checks
    if matches!(meta.init_error, Some(InitStop::Constraint(_))) {
        return Ok(Some(damaged("missing initial constraint candidate")));
    }
    if let Some(InitStop::Generation { fault, .. }) = meta.init_error {
        if roots.len() as u64 != meta.init_generated {
            return Ok(Some(damaged("incomplete Init prefix before generation fault")));
        }
        return exits(init_failure(take(roots), take(&mut rows.events), InitFault::Generation(fault)));
    }
    if !walk && allow_omitted && meta.init_error.is_none() && (roots.len() as u64) < meta.init_generated {
        let placeholder = Candidate { state: vec![0; P::words()], admission: Admission::Pruned };
        roots.resize(meta.init_generated as usize, placeholder);
    }
    Ok(None)
}
