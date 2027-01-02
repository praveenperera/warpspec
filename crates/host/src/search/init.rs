//! TLC's walk over the initial states: each occurrence admitted and checked in the order Init
//! generated it

use std::collections::HashMap;
use std::mem::take;

use color_eyre::eyre::{Result, eyre};
use warpspec_abi::check_order::{CheckMode, Fate, InitBatch};
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::wire::claim::{
    Admission, BfsExit, ContinueExit, DfidExit, Event, FatalEvent, Initial, InitExit, InitFault, InitTail,
    InitialCheck, Predicate, Progress, Request, Search, SearchExit, SimulationExit, UnkeyedInit, WalkEnd, WalkInit,
};

use warpspec_abi::wire::envelope::WalkFound;

use super::evidence::{damaged, full, stopped};
use super::lineage::Lineage;
use super::orbits::OrbitSteps;
use super::roots::Occurrences;
use super::row::{Rows, initial_property, numbered, raised_atom, violations};
use super::visited::{Admitted, Visited};
use super::{Discoveries, InitEvidence};
use crate::check_order::Item;
use crate::check_order::walk::hand_over_init;
use crate::generated::{Fp128, InitStop, Spec, claim_refusal as refusal};
use crate::init_order::{ClaimRoot, claim_progress, claim_roots};
use crate::liveness::claim::{Recorder, initial_atom};

/// Search state mutated while admitting initial states
pub(super) struct Target<'a, P: Spec> {
    pub(super) seen: &'a mut Discoveries<P>,
    pub(super) table: &'a mut Visited,
    pub(super) lineage: &'a mut Lineage,
    pub(super) roots: &'a mut Occurrences,
}

/// The discovery behind each key of an initial state, for a store that numbers none. Built only
/// once an initial state repeats
struct RootIds(HashMap<Fp128, u64>);

impl RootIds {
    /// The keys of the roots `lineage` holds
    fn of<P: Spec>(table: &Visited, lineage: &Lineage) -> Result<Self> {
        let mut ids = Self(HashMap::with_capacity(usize::try_from(lineage.roots())?));
        for id in 0..lineage.roots() {
            let state = lineage
                .root_init_index(id)
                .and_then(|at| P::init().get(at as usize))
                .ok_or_else(|| eyre!("missing Init state index"))?;
            ids.add::<P>(table, state, id);
        }
        Ok(ids)
    }

    fn add<P: Spec>(&mut self, table: &Visited, state: &P::St, id: u64) {
        self.0.insert(table.key::<P>(state), id);
    }
}

/// Admits and checks every initial state, recording each in `target.roots`. None where they all pass
pub(super) fn admit<P: Spec>(
    target: Target<'_, P>,
    request: &Request,
    evidence: InitEvidence,
    rows: &mut Rows,
    mut live: Option<&mut Recorder<P>>,
    orbits: Option<OrbitSteps>,
) -> Result<Option<SearchExit>> {
    let Target { seen, table, lineage, roots } = target;
    let meta = P::meta();
    let mode = rows.mode;
    let batch = mode.init_batch() == InitBatch::Whole;
    let walk = match &request.search {
        Search::Simulate(w) | Search::Generate(w) => Some(w),
        Search::Bfs | Search::Dfid { .. } | Search::Continue => None,
    };
    let allow_omitted = evidence == InitEvidence::AllowOmittedPruned && P::unkeyed_init().is_empty();
    let exits = |exit: Result<SearchExit>| exit.map(Some);
    let init_failure = |checked: Occurrences, earlier: Vec<Event>, failure: InitFault| -> Result<SearchExit> {
        let checked = checked.into_candidates::<P>()?;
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
    let mut root_ids: Option<RootIds> = None;
    for (at, item) in claim_roots::<P>(mode) {
        let ordinal = u64::from(at);
        // histories require every root, but a walk names the failing state by its
        // original place in the batch, including any passing pruned states before it
        if walk.is_none() {
            let listed = roots.len();
            if ordinal < listed {
                return Ok(Some(damaged("duplicate or out-of-order Init occurrence")));
            }
            if ordinal > listed {
                if allow_omitted {
                    roots.omit_to(ordinal);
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
            ClaimRoot::Listed(Item::Pruned(_)) if let Some(w) = walk => {
                return Ok(Some(hand_over_init::<P>(w, WalkFound::Undecided, &mut seen.walks)));
            }
            ClaimRoot::Listed(Item::Pruned(_)) => return Ok(Some(refusal(
                "missing pruned Init state",
                claim_progress::<P>(mode, roots.len(), seen.states.len()),
            ))),
            ClaimRoot::Unkeyed(UnkeyedInit::Pruned { state, .. }) => {
                if state.len() != P::words() {
                    return Ok(Some(damaged("invalid pruned initial row")));
                }
                let mut padded = vec![0; P::W];
                padded[..P::words()].copy_from_slice(&state);
                roots.push_unkeyed(state, Admission::Pruned);
                // a walk checks its invariants before the CONSTRAINT prunes the state
                let fate = if mode.constraint_before_invariants() { Fate::Pruned } else { Fate::Kept };
                (P::load(&padded), None, fate)
            }
            ClaimRoot::Unkeyed(UnkeyedInit::Constraint { state, which, fault, .. }) => {
                if !matches!(meta.init_error, Some(InitStop::Constraint(_)))
                    || ordinal + 1 != meta.init_generated || state.len() != P::words()
                {
                    return Ok(Some(damaged("invalid initial constraint failure")));
                }
                roots.push_unkeyed(state, Admission::BeforeInsertion);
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
                roots.push_unkeyed(state, Admission::BeforeInsertion);
                return Ok(Some(SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                    checked: take(roots).into_candidates::<P>()?,
                    tail: InitTail::Immediate,
                    failure: InitFault::Check(InitialCheck::View { fault }),
                }))));
            }
        };
<<<<<<< HEAD
        if !walk && fate == Fate::Kept {
||||||| 3e86a7b80
        let pending = if !walk && fate == Fate::Kept {
=======
        let pending = if walk.is_none() && fate == Fate::Kept {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            table.start_row(seen.states.len());
            let admitted = match seen.admit(table, mode, state) {
                Ok(admitted) => admitted,
                Err(stop) => return exits(full(stop)),
            };
            let init_index = u32::try_from(init_index.ok_or_else(|| eyre!("missing Init state index"))?)?;
            match admitted {
                Admitted::New => {
                    if let Some(ids) = &mut root_ids {
                        ids.add::<P>(table, &state, seen.states.len() as u64 - 1);
                    }
                    lineage.push_root(ordinal, init_index)?;
                    roots.push_new(init_index);
                }
                Admitted::Repeat(discovery) => {
                    // a claim always lists every root, so a repeated one needs its number
                    let discovery = match discovery {
                        Some(discovery) => discovery,
                        None => {
                            let ids = match &mut root_ids {
                                Some(ids) => ids,
                                None => root_ids.insert(RootIds::of::<P>(table, lineage)?),
                            };
                            numbered(ids.0.get(&table.key::<P>(&state)).copied())?
                        }
                    };
                    roots.push_seen(init_index, discovery);
                    if let Some(recorder) = live.as_deref_mut() {
                        recorder.alias(u32::try_from(discovery)?, &state)?;
                    }
                    continue;
                }
            }
            let raised = match (live.as_deref_mut(), orbits) {
                (Some(recorder), _) => recorder.admit(&state, true)?,
                (None, Some(OrbitSteps::Made)) => initial_atom::<P>(&state),
                (None, Some(OrbitSteps::Undecided) | None) => None,
            };
            if let Some(raised) = raised {
                return exits(match raised_atom::<P>(&raised) {
                    Ok((which, fault)) => init_failure(take(roots), take(&mut rows.events), InitFault::Check(InitialCheck::Atom { which, fault })),
                    Err(stop) => stopped(seen, stop, claim_progress::<P>(mode, ordinal + 1, seen.states.len())),
                });
            }
        }
        let checks = match violations::<P>(mode, true, &state) {
            Ok(checks) => checks,
            Err(stop) => {
                let progress = if walk.is_some() {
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
                Search::Generate(ref w) | Search::Simulate(ref w) if predicate == (Predicate::Unclassified {}) => {
                    return Ok(Some(hand_over_init::<P>(w, WalkFound::Undecided, &mut seen.walks)));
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
        // a walk checks them on the kept states once every initial state passed its invariants
        if walk.is_some() {
            continue;
        }
        match initial_property::<P>(rows.properties, &state, fate, &mut rows.bits) {
            Ok(None) => {}
            Ok(Some(failure)) => return exits(init_failure(take(roots), take(&mut rows.events), InitFault::Check(failure))),
            Err(stop) => return exits(stopped(seen, stop, claim_progress::<P>(mode, ordinal + 1, seen.states.len()))),
        }
    }
    // a streamed Init raises only after the whole emitted prefix has passed its checks
    if matches!(meta.init_error, Some(InitStop::Constraint(_))) {
        return Ok(Some(damaged("missing initial constraint candidate")));
    }
    if let Some(InitStop::Generation { fault, .. }) = meta.init_error {
        if roots.len() != meta.init_generated {
            return Ok(Some(damaged("incomplete Init prefix before generation fault")));
        }
        return exits(init_failure(take(roots), take(&mut rows.events), InitFault::Generation(fault)));
    }
    if walk.is_none() && allow_omitted && meta.init_error.is_none() {
        roots.omit_to(meta.init_generated);
    }
    Ok(None)
}
