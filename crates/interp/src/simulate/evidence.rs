//! What a compiled simulation claims, and its verification: the claimed behavior is walked
//! again, every state and position compared, before its verdict stands

use std::collections::HashMap;

use super::walk::{Begin, start_behaviors, walk};
use super::{SimOptions, SimStats, WalkPlan, WalkResult, Walked, mean, rate};
use crate::check::{ClaimedRows, Pruner, SearchedEffects, Stop, Verdict, mismatch, replay_matches};
use crate::error::R;
use crate::eval::{Machine, Register, Stage};
use crate::startup::Started;
use crate::value::Value;
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::wire::claim;

pub(super) fn invalid() -> Stop {
    crate::check::stop(mismatch())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Position {
    pub(super) action: u64,
    pub(super) emission: u64,
}

impl From<&claim::Occurrence> for Position {
    fn from(o: &claim::Occurrence) -> Self {
        Self {
            action: u64::from(o.action),
            emission: o.emission,
        }
    }
}

pub(super) struct Transition {
    pub(super) position: Position,
    pub(super) state: Vec<Value>,
}

impl Transition {
    pub(super) fn verify(&self, m: &Machine<'_>, position: Position, state: &[Value]) -> R<()> {
        if self.position != position || !replay_matches(m.budget(), state.iter(), &self.state)? {
            return Err(mismatch());
        }
        Ok(())
    }
}

pub(super) enum Claimed {
    Init(claim::Check),
    Invariant(claim::Check),
    Deadlock,
    Next(Position, warpspec_abi::RaisedKind),
    /// A constraint raised on the successor there, whose state the claim does not carry
    Constraint(Position, claim::ConstraintKind, warpspec_abi::RaisedKind),
}

pub(super) struct Witness {
    /// Initial states Init generated, and how many of them the CONSTRAINT keeps
    pub(super) generated: u64,
    pub(super) kept: u64,
    pub(super) ordinal: u64,
    pub(super) initial: Vec<Value>,
    /// Whether the claim says what the behavior started from
    pub(super) start_known: bool,
    /// The registers as the behavior started, none where startup left them so
    pub(super) registers: Option<HashMap<Register, Value>>,
    pub(super) steps: Vec<Transition>,
    pub(super) successors: Vec<Transition>,
    pub(super) end: Claimed,
}

impl Witness {
    /// Whether drawing the kept state `draw` can give the claimed one, whose place counts the
    /// pruned states before it
    pub(super) fn draws(&self, draw: u64) -> bool {
        let pruned = self.generated.checked_sub(self.kept);
        let before = self.ordinal.checked_sub(draw);
        before
            .zip(pruned)
            .is_some_and(|(before, pruned)| before <= pruned)
    }

    /// Successors the failing step generated, counting one a constraint raised on
    pub(super) fn generated(&self) -> u64 {
        self.successors.len() as u64 + u64::from(matches!(self.end, Claimed::Constraint(..)))
    }

    /// Checks successor `at` of the failing step
    pub(super) fn successor(
        &self,
        m: &Machine<'_>,
        at: u64,
        position: Position,
        state: &[Value],
    ) -> R<()> {
        match (self.successors.get(at as usize), &self.end) {
            (Some(claimed), _) => claimed.verify(m, position, state),
            (None, Claimed::Constraint(claimed, ..))
                if at == self.successors.len() as u64 && *claimed == position =>
            {
                Ok(())
            }
            (None, _) => Err(mismatch()),
        }
    }
}

/// Admitted counts and, only on failure, the behavior to replay
pub(crate) struct Evidence {
    stats: WalkStats,
    /// How long the compiled walks took, by their own clock
    seconds: f64,
    /// Initial states the CONSTRAINT keeps, which a behavior draws from
    kept: u64,
    witness: Option<Witness>,
    done: SearchedEffects,
}

impl Evidence {
    pub(crate) fn decode(
        exit: &claim::SimulationExit,
        mut done: SearchedEffects,
        (kept, seconds): (u64, f64),
        mut decode: impl FnMut(&[u64]) -> Result<Vec<Value>, Stop>,
    ) -> Result<Self, Stop> {
        use claim::{ExpansionFault, InitialCheck, Predicate, SuccessorCheck, WalkEnd, WalkInit};
        let stats = exit.stats;
        let (initial, steps, successors, end) = match &exit.end {
            WalkEnd::Completed => {
                return Ok(Self {
                    stats,
                    seconds,
                    kept,
                    witness: None,
                    done,
                });
            }
            WalkEnd::Init(WalkInit::Check {
                initial,
                failure:
                    InitialCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    },
            }) => (initial, &[][..], &[][..], Claimed::Init(which.clone())),
            WalkEnd::Failure {
                path,
                successors,
                failure,
            } => {
                let end = match failure {
                    ExpansionFault::Deadlock => Claimed::Deadlock,
                    ExpansionFault::Next { occurrence, fault } => {
                        Claimed::Next(occurrence.into(), fault.raised)
                    }
                    ExpansionFault::Constraint {
                        occurrence,
                        constraint,
                        fault,
                    } => Claimed::Constraint(occurrence.into(), *constraint, fault.raised),
                    ExpansionFault::Check(SuccessorCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    }) if !successors.is_empty() => Claimed::Invariant(which.clone()),
                    _ => return Err(invalid()),
                };
                (
                    &path.initial,
                    path.steps.as_slice(),
                    successors.as_slice(),
                    end,
                )
            }
            _ => return Err(invalid()),
        };
        let start_known = !matches!(done.rows, ClaimedRows::Unsaid);
        let registers = match (std::mem::take(&mut done.rows), &end) {
            (ClaimedRows::Each(_), Claimed::Init(_)) => return Err(invalid()),
            (ClaimedRows::Each(mut rows), _) => rows.pop().map(|row| row.registers),
            (ClaimedRows::Unsaid | ClaimedRows::Alike, _) => None,
        };
        let state = decode(&initial.state)?;
        let mut transition = |step: &claim::Step| {
            Ok(Transition {
                position: (&step.occurrence).into(),
                state: decode(&step.state)?,
            })
        };
        Ok(Self {
            stats,
            seconds,
            kept,
            witness: Some(Witness {
                generated: stats.initial,
                kept,
                ordinal: initial.ordinal,
                initial: state,
                start_known,
                registers,
                steps: steps
                    .iter()
                    .map(&mut transition)
                    .collect::<Result<_, Stop>>()?,
                successors: successors
                    .iter()
                    .map(transition)
                    .collect::<Result<_, Stop>>()?,
                end,
            }),
            done,
        })
    }

    pub(crate) fn verify<'p>(
        self,
        m: &Machine<'p>,
        started: Started<'p>,
        plan: &WalkPlan,
    ) -> Result<WalkResult, Stop> {
        let stats = self.stats;
        let sim = &plan.options;
        let temporal_checks = started.plan.as_ref().map_or(0, |plan| plan.checks.len());
        // wire admission binds the completed count and depth bounds to this request
        // with deadlock checks enabled, only a full-depth behavior can complete
        if m.prog.check_deadlock
            && stats.completed_walks.checked_mul(sim.depth) != Some(stats.total_depth)
        {
            return Err(invalid());
        }
        let mut found = if let Some(w) = self.witness {
            let id = sim.replay.unwrap_or(stats.completed_walks);
            let depth = w.steps.len() as u64 + 1;
            if depth > sim.depth {
                return Err(invalid());
            }
            if let Claimed::Init(which) | Claimed::Invariant(which) = &w.end
                && !started
                    .props
                    .invariants
                    .ordered()
                    .any(|(k, _)| started.props.invariants.names(k, which))
            {
                return Err(invalid());
            }
            let replay = SimOptions {
                replay: Some(id),
                depth,
                ..sim.clone()
            };
            let rehearsal = m.rehearse_effects();
            let found = walk(
                m,
                started,
                &replay,
                plan.kind,
                &mut Vec::new(),
                Begin::Claimed(&w),
            )?;
            drop(rehearsal);
            if (self.done.registers.as_ref())
                .is_some_and(|left| *left != *m.registers.values.borrow())
            {
                return Err(invalid());
            }
            let prints = match w.end {
                Claimed::Init(_) => self.done.prints,
                Claimed::Invariant(_)
                | Claimed::Deadlock
                | Claimed::Next(..)
                | Claimed::Constraint(..) => self.done.prints.past_init(),
            };
            m.print_proposed(prints).map_err(crate::check::stop)?;
            // the model asks its constraints as it builds a successor, while TLC's simulator
            // asks its invariants and `[][A]_v` conjuncts first, so on that same successor the
            // replay may find one of those failing instead
            let checked_first = matches!(w.end, Claimed::Constraint(..))
                && matches!(
                    found.verdict,
                    Verdict::Violated { .. }
                        | Verdict::InvariantError { .. }
                        | Verdict::PropertyViolated { .. }
                        | Verdict::ActionPropertyError { .. }
                );
            let matches = match (&found.verdict, &w.end) {
                (Verdict::Violated { invariant }, Claimed::Init(which)) => {
                    found.stats.initial.is_none() && invariant == which.name.as_str()
                }
                (Verdict::Violated { invariant }, Claimed::Invariant(which)) => {
                    found.stats.initial.is_some() && invariant == which.name.as_str()
                }
                (Verdict::Deadlock, Claimed::Deadlock) => true,
                (Verdict::NextError { cause, .. }, Claimed::Next(_, raised)) => {
                    cause.raised_before_deadlock() && cause.raised() == *raised
                }
                (Verdict::NextError { cause, .. }, Claimed::Constraint(_, constraint, raised)) => {
                    cause.pruner().map(Pruner::kind) == Some(*constraint)
                        && cause.raised() == *raised
                }
                (_, Claimed::Constraint(..)) => checked_first,
                _ => false,
            };
            // replay retained one initial state, not the complete compiled vector
            let emissions = found
                .stats
                .states_generated
                .checked_sub(1)
                .ok_or_else(invalid)?;
            let available = stats.successors().ok_or_else(invalid)?;
            if !matches
                || found.walked.states().len()
                    != w.steps.len()
                        + 1
                        + usize::from(checked_first || matches!(w.end, Claimed::Invariant(_)))
                || available
                    .checked_sub(emissions)
                    .is_none_or(|n| n < stats.total_depth || (stats.completed_walks == 0 && n != 0))
            {
                return Err(invalid());
            }
            found
        } else {
            m.enter_stage(Stage::Search);
            m.print_proposed(self.done.prints.past_init())
                .map_err(crate::check::stop)?;
            start_behaviors(m);
            if let Some(left) = self.done.registers {
                *m.registers.values.borrow_mut() = left;
            }
            WalkResult {
                verdict: Verdict::Passed,
                stats: SimStats {
                    initial: Some((stats.initial, self.kept)),
                    ..Default::default()
                },
                trace: None,
                walked: Walked::Nothing,
            }
        };
        let seconds = self.seconds;
        found.stats = SimStats {
            initial: found.stats.initial.map(|_| (stats.initial, self.kept)),
            traces_completed: stats.completed_walks,
            states_generated: stats.generated,
            max_depth_reached: stats.max_depth_reached,
            mean_depth: mean(u128::from(stats.total_depth), stats.completed_walks),
            failing_trace: found.stats.failing_trace,
            seconds,
            states_per_s: rate(stats.generated, seconds),
            temporal_checks,
        };
        Ok(found)
    }
}
