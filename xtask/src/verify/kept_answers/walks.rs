//! What a search shows that TLC draws at random: each way it ended under several seeds, and the
//! parts of the answer that no seed changed

use std::collections::BTreeSet;
use std::convert::Infallible;
use std::fmt;

use serde::{Deserialize, Serialize};

use super::answer::{Answer, Aspect, Counts, Failure, Part, Register, State, Verdict, VerdictExit};
use super::record::{Mode, Search};
use super::replay::Replay;

/// Runs that must agree on a part before it counts as the only right one. Two random draws of two
/// traces agree half the time
const AGREE: usize = 8;

/// One way the search ended. A part that is null differs between TLC's runs, so an answer is not
/// held to it
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Ending {
    pub exit: VerdictExit,
    pub failure: Option<Failure>,
    pub trace: Trace,
    /// The trace's length. Only a deepening search has one: it meets a failure first at the least
    /// depth that has one
    pub states: Option<usize>,
    pub prints: Option<Vec<String>>,
    pub trace_prints: Option<Vec<String>>,
    pub registers: Option<Vec<Register>>,
}

/// What holds a build's trace to TLC
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Trace {
    /// Every run of TLC's showed this one, so a build must
    Only {
        states: Vec<State>,
        back_to: Option<usize>,
    },
    /// TLC showed several, so it replays the build's
    Replayed,
    /// TLC showed several, and cannot replay one of its own
    Unjudged(String),
}

impl fmt::Display for Ending {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.verdict().fmt(f)
    }
}

/// The part all `runs` have, if they have one
fn agreed<T: PartialEq>(runs: &[&Answer], part: impl Fn(&Answer) -> T) -> Option<T> {
    let (first, rest) = runs.split_first()?;
    let first = part(first);
    rest.iter().all(|run| part(run) == first).then_some(first)
}

impl Ending {
    /// Each ending of `answers`. `replay` lets TLC replay the trace of the one with that index
    pub fn each<E>(
        answers: &[Answer],
        search: Search,
        mut replay: impl FnMut(usize) -> Result<Replay, E>,
    ) -> Result<Vec<Self>, E> {
        let every: Vec<_> = answers.iter().collect();
        let mut verdicts: Vec<_> = answers.iter().map(Answer::verdict).collect();
        verdicts.sort();
        verdicts.dedup();
        let ending = |verdict: Verdict| {
            let runs: Vec<_> = (every.iter().copied())
                .filter(|run| run.verdict() == verdict)
                .collect();
            let length = agreed(&runs, |run| run.trace.len());
            let (trace, length) = match agreed(&runs, |run| (run.trace.clone(), run.back_to)) {
                Some((states, back_to)) if states.is_empty() || runs.len() >= AGREE => {
                    (Trace::Only { states, back_to }, length)
                }
                _ => {
                    let runs = (answers.iter().enumerate())
                        .filter(|(_, run)| run.verdict() == verdict && !run.trace.is_empty());
                    let own = Own::replayed(runs, length.is_none(), &mut replay)?;
                    let length = length.or_else(|| agreed(&own.legal, |run| run.trace.len()));
                    (own.judge(), length)
                }
            };
            let lines = |part: fn(&Answer) -> &Vec<String>| {
                agreed(&runs, |run| part(run).clone()).filter(|lines| {
                    runs.len() >= AGREE
                        || lines.is_empty() && every.iter().all(|a| part(a).is_empty())
                })
            };
            let registers = agreed(&runs, |run| run.registers.clone()).filter(|found| {
                let none = || every.iter().all(|run| run.registers.is_empty());
                runs.len() >= AGREE || found.is_empty() && none()
            });
            Ok(Self {
                exit: verdict.exit,
                failure: verdict.failure,
                states: length.filter(|_| search == Search::Deepening),
                trace,
                prints: lines(|run| &run.prints),
                trace_prints: lines(|run| &run.trace_prints),
                registers,
            })
        };
        verdicts.into_iter().map(ending).collect()
    }

    /// Whether more runs could still show that a part is not the only right one
    pub fn needs_more(answers: &[Answer]) -> bool {
        answers.iter().any(|one| {
            let runs: Vec<_> = (answers.iter())
                .filter(|run| run.verdict() == one.verdict())
                .collect();
            let shown = |agreed: Option<bool>| agreed == Some(false);
            let same = |part: fn(&Answer) -> (bool, String)| {
                shown(agreed(&runs, part).map(|(empty, _)| empty))
            };
            same(|run| (run.trace.len() < 2, format!("{:?}", run.trace)))
                || same(|run| (run.prints.is_empty(), run.prints.join("\n")))
                || same(|run| (run.trace_prints.is_empty(), run.trace_prints.join("\n")))
                || same(|run| (run.registers.is_empty(), format!("{:?}", run.registers)))
        })
    }

    pub fn verdict(&self) -> Verdict {
        Verdict {
            exit: self.exit,
            failure: self.failure.clone(),
        }
    }

    pub fn leaves_trace_open(&self, got: &Answer) -> bool {
        match &self.trace {
            Trace::Only { states, back_to } => *states != got.trace || *back_to != got.back_to,
            Trace::Replayed | Trace::Unjudged(_) => true,
        }
    }

    /// The parts of `got`, which ends this way, that are not TLC's
    pub fn differences(&self, got: &Answer, mode: Mode) -> Vec<Aspect> {
        let mut differs = self.as_shown_beside(got).differences(got, mode);
        let unjudged = match &self.trace {
            Trace::Replayed if got.trace.is_empty() => Some(Aspect::Part(Part::Trace)),
            Trace::Replayed => match got.replay {
                Replay::NotAsked | Replay::Unknown(_) => Some(Aspect::UnjudgedTrace),
                Replay::Legal | Replay::Illegal(_) => None,
            },
            Trace::Only { .. } | Trace::Unjudged(_) => None,
        };
        let length = (self.states.is_some_and(|states| states != got.trace.len()))
            .then_some(Aspect::Part(Part::Trace));
        for more in [unjudged, length].into_iter().flatten() {
            if !differs.contains(&more) {
                differs.push(more);
            }
        }
        differs
    }

    /// This ending, with `got`'s in each part that TLC's runs differ in
    fn as_shown_beside(&self, got: &Answer) -> Answer {
        let (trace, back_to) = match &self.trace {
            Trace::Only { states, back_to } => (states.clone(), *back_to),
            Trace::Replayed | Trace::Unjudged(_) => (got.trace.clone(), got.back_to),
        };
        // a report lists the prints of the search and of the trace in one sequence
        let printed = [&got.prints[..], &got.trace_prints].concat();
        let (prints, trace_prints) = match (&self.prints, &self.trace_prints) {
            (Some(prints), Some(again)) => (prints.clone(), again.clone()),
            (Some(prints), None) => {
                let again = printed.strip_prefix(&prints[..]).unwrap_or_default();
                (prints.clone(), again.to_vec())
            }
            (None, Some(again)) => {
                let searched = printed.strip_suffix(&again[..]).unwrap_or_default();
                (searched.to_vec(), again.clone())
            }
            (None, None) => (printed, Vec::new()),
        };
        Answer {
            exit: self.exit,
            counts: None::<Counts>,
            failure: self.failure.clone(),
            trace,
            back_to,
            prints,
            trace_prints,
            registers: (self.registers.clone()).unwrap_or_else(|| got.registers.clone()),
            replay: Replay::NotAsked,
        }
    }
}

/// The parts of `got` that `known`, the one run there is of a search, rules out. Where the search
/// is drawn, another trace is as right if TLC replays it, and what was printed on the way is open
pub(super) fn beside_one(known: &Answer, got: &Answer, search: Search, mode: Mode) -> Vec<Aspect> {
    let mut differs = if search.is_drawn() && got.replay == Replay::Legal {
        let known = std::slice::from_ref(known);
        let Ok(endings) = Ending::each(known, search, |_| Ok::<_, Infallible>(Replay::Legal));
        endings[0].differences(got, mode)
    } else {
        known.differences(got, mode)
    };
    if let Replay::Illegal(_) = got.replay {
        differs.push(Aspect::IllegalTrace);
    }
    if got.replay == Replay::Legal
        && names_other_values(search, &known.trace, &got.trace)
        && !differs.contains(&Aspect::Part(Part::Trace))
    {
        differs.push(Aspect::Part(Part::Trace));
    }
    differs
}

/// Whether the states of `got` have none of the names that those of `known` have, as where one shows
/// the cfg's `ALIAS` and the other the variables. TLC replays variables, so it does not see that.
/// A deepening search of TLC shows the `ALIAS` of an initial state only, so the names of a longer
/// trace are no other search's
pub(super) fn names_other_values(search: Search, known: &[State], got: &[State]) -> bool {
    match search {
        Search::Deepening if got.len() > 1 => return false,
        Search::Breadth
        | Search::Continue
        | Search::Deepening
        | Search::Simulate
        | Search::Generate => {}
    }
    let names = |states: &[State]| -> BTreeSet<Vec<String>> {
        (states.iter())
            .map(|state| state.keys().cloned().collect())
            .collect()
    };
    !known.is_empty() && !got.is_empty() && names(known).is_disjoint(&names(got))
}

/// Whether `got` shows another cycle than TLC does, which TLC replayed: any fair behavior that
/// violates the property is a right one
pub(super) fn shows_another_lasso(known: &Answer, got: &Answer) -> bool {
    got.replay == Replay::Legal && known.back_to.is_some() && got.back_to.is_some()
}

/// The parts of `got` that are not in `known`, where its cycle may be another. Rebuilding that one
/// prints other lines after the search's
pub(super) fn beside_lasso(known: &Answer, got: &Answer, mode: Mode) -> Vec<Aspect> {
    let printed = [&got.prints[..], &got.trace_prints].concat();
    let again = printed.strip_prefix(&known.prints[..]);
    Answer {
        trace: got.trace.clone(),
        back_to: got.back_to,
        trace_prints: again.unwrap_or_default().to_vec(),
        ..known.clone()
    }
    .differences(got, mode)
}

/// What TLC says of its own traces of one ending. Its deepening search can show a trace cut short
/// or with a state of another path, as it keeps its level from one initial state to the next
struct Own<'a> {
    legal: Vec<&'a Answer>,
    refused: Option<Replay>,
}

/// Traces of TLC's own that it may refuse before its replay counts as one that does not work here
const TRIES: usize = 4;

impl<'a> Own<'a> {
    /// Replays traces of `runs` until one is legal, or `all` of them
    fn replayed<E>(
        runs: impl Iterator<Item = (usize, &'a Answer)>,
        all: bool,
        replay: &mut impl FnMut(usize) -> Result<Replay, E>,
    ) -> Result<Self, E> {
        let mut asked: Vec<&Answer> = Vec::new();
        let mut own = Self {
            legal: Vec::new(),
            refused: None,
        };
        for (at, run) in runs {
            if asked.iter().any(|known| known.trace == run.trace) {
                continue;
            }
            if !all && (!own.legal.is_empty() || asked.len() == TRIES) {
                break;
            }
            asked.push(run);
            match replay(at)? {
                Replay::Legal => own.legal.push(run),
                refused => own.refused = own.refused.or(Some(refused)),
            }
        }
        Ok(own)
    }

    fn judge(self) -> Trace {
        match self.refused {
            _ if !self.legal.is_empty() => Trace::Replayed,
            Some(Replay::Illegal(why)) => {
                Trace::Unjudged(format!("TLC refuses its own trace: {why}"))
            }
            Some(why) => Trace::Unjudged(why.to_string()),
            None => Trace::Unjudged("TLC shows no trace".to_owned()),
        }
    }
}
