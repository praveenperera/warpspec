//! TLC's word on a trace that is not the one it showed itself. TLC draws a walk and the order it
//! deepens in, so several traces are right, and it replays the one a build gave on the model

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

use color_eyre::eyre::{Result, ensure};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use tempfile::TempDir;

use super::answer::{Answer, Failure, State};
use super::options;
use super::record::{Case, Inputs, Mode, PerSearch, Search};
use crate::verify::trace_validate::oracle::{self, Behavior, End, Oracle};

/// What TLC says of an answer's trace
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Replay {
    /// There is no trace, or it is TLC's own
    #[default]
    NotAsked,
    /// It starts in an initial state, takes steps of the model within its constraints, and has the
    /// failure in its last state and in none before
    Legal,
    Illegal(String),
    /// TLC cannot replay it
    Unknown(String),
}

impl Replay {
    pub fn is_not_asked(&self) -> bool {
        *self == Self::NotAsked
    }
}

impl fmt::Display for Replay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotAsked => f.write_str("not replayed"),
            Self::Legal => f.write_str("legal"),
            Self::Illegal(why) | Self::Unknown(why) => f.write_str(why),
        }
    }
}

fn said(verdict: oracle::Verdict, model: &Path) -> Replay {
    match verdict {
        Ok(_) => Replay::Legal,
        Err(oracle::Failure::Refuted(why)) => Replay::Illegal(why),
        Err(oracle::Failure::Unavailable(why)) => {
            Replay::Unknown(super::run::without_dir(&why.to_string(), model))
        }
    }
}

const COUNTER: &str = "---- MODULE Counter ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == TLCSet(1, x) /\\ x' \\in {x + 1, x + 2}
Small == x < 3
NotTwo == x # 2
Settles == <>[]Assert(x < 5, \"five\")
====
";
const FALSE_INVARIANT: &str = "INIT Init\nNEXT Next\nCONSTRAINT NotTwo\nINVARIANT Small\n";
const PROPERTY_ERROR: &str = "INIT Init\nNEXT Next\nCONSTRAINT NotTwo\nPROPERTY Settles\n";

/// A TLC that accepted a right trace and refused one of each wrong kind, so one that accepts
/// everything cannot pass a check
pub(super) struct Judge(Oracle);

impl Judge {
    pub fn oracle(&self) -> &Oracle {
        &self.0
    }

    pub fn proved(oracle: Oracle) -> Result<Self> {
        let small = || End::Invariant("Small".to_owned());
        let says = |cfg_text: &str, end: End, trace: &[i32]| -> Result<Replay> {
            let dir = tempfile::tempdir()?;
            let [spec, cfg] = ["Counter.tla", "Counter.cfg"].map(|file| dir.path().join(file));
            std::fs::write(&spec, COUNTER)?;
            std::fs::write(&cfg, cfg_text)?;
            let behavior = Behavior {
                end,
                states: (trace.iter())
                    .map(|x| State::from([("x".to_owned(), x.to_string())]))
                    .collect(),
                back_to: None,
                continued: false,
            };
            let work = tempfile::tempdir()?;
            Ok(said(
                oracle.validate_path(&spec, &cfg, &behavior, work.path()),
                dir.path(),
            ))
        };
        for (cfg, end, trace) in [
            (FALSE_INVARIANT, small(), [0, 1, 3].as_slice()),
            (PROPERTY_ERROR, End::Error, &[0, 1, 3, 5]),
        ] {
            let accepts = says(cfg, end, trace)?;
            ensure!(
                accepts == Replay::Legal,
                "TLC does not replay a right trace: {accepts}"
            );
        }
        let wrong = [
            ("starts in no initial state", small(), [1, 3].as_slice()),
            ("takes a step that is not the model's", small(), &[0, 3]),
            ("leaves the constraint", small(), &[0, 2, 3]),
            ("ends before the failure", small(), &[0, 1]),
            ("goes on after the failure", small(), &[0, 1, 3, 4]),
            ("meets no error", End::Error, &[0, 1]),
        ];
        let refuses = (wrong.into_par_iter())
            .map(|(what, end, trace)| {
                let cfg = match end {
                    End::Error => PROPERTY_ERROR,
                    _ => FALSE_INVARIANT,
                };
                Ok((what, says(cfg, end, trace)?))
            })
            .collect::<Result<Vec<_>>>()?;
        for (what, said) in refuses {
            ensure!(
                matches!(said, Replay::Illegal(_)),
                "TLC does not refuse a trace that {what}: {said}"
            );
        }
        Ok(Self(oracle))
    }
}

/// TLC on one case's model, which remembers the traces it replayed
pub(super) struct Replays<'a> {
    oracle: Oracle,
    case: &'a Case,
    model: TempDir,
    work: TempDir,
    known: RefCell<BTreeMap<Behavior, Replay>>,
}

impl<'a> Replays<'a> {
    pub fn new(judge: &Judge, case: &'a Case, inputs: &Inputs) -> Result<Self> {
        let model = tempfile::tempdir()?;
        let walked = inputs.walked(case.asked_of_tlc()?.1);
        walked.as_ref().unwrap_or(inputs).write(model.path())?;
        Ok(Self {
            oracle: inputs.oracle(&judge.0),
            case,
            model,
            work: tempfile::tempdir()?,
            known: RefCell::default(),
        })
    }

    /// Replays `states`, the variables of each state of the trace `answer` has
    pub fn of(&self, answer: &Answer, states: Vec<State>, search: Search) -> Result<Replay> {
        let Some(failure) = answer.failure.as_ref().filter(|_| !states.is_empty()) else {
            return Ok(Replay::NotAsked);
        };
        let behavior = Behavior {
            end: match failure {
                Failure::Invariant(name) => End::Invariant(name.clone()),
                Failure::Properties(names) => End::Property(names.first().cloned()),
                Failure::Deadlock => End::Deadlock,
                Failure::Error { .. } => End::Error,
                Failure::Postcondition(_) | Failure::Possible(_) => End::Path,
            },
            states,
            back_to: answer.back_to,
            continued: search == Search::Continue,
        };
        if let Some(known) = self.known.borrow().get(&behavior) {
            return Ok(known.clone());
        }
        let (module, cfg) = self.case.asked_of_tlc()?;
        let [spec, cfg] = [format!("{module}.tla"), format!("{cfg}.cfg")]
            .map(|file| self.model.path().join(file));
        let verdict = (self.oracle).validate_path(&spec, &cfg, &behavior, self.work.path());
        let said = said(verdict, self.model.path());
        self.known.borrow_mut().insert(behavior, said.clone());
        Ok(said)
    }

    /// Lets TLC replay the trace of `answer` where the one it showed in `mode` is another, or is
    /// one of several
    pub fn judge(
        &self,
        tlc: &PerSearch,
        mode: Mode,
        answer: &mut Answer,
        states: Vec<State>,
    ) -> Result<()> {
        if tlc.get(mode.search()).leaves_trace_open(answer, mode) {
            answer.replay = self.of(answer, states, mode.search())?;
        }
        Ok(())
    }

    /// The same for a command line
    pub fn judge_list(
        &self,
        row: &options::Row,
        answer: &mut Answer,
        states: Vec<State>,
    ) -> Result<()> {
        if row.leaves_trace_open(answer) {
            answer.replay = self.of(answer, states, row.list.search())?;
        }
        Ok(())
    }
}
