//! One `warpspec check --json` run, parsed once into the answer it gives

use std::fmt;
use std::path::Path;
use std::process::Command;

use color_eyre::eyre::{Result, bail, ensure, eyre};
use serde::Deserialize;
use warpspec_abi::wire::{StopDisposition, StopTag};

use super::Outcome;
use super::conformance::Engine;
use crate::util::{Captured, Counts, first_chars, last_chars, py_strip, strip_ansi};

/// Variables that would choose another engine or probe than the command line names
const ENGINE_ENV: [&str; 6] = [
    "WARPSPEC_CPU_BACKEND",
    "WARPSPEC_TIER0",
    "WARPSPEC_TIER0_RACE",
    "WARPSPEC_TIER0_MAX_MS",
    "WARPSPEC_TIER0_MAX_STATES",
    "WARPSPEC_COMPILE_MAX_MS",
];

/// `warpspec check` with the engine its flags name, whatever the environment says
pub fn check_command(binary: &Path) -> Command {
    let mut cmd = Command::new(binary);
    cmd.arg("check");
    for key in ENGINE_ENV {
        cmd.env_remove(key);
    }
    cmd
}

/// The class of a violated `PROPERTY`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyClass {
    Action,
    Initial,
    Temporal,
}

/// An evaluation error TLC also stops on
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationFailure {
    /// The report's `error.kind`
    pub kind: String,
    /// The invariant, property or temporal atom whose evaluation failed
    pub subject: Option<String>,
}

/// What a check answered
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Success(Counts),
    Invariant(String),
    Property(PropertyClass, String),
    Deadlock,
    Evaluation(EvaluationFailure),
    /// No answer
    Stopped {
        tag: StopTag,
        message: String,
    },
}

/// A finished check
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked {
    pub answer: Answer,
    pub exit: i32,
    /// The totals the report closes with, which are tier 0's at the failure that stopped the
    /// search where it found one, as TLC's are
    pub counts: Option<Counts>,
    /// The engine that gave the answer, which is not always the one the command asked for
    pub engine: Option<Engine>,
}

#[derive(Deserialize)]
struct Report {
    result: String,
    exit_code: i32,
    cpu_backend: Option<Engine>,
    stats: Option<Totals>,
    stopped_bfs: Option<Totals>,
    violation: Option<Violation>,
    error: Option<Failed>,
}

#[derive(Clone, Copy, Deserialize)]
struct Totals {
    distinct: u64,
    generated: u64,
    depth: u64,
}

impl From<Totals> for Counts {
    fn from(t: Totals) -> Self {
        Self {
            distinct: t.distinct,
            generated: t.generated,
            depth: t.depth,
        }
    }
}

#[derive(Deserialize)]
struct Violation {
    kind: Option<String>,
    property: String,
}

#[derive(Deserialize)]
struct Failed {
    kind: String,
    reason: Option<String>,
    message: Option<String>,
    invariant: Option<String>,
    property: Option<String>,
    atom: Option<String>,
}

impl Checked {
    /// The report a finished check printed. A tool fault, a malformed report and one that
    /// contradicts the process's exit are errors, never answers
    pub fn of(run: &Captured) -> Result<Self> {
        super::check_diagnostic(&run.stderr)?;
        let exit = run
            .status
            .code()
            .ok_or_else(|| eyre!("the check died of a signal: {}", run.status))?;
        let Some(line) = run.stdout.lines().rev().find(|l| l.starts_with('{')) else {
            let text = strip_ansi(&run.both());
            bail!(
                "no JSON report: {}",
                last_chars(py_strip(&text), 120).replace('\n', " ")
            );
        };
        Self::parse(exit, line)
    }

    /// The answer in the JSON report `line` of a process that exited `exit`
    pub fn parse(exit: i32, line: &str) -> Result<Self> {
        let report: Report =
            serde_json::from_str(line).map_err(|e| eyre!("malformed JSON report: {e}"))?;
        ensure!(
            report.exit_code == exit,
            "the report names exit code {}, the process exited {exit}",
            report.exit_code
        );
        let counts = report.stopped_bfs.or(report.stats).map(Counts::from);
        let stopped_exit;
        let (answer, exits): (Answer, &[i32]) = match report.result.as_str() {
            "ok" => {
                let counts = counts.ok_or_else(|| eyre!("a pass without its counts"))?;
                (Answer::Success(counts), &[0])
            }
            "deadlock" => (Answer::Deadlock, &[11]),
            "violation" => {
                let v = report
                    .violation
                    .ok_or_else(|| eyre!("a violation without its property"))?;
                match v.kind.as_deref() {
                    None => (Answer::Invariant(v.property), &[12]),
                    Some("action") => (Answer::Property(PropertyClass::Action, v.property), &[13]),
                    Some("initial") => {
                        (Answer::Property(PropertyClass::Initial, v.property), &[13])
                    }
                    Some("temporal") => {
                        (Answer::Property(PropertyClass::Temporal, v.property), &[13])
                    }
                    Some(kind) => bail!("unknown violation kind {kind:?}"),
                }
            }
            "error" => {
                let e = report
                    .error
                    .ok_or_else(|| eyre!("an error without its kind"))?;
                let exits: &[i32] = match e.kind.as_str() {
                    "evaluation" => &[76],
                    "liveness_evaluation" => &[255],
                    _ => &[1, 10, 12, 13, 14, 75, 76, 77, 151, 255],
                };
                let failure = EvaluationFailure {
                    kind: e.kind,
                    subject: e.invariant.or(e.property).or(e.atom),
                };
                (Answer::Evaluation(failure), exits)
            }
            "stopped" => {
                let e = report
                    .error
                    .ok_or_else(|| eyre!("a stop without its kind"))?;
                let tag = StopTag::from_error(&e.kind, e.reason.as_deref())
                    .ok_or_else(|| eyre!("unknown stop {} {:?}", e.kind, e.reason))?;
                let message = e.message.unwrap_or_default();
                ensure!(
                    tag != StopTag::Reason(StopDisposition::Fault),
                    "runner fault: {message}"
                );
                stopped_exit = [i32::from(tag.kind().exit_code())];
                (Answer::Stopped { tag, message }, &stopped_exit)
            }
            other => bail!("result {other:?} is no verdict of an exhaustive check"),
        };
        ensure!(
            exits.contains(&exit),
            "result {:?} with exit {exit}",
            report.result
        );
        Ok(Self {
            answer,
            exit,
            counts,
            engine: report.cpu_backend,
        })
    }

    /// Fails unless `engine` gave the answer: one another engine gave is no evidence about it.
    /// A stop names no engine, and an error before the search may not either
    pub fn answered_by(&self, engine: Engine) -> Result<()> {
        match (&self.answer, self.engine) {
            (Answer::Stopped { .. }, _) | (Answer::Evaluation(_), None) => Ok(()),
            (_, actual) => {
                ensure!(
                    actual == Some(engine),
                    "{} was asked for, {} answered",
                    engine.label(),
                    actual.map_or("no engine", Engine::label)
                );
                Ok(())
            }
        }
    }
}

impl fmt::Display for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Success(c) => write!(f, "success {c}"),
            Self::Invariant(name) => write!(f, "invariant violated: {name}"),
            Self::Property(PropertyClass::Action, name) => {
                write!(f, "action property violated: {name}")
            }
            Self::Property(PropertyClass::Initial, name) => {
                write!(f, "initial property violated: {name}")
            }
            Self::Property(PropertyClass::Temporal, name) => {
                write!(f, "liveness violated: {name}")
            }
            Self::Deadlock => f.write_str("deadlock"),
            Self::Evaluation(EvaluationFailure { kind, subject }) => match subject {
                Some(subject) => write!(f, "error evaluating {subject} ({kind})"),
                None => write!(f, "evaluation error ({kind})"),
            },
            Self::Stopped { tag, message } => {
                let line = message.lines().next().unwrap_or_default();
                write!(f, "stopped ({}): {}", tag.as_wire(), first_chars(line, 120))
            }
        }
    }
}

impl Outcome {
    /// Whether `answer` is this verdict, with the counts or the name wherever TLC's record
    /// gives one
    pub fn given_by(&self, answer: &Answer) -> bool {
        fn named(want: &Option<String>, got: &str) -> bool {
            want.as_ref().is_none_or(|w| w == got)
        }
        match (self, answer) {
            (Self::Success(want), Answer::Success(got)) => want.is_none_or(|w| w == *got),
            (Self::SafetyFailure(want), Answer::Invariant(got)) => named(want, got),
            (Self::EvaluationError(None), Answer::Evaluation(_)) => true,
            (Self::EvaluationError(Some(want)), Answer::Evaluation(got)) => {
                got.subject.as_ref() == Some(want)
            }
            (Self::Deadlock, Answer::Deadlock) => true,
            (Self::LivenessFailure(want), Answer::Property(PropertyClass::Temporal, got))
            | (Self::ActionPropertyFailure(want), Answer::Property(PropertyClass::Action, got)) => {
                named(want, got)
            }
            (Self::InitialPropertyFailure, Answer::Property(PropertyClass::Initial, _)) => true,
            (
                Self::Success(_)
                | Self::SafetyFailure(_)
                | Self::EvaluationError(_)
                | Self::Deadlock
                | Self::LivenessFailure(_)
                | Self::ActionPropertyFailure(_)
                | Self::InitialPropertyFailure
                | Self::Other(_),
                _,
            ) => false,
        }
    }

    /// Whether TLC's record pins counts or a name, so an agreeing answer matches more than
    /// the kind of outcome
    pub fn is_exact(&self) -> bool {
        match self {
            Self::Success(counts) => counts.is_some(),
            Self::SafetyFailure(name)
            | Self::EvaluationError(name)
            | Self::LivenessFailure(name)
            | Self::ActionPropertyFailure(name) => name.is_some(),
            Self::Deadlock | Self::InitialPropertyFailure | Self::Other(_) => false,
        }
    }
}
