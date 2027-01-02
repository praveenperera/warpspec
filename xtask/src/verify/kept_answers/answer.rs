//! What a check answered, read from TLC's `-tool` output or a WarpSpec report, and how two
//! answers differ

use std::collections::BTreeMap;
use std::fmt;
use std::sync::LazyLock;

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::record::{Mode, Search, Tlc, Way};
use super::replay::Replay;
use crate::tlc_cache::is_verdict_exit_code;
use crate::verify::release_record::Version;
use crate::verify::release_record::collect::ReportVersion;
use crate::verify::trace_validate::driver::{ToolMessage, tool_output};
use crate::verify::trace_validate::oracle::ToolRun;
use crate::verify::traces::canon_tla;

/// A finished check's answer. It has no form for a stop
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Answer {
    pub exit: VerdictExit,
    /// None where the tool reports no totals, or a search of no state
    pub counts: Option<Counts>,
    /// None for a pass
    pub failure: Option<Failure>,
    /// The counterexample's states, each variable's value in TLA+
    pub trace: Vec<State>,
    /// Where a liveness counterexample loops back to, counting states from 1
    pub back_to: Option<usize>,
    /// What the search printed, in order
    pub prints: Vec<String>,
    /// What rebuilding the counterexample printed again, after `prints`
    pub trace_prints: Vec<String>,
    /// The register values the model printed as `<<"register", i, v>>`, in order
    pub registers: Vec<Register>,
    /// What TLC says of `trace`, where it showed another or one of several
    #[serde(default, skip_serializing_if = "Replay::is_not_asked")]
    pub replay: Replay,
}

pub(super) type State = BTreeMap<String, String>;

/// An exit code that says what a check found
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(try_from = "i32")]
pub(super) struct VerdictExit(i32);

impl VerdictExit {
    const PASSED: Self = Self(0);
    const POSTCONDITION: Self = Self(10);
    const DEADLOCK: Self = Self(11);
    const INVARIANT: Self = Self(12);
    const PROPERTY: Self = Self(13);
    /// An error TLC has no class for. TLC also crashes with this code, and both tools report a
    /// model's errors with it (`docs/architecture.md`)
    const GENERAL_ERROR: Self = Self(255);
}

impl TryFrom<i32> for VerdictExit {
    type Error = String;

    fn try_from(code: i32) -> Result<Self, String> {
        if is_verdict_exit_code(code) || code == Self::GENERAL_ERROR.0 {
            Ok(Self(code))
        } else {
            Err(format!("exit {code} is no verdict"))
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Counts {
    pub generated: u64,
    pub distinct: u64,
    pub depth: u64,
}

impl Counts {
    /// None where the search made no state, which a tool may also report as no totals
    fn of_states(self) -> Option<Self> {
        (self.generated > 0).then_some(self)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Failure {
    Invariant(String),
    /// The temporal, action or initial-state properties violated, as the tool lists them. TLC
    /// sometimes names none
    Properties(Vec<String>),
    Deadlock,
    /// A POSTCONDITION that is false or fails to evaluate
    Postcondition(String),
    /// A `_POSSIBLE` predicate that nothing witnessed
    Possible(String),
    /// An evaluation or startup error, naming the invariant whose evaluation failed. TLC
    /// sometimes names none
    Error {
        invariant: Option<String>,
    },
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invariant(name) => write!(f, "invariant {name}"),
            Self::Properties(names) if names.is_empty() => f.write_str("a property"),
            Self::Properties(names) => write!(f, "properties {}", names.join(", ")),
            Self::Deadlock => f.write_str("deadlock"),
            Self::Postcondition(name) => write!(f, "postcondition {name}"),
            Self::Possible(name) => write!(f, "possible {name}"),
            Self::Error { invariant: None } => f.write_str("error"),
            Self::Error {
                invariant: Some(name),
            } => write!(f, "error in invariant {name}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Register {
    pub index: u32,
    pub value: String,
}

/// Whether a check passes and, if not, what it found
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Verdict {
    pub exit: VerdictExit,
    pub failure: Option<Failure>,
}

impl fmt::Display for Verdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "exit {}", self.exit.0)?;
        match &self.failure {
            Some(failure) => write!(f, ", {failure}"),
            None => Ok(()),
        }
    }
}

impl Verdict {
    /// What `warpspec check` documents for this verdict of TLC's. TLC's `-continue` passes over
    /// violated invariants, and `check --continue` exits 12 for them (`docs/cli.md`)
    pub fn in_mode(self, mode: Mode) -> Self {
        let passed_over = mode.way() == Way::Continue
            && matches!(self.failure, Some(Failure::Invariant(_)))
            && matches!(self.exit, VerdictExit::PASSED | VerdictExit::POSTCONDITION);
        let exit = if passed_over {
            VerdictExit::INVARIANT
        } else {
            self.exit
        };
        Self { exit, ..self }
    }
}

/// Something two answers can differ in
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Aspect {
    Exit,
    Failure,
    /// The trace is none of the model's, or does not end in the failure
    IllegalTrace,
    /// Any legal trace is right, and TLC did not replay this one
    UnjudgedTrace,
    /// The verdict is the same
    Part(Part),
}

impl fmt::Display for Aspect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exit => f.write_str("exit"),
            Self::Failure => f.write_str("failure"),
            Self::IllegalTrace => f.write_str("illegal trace"),
            Self::UnjudgedTrace => f.write_str("unjudged trace"),
            Self::Part(part) => part.fmt(f),
        }
    }
}

/// A part of an answer that is compared on its own, apart from the verdict
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, strum_macros::Display, Deserialize,
)]
#[serde(rename_all = "kebab-case")]
#[strum(serialize_all = "kebab-case")]
pub(super) enum Part {
    /// Some of the properties one behavior violates are not named
    OtherProperties,
    Counts,
    Depth,
    Trace,
    Prints,
    /// The search's prints are right, and those of rebuilding the trace are not
    RepeatedPrints,
    Registers,
}

/// Which of WarpSpec's engines gave an answer
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct By {
    /// None where no engine ran, as for a failed `ASSUME`, or the output does not name it
    pub engine: Option<Answering>,
    /// Why the compiled engine, tried first, did not answer
    pub fallback: Option<Fallback>,
}

#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    strum_macros::Display,
    Serialize,
    Deserialize,
)]
#[serde(rename_all = "kebab-case")]
#[strum(serialize_all = "kebab-case")]
pub(super) enum Answering {
    Interp,
    Jit,
    Rustc,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Fallback {
    /// The report's class of reasons. An older report has none
    pub kind: Option<String>,
    pub reason: String,
}

impl By {
    /// Why this answer came from the interpreter, where `was` came from a compiled model
    pub fn no_longer_compiled(&self, was: &Self) -> Option<&Fallback> {
        let compiled = match was.engine? {
            Answering::Jit | Answering::Rustc => true,
            Answering::Interp => false,
        };
        // without a fallback, the interpreter's probe was only the first to finish
        self.fallback.as_ref().filter(|_| compiled)
    }
}

/// What one run of a tool came to
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Run {
    Answered { answer: Box<Answer>, by: By },
    Stopped { kind: String, message: String },
    CutOff(Limit),
    NoReport { detail: String },
}

impl Run {
    /// Whether the run ended without a violation or an error
    pub fn found_nothing(&self) -> bool {
        match self {
            Self::Answered { answer, .. } => {
                answer.exit == VerdictExit::PASSED && answer.failure.is_none()
            }
            Self::Stopped { .. } | Self::CutOff(_) | Self::NoReport { .. } => false,
        }
    }
}

/// What ended a run that had not finished, so that it shows nothing about the model
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Limit {
    Time,
    Memory,
}

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Time => "time",
            Self::Memory => "memory",
        })
    }
}

impl fmt::Display for Answer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.verdict().fmt(f)?;
        match &self.counts {
            Some(Counts {
                generated,
                distinct,
                depth,
            }) => write!(
                f,
                ", {generated} generated, {distinct} distinct, depth {depth}"
            ),
            None => Ok(()),
        }
    }
}

impl Answer {
    /// What the tool gave, without what TLC said of it
    pub fn as_run(&self) -> Self {
        Self {
            replay: Replay::NotAsked,
            ..self.clone()
        }
    }

    pub fn verdict(&self) -> Verdict {
        Verdict {
            exit: self.exit,
            failure: self.failure.clone(),
        }
    }

    /// The parts of `got` that are not this answer's in `mode`
    pub fn differences(&self, got: &Self, mode: Mode) -> Vec<Aspect> {
        let way = mode.way();
        let registers = shown_as(&self.registers, &got.registers, way);
        let (states, depth) = match (&self.counts, &got.counts) {
            (None, _) => (true, true),
            (Some(_), None) => (false, true),
            (Some(want), Some(got)) => (
                (want.generated, want.distinct) == (got.generated, got.distinct),
                want.depth == got.depth,
            ),
        };
        let same = |same: bool, aspect| (!same).then_some(aspect);
        [
            same(self.verdict().in_mode(mode).exit == got.exit, Aspect::Exit),
            self.failure_difference(got),
            same(states, Aspect::Part(Part::Counts)),
            same(depth, Aspect::Part(Part::Depth)),
            same(self.shows_behavior_of(got), Aspect::Part(Part::Trace)),
            self.print_difference(got, way),
            same(registers, Aspect::Part(Part::Registers)),
        ]
        .into_iter()
        .flatten()
        .collect()
    }

    /// Whether `got` is this trace. An `ALIAS` with a `_format` prints a state as text without its
    /// variables, which a report still names
    pub fn shows_trace(&self, got: &[State]) -> bool {
        self.trace.len() == got.len()
            && (self.trace.iter().zip(got)).all(|(want, got)| want.is_empty() || want == got)
    }

    /// Whether `got` has this trace and loops back to the same state
    pub fn shows_behavior_of(&self, got: &Self) -> bool {
        self.shows_trace(&got.trace) && self.back_to == got.back_to
    }

    fn failure_difference(&self, got: &Self) -> Option<Aspect> {
        match (&self.failure, &got.failure) {
            (want, got) if want == got => None,
            (Some(Failure::Properties(want)), Some(Failure::Properties(_))) if want.is_empty() => {
                None
            }
            (Some(Failure::Error { invariant: None }), Some(Failure::Error { .. })) => None,
            (Some(Failure::Properties(want)), Some(Failure::Properties(got)))
                if !got.is_empty() && got.iter().all(|name| want.contains(name)) =>
            {
                Some(Aspect::Part(Part::OtherProperties))
            }
            _ => Some(Aspect::Failure),
        }
    }

    fn print_difference(&self, got: &Self, way: Way) -> Option<Aspect> {
        // a report lists both in one sequence
        let (want, got) = (self.all_prints(), got.all_prints());
        if shown_as(&want, &got, way) {
            return None;
        }
        let searched: Vec<_> = self.prints.iter().collect();
        let only_repeats = !self.trace_prints.is_empty() && got.starts_with(&searched);
        Some(Aspect::Part(if only_repeats {
            Part::RepeatedPrints
        } else {
            Part::Prints
        }))
    }

    fn all_prints(&self) -> Vec<&String> {
        self.prints.iter().chain(&self.trace_prints).collect()
    }
}

/// Whether a search run this `way` shows TLC's lines `want` by showing `got`
fn shown_as<T: Clone + Ord>(want: &[T], got: &[T], way: Way) -> bool {
    match way {
        // a resumed search evaluates, and so prints, only what is left
        Way::Recover => want.ends_with(got),
        // TLC draws the order it deepens in
        Way::Dfid => {
            let sorted = |lines: &[T]| {
                let mut lines = lines.to_vec();
                lines.sort();
                lines
            };
            sorted(want) == sorted(got)
        }
        Way::Plain
        | Way::Table
        | Way::Fp128
        | Way::Compact
        | Way::Spill
        | Way::Checkpoint
        | Way::Continue
        | Way::Simulate
        | Way::Generate => want == got,
    }
}

static REGISTER: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"^<<"register", (\d+), (.+)>>$"#).expect("static regex"));

/// Takes the register lines out of `lines`
fn split_registers(lines: Vec<String>) -> Result<(Vec<String>, Vec<Register>)> {
    let mut prints = Vec::new();
    let mut registers = Vec::new();
    for line in lines {
        match REGISTER.captures(&line) {
            Some(found) => registers.push(Register {
                index: found[1].parse()?,
                value: canon_tla(&found[2]),
            }),
            None => prints.push(line),
        }
    }
    Ok((prints, registers))
}

static FAILED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"(?x)^(?: Invariant\s(?P<i>.+?)\sis\sviolated
        | (?:Action\sproperty|Temporal\sproperty|Property)\s(?P<p>.+?)\s(?:is|was)\sviolated
        | (?P<plural>Temporal\sproperties)(?:\s(?P<many>.+))?\swere\sviolated
        | (?P<dead>Deadlock\sreached)
        | Evaluating\sinvariant\s(?P<e>.+?)\sfailed
        | (?P<step>Evaluating\saction\sproperty)\s.+?\sfailed
        | (?:Evaluating\spostcondition|Postcondition)\s(?P<post>\S+)\sat\s
        | The\s_POSSIBLE\spredicate\s(?P<possible>\S+)\sat\s )",
    )
    .expect("static regex")
});
static STATE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^\d+:(?: <| ?\n)").expect("static regex"));

const STATE_PRINTED: &str = "2217";
const STATE_WITHOUT_ACTION: &str = "2216";
/// "The behavior up to this point is", which has an error's severity
pub(super) const BEHAVIOR: &str = "2121";
const STUTTERING: &str = "2218";
const BACK_TO_STATE: &str = "2122";
const TOTALS: &str = "2199";
const DEPTH: &str = "2194";
/// How TLC reports an exception it has no message for
const THREW: &str = "TLC threw an unexpected exception.";
const STACK_OVERFLOW: &str = "1005";
/// What TLC says of a search that does not take the model's properties
const UNSUPPORTED: &str = " mode does not support ";
/// What TLC writes between an error and the initial state it met it on
const AT_INITIAL_STATE: &str = "While working on the initial state:\n";
const OUT_OF_MEMORY: [&str; 3] = ["1001", "1002", "1003"];
/// What an error holds that TLC wrote inside another message
const JAVA_OUT_OF_MEMORY: &str = "java.lang.OutOfMemoryError";

/// The exceptions TLC raises for an error in the model. Any other is a crash of its own
const MODEL_EXCEPTIONS: [&str; 3] = [
    "tlc2.tool.EvalException",
    "java.lang.RuntimeException",
    "util.Assert$TLCRuntimeException",
];
/// What Java says of a null dereference, which TLC reports as an error of the model's operator
const NULL_DEREFERENCE: &str = "Cannot invoke \"";
static EXCEPTION: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^The exception was an? (\S+)").expect("static regex"));

/// `-tool` framing around an error message that a printed value quotes, as `_ALIASEvalError` does
static QUOTED_FRAME: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"@!@!@STARTMSG \d+:\d+ @!@!@\\n|\\n@!@!@ENDMSG \d+ @!@!@").expect("static regex")
});

/// Reads TLC's answer to `search` from a run
pub(super) fn of_tool_run(run: ToolRun, search: Search) -> Result<Tlc> {
    match run {
        ToolRun::Exited { exit, stdout } => of_tlc(exit, &stdout, search),
        ToolRun::TimedOut => Ok(Tlc::NotCaptured(Limit::Time)),
        ToolRun::Killed => Ok(Tlc::NotCaptured(Limit::Memory)),
    }
}

/// Reads TLC's answer to `search` from its exit code and `-tool` output
pub(super) fn of_tlc(exit: i32, stdout: &str, search: Search) -> Result<Tlc> {
    let output = tool_output(&QUOTED_FRAME.replace_all(stdout, ""))?;
    let first_error = output.messages.iter().find(|m| m.severity == 1);
    let exit = match VerdictExit::try_from(exit) {
        Ok(exit) if exit != VerdictExit::GENERAL_ERROR && !null_dereferenced(&output.messages) => {
            exit
        }
        _ if out_of_memory(&output.messages) => return Ok(Tlc::NotCaptured(Limit::Memory)),
        Ok(exit) if models_error(&output.messages, search) => exit,
        Ok(_) | Err(_) => {
            return Ok(Tlc::NoAnswer {
                exit,
                message: first_error
                    .and_then(|m| {
                        let exception = EXCEPTION.find(&m.text).map(|found| found.as_str());
                        exception.or_else(|| m.text.lines().find(|l| !l.is_empty()))
                    })
                    .unwrap_or("no message")
                    .to_owned(),
            });
        }
    };
    let (failure, reported) = match search {
        Search::Continue => last_failure(&output.messages, exit),
        Search::Breadth | Search::Deepening | Search::Simulate | Search::Generate => {
            first_failure(&output.messages, exit)
        }
    };
    let error = reported.iter().find(|m| m.severity == 1);
    let mut trace = Vec::new();
    let mut back_to = None;
    for message in reported {
        match message.code.as_str() {
            STATE_PRINTED | STATE_WITHOUT_ACTION if STATE.is_match(&message.text) => {
                // a continued search goes on to other counterexamples
                if !trace.is_empty() && message.text.starts_with("1:") {
                    break;
                }
                let (_, state) = message.text.split_once('\n').unwrap_or_default();
                trace.push(assignments(state));
            }
            STUTTERING => back_to = Some(trace.len()),
            BACK_TO_STATE => back_to = Some(leading_number(&message.text)?),
            _ => {}
        }
    }
    // the error's own state comes before one that TLC names as violating after the error
    if trace.is_empty()
        && let Some((_, state)) = error.and_then(|m| m.text.split_once(AT_INITIAL_STATE))
    {
        trace.push(assignments(state));
    }
    if trace.is_empty()
        && let Some(alone) = reported
            .iter()
            .find(|m| m.severity == 1 && initial_failure(m))
    {
        let (_, state) = alone.text.split_once('\n').unwrap_or_default();
        trace.push(assignments(state));
    }
    let searched = first_error.map_or(output.printed.len(), |first| first.printed_before);
    let mut lines = output.printed;
    let repeated = lines.split_off(searched);
    let (prints, mut registers) = split_registers(lines)?;
    let (trace_prints, more) = split_registers(repeated)?;
    registers.extend(more);
    Ok(Tlc::Answered(Answer {
        exit,
        counts: match search {
            Search::Breadth | Search::Continue => tlc_counts(&output.messages)?,
            // none of them reports the totals of one search
            Search::Deepening | Search::Simulate | Search::Generate => None,
        },
        failure,
        trace,
        back_to,
        prints,
        trace_prints,
        registers,
        replay: Replay::NotAsked,
    }))
}

/// The failure a search stopped at, and the messages from it on. After an error in the model TLC
/// still names what the initial state violates, but exits for the error
fn first_failure(messages: &[ToolMessage], exit: VerdictExit) -> (Option<Failure>, &[ToolMessage]) {
    let Some(at) = messages.iter().position(|m| m.severity == 1) else {
        return (None, &[]);
    };
    let errors = messages.iter().filter(|m| m.severity == 1);
    let named = errors
        .filter_map(|m| named_failure(&m.text))
        .find(|found| exit != VerdictExit::GENERAL_ERROR || matches!(found, Failure::Error { .. }));
    let failure = named.unwrap_or(Failure::Error { invariant: None });
    (Some(failure), &messages[at..])
}

/// The failure a continued search exits for, and the messages from it on. TLC reports each
/// violation and error it passes over, then the deadlock or error that ends the search
fn last_failure(messages: &[ToolMessage], exit: VerdictExit) -> (Option<Failure>, &[ToolMessage]) {
    let ended = |failure: &Failure| match failure {
        Failure::Invariant(_) => false,
        Failure::Deadlock => exit == VerdictExit::DEADLOCK,
        Failure::Properties(_) => exit == VerdictExit::PROPERTY,
        Failure::Error { .. } => exit != VerdictExit::DEADLOCK && exit != VerdictExit::PROPERTY,
        Failure::Postcondition(_) | Failure::Possible(_) => true,
    };
    let last = messages.iter().enumerate().find_map(|(at, m)| {
        let failure = match named_failure(&m.text) {
            _ if m.severity != 1 || m.code == BEHAVIOR => return None,
            Some(named) => named,
            None => Failure::Error { invariant: None },
        };
        ended(&failure).then(|| (Some(failure), &messages[at..]))
    });
    last.unwrap_or_else(|| first_failure(messages, exit))
}

/// Whether TLC's general error is one in the model, and no crash of TLC's or refused search
fn models_error(messages: &[ToolMessage], search: Search) -> bool {
    let errors = || messages.iter().filter(|m| m.severity == 1);
    let Some(first) = errors().next() else {
        return false;
    };
    // after a violation, an error comes from rebuilding its trace, unless the search goes on
    let after_violation = named_failure(&first.text)
        .is_some_and(|found| !matches!(found, Failure::Error { .. }))
        && search != Search::Continue;
    let crashed = errors().any(|m| {
        m.code == STACK_OVERFLOW
            || m.text.starts_with(THREW)
                && !EXCEPTION
                    .captures(&m.text)
                    .is_some_and(|found| MODEL_EXCEPTIONS.contains(&&found[1]))
    });
    !after_violation
        && !crashed
        && !null_dereferenced(messages)
        && !first.text.contains(UNSUPPORTED)
}

fn null_dereferenced(messages: &[ToolMessage]) -> bool {
    (messages.iter()).any(|m| m.text.lines().any(|l| l.starts_with(NULL_DEREFERENCE)))
}

fn out_of_memory(messages: &[ToolMessage]) -> bool {
    messages
        .iter()
        .any(|m| OUT_OF_MEMORY.contains(&m.code.as_str()) || m.text.contains(JAVA_OUT_OF_MEMORY))
}

fn named_failure(text: &str) -> Option<Failure> {
    let found = FAILED.captures(text)?;
    let name = |group: &str| found.name(group).map(|m| m.as_str().to_owned());
    name("i")
        .map(Failure::Invariant)
        .or_else(|| name("p").map(|one| Failure::Properties(vec![one])))
        .or_else(|| {
            name("plural").map(|_| {
                Failure::Properties(
                    name("many").map_or_else(Vec::new, |list| property_names(&list)),
                )
            })
        })
        .or_else(|| name("dead").map(|_| Failure::Deadlock))
        .or_else(|| name("post").map(Failure::Postcondition))
        .or_else(|| name("possible").map(Failure::Possible))
        .or_else(|| {
            name("e").map(|invariant| Failure::Error {
                invariant: Some(invariant),
            })
        })
        .or_else(|| name("step").map(|_| Failure::Error { invariant: None }))
}

/// The names in TLC's `A, B and C`
fn property_names(list: &str) -> Vec<String> {
    list.replace(" and ", ", ")
        .split(", ")
        .map(|name| name.trim_end_matches(',').to_owned())
        .collect()
}

fn initial_failure(message: &ToolMessage) -> bool {
    message
        .text
        .lines()
        .next()
        .is_some_and(|l| l.ends_with(" is violated by the initial state:"))
}

fn leading_number(text: &str) -> Result<usize> {
    text.split(|c: char| !c.is_ascii_digit())
        .next()
        .and_then(|n| n.parse().ok())
        .ok_or_else(|| eyre!("no state number in {text:?}"))
}

fn tlc_counts(messages: &[ToolMessage]) -> Result<Option<Counts>> {
    let last = |code: &str| messages.iter().rev().find(|m| m.code == code);
    let (Some(totals), Some(depth)) = (last(TOTALS), last(DEPTH)) else {
        return Ok(None);
    };
    let number = |text: &str, name: &str| -> Result<u64> {
        let (before, _) = text
            .split_once(name)
            .ok_or_else(|| eyre!("no {name:?} in {text:?}"))?;
        let digits = before.trim_end().rsplit(' ').next().unwrap_or_default();
        digits
            .replace(',', "")
            .parse()
            .wrap_err_with(|| format!("reading {text:?}"))
    };
    Ok(Counts {
        generated: number(&totals.text, "states generated")?,
        distinct: number(&totals.text, "distinct states found")?,
        depth: number(&depth.text, ".")?,
    }
    .of_states())
}

fn assignments(state: &str) -> State {
    let mut each: Vec<(String, String)> = Vec::new();
    for line in state.lines().filter(|l| !l.trim().is_empty()) {
        let opens = line.strip_prefix("/\\ ").unwrap_or(line);
        match opens.split_once(" = ") {
            Some((name, value)) if line.starts_with("/\\ ") || each.is_empty() => {
                each.push((name.to_owned(), value.to_owned()));
            }
            _ => {
                if let Some((_, value)) = each.last_mut() {
                    value.push(' ');
                    value.push_str(line.trim());
                }
            }
        }
    }
    each.into_iter()
        .map(|(name, value)| (name, canon_tla(&value)))
        .collect()
}

/// Reads a `warpspec check --json` report
pub(super) fn of_report(exit: i32, stdout: &str, search: Search) -> Result<Run> {
    let line = stdout.lines().next_back().unwrap_or_default();
    let report: Value = serde_json::from_str(line).wrap_err("no JSON report")?;
    ensure!(
        report["tool"] == "warpspec" && report["exit_code"] == exit,
        "the report is not of this run"
    );
    let text = |v: &Value| v.as_str().map(str::to_owned);
    if report["result"] == "stopped" {
        let error = &report["error"];
        let kind = text(&error["kind"]).ok_or_else(|| eyre!("a stop without a kind"))?;
        return Ok(Run::Stopped {
            kind: match error["reason"].as_str() {
                Some(reason) => format!("{kind}:{reason}"),
                None => kind,
            },
            message: text(&error["message"]).unwrap_or_default(),
        });
    }
    let exit = VerdictExit::try_from(exit).map_err(|e| eyre!(e))?;
    let failure = match report["result"].as_str() {
        Some("ok") => None,
        Some("deadlock") => Some(Failure::Deadlock),
        Some("error") => Some(Failure::Error {
            invariant: text(&report["error"]["invariant"]),
        }),
        Some("violation") => {
            let violation = &report["violation"];
            let name = text(&violation["property"]).ok_or_else(|| eyre!("an unnamed violation"))?;
            Some(match violation["kind"].as_str() {
                None | Some("invariant") => Failure::Invariant(name),
                Some("temporal" | "safety_temporal" | "action" | "initial") => {
                    Failure::Properties(vec![name])
                }
                Some("postcondition") => Failure::Postcondition(name),
                Some("possible") => Failure::Possible(name),
                Some(other) => color_eyre::eyre::bail!("unknown violation kind {other:?}"),
            })
        }
        other => color_eyre::eyre::bail!("unknown result {other:?}"),
    };
    let (trace, back_to) = report_trace(&report)?;
    let mut lines = Vec::new();
    for print in report_prints(&report)? {
        lines.extend(print.lines().map(str::to_owned));
    }
    let (prints, registers) = split_registers(lines)?;
    let answer = Answer {
        exit,
        counts: match search {
            Search::Breadth | Search::Continue => report_counts(&report)?,
            Search::Deepening | Search::Simulate | Search::Generate => None,
        },
        failure,
        trace,
        back_to,
        prints,
        trace_prints: Vec::new(),
        registers,
        replay: Replay::NotAsked,
    };
    let by = report_engine(&report)?;
    Ok(Run::Answered {
        answer: Box::new(answer),
        by,
    })
}

/// Everything the run printed, in order
fn report_prints(report: &Value) -> Result<Vec<String>> {
    let version: Version =
        serde_json::from_value(report["version"].clone()).wrap_err("reading the version")?;
    let prints = serde_json::from_value(report["prints"].clone()).wrap_err("reading the prints")?;
    ReportVersion::of(&version).prints(prints, &report["postcondition"])
}

fn report_engine(report: &Value) -> Result<By> {
    let attempt = &report["tier0"];
    let fallback = (attempt["outcome"] == "fallback").then(|| {
        let text = |name: &str| attempt[name].as_str().map(str::to_owned);
        let reason = text("reason").ok_or_else(|| eyre!("a fallback without a reason"))?;
        Ok::<_, color_eyre::Report>(Fallback {
            kind: text("fallback_kind"),
            reason,
        })
    });
    Ok(By {
        engine: serde_json::from_value(report["cpu_backend"].clone())
            .wrap_err("reading the engine")?,
        fallback: fallback.transpose()?,
    })
}

fn report_counts(report: &Value) -> Result<Option<Counts>> {
    let Some(totals) = ["stats", "stopped_bfs", "compiled_bfs"]
        .into_iter()
        .map(|field| &report[field])
        .find(|v| !v.is_null())
    else {
        return Ok(None);
    };
    let number = |name: &str| {
        totals[name]
            .as_u64()
            .ok_or_else(|| eyre!("the report's totals have no {name}"))
    };
    Ok(Counts {
        generated: number("generated")?,
        distinct: number("distinct")?,
        depth: number("depth")?,
    }
    .of_states())
}

/// The values of the variables in each state of the report's trace, which an `ALIAS` shows others of
pub(super) fn variables(stdout: &str) -> Result<Vec<State>> {
    let line = stdout.lines().next_back().unwrap_or_default();
    let report = serde_json::from_str(line).wrap_err("no JSON report")?;
    let (states, _) = trace_of(&report, |step| {
        let unaliased = &step["unaliased"]["tla"];
        if unaliased.is_null() {
            &step["tla"]
        } else {
            unaliased
        }
    })?;
    Ok(states)
}

fn report_trace(report: &Value) -> Result<(Vec<State>, Option<usize>)> {
    trace_of(report, |step| &step["tla"])
}

fn trace_of(
    report: &Value,
    values: impl Fn(&Value) -> &Value,
) -> Result<(Vec<State>, Option<usize>)> {
    let states = |list: &Value| -> Result<Vec<State>> {
        list.as_array()
            .into_iter()
            .flatten()
            .map(|step| {
                values(step)
                    .as_object()
                    .ok_or_else(|| eyre!("a trace state has no values"))?
                    .iter()
                    .map(|(name, value)| {
                        let value = value.as_str().ok_or_else(|| eyre!("{name} has no text"))?;
                        Ok((name.clone(), canon_tla(value)))
                    })
                    .collect()
            })
            .collect()
    };
    let lasso = &report["lasso_trace"];
    if lasso.is_null() {
        return Ok((states(&report["trace"])?, None));
    }
    let mut trace = states(&lasso["stem"])?;
    trace.extend(states(&lasso["cycle"])?);
    let back = lasso["back_to"]["state"]
        .as_u64()
        .ok_or_else(|| eyre!("the lasso does not say where it loops"))?;
    Ok((trace, Some(usize::try_from(back)?)))
}
