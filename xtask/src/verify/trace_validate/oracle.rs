//! A completed TLC search takes precedence over a path checked in isolation.

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::time::Duration;

use serde::{Deserialize, Serialize};

use super::driver::{self, Driver, PrintedRun, TraceSpec};
use super::report::{
    self, Action, Closing, Counterexample, PrefixKind, PropertyPrefix, Step, Witness,
};
use crate::tlc_cache::TlcCache;
use crate::verify::traces::Printed;

#[derive(Clone, Debug)]
pub struct Oracle {
    pub(super) java: PathBuf,
    pub(super) jar: PathBuf,
    pub(super) community: PathBuf,
    pub(super) library: Vec<PathBuf>,
    pub(super) timeout: Duration,
    pub(super) cache: TlcCache,
}

impl Oracle {
    /// Where TLC is installed, by the path it was given and by the one links lead to. A model can
    /// print either
    pub(crate) fn directories(&self) -> Vec<PathBuf> {
        let real = self.jar.canonicalize().ok();
        [Some(&self.jar), real.as_ref()]
            .into_iter()
            .flatten()
            .filter_map(|jar| jar.parent().map(Path::to_owned))
            .collect()
    }

    /// The same TLC, with only the modules its jars hold
    pub(crate) fn without_library(self) -> Self {
        Self {
            library: Vec::new(),
            ..self
        }
    }

    pub fn in_tools(tools: &Path, timeout: Duration) -> Result<Self, String> {
        Self::with_cache(
            tools,
            timeout,
            TlcCache::from_env().map_err(|e| format!("{e:#}"))?,
        )
    }

    pub fn with_cache(tools: &Path, timeout: Duration, cache: TlcCache) -> Result<Self, String> {
        let tools = std::path::absolute(tools).map_err(|e| e.to_string())?;
        let mut oracle = Self::for_search(
            "java".into(),
            tools.join("tla2tools.jar"),
            tools.join("CommunityModules-deps.jar"),
            timeout,
            cache,
        );
        let library = tools.join("tlapm-lib");
        if library.is_dir() {
            oracle.library.push(library);
        }
        Ok(oracle)
    }

    pub(crate) fn for_search(
        java: PathBuf,
        jar: PathBuf,
        community: PathBuf,
        timeout: Duration,
        cache: TlcCache,
    ) -> Self {
        Self {
            java,
            jar,
            community,
            timeout,
            cache,
            library: Vec::new(),
        }
    }

    pub(crate) fn validate_counterexample(
        &self,
        spec: &Path,
        cfg: &Path,
        cx: &Counterexample,
        work: &Path,
    ) -> Verdict {
        self.validate(&Model { spec, cfg }, Claim::try_from(cx)?, work)
    }

    /// Whether TLC, given the model alone, takes each step of `path` and meets its end there. Unlike
    /// a counterexample's check, this asks for no search that finds the path: a random walk or a
    /// deepening search may end in any of several
    pub(crate) fn validate_path(
        &self,
        spec: &Path,
        cfg: &Path,
        path: &Behavior,
        work: &Path,
    ) -> Verdict {
        let claim = Claim::try_from(path)?;
        let unavailable =
            |e: color_eyre::Report| Failure::Unavailable(Reason::Driver(format!("{e:#}")));
        let driver = Driver::new(self, &Model { spec, cfg }, work).map_err(unavailable)?;
        let (_, walk) = driver.walk(&claim).map_err(unavailable)?;
        walked(walk).map(|_| claim.confirmed())
    }

    /// Runs the model under TLC and captures what it prints. `library` adds module
    /// directories after the oracle's own
    pub(crate) fn printed_run(
        &self,
        spec: &Path,
        cfg: &Path,
        library: &[PathBuf],
    ) -> color_eyre::Result<PrintedRun> {
        driver::printed_run(self, &Model { spec, cfg }, library)
    }

    /// Runs the model under TLC with `flags`, one worker and `-tool` output
    pub(crate) fn tool_run(
        &self,
        spec: &Path,
        cfg: &Path,
        trace_spec: TraceSpec,
        flags: &[String],
    ) -> color_eyre::Result<ToolRun> {
        driver::tool_run(self, &Model { spec, cfg }, trace_spec, flags)
    }

    /// Runs TLC in `dir` with exactly `args`, outside the cache, since they may write files
    pub(crate) fn run_in(&self, dir: &Path, args: &[String]) -> color_eyre::Result<ToolRun> {
        driver::run_in(self, dir, args)
    }

    pub(super) fn validate(&self, model: &Model<'_>, claim: Claim, work: &Path) -> Verdict {
        let unavailable =
            |e: color_eyre::Report| Failure::Unavailable(Reason::Driver(format!("{e:#}")));
        let driver = Driver::new(self, model, work).map_err(unavailable)?;
        let walk = || driver.walk(&claim).map_err(unavailable);
        if matches!(
            claim.failure.kind,
            Kind::InvariantOverflow | Kind::SuccessorOverflow
        ) {
            let (traits, result) = walk()?;
            return checked_path(traits, result).map(|_| claim.confirmed());
        }
        decide(&claim, driver.search(&claim).map_err(unavailable)?, walk)
    }
}

/// How a run of TLC with `-tool` output ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ToolRun {
    Exited { exit: i32, stdout: String },
    TimedOut,
    Killed,
}

pub(super) struct Model<'a> {
    pub spec: &'a Path,
    pub cfg: &'a Path,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Refuted(String),
    Unavailable(Reason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reason {
    Driver(String),
    UnreadableValue(String),
    Unknown(String),
    History,
    External,
    Reduced,
    OtherFailure(String),
}

impl std::fmt::Display for Reason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Driver(s) | Self::Unknown(s) => f.write_str(s),
            Self::UnreadableValue(name) => write!(f, "unsupported printed TLA+ value for {name}"),
            Self::History => f.write_str("TLC needs the original search history"),
            Self::External => f.write_str("TLC depends on random choices or external inputs"),
            Self::Reduced => f.write_str("TLC timed out with VIEW or SYMMETRY"),
            Self::OtherFailure(s) => write!(f, "TLC found a different failure: {s}"),
        }
    }
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Refuted(s) => f.write_str(s),
            Self::Unavailable(reason) => reason.fmt(f),
        }
    }
}

pub type Verdict = Result<String, Failure>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum Kind {
    Invariant,
    Evaluation,
    Initial,
    Action,
    Temporal,
    Prefix,
    Deadlock,
    Arithmetic,
    InvariantOverflow,
    SuccessorOverflow,
    /// How a [`Behavior`] ends
    Property,
    Stop,
    Path,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct ReportedFailure {
    kind: Kind,
    name: Option<String>,
}

type Values = BTreeMap<String, Printed>;

#[derive(Debug, Serialize)]
struct Want {
    state: Values,
    label: Option<String>,
}

fn compact(text: &str) -> String {
    let mut quoted = false;
    let mut separated = false;
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut chars = text.chars();
    let mut value = String::with_capacity(text.len());
    while let Some(c) = chars.next() {
        if c == '"' {
            quoted = !quoted;
        }
        if !quoted && c.is_whitespace() {
            separated = true;
            continue;
        }
        if separated && word(c) && value.ends_with(word) {
            value.push(' ');
        }
        separated = false;
        value.push(c);
        if quoted && c == '\\' {
            value.extend(chars.next());
        }
    }
    value
}

fn values(state: &BTreeMap<String, String>) -> Result<Values, Failure> {
    let value = |(name, text): (&String, &String)| {
        let value = Printed::parse(text)
            .map_err(|_| Failure::Unavailable(Reason::UnreadableValue(name.clone())))?;
        Ok((name.clone(), value))
    };
    state.iter().map(value).collect()
}

impl TryFrom<&Step> for Want {
    type Error = Failure;

    fn try_from(step: &Step) -> Result<Self, Failure> {
        Ok(Self {
            state: values(step.state.vars())?,
            label: match &step.action {
                Action::Initial => None,
                Action::Named(s) => Some(compact(s)),
            },
        })
    }
}

/// A behavior's states, each variable's value as TLA+ text, and how it ends. It names no action
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Behavior {
    pub end: End,
    /// Never empty
    pub states: Vec<BTreeMap<String, String>>,
    /// Where a liveness counterexample loops back to, counting states from 1
    pub back_to: Option<usize>,
    /// The search goes on past violations, so states before the last may have some
    pub continued: bool,
}

/// What a [`Behavior`] shows
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum End {
    /// The last state is the first to violate the invariant
    Invariant(String),
    Deadlock,
    /// It violates this property, or some property where the name is not known
    Property(Option<String>),
    /// An error in evaluating the last state or a step from it, or the temporal formulas on the path
    Error,
    /// Nothing but a legal path
    Path,
}

impl TryFrom<&Behavior> for Claim {
    type Error = Failure;

    fn try_from(path: &Behavior) -> Result<Self, Failure> {
        let (kind, name) = match (&path.end, path.back_to) {
            (End::Invariant(name), _) => (Kind::Invariant, Some(name.clone())),
            (End::Deadlock, _) => (Kind::Deadlock, None),
            (End::Property(name), Some(_)) => (Kind::Temporal, name.clone()),
            (End::Property(name), None) => (Kind::Property, name.clone()),
            (End::Error, _) => (Kind::Stop, None),
            (End::Path, _) => (Kind::Path, None),
        };
        let steps = path.states.iter().map(|state| {
            let state = values(state)?;
            Ok(Want { state, label: None })
        });
        Ok(Self {
            failure: ReportedFailure { kind, name },
            steps: steps.collect::<Result<_, Failure>>()?,
            back: path.back_to,
            closing: None,
            continued: path.continued,
            bare: true,
        })
    }
}

#[derive(Debug, Serialize)]
pub(super) struct Claim {
    pub(super) failure: ReportedFailure,
    steps: Vec<Want>,
    back: Option<usize>,
    closing: Option<Closing>,
    pub(super) continued: bool,
    /// Only the steps and the end are judged, and states may repeat
    bare: bool,
}

impl TryFrom<&Counterexample> for Claim {
    type Error = Failure;

    fn try_from(cx: &Counterexample) -> Result<Self, Failure> {
        Ok(match cx {
            Counterexample::Safety(trace) => {
                let (kind, name) = match &trace.witness {
                    Witness::Invariant(n) => (Kind::Invariant, Some(n.clone())),
                    Witness::InvariantError(n) => (Kind::Evaluation, Some(n.clone())),
                    Witness::Deadlock => (Kind::Deadlock, None),
                    Witness::Overflow {
                        invariant: Some(n), ..
                    } => (Kind::InvariantOverflow, Some(n.clone())),
                    Witness::Overflow {
                        invariant: None, ..
                    } => (Kind::SuccessorOverflow, None),
                };
                Self {
                    failure: ReportedFailure { kind, name },
                    steps: trace
                        .steps
                        .iter()
                        .map(Want::try_from)
                        .collect::<Result<_, _>>()?,
                    back: None,
                    closing: None,
                    continued: trace.search == report::Search::Continue,
                    bare: false,
                }
            }
            Counterexample::Lasso(lasso) => Self {
                failure: ReportedFailure {
                    kind: Kind::Temporal,
                    name: Some(lasso.property.clone()),
                },
                steps: lasso
                    .steps()
                    .map(Want::try_from)
                    .collect::<Result<_, _>>()?,
                back: Some(lasso.loop_back()),
                closing: Some(match &lasso.closing {
                    Closing::Stutter => Closing::Stutter,
                    Closing::Action(n) => Closing::Action(compact(n)),
                }),
                continued: false,
                bare: false,
            },
        })
    }
}

impl TryFrom<&PropertyPrefix> for Claim {
    type Error = Failure;

    fn try_from(prefix: &PropertyPrefix) -> Result<Self, Failure> {
        let kind = match prefix.kind {
            PrefixKind::Action => Kind::Action,
            PrefixKind::SafetyTemporal => Kind::Prefix,
        };
        Ok(Self {
            failure: ReportedFailure {
                kind,
                name: Some(prefix.property.clone()),
            },
            steps: prefix
                .steps
                .iter()
                .map(Want::try_from)
                .collect::<Result<_, _>>()?,
            back: None,
            closing: None,
            continued: false,
            bare: false,
        })
    }
}

#[derive(Debug, Deserialize)]
struct Observed {
    state: Values,
    labels: Vec<String>,
}

#[derive(Debug, Deserialize)]
pub(super) struct Trace {
    steps: Vec<Observed>,
    back: Option<usize>,
    closing: Option<Closing<Vec<String>>>,
}

#[derive(Debug, PartialEq, Eq)]
struct Word<'a, T> {
    stem: &'a [T],
    cycle: &'a [T],
}

fn canonical<T: Eq>(states: &[T], back: Option<usize>) -> Option<Word<'_, T>> {
    let Some(back) = back else {
        return Some(Word {
            stem: states,
            cycle: &[],
        });
    };
    let mut start = back.checked_sub(1)?;
    let cycle = states.get(start..)?;
    let period = (1..=cycle.len())
        .find(|&p| cycle.len().is_multiple_of(p) && cycle[p..] == cycle[..cycle.len() - p])?;
    while start > 0 && states[start - 1] == states[start + period - 1] {
        start -= 1;
    }
    Some(Word {
        stem: &states[..start],
        cycle: &states[start..start + period],
    })
}

impl Trace {
    fn matches(&self, claim: &Claim) -> bool {
        if self.steps.is_empty() {
            return false;
        }
        let (closing_labels, closing_label) = match (&self.closing, &claim.closing) {
            (Some(Closing::Action(labels)), Some(Closing::Action(label))) => (labels, label),
            (Some(Closing::Stutter), Some(Closing::Stutter)) | (None, None) => {
                return self.back == claim.back
                    && self.steps.len() == claim.steps.len()
                    && self.steps.iter().zip(&claim.steps).all(|(step, want)| {
                        step.state == want.state
                            && want.label.as_ref().is_none_or(|l| step.labels.contains(l))
                    });
            }
            (Some(Closing::Stutter), Some(Closing::Action(_)))
            | (Some(Closing::Action(_)), Some(Closing::Stutter))
            | (Some(_), None)
            | (None, Some(_)) => return false,
        };
        let got: Vec<_> = self.steps.iter().map(|s| &s.state).collect();
        let want: Vec<_> = claim.steps.iter().map(|s| &s.state).collect();
        if canonical(&got, self.back) != canonical(&want, claim.back) {
            return false;
        }
        let matches_label = |index: usize, label: &str| {
            if let Some(step) = self.steps.get(index) {
                return step.labels.iter().any(|s| s == label);
            }
            let Some(back) = self.back else { return false };
            let offset = (index - self.steps.len()) % (self.steps.len() + 1 - back);
            if offset == 0 {
                closing_labels.iter().any(|s| s == label)
            } else {
                self.steps[back - 1 + offset]
                    .labels
                    .iter()
                    .any(|s| s == label)
            }
        };
        claim
            .steps
            .iter()
            .enumerate()
            .all(|(i, s)| s.label.as_ref().is_none_or(|l| matches_label(i, l)))
            && matches_label(claim.steps.len(), closing_label)
    }
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
pub(super) enum Dependency {
    Pure,
    /// It prints or writes registers, which no step reads
    Effects,
    History,
    External,
}

impl Dependency {
    pub(super) fn repeatable(self) -> bool {
        match self {
            Self::Pure | Self::Effects | Self::History => true,
            Self::External => false,
        }
    }

    fn require_walkable(self) -> Result<(), Failure> {
        match self {
            Self::Pure => Ok(()),
            Self::Effects | Self::History => Err(Failure::Unavailable(Reason::History)),
            Self::External => Err(Failure::Unavailable(Reason::External)),
        }
    }

    fn refutation(self, detail: String) -> Failure {
        if self.repeatable() {
            Failure::Refuted(detail)
        } else {
            Failure::Unavailable(Reason::External)
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize)]
pub(super) struct ModelTraits {
    pub dependency: Dependency,
    pub reduced_search: bool,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum InitialCandidate {
    State(Values),
    Ordinal(NonZeroUsize),
}

#[derive(Debug)]
pub(super) enum Search {
    Rejected {
        code: i32,
        detail: String,
        dependency: Dependency,
    },
    NoError {
        dependency: Dependency,
    },
    InitializationFailed {
        candidate: InitialCandidate,
        traits: ModelTraits,
    },
    Failed {
        failure: ReportedFailure,
        trace: Option<Trace>,
        traits: ModelTraits,
    },
    TimedOut,
    Unknown {
        reason: String,
    },
}

#[derive(Debug, Deserialize)]
pub(super) enum PathFault {
    Initial,
    Transition,
    Repeated,
    Label,
    Constraint,
    EarlierFailure,
    DifferentFailure,
    NoFailure,
    NotDeadlocked,
    Deadlock,
    Loop,
    UnfairLoop,
    Property,
}

#[derive(Debug, Deserialize)]
pub(super) enum LabelMatch {
    All,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "status")]
pub(super) enum Walk {
    Confirms {
        labels: LabelMatch,
        #[serde(rename = "initialOrdinal")]
        initial_ordinal: NonZeroUsize,
    },
    Contradicts {
        fault: PathFault,
        reason: String,
    },
    Unknown {
        reason: String,
    },
}

impl Claim {
    fn agrees_after_walk(&self, failure: &ReportedFailure) -> bool {
        if failure == &self.failure {
            return true;
        }
        if failure.kind != self.failure.kind || failure.name.is_some() {
            return false;
        }
        match failure.kind {
            Kind::Temporal | Kind::Prefix => true,
            Kind::Invariant
            | Kind::Evaluation
            | Kind::Initial
            | Kind::Action
            | Kind::Deadlock
            | Kind::Arithmetic
            | Kind::InvariantOverflow
            | Kind::SuccessorOverflow
            | Kind::Property
            | Kind::Stop
            | Kind::Path => false,
        }
    }

    fn confirmed(&self) -> String {
        let n = self.steps.len();
        let name = self.failure.name.as_deref().unwrap_or_default();
        let labels = n - 1 + usize::from(matches!(self.closing, Some(Closing::Action(_))));
        match self.failure.kind {
            Kind::Action => format!("TLC confirms the last step of {n} states violates {name}"),
            Kind::Prefix => format!(
                "TLC confirms that the prefix of {n} state{} violates {name}",
                if n == 1 { "" } else { "s" }
            ),
            Kind::Invariant
            | Kind::Evaluation
            | Kind::Initial
            | Kind::Deadlock
            | Kind::Temporal
            | Kind::Arithmetic
            | Kind::InvariantOverflow
            | Kind::SuccessorOverflow
            | Kind::Property
            | Kind::Stop
            | Kind::Path => {
                format!("TLC replays all {n} states; {labels}/{labels} action names checked")
            }
        }
    }
}

fn decide(
    claim: &Claim,
    search: Search,
    walk: impl FnOnce() -> Result<(ModelTraits, Walk), Failure>,
) -> Verdict {
    let searched = match search {
        Search::Rejected {
            code,
            detail,
            dependency,
        } => {
            return Err(dependency.refutation(format!("{detail} [EC {code}]")));
        }
        Search::NoError { dependency } => {
            return Err(
                dependency.refutation("TLC completed the search without a violation".into())
            );
        }
        Search::Unknown { reason } => return Err(Failure::Unavailable(Reason::Unknown(reason))),
        Search::InitializationFailed { candidate, traits } => {
            traits.dependency.require_walkable()?;
            let (traits, result) = walk()?;
            let ordinal = checked_path(traits, result)?;
            let same = match candidate {
                InitialCandidate::State(state) => claim.steps[0].state == state,
                InitialCandidate::Ordinal(n) => n == ordinal,
            };
            return if claim.failure.kind == Kind::Evaluation && claim.steps.len() == 1 && same {
                Ok(claim.confirmed())
            } else {
                Err(Failure::Unavailable(Reason::OtherFailure(
                    "TLC stopped during initialization".into(),
                )))
            };
        }
        Search::Failed {
            failure,
            trace,
            traits,
        } => {
            if failure == claim.failure && trace.as_ref().is_some_and(|t| t.matches(claim)) {
                return Ok(claim.confirmed());
            }
            traits.dependency.require_walkable()?;
            Some(failure)
        }
        Search::TimedOut => None,
    };
    let (traits, result) = walk()?;
    checked_path(traits, result)?;
    match searched {
        Some(failure) if claim.agrees_after_walk(&failure) => Ok(claim.confirmed()),
        Some(failure) => Err(Failure::Unavailable(Reason::OtherFailure(format!(
            "{failure:?}"
        )))),
        None if traits.reduced_search => Err(Failure::Unavailable(Reason::Reduced)),
        None => Ok(claim.confirmed()),
    }
}

fn checked_path(traits: ModelTraits, walk: Walk) -> Result<NonZeroUsize, Failure> {
    traits.dependency.require_walkable()?;
    walked(walk)
}

fn walked(walk: Walk) -> Result<NonZeroUsize, Failure> {
    match walk {
        Walk::Contradicts { fault, reason } => {
            Err(Failure::Refuted(format!("{reason} ({fault:?})")))
        }
        Walk::Unknown { reason } => Err(Failure::Unavailable(Reason::Unknown(reason))),
        Walk::Confirms {
            labels: LabelMatch::All,
            initial_ordinal,
        } => Ok(initial_ordinal),
    }
}

/// Identifiers in printed values that are reserved words, so never model values; a name
/// such as `Nat` is a model value when a printed value holds it, since a standard set is
/// never a state's value
const KEYWORDS: &[&str] = &[
    "TRUE", "FALSE", "SUBSET", "UNION", "DOMAIN", "STRING", "BOOLEAN",
];

pub fn bare_identifiers(text: &str, out: &mut BTreeSet<String>) {
    let b = text.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(b.len());
        } else if b[i].is_ascii_alphabetic() || b[i] == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let ident = &text[start..i];
            let is_field = text[i..].trim_start().starts_with("|->");
            if !is_field && !KEYWORDS.contains(&ident) {
                out.insert(ident.to_owned());
            }
        } else if b[i].is_ascii_digit() {
            // a number, or an identifier that starts with digits
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_words_preserve_phase_and_initial_state() {
        assert_eq!(canonical(b"abc", Some(2)), canonical(b"abcbcbc", Some(4)));
        assert_eq!(canonical(b"abc", Some(2)), canonical(b"abcb", Some(3)));
        assert_eq!(canonical(b"abb", Some(2)), canonical(b"ab", Some(2)));
        assert_ne!(canonical(b"abc", Some(2)), canonical(b"abc", Some(1)));
        assert_ne!(canonical(b"ab", None), canonical(b"ab", Some(1)));
        assert_eq!(canonical(b"abc", Some(4)), None);
    }

    #[test]
    fn quoted_spaces_and_escaped_quotes_are_part_of_the_value() {
        assert_eq!(compact(r#"<< "a b", "c\" d" >>"#), r#"<<"a b","c\" d">>"#);
        assert_ne!(compact(r#""a b""#), compact(r#""ab""#));
        assert_ne!(compact("1 2"), compact("12"));
        assert_ne!(compact("N ext"), compact("Next"));
    }

    #[test]
    fn a_stutter_cannot_supply_a_finite_action() {
        let state = Values::from([("x".into(), Printed::parse("0").unwrap())]);
        let trace = Trace {
            steps: vec![Observed {
                state: state.clone(),
                labels: vec![],
            }],
            back: Some(1),
            closing: Some(Closing::Stutter),
        };
        let mut claim = Claim {
            failure: ReportedFailure {
                kind: Kind::Temporal,
                name: Some("Live".into()),
            },
            steps: vec![Want {
                state: state.clone(),
                label: None,
            }],
            back: Some(1),
            closing: Some(Closing::Stutter),
            continued: false,
            bare: false,
        };
        assert!(trace.matches(&claim));
        claim.closing = Some(Closing::Action("Stuttering".into()));
        assert!(!trace.matches(&claim));
        claim.closing = Some(Closing::Stutter);
        claim.steps.push(Want {
            state,
            label: Some("Stuttering".into()),
        });
        claim.back = Some(2);
        assert!(!trace.matches(&claim));
    }

    #[test]
    fn exact_history_match_needs_no_walk_but_an_unattributed_lasso_does() {
        let traits = ModelTraits {
            dependency: Dependency::History,
            reduced_search: true,
        };
        let claim = Claim {
            failure: ReportedFailure {
                kind: Kind::Temporal,
                name: Some("Live".into()),
            },
            steps: vec![Want {
                state: Values::from([("x".into(), Printed::parse("0").unwrap())]),
                label: None,
            }],
            back: Some(1),
            closing: Some(Closing::Stutter),
            continued: false,
            bare: false,
        };
        let search = |name: Option<&str>, traits| Search::Failed {
            failure: ReportedFailure {
                kind: Kind::Temporal,
                name: name.map(str::to_owned),
            },
            trace: Some(Trace {
                steps: vec![Observed {
                    state: claim.steps[0].state.clone(),
                    labels: vec![],
                }],
                back: Some(1),
                closing: Some(Closing::Stutter),
            }),
            traits,
        };
        assert_eq!(
            decide(&claim, search(Some("Live"), traits), || panic!(
                "unexpected walk"
            )),
            Ok(claim.confirmed())
        );
        assert_eq!(
            decide(&claim, search(None, traits), || panic!(
                "cannot walk history"
            )),
            Err(Failure::Unavailable(Reason::History))
        );
        let pure = ModelTraits {
            dependency: Dependency::Pure,
            ..traits
        };
        assert_eq!(
            decide(&claim, search(None, pure), || Ok((
                pure,
                Walk::Unknown {
                    reason: "unsupported".into()
                }
            ))),
            Err(Failure::Unavailable(Reason::Unknown("unsupported".into())))
        );
        assert_eq!(
            decide(&claim, search(None, pure), || Ok((
                pure,
                Walk::Confirms {
                    labels: LabelMatch::All,
                    initial_ordinal: NonZeroUsize::MIN,
                }
            ))),
            Ok(claim.confirmed())
        );
        assert!(matches!(
            decide(&claim, Search::TimedOut, || Ok((
                pure,
                Walk::Contradicts {
                    fault: PathFault::UnfairLoop,
                    reason: "unfair".into()
                }
            ))),
            Err(Failure::Refuted(_))
        ));
    }
}
