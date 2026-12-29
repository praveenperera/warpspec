//! The TLC oracle: writes a wrapper module and config that pin TLC to one counterexample,
//! runs TLC, and turns its verdict into a pass or a diagnosis naming the failing state or step
//!
//! A safety trace of N states replays under the model's own `INIT`/`NEXT` or
//! `SPECIFICATION`, with a `CONSTRAINT` that keeps only the trace's state at each BFS level
//! (`TLCGet("level")`) up to the last state TLC would expand: state N - 1, or state N for a
//! deadlock. TLC checks invariants and implied actions even on successors a constraint
//! excludes, so every check is guarded to the trace's own states, and an implied action
//! listed last, which fails exactly on the step from state N - 1 to state N, proves that TLC
//! generates state N without expanding it, as TLC's own search would stop there. A second
//! run checks the violation, evaluation error or deadlock at state N. The model's checks of
//! a step apply to the steps into the states TLC expands, not the one into a violating last
//! state, whose invariants TLC checks first.
//!
//! A lasso becomes a spec of its own, with a counter `_tv_i` walking the stem and the cycle
//! and a weakly fair step back to the cycle's start, so its only fair behavior (up to
//! stuttering) is the lasso. TLC then checks that this behavior satisfies the model's
//! `SPECIFICATION` (initial predicate, every step including the closing one, and fairness)
//! and violates the property. With deadlock checking on, a state the lasso stutters on
//! forever must have a successor, or TLC would report a deadlock first.
//!
//! A finite prefix said to violate a temporal property replays under the model's own behavior,
//! constraints, `VIEW` and `SYMMETRY`, pinned to the prefix's states and checked against that
//! property alone. TLC then judges the values the model builds, which can differ from equal
//! printed ones (`2..2` and `{2}` under `ToString`). It may take one step past the prefix, since a
//! successor with the last state's fingerprint can be what fails, and TLC prints no state for it.
//! TLC exits 12 at the last state only when no continuation can satisfy the property: one that
//! merely fails when the last state repeats forever is a liveness violation, which exits 13.
//! An action property also exits 13, but TLC names the failing clause and prints a finite
//! trace. Replay must reproduce both, including the last step
//!
//! Every state must give exactly the spec's variables, and each model value a trace prints is
//! bound to a wrapper constant of its own (`_TV_MV_p1 = p1`), so no identifier in a value can
//! name a constant or definition of the spec

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;
use std::time::Duration;

use regex::Regex;

use super::cfg::{Behavior, ConfiguredOp, TlcCfg};
use super::report::{
    Action, Closing, Lasso, PrefixKind, PropertyPrefix, SafetyTrace, Search, State, Step, Witness,
};
use super::spec::{Clause, ClauseKind, Formula, SpecInfo};
use crate::tlc_cache::{JvmArg, ModelEnv, OracleInvocation, Outcome, TlcArg, TlcCache};
use crate::verify::traces::{TlcState, canon_tla, parse_tlc_trace};

/// The wrapper module's name
const MODULE: &str = "_TV";
/// The lasso spec's step counter
const COUNTER: &str = "_tv_i";
/// The prefix of the wrapper constant that holds each model value
const VALUE: &str = "_TV_MV_";

/// How TLC runs: the JVM, its classpath and the module search path
#[derive(Clone, Debug)]
pub struct Oracle {
    java: PathBuf,
    /// `tla2tools.jar` and any jars beside it, such as the CommunityModules
    pub classpath: Vec<PathBuf>,
    /// Directories TLC searches for modules, after the spec's own
    pub library: Vec<PathBuf>,
    /// Directories `warpspec-syntax` searches for modules, after the spec's own; it reads
    /// no jar, so this also lists the CommunityModules sources
    pub modules: Vec<PathBuf>,
    /// One TLC run's limit
    pub timeout: Duration,
    /// Where finished TLC runs are kept, so a rerun on unchanged inputs skips TLC
    cache: TlcCache,
}

impl Oracle {
    /// The oracle in `tools`: `tla2tools.jar`, plus `CommunityModules-deps.jar` and
    /// `tlapm-lib` when present
    pub fn in_tools(tools: &Path, timeout: Duration) -> Result<Self, String> {
        Self::with_cache(
            tools,
            timeout,
            TlcCache::from_env().map_err(|e| format!("{e:#}"))?,
        )
    }

    /// Use an explicit store instead of reading the process environment
    pub fn with_cache(tools: &Path, timeout: Duration, cache: TlcCache) -> Result<Self, String> {
        // TLC runs in each case's own directory, so a relative path would not resolve there
        let tools = std::path::absolute(tools)
            .map_err(|e| format!("resolving {}: {e}", tools.display()))?;
        let jar = tools.join("tla2tools.jar");
        if !jar.is_file() {
            return Err(format!("{} is missing; TLC is the oracle", jar.display()));
        }
        let mut classpath = vec![jar];
        let deps = tools.join("CommunityModules-deps.jar");
        if deps.is_file() {
            classpath.push(deps);
        }
        let library: Vec<PathBuf> = [tools.join("tlapm-lib")]
            .into_iter()
            .filter(|p| p.is_dir())
            .collect();
        Ok(Self {
            java: "java".into(),
            classpath,
            modules: library.clone(),
            library,
            timeout,
            cache,
        })
    }

    /// Replay with the search JVM, classpath, timeout and cache
    pub(crate) fn for_search(
        java: PathBuf,
        classpath: Vec<PathBuf>,
        timeout: Duration,
        cache: TlcCache,
    ) -> Self {
        Self {
            java,
            classpath,
            timeout,
            cache,
            modules: Vec::new(),
            library: Vec::new(),
        }
    }

    /// This oracle with `dirs` searched first for the modules `warpspec-syntax` reads, such
    /// as the CommunityModules sources that TLC takes from its jar
    pub fn with_modules(mut self, dirs: impl IntoIterator<Item = PathBuf>) -> Self {
        let mut modules: Vec<PathBuf> = dirs.into_iter().filter(|d| d.is_dir()).collect();
        modules.append(&mut self.modules);
        self.modules = modules;
        self
    }
}

/// The spec and config a counterexample came from
#[derive(Clone, Debug)]
pub struct Model<'a> {
    pub spec: &'a Path,
    pub cfg: &'a TlcCfg,
}

impl Model<'_> {
    fn dir(&self) -> &Path {
        self.spec.parent().unwrap_or(Path::new("."))
    }

    fn behavior_name(&self) -> String {
        match &self.cfg.behavior {
            Behavior::Specification(s) => s.clone(),
            Behavior::InitNext { init, next } => format!("{init} /\\ [][{next}]_vars"),
        }
    }
}

/// TLC's verdict on one run
#[derive(Clone, Debug, PartialEq, Eq)]
enum TlcError {
    /// `Model checking completed. No error has been found.`
    None,
    Invariant(String),
    InvariantEval(String),
    /// An implied action: its name, or TLC's location text for a conjunct of a formula
    ActionProperty(String),
    /// An error evaluating an implied action, by its name
    ActionPropertyEval(String),
    /// A property's initial predicate (TLC names the conjunct)
    InitialProperty(String),
    Temporal(String),
    /// A temporal property TLC does not name, as when evaluating the printed states again does
    /// not reproduce the failure
    TemporalProperties,
    Deadlock,
    /// Anything else, as TLC printed it
    Other(String),
}

struct TlcRun {
    error: TlcError,
    exit_code: i32,
    /// The error trace, when TLC printed one
    trace: Vec<TlcState>,
    /// The number of states in the error trace, 1 for an error in an initial state
    level: usize,
    distinct: Option<u64>,
    dir: PathBuf,
}

static ERROR_LINE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"(?m)^Error: (?:Invariant (.+) is violated|Evaluating invariant (.+) failed|Action property (.+) is violated|Property (.+) is violated by the initial state|Temporal property (.+) was violated|Evaluating action property (.+) failed|(Deadlock reached)|(Temporal properties were violated))",
    )
    .expect("static regex")
});

static POSITION: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^\d+\. Line (\d+), column \d+ to line \d+, column \d+ in (\S+)$")
        .expect("static regex")
});

static DISTINCT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(\d+) distinct states? found").expect("static regex"));

/// The first `Error:` paragraph of TLC's output, joined onto one line, with SANY's first
/// complaint when the wrapper did not parse
fn first_error(out: &str) -> Option<String> {
    if let Some(start) = out
        .find("***Parse Error***")
        .or_else(|| out.find("Semantic errors:"))
    {
        let para: Vec<&str> = out[start..]
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .take(5)
            .collect();
        return Some(para.join(" "));
    }
    let start = out.find("Error: ")?;
    let para: Vec<&str> = out[start..]
        .lines()
        .take_while(|l| !l.trim().is_empty() && !l.starts_with("Error: The behavior"))
        .take(8)
        .map(str::trim)
        .collect();
    Some(para.join(" "))
}

fn check_name(name: &str) -> &str {
    static WRAPPER: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"_Box(?:_Call\d+)?$").expect("static regex"));
    let head = name.split_once('(').map_or(name, |(head, _)| head).trim();
    WRAPPER
        .find(head)
        .map_or(head, |suffix| &head[..suffix.start()])
}

/// The wrapper definition whose line TLC names first among the expressions it was
/// evaluating when an error stopped it
fn evaluating(out: &str, module: &str) -> Option<String> {
    let lines: Vec<&str> = module.lines().collect();
    POSITION.captures_iter(out).find_map(|c| {
        if &c[2] != MODULE {
            return None;
        }
        let line = lines.get(c[1].parse::<usize>().ok()?.checked_sub(1)?)?;
        let (name, _) = line.split_once(" == ")?;
        let name = check_name(name);
        // The lasso's initial predicate encloses every initial check.
        (name.strip_prefix(MODULE)? != "_Init").then(|| name.to_owned())
    })
}

fn classify(out: &str, module: &str) -> TlcError {
    if let Some(caps) = ERROR_LINE.captures(out) {
        let get = |i: usize| caps.get(i).map(|m| m.as_str().to_string());
        if let Some(n) = get(1) {
            return TlcError::Invariant(n);
        }
        if let Some(n) = get(2) {
            return TlcError::InvariantEval(n);
        }
        if let Some(n) = get(3) {
            return TlcError::ActionProperty(n);
        }
        if let Some(n) = get(4) {
            return TlcError::InitialProperty(n);
        }
        if let Some(n) = get(5) {
            return TlcError::Temporal(n);
        }
        if let Some(n) = get(6) {
            return TlcError::ActionPropertyEval(n);
        }
        if get(8).is_some() {
            return TlcError::TemporalProperties;
        }
        return TlcError::Deadlock;
    }
    if out.contains("Model checking completed. No error has been found.") {
        return TlcError::None;
    }
    // an error evaluating an invariant or constraint in an initial state names neither,
    // only the expressions TLC was in, and the constraints' error leaves the initial
    // states unfinished
    let initial = out.contains("While working on the initial state:")
        || (out.contains("Computing initial states...")
            && !out.contains("Finished computing initial states"));
    if initial && let Some(name) = evaluating(out, module) {
        return TlcError::InvariantEval(name);
    }
    let tail: Vec<&str> = out.lines().rev().take(6).collect();
    TlcError::Other(first_error(out).unwrap_or_else(|| {
        tail.into_iter()
            .rev()
            .map(str::trim)
            .collect::<Vec<_>>()
            .join(" ")
    }))
}

impl Oracle {
    fn run(&self, model: &Model, dir: &Path, module: &str, cfg: &str) -> Result<TlcRun, Failure> {
        self.execute(model, dir, module, cfg)
            .map_err(Failure::Unavailable)
    }

    fn execute(
        &self,
        model: &Model,
        dir: &Path,
        module: &str,
        cfg: &str,
    ) -> Result<TlcRun, String> {
        let _ = fs::remove_dir_all(dir);
        fs::create_dir_all(dir).map_err(|e| format!("creating {}: {e}", dir.display()))?;
        fs::write(dir.join(format!("{MODULE}.tla")), module)
            .map_err(|e| format!("writing the wrapper module: {e}"))?;
        fs::write(dir.join(format!("{MODULE}.cfg")), cfg)
            .map_err(|e| format!("writing the wrapper config: {e}"))?;
        let spec_dir = std::path::absolute(model.dir())
            .map_err(|e| format!("resolving {}: {e}", model.dir().display()))?;
        let invocation = OracleInvocation {
            java: self.java.clone(),
            jvm: ["-XX:+UseParallelGC", "-Xmx1g"]
                .into_iter()
                .map(JvmArg::parse)
                .collect::<Result<_, _>>()
                .map_err(|e| e.to_string())?,
            library: std::iter::once(spec_dir)
                .chain(self.library.iter().cloned())
                .collect(),
            classpath: self.classpath.clone(),
            // warnings stay on: -nowarning also switches TLC's successor walk once every
            // variable is assigned, away from the default warpspec matches
            tlc: TlcArg::flags(["-workers", "1", "-cleanup", "-noGenerateSpecTE"])
                .chain([
                    TlcArg::Metadir(dir.join("meta")),
                    TlcArg::Config(PathBuf::from(format!("{MODULE}.cfg"))),
                ])
                .collect(),
            dir: dir.to_path_buf(),
            spec: format!("{MODULE}.tla"),
            env: ModelEnv::Inherited,
        };
        let outcome = crate::tlc::cached_oracle(
            &self.cache,
            &invocation,
            self.timeout,
            // TLC prints its banner before anything else, so output without it came
            // from something other than a TLC run
            |out| out.stdout.contains("TLC2 Version "),
        )
        .map_err(|e| format!("running TLC: {e:#}"))?;
        let (out, exit_code) = match outcome {
            Outcome::Exited(out) => (out.both(), out.exit_code),
            Outcome::Killed { .. } => return Err("TLC was killed during replay".into()),
            Outcome::TimedOut { .. } => {
                return Err(format!(
                    "TLC ran past {} s ({})",
                    self.timeout.as_secs(),
                    dir.display()
                ));
            }
        };
        fs::write(dir.join("tlc.out"), &out).map_err(|e| format!("writing tlc.out: {e}"))?;
        // a wrapper that never loaded gives no evidence about the reported behavior
        if !out.contains("TLC2 Version ")
            || out
                .lines()
                .any(|line| line.starts_with("Error: Parsing or semantic analysis failed"))
        {
            return Err(format!(
                "TLC could not load the replay in {}",
                dir.display()
            ));
        }
        let trace = parse_tlc_trace(&out);
        let initial = out.contains("While working on the initial state:");
        Ok(TlcRun {
            error: classify(&out, module),
            exit_code,
            level: if initial { 1 } else { trace.len() },
            trace,
            distinct: DISTINCT
                .captures_iter(&out)
                .last()
                .and_then(|c| c[1].parse().ok()),
            dir: dir.to_path_buf(),
        })
    }
}

/// The checks a wrapper adds, by the name TLC reports them under
#[derive(Clone, Debug, PartialEq, Eq)]
enum Check {
    /// A model invariant, or the state predicate of a `[]P` PROPERTY clause, as named
    Invariant(String),
    /// A PROPERTY clause TLC checks at the initial states
    InitialProperty(String),
    /// A `[][A]_v` PROPERTY clause, on every step
    ActionProperty(String),
    /// A model `CONSTRAINT`, which must hold on every state TLC explores
    Constraint(String),
    /// The model's `ACTION_CONSTRAINT`s, on every step
    ActionConstraint,
    /// A model `CONSTRAINT` evaluates at the last state, whatever its value
    ConstraintEval(String),
    /// The model's `ACTION_CONSTRAINT`s evaluate on the last step, whatever their value
    ActionConstraintEval,
    /// Each lasso step is a step of the model's next-state action, or changes no variable
    Edges,
    /// Each step is the action warpspec names for it
    Labels,
    /// Fails exactly when TLC generates the trace's last state from the one before
    Reach,
    /// The invariants TLC checks before the violated one hold at the last state
    Order,
    /// The last state witnesses the violation
    Witness,
    /// The lasso satisfies the model's behavior spec
    Holds,
    /// The lasso violates the property
    Negated,
}

/// The wrapper's definitions and the TLC names of its checks
#[derive(Default)]
struct Checks {
    names: Vec<(String, Check)>,
}

impl Checks {
    fn add(&mut self, name: String, check: Check) -> String {
        self.names.push((name.clone(), check));
        name
    }

    fn get(&self, name: &str) -> Option<&Check> {
        let name = check_name(name);
        self.names.iter().find(|(n, _)| n == name).map(|(_, c)| c)
    }
}

/// The distinction between an invalid counterexample and an incomplete replay
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The report contradicts the model
    Refuted(String),
    /// The oracle could not perform the check
    Unavailable(String),
}

impl From<String> for Failure {
    fn from(detail: String) -> Self {
        Self::Refuted(detail)
    }
}

fn refuted<T>(detail: String) -> Result<T, Failure> {
    Err(Failure::Refuted(detail))
}

/// TLC's confirmation or a classified replay failure
pub type Verdict = Result<String, Failure>;

/// Identifiers in printed values that are reserved words, so never model values; a name
/// such as `Nat` is a model value when a printed value holds it, since a standard set is
/// never a state's value
const KEYWORDS: &[&str] = &[
    "TRUE", "FALSE", "SUBSET", "UNION", "DOMAIN", "STRING", "BOOLEAN",
];

/// Rewrites each bare identifier in TLA+ value text with `f`: a model value, leaving out
/// strings, keywords and record field names
fn map_identifiers(text: &str, mut f: impl FnMut(&str) -> String) -> String {
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let (mut i, mut copied) = (0, 0);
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
                out.push_str(&text[copied..start]);
                out.push_str(&f(ident));
                copied = i;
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
    out.push_str(&text[copied..]);
    out
}

/// Bare identifiers in TLA+ value text: model values, leaving out strings, keywords and
/// record field names
pub fn bare_identifiers(text: &str, out: &mut BTreeSet<String>) {
    map_identifiers(text, |ident| {
        out.insert(ident.to_string());
        ident.to_string()
    });
}

/// The model values a wrapper declares, each as a constant of its own
#[derive(Default)]
struct Values(BTreeSet<String>);

impl Values {
    /// `text` with each model value replaced by its wrapper constant
    fn rewrite(&mut self, text: &str) -> String {
        map_identifiers(text, |ident| {
            self.0.insert(ident.to_string());
            format!("{VALUE}{ident}")
        })
    }
}

/// Splits `text` at its top-level commas
fn split_args(text: &str) -> Vec<&str> {
    let b = text.as_bytes();
    let (mut depth, mut start, mut i) = (0i32, 0, 0);
    let mut out = Vec::new();
    while i < b.len() {
        match b[i] {
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += if b[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'<' if b.get(i + 1) == Some(&b'<') => {
                depth += 1;
                i += 1;
            }
            b'>' if b.get(i + 1) == Some(&b'>') => {
                depth -= 1;
                i += 1;
            }
            b',' if depth == 0 => {
                out.push(text[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(text[start..].trim());
    out
}

/// Whether `name` is an operator name as a step's action gives it, `I!Op` through a named
/// instance
fn is_op_name(name: &str) -> bool {
    name.split('!').all(|part| {
        !part.is_empty()
            && part.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            && part.bytes().any(|c| c.is_ascii_alphabetic())
    })
}

/// The TLA+ expression a step's action name stands for, with its arguments' model values
/// through `values`; `None` for an operator with parameters named alone, as warpspec names
/// a step whose arguments depend on the state, which says only which operator took it. An
/// `Err` says why the name cannot be a step of the spec
fn label_expr(
    label: &str,
    cfg: &TlcCfg,
    arities: &BTreeMap<String, usize>,
    values: &mut Values,
) -> Result<Option<String>, String> {
    let (op, args) = match label.split_once('(') {
        Some((op, rest)) => {
            let args = rest
                .strip_suffix(')')
                .ok_or_else(|| format!("`{label}` is not an operator call"))?;
            (op, Some(args))
        }
        None => (label, None),
    };
    if !is_op_name(op) {
        return Err(format!("`{label}` is not an operator call"));
    }
    let arity = *arities
        .get(op)
        .ok_or_else(|| format!("`{label}` names no operator of the spec"))?;
    match args {
        None if arity > 0 => Ok(None),
        None => Ok(Some(cfg.action_expr(op))),
        Some(args) => {
            let given = split_args(args).len();
            if given != arity {
                return Err(format!(
                    "`{label}` gives {op} {}, but it takes {arity}",
                    plural(given, "argument", "arguments")
                ));
            }
            Ok(Some(format!("{op}({})", values.rewrite(args))))
        }
    }
}

/// A state's variables with their values as wrapper text
type Rendered = Vec<(String, String)>;

fn render(state: &State, values: &mut Values) -> Rendered {
    state
        .vars()
        .iter()
        .map(|(var, value)| (var.clone(), values.rewrite(value)))
        .collect()
}

/// `x = (v) /\ y = (w)`, or with `x'` when `primed`
fn state_pred(state: &Rendered, primed: bool) -> String {
    let p = if primed { "'" } else { "" };
    state
        .iter()
        .map(|(var, value)| format!("({var}{p} = ({value}))"))
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

fn var_tuple(state: &State, counter: bool) -> String {
    let mut names: Vec<&str> = state.vars().keys().map(String::as_str).collect();
    if counter {
        names.insert(0, COUNTER);
    }
    format!("<<{}>>", names.join(", "))
}

fn conj(parts: &[impl std::fmt::Display]) -> String {
    if parts.is_empty() {
        "TRUE".into()
    } else {
        parts
            .iter()
            .map(|p| format!("({p})"))
            .collect::<Vec<_>>()
            .join(" /\\ ")
    }
}

fn short(text: &str, max: usize) -> String {
    if text.chars().count() <= max {
        text.to_string()
    } else {
        format!("{}...", text.chars().take(max).collect::<String>())
    }
}

/// The variables whose values differ between two states, as `x: a -> b`
fn diff(from: &State, to: &State) -> String {
    let changed: Vec<String> = from
        .vars()
        .iter()
        .filter_map(|(var, a)| {
            let b = to.vars().get(var)?;
            (canon_tla(a) != canon_tla(b))
                .then(|| format!("{var}: {} -> {}", short(a, 80), short(b, 80)))
        })
        .collect();
    if changed.is_empty() {
        "no variable changes".into()
    } else {
        changed.join("; ")
    }
}

/// Fails unless every state gives exactly the spec's variables
fn check_variables<'a>(
    steps: impl Iterator<Item = &'a Step>,
    variables: &BTreeSet<String>,
) -> Result<(), String> {
    for (k, step) in steps.enumerate() {
        let given: BTreeSet<&String> = step.state.vars().keys().collect();
        let missing: Vec<&str> = variables
            .iter()
            .filter(|v| !given.contains(v))
            .map(String::as_str)
            .collect();
        let extra: Vec<&str> = given
            .iter()
            .filter(|v| !variables.contains(**v))
            .map(|v| v.as_str())
            .collect();
        if !missing.is_empty() || !extra.is_empty() {
            return Err(format!(
                "state {} does not give exactly the spec's variables (missing: {}; unknown: {})",
                k + 1,
                if missing.is_empty() {
                    "-".into()
                } else {
                    missing.join(", ")
                },
                if extra.is_empty() {
                    "-".into()
                } else {
                    extra.join(", ")
                },
            ));
        }
    }
    Ok(())
}

/// The spec's variables, operators and PROPERTY clauses, read once per counterexample
fn spec_info(
    oracle: &Oracle,
    model: &Model,
    work: &Path,
    lasso_target: Option<&str>,
) -> Result<SpecInfo, String> {
    SpecInfo::load(
        model.spec,
        &oracle.classpath,
        &oracle.modules,
        model.cfg,
        &work.join("probe"),
        lasso_target,
    )
}

/// The PROPERTY clauses TLC checks at states and steps, or why they cannot be had
fn clauses(info: &SpecInfo) -> Result<&[Clause], String> {
    info.clauses.as_deref().map_err(Clone::clone)
}

enum Predicate<'a> {
    Invariant(Cow<'a, str>),
    Property(&'a Formula),
}

impl Predicate<'_> {
    fn register(
        &self,
        name: String,
        guard: &str,
        require_true: bool,
        module: &mut String,
        invariants: &mut Vec<String>,
        properties: &mut Vec<String>,
    ) {
        let text = match self {
            Self::Invariant(text) => text.as_ref(),
            Self::Property(formula) => &formula.body,
        };
        let test = if require_true {
            format!("({text})")
        } else {
            format!("(({text}) \\/ TRUE)")
        };
        let predicate = format!("({guard}) => {test}");
        match self {
            Self::Invariant(_) => {
                let _ = writeln!(module, "{name} == {predicate}");
                invariants.push(name);
            }
            Self::Property(formula) => properties.push(formula.boxed(module, &name, predicate)),
        }
    }
}

/// A check TLC makes at every state it reaches
struct StateCheck<'a> {
    predicate: Predicate<'a>,
    /// How diagnoses name it
    label: String,
    /// The names a report may give it by
    answers: Vec<&'a str>,
}

/// What TLC checks at every state, in its order: each INVARIANT, then each `[]P` clause of
/// the PROPERTYs, in config order
fn state_checks<'a>(model: &'a Model, clauses: &'a [Clause]) -> Vec<StateCheck<'a>> {
    let invariants = model.cfg.invariants.iter().map(|i| StateCheck {
        predicate: Predicate::Invariant(model.cfg.configured(i).expr),
        label: i.clone(),
        answers: vec![i.as_str()],
    });
    let boxes = clauses
        .iter()
        .filter(|c| c.kind == ClauseKind::Invariant)
        .map(|c| StateCheck {
            predicate: Predicate::Property(&c.formula),
            label: clause_label(c),
            answers: [c.name.as_str(), c.property.as_str()]
                .into_iter()
                .chain(c.target_name.as_deref())
                .collect(),
        });
    invariants.chain(boxes).collect()
}

/// How diagnoses name a PROPERTY clause: by TLC's name for it, and its PROPERTY when that
/// differs
fn clause_label(c: &Clause) -> String {
    if c.name == c.property {
        c.name.clone()
    } else {
        format!("{} (of PROPERTY {})", c.name, c.property)
    }
}

/// The trace's states up to BFS level `upto` (`_TV_S1` to `_TV_S<upto>`), with no
/// arithmetic a model may not import
fn at_most(tlc_get: &str, upto: usize) -> String {
    if upto == 0 {
        return "FALSE".to_string();
    }
    format!("(CASE {} [] OTHER -> FALSE)", level_arms(tlc_get, upto))
}

/// The `CASE` arms that give each level up to `upto` the trace's state there
fn level_arms(tlc_get: &str, upto: usize) -> String {
    (1..=upto)
        .map(|k| format!("{tlc_get}(\"level\") = {k} -> {MODULE}_S{k}"))
        .collect::<Vec<_>>()
        .join(" [] ")
}

/// A constraint that keeps the trace's states up to level `upto` and any state one level after
/// it, so TLC expands the last state and no further
fn pinned_and_after(tlc_get: &str, upto: usize) -> String {
    format!(
        "(CASE {} [] {tlc_get}(\"level\") = {} -> TRUE [] OTHER -> FALSE)",
        level_arms(tlc_get, upto),
        upto + 1
    )
}

/// A constraint that keeps the trace's states up to level `upto`; TLC rejects a constraint
/// that is constant FALSE, so excluding every state takes one that depends on the state
fn pinned(tlc_get: &str, upto: usize) -> String {
    if upto == 0 {
        format!("{MODULE}_S1 /\\ ~{MODULE}_S1")
    } else {
        at_most(tlc_get, upto)
    }
}

/// `then` if TLC gets past the `constraints` before it, which it evaluates in order until
/// one is FALSE: in the step's new state when `primed`
fn reached(constraints: &[ConfiguredOp<'_>], then: &str, primed: bool) -> String {
    if constraints.is_empty() {
        return format!("({then})");
    }
    let prime = if primed { "'" } else { "" };
    format!(
        "(IF ({}){prime} THEN ({then}) ELSE TRUE)",
        conj(constraints)
    )
}

/// Whether two states give every variable the same value
fn same_state(a: &State, b: &State) -> bool {
    a.vars().iter().all(|(var, x)| {
        b.vars()
            .get(var)
            .is_some_and(|y| canon_tla(x) == canon_tla(y))
    })
}

/// Whether TLC's error trace is exactly the states of `steps`
fn same_trace(trace: &[TlcState], steps: &[Step]) -> bool {
    trace.len() == steps.len()
        && trace.iter().zip(steps).all(|(tlc, step)| {
            let given = step.state.vars();
            tlc.vars.len() == given.len()
                && given.iter().all(|(var, value)| {
                    tlc.vars
                        .get(var)
                        .is_some_and(|v| canon_tla(v) == canon_tla(value))
                })
        })
}

/// The wrapper module's header: the root module copied under the wrapper's name, then the
/// model values it declares
fn header(info: &SpecInfo, values: &Values) -> String {
    let mut out = info.module_head(MODULE);
    if !values.0.is_empty() {
        let names: Vec<String> = values.0.iter().map(|v| format!("{VALUE}{v}")).collect();
        let _ = writeln!(out, "CONSTANTS {}", names.join(", "));
    }
    out
}

/// The config's constants, then the model values, then the behavior unless `own_spec`
fn cfg_header(model: &Model, info: &SpecInfo, values: &Values, own_spec: bool) -> String {
    let mut out = String::new();
    for body in model.cfg.bindings(&info.root_name, MODULE) {
        let _ = writeln!(out, "CONSTANTS\n{body}");
    }
    if !values.0.is_empty() {
        out.push_str("CONSTANTS\n");
        for v in &values.0 {
            let _ = writeln!(out, "  {VALUE}{v} = {v}");
        }
    }
    if own_spec {
        let _ = writeln!(out, "SPECIFICATION {MODULE}_Spec");
    } else {
        match &model.cfg.behavior {
            Behavior::InitNext { init, next } => {
                let _ = writeln!(out, "INIT {init}\nNEXT {next}");
            }
            Behavior::Specification(spec) => {
                let _ = writeln!(out, "SPECIFICATION {spec}");
            }
        }
    }
    out
}

fn location(run: &TlcRun) -> String {
    format!(" (TLC output in {})", run.dir.join("tlc.out").display())
}

fn plural(n: usize, one: &str, many: &str) -> String {
    if n == 1 {
        format!("1 {one}")
    } else {
        format!("{n} {many}")
    }
}

/// The position among `checks` of the check a trace's last state witnesses
fn target(model: &Model, checks: &[StateCheck], name: &str) -> Result<usize, String> {
    if let Some(at) = checks.iter().position(|c| c.answers.contains(&name)) {
        return Ok(at);
    }
    if model.cfg.properties.iter().any(|p| p == name) {
        return Err(format!(
            "{name} is a PROPERTY, but TLC checks no clause of it at a single state, so no state can violate it"
        ));
    }
    Err(format!(
        "{name} is not an INVARIANT or PROPERTY of the config"
    ))
}

/// How many action names a check covered, out of how many steps
fn action_names(checked: usize, unchecked: usize, steps: usize) -> String {
    let mut out = format!("{checked}/{steps} action names checked");
    if unchecked > 0 {
        let _ = write!(
            out,
            ", {unchecked} more naming only an operator with parameters, so unchecked"
        );
    }
    out
}

/// Validates a safety trace against TLC; `work` holds each run's files
pub fn validate_safety(
    oracle: &Oracle,
    model: &Model,
    trace: &SafetyTrace,
    work: &Path,
) -> Verdict {
    let n = trace.steps.len();
    let info = spec_info(oracle, model, work, None).map_err(Failure::Unavailable)?;
    check_variables(trace.steps.iter(), &info.variables)?;
    // a shortest counterexample never revisits a state, and pinning levels needs that
    for (j, later) in trace.steps.iter().enumerate() {
        if let Some(i) = trace.steps[..j]
            .iter()
            .position(|earlier| same_state(&earlier.state, &later.state))
        {
            return refuted(format!(
                "state {} repeats state {}: the trace is not a simple path",
                j + 1,
                i + 1
            ));
        }
    }

    let clauses = clauses(&info).map_err(Failure::Unavailable)?;
    let state_checks = state_checks(model, clauses);
    let target = match &trace.witness {
        Witness::Deadlock if !model.cfg.check_deadlock => {
            return refuted(
                "the trace ends in a deadlock, but the config sets CHECK_DEADLOCK FALSE".into(),
            );
        }
        Witness::Deadlock | Witness::Overflow { .. } => None,
        Witness::Invariant(name) | Witness::InvariantError(name) => {
            Some(target(model, &state_checks, name)?)
        }
    };
    // TLC checks the last state of a failure it shares, and only reaches the last state of an
    // overflow, which may be an error TLC raises expanding it; a deadlock it expands
    let reach_last = target.is_some() || matches!(trace.witness, Witness::Overflow { .. });
    let mut values = Values::default();
    let states: Vec<Rendered> = trace
        .steps
        .iter()
        .map(|s| render(&s.state, &mut values))
        .collect();
    let mut labels: Vec<(usize, String)> = Vec::new();
    let mut unchecked = 0;
    for (k, step) in trace.steps.iter().enumerate().skip(1) {
        if let Action::Named(label) = &step.action {
            match label_expr(label, model.cfg, &info.arities, &mut values)
                .map_err(|why| format!("step {k} -> {}: {why}", k + 1))?
            {
                Some(e) => labels.push((k, e)),
                None => unchecked += 1,
            }
        }
    }
    let vars = var_tuple(&trace.steps[0].state, false);
    // TLC expands every state but a violating last one, which it only checks
    let explored = if reach_last { n - 1 } else { n };
    // a --continue search expands a state that fails a check, so only the last state's
    // failure is the trace's
    let first_failure = trace.search == Search::FirstFailure;
    let tlc_get = info.tlc_get;

    let mut base = header(&info, &values);
    for (k, state) in states.iter().enumerate() {
        let _ = writeln!(base, "{MODULE}_S{} == {}", k + 1, state_pred(state, false));
        if k > 0 {
            let _ = writeln!(base, "{MODULE}_P{} == {}", k + 1, state_pred(state, true));
        }
    }
    let _ = writeln!(base, "{MODULE}_Pinned == {}", pinned(tlc_get, explored));
    let _ = writeln!(
        base,
        "{MODULE}_AtLast == {tlc_get}(\"level\") = {n} /\\ {MODULE}_S{n}"
    );
    let pair = |k: usize| format!("({MODULE}_S{k} /\\ {MODULE}_P{})", k + 1);
    // the steps into the states TLC expands, which pass every check TLC makes on a step;
    // the step into a violating last state only has to reach it, as TLC checks the state's
    // invariants before anything about the step, ACTION_CONSTRAINT included
    let expanded_steps: Vec<String> = (1..explored).map(pair).collect();
    let guarded = at_most(tlc_get, explored);

    // run 1: replay with the model's checks and the action names, ending on state N
    let mut checks = Checks::default();
    let mut module = base.clone();
    let mut invariants = Vec::new();
    let constraints = model.cfg.state_bounds();
    let action_constraints = model.cfg.action_bounds();
    for (j, c) in constraints.iter().enumerate() {
        let name = checks.add(format!("{MODULE}_Con{j}"), Check::Constraint(c.name.into()));
        let _ = writeln!(module, "{name} == {guarded} => ({c})");
        invariants.push(name);
    }
    // TLC decides whether to explore a new state, initial ones included, before it checks
    // the state's invariants: it evaluates the CONSTRAINTs in order up to the first that is
    // FALSE, then, only if none is, the ACTION_CONSTRAINTs the same way. So at a violating
    // last state the ones it reaches must evaluate, whatever their value
    if reach_last {
        for (j, c) in constraints.iter().enumerate() {
            let name = checks.add(
                format!("{MODULE}_ConEval{j}"),
                Check::ConstraintEval(c.name.into()),
            );
            let _ = writeln!(
                module,
                "{name} == {MODULE}_AtLast => {}",
                reached(&constraints[..j], &format!("({c}) \\/ TRUE"), false)
            );
            invariants.push(name);
        }
    }
    let mut properties = Vec::new();
    let last_step = reach_last && n > 1;
    if first_failure {
        for (j, c) in state_checks.iter().enumerate() {
            let name = checks.add(
                format!("{MODULE}_Inv{j}"),
                Check::Invariant(c.label.clone()),
            );
            c.predicate.register(
                name,
                &guarded,
                true,
                &mut module,
                &mut invariants,
                &mut properties,
            );
        }
        let initial = at_most(tlc_get, explored.min(1));
        for (j, c) in clauses
            .iter()
            .filter(|c| c.kind == ClauseKind::Init)
            .enumerate()
        {
            let name = checks.add(
                format!("{MODULE}_InitProp{j}"),
                Check::InitialProperty(clause_label(c)),
            );
            Predicate::Property(&c.formula).register(
                name,
                &initial,
                true,
                &mut module,
                &mut invariants,
                &mut properties,
            );
        }
    }
    if !expanded_steps.is_empty() {
        let steps = expanded_steps.join(" \\/ ");
        if !action_constraints.is_empty() {
            let name = checks.add(format!("{MODULE}_ActCon"), Check::ActionConstraint);
            let _ = writeln!(
                module,
                "{name} == [][({steps}) => {}]_{vars}",
                conj(&action_constraints)
            );
            properties.push(name);
        }
        if first_failure {
            for (j, c) in clauses.iter().enumerate() {
                let ClauseKind::Action { sub } = &c.kind else {
                    continue;
                };
                let name = checks.add(
                    format!("{MODULE}_Act{j}"),
                    Check::ActionProperty(clause_label(c)),
                );
                properties.push(c.formula.boxed_action(
                    &mut module,
                    &name,
                    format!(
                        "[][({steps}) => (({}) \\/ UNCHANGED ({sub}))]_{vars}",
                        c.formula.body
                    ),
                ));
            }
        }
    }
    if last_step && !action_constraints.is_empty() {
        let name = checks.add(format!("{MODULE}_ActConEval"), Check::ActionConstraintEval);
        let _ = writeln!(
            module,
            "{name} == [][{} => {}]_{vars}",
            pair(n - 1),
            reached(
                &constraints,
                &format!("({}) \\/ TRUE", conj(&action_constraints)),
                true
            )
        );
        properties.push(name);
    }
    if !labels.is_empty() {
        let parts: Vec<String> = labels
            .iter()
            .map(|(k, e)| format!("{} => ({e})", pair(*k)))
            .collect();
        let name = checks.add(format!("{MODULE}_Labels"), Check::Labels);
        let _ = writeln!(module, "{name} == [][{}]_{vars}", conj(&parts));
        properties.push(name);
    }
    if reach_last {
        // listed last, so TLC checks every other property of the last step first
        let name = checks.add(format!("{MODULE}_Reach"), Check::Reach);
        if n == 1 {
            let _ = writeln!(module, "{name} == ~{MODULE}_AtLast");
            let reach = format!("{name}_Box");
            let _ = writeln!(module, "{reach} == []{name}");
            properties.push(reach);
        } else {
            let _ = writeln!(module, "{name} == [][~{}]_{vars}", pair(n - 1));
            properties.push(name);
        }
    }
    module.push_str("====\n");
    let mut cfg = cfg_header(model, &info, &values, false);
    let _ = writeln!(cfg, "CONSTRAINT {MODULE}_Pinned");
    if !invariants.is_empty() {
        let _ = writeln!(cfg, "INVARIANT {}", invariants.join(" "));
    }
    if !properties.is_empty() {
        let _ = writeln!(cfg, "PROPERTY {}", properties.join(" "));
    }
    cfg.push_str("CHECK_DEADLOCK FALSE\n");
    let run = oracle.run(model, &work.join("replay"), &module, &cfg)?;
    let label_of = |level: usize| {
        trace
            .steps
            .get(level.wrapping_sub(1))
            .map_or_else(|| "?".to_string(), |s| s.action.to_string())
    };
    let reached = match &run.error {
        TlcError::Invariant(name) | TlcError::ActionProperty(name) => {
            checks.get(name) == Some(&Check::Reach)
        }
        TlcError::None => !reach_last && run.distinct == Some(n as u64),
        _ => false,
    };
    if !reached {
        if run.error != TlcError::None {
            return refuted(diagnose_safety(&run.error, &run, &checks, &label_of));
        }
        // every state TLC expanded is the trace's, so the count says how far it got
        let d = run.distinct.unwrap_or(0) as usize;
        if d == 0 || n == 1 {
            return refuted(format!(
                "state 1 is not an initial state of the model{}",
                location(&run)
            ));
        }
        if d >= n {
            return refuted(format!(
                "TLC reached {d} states for a trace of {n}{}",
                location(&run)
            ));
        }
        return refuted(format!(
            "step {d} -> {} ({}) is not a step of the model: TLC generates no successor of state {d} equal to state {} ({}){}",
            d + 1,
            label_of(d + 1),
            d + 1,
            diff(&trace.steps[d - 1].state, &trace.steps[d].state),
            location(&run)
        ));
    }

    let pass = format!(
        "TLC replays {} and confirms the {}; {}",
        if n == 1 {
            "the 1 state".to_string()
        } else {
            format!("all {n} states")
        },
        trace.witness,
        action_names(labels.len(), unchecked, n - 1)
    );

    if let Witness::Overflow { .. } = &trace.witness {
        return Ok(format!(
            "TLC replays {} up to the {} in state {n}, which TLC, sharing no state encoding, does not check; {}",
            if n == 1 {
                "the 1 state".to_string()
            } else {
                format!("all {n} states")
            },
            trace.witness,
            action_names(labels.len(), unchecked, n - 1)
        ));
    }

    // run 2: the witness at state N
    let mut module = base;
    let mut cfg = cfg_header(model, &info, &values, false);
    let _ = writeln!(cfg, "CONSTRAINT {MODULE}_Pinned");
    let Some(at) = target else {
        let checks = Checks::default();
        module.push_str("====\n");
        cfg.push_str("CHECK_DEADLOCK TRUE\n");
        let run = oracle.run(model, &work.join("witness"), &module, &cfg)?;
        return match &run.error {
            TlcError::Deadlock if run.level == n => Ok(pass),
            TlcError::None => refuted(format!(
                "state {n} is not a deadlock: TLC finds a successor{}",
                location(&run)
            )),
            err => refuted(diagnose_safety(err, &run, &checks, &label_of)),
        };
    };
    let name = match &trace.witness {
        Witness::Invariant(name) | Witness::InvariantError(name) => name.as_str(),
        Witness::Deadlock | Witness::Overflow { .. } => {
            unreachable!("a deadlock or an overflow has no target")
        }
    };
    let what = match state_checks[at].predicate {
        Predicate::Invariant(_) => "invariant",
        Predicate::Property(_) => "property",
    };
    // TLC checks every INVARIANT, then each []P clause, in config order, and reports the
    // first that fails, so the first that fails must be one the trace names. Each clause
    // that answers to the name gets a run of its own, as TLA+ cannot catch an evaluation
    // error to tell which clause of a chain raised it
    let candidates: Vec<usize> = (at..state_checks.len())
        .filter(|&j| state_checks[j].answers.contains(&name))
        .collect();
    let violation = matches!(trace.witness, Witness::Invariant(_));
    let mut last_run = None;
    for (round, &j) in candidates.iter().enumerate() {
        let mut module = module.clone();
        let mut cfg = cfg.clone();
        let mut checks = Checks::default();
        let mut invariants = Vec::new();
        let mut properties = Vec::new();
        for (k, check) in state_checks[..=j].iter().enumerate() {
            let name = if k == j {
                checks.add(format!("{MODULE}_Witness"), Check::Witness)
            } else {
                checks.add(format!("{MODULE}_Order{k}"), Check::Order)
            };
            // a continued search still evaluates every preceding check
            check.predicate.register(
                name,
                &format!("{MODULE}_AtLast"),
                first_failure || k == j,
                &mut module,
                &mut invariants,
                &mut properties,
            );
        }
        if !invariants.is_empty() {
            let _ = writeln!(cfg, "INVARIANT {}", invariants.join(" "));
        }
        if !properties.is_empty() {
            let _ = writeln!(cfg, "PROPERTY {}", properties.join(" "));
        }
        module.push_str("====\n");
        cfg.push_str("CHECK_DEADLOCK FALSE\n");
        let dir = if candidates.len() == 1 {
            work.join("witness")
        } else {
            work.join(format!("witness{}", round + 1))
        };
        let run = oracle.run(model, &dir, &module, &cfg)?;
        let at = location(&run);
        let label = &state_checks[j].label;
        match &run.error {
            TlcError::Invariant(c) if checks.get(c) == Some(&Check::Witness) => {
                return if violation {
                    Ok(pass)
                } else {
                    refuted(format!(
                        "TLC evaluates {label} to FALSE in state {n}: a violation, not an evaluation error{at}"
                    ))
                };
            }
            TlcError::InvariantEval(c) if checks.get(c) == Some(&Check::Witness) => {
                return if violation {
                    refuted(format!(
                        "evaluating {label} in state {n} is an error in TLC, not a violation{at}"
                    ))
                } else {
                    Ok(pass)
                };
            }
            TlcError::Invariant(c) if checks.get(c) == Some(&Check::Order) => {
                return refuted(format!(
                    "a check TLC makes before {what} {label} already fails in state {n}, so TLC would report that one{at}"
                ));
            }
            TlcError::InvariantEval(c) if checks.get(c) == Some(&Check::Order) => {
                return refuted(format!(
                    "evaluating a check TLC makes before {what} {label} is an error in state {n}, so TLC would report that{at}"
                ));
            }
            // this clause holds; TLC goes on to the next one of the name
            TlcError::None => last_run = Some(run),
            err => return refuted(diagnose_safety(err, &run, &checks, &label_of)),
        }
    }
    let at = last_run.as_ref().map(location).unwrap_or_default();
    refuted(if violation {
        format!("state {n} satisfies {name}: it does not violate the {what}{at}")
    } else {
        format!("TLC evaluates {name} in state {n} without error{at}")
    })
}

fn diagnose_safety(
    err: &TlcError,
    run: &TlcRun,
    checks: &Checks,
    label_of: &dyn Fn(usize) -> String,
) -> String {
    // an error while TLC computes the initial states leaves it at no level yet
    let level = run.level.max(1);
    let at = location(run);
    match err {
        TlcError::Invariant(name) | TlcError::InvariantEval(name) => {
            let eval = matches!(err, TlcError::InvariantEval(_));
            match checks.get(name) {
                Some(Check::Invariant(inv)) if eval => {
                    format!("evaluating {inv} in state {level} is an error in TLC{at}")
                }
                Some(Check::Invariant(inv)) => {
                    format!("state {level} violates {inv} before the end of the trace{at}")
                }
                Some(Check::Constraint(c)) => format!(
                    "state {level} violates CONSTRAINT {c}, so TLC would not explore past it{at}"
                ),
                Some(Check::ConstraintEval(c)) => format!(
                    "evaluating CONSTRAINT {c} in state {level} is an error, which TLC hits before it checks the state's invariants{at}"
                ),
                Some(Check::InitialProperty(p)) if eval => {
                    format!("evaluating {p} in state 1 is an error in TLC{at}")
                }
                Some(Check::InitialProperty(p)) => {
                    format!("state 1 violates {p}, which TLC checks at the initial states{at}")
                }
                _ => format!("TLC reports invariant {name} in state {level}{at}"),
            }
        }
        TlcError::ActionProperty(name) => match checks.get(name) {
            Some(Check::Labels) => format!(
                "step {} -> {level} is not the action {} the trace names{at}",
                level.saturating_sub(1),
                label_of(level)
            ),
            Some(Check::ActionConstraint) => format!(
                "step {} -> {level} violates the ACTION_CONSTRAINT{at}",
                level.saturating_sub(1)
            ),
            Some(Check::ActionProperty(p)) => format!(
                "step {} -> {level} violates the action property {p} before the end of the trace{at}",
                level.saturating_sub(1)
            ),
            _ => format!("TLC reports action property {name} at state {level}{at}"),
        },
        TlcError::ActionPropertyEval(name) => match checks.get(name) {
            Some(Check::ActionConstraintEval) => format!(
                "evaluating the ACTION_CONSTRAINT on step {} -> {level} is an error, which TLC hits before it checks state {level}'s invariants{at}",
                level.saturating_sub(1)
            ),
            Some(Check::ActionConstraint) => format!(
                "evaluating the ACTION_CONSTRAINT on step {} -> {level} is an error{at}",
                level.saturating_sub(1)
            ),
            Some(Check::ActionProperty(p)) => format!(
                "evaluating the action property {p} on step {} -> {level} is an error{at}",
                level.saturating_sub(1)
            ),
            Some(Check::Labels) => format!(
                "evaluating the action {} the trace names on step {} -> {level} is an error{at}",
                label_of(level),
                level.saturating_sub(1)
            ),
            _ => {
                format!("evaluating action property {name} at state {level} is an error in TLC{at}")
            }
        },
        TlcError::Deadlock => {
            format!("state {level} is a deadlock before the end of the trace{at}")
        }
        TlcError::None => format!("TLC finds no error{at}"),
        TlcError::InitialProperty(p) | TlcError::Temporal(p) => {
            format!("TLC reports property {p}{at}")
        }
        TlcError::TemporalProperties => {
            format!("TLC reports a temporal property it does not name{at}")
        }
        TlcError::Other(text) => format!("TLC: {}{at}", short(text, 300)),
    }
}

/// Validates a liveness lasso against TLC; `work` holds the run's files
pub fn validate_lasso(oracle: &Oracle, model: &Model, lasso: &Lasso, work: &Path) -> Verdict {
    if !model.cfg.properties.contains(&lasso.property) {
        return refuted(format!(
            "{} is not a PROPERTY of the config",
            lasso.property
        ));
    }
    let info =
        spec_info(oracle, model, work, Some(&lasso.property)).map_err(Failure::Unavailable)?;
    check_variables(lasso.steps(), &info.variables)?;
    let steps: Vec<&Step> = lasso.steps().collect();
    let len = steps.len();
    let back = lasso.loop_back();
    let closing_label = match &lasso.closing {
        Closing::Named(label) => Some(label.as_str()),
        Closing::Stutter => None,
    };
    let mut values = Values::default();
    let states: Vec<Rendered> = steps
        .iter()
        .map(|s| render(&s.state, &mut values))
        .collect();
    // the action into state k + 1, then the closing step
    let named: Vec<(usize, usize, &str)> = steps[1..]
        .iter()
        .enumerate()
        .filter_map(|(k, s)| match &s.action {
            Action::Named(l) => Some((k + 1, k + 2, l.as_str())),
            Action::Initial => None,
        })
        .chain(closing_label.map(|l| (len, back, l)))
        .collect();
    let mut labels: Vec<String> = Vec::new();
    let mut unchecked = 0;
    for &(from, to, label) in &named {
        let expr = label_expr(label, model.cfg, &info.arities, &mut values).map_err(|why| {
            let closing = if from == len { "the closing " } else { "" };
            format!("{closing}step {from} -> {to}: {why}")
        })?;
        match expr {
            Some(e) => labels.push(format!(
                "(({COUNTER} = {from}) /\\ ({COUNTER}' = {to})) => ({e})"
            )),
            None => unchecked += 1,
        }
    }
    let clauses = clauses(&info).map_err(Failure::Unavailable)?;
    let first = &steps[0].state;
    let model_vars = var_tuple(first, false);
    let all_vars = var_tuple(first, true);

    let mut module = header(&info, &values);
    let _ = writeln!(module, "VARIABLE {COUNTER}");
    let _ = writeln!(
        module,
        "{MODULE}_Init == ({COUNTER} = 1) /\\ {}",
        state_pred(&states[0], false)
    );
    let mut arms: Vec<String> = (1..len)
        .map(|k| {
            format!(
                "(({COUNTER} = {k}) /\\ ({COUNTER}' = {}) /\\ {})",
                k + 1,
                state_pred(&states[k], true)
            )
        })
        .collect();
    arms.push(format!(
        "(({COUNTER} = {len}) /\\ ({COUNTER}' = {back}) /\\ {})",
        state_pred(&states[back - 1], true)
    ));
    let _ = writeln!(module, "{MODULE}_Next == {}", arms.join(" \\/ "));
    let _ = writeln!(
        module,
        "{MODULE}_Spec == {MODULE}_Init /\\ [][{MODULE}_Next]_{all_vars} /\\ WF_{all_vars}({MODULE}_Next)"
    );

    let mut checks = Checks::default();
    let behavior = match &model.cfg.behavior {
        Behavior::Specification(spec) => model.cfg.configured(spec).to_string(),
        Behavior::InitNext { init, next } => {
            let init = model.cfg.configured(init);
            let next = model.cfg.configured(next);
            format!("{init} /\\ [][{next}]_{model_vars}")
        }
    };
    let holds = checks.add(format!("{MODULE}_Holds"), Check::Holds);
    let _ = writeln!(module, "{holds} == {behavior}");
    // TLC checks safety on every state before it looks for a lasso
    let mut invariants = Vec::new();
    for (j, c) in model.cfg.state_bounds().iter().enumerate() {
        let name = checks.add(format!("{MODULE}_Con{j}"), Check::Constraint(c.name.into()));
        let _ = writeln!(module, "{name} == {c}");
        invariants.push(name);
    }
    let mut properties = Vec::new();
    for (j, c) in state_checks(model, clauses).iter().enumerate() {
        let name = checks.add(
            format!("{MODULE}_Inv{j}"),
            Check::Invariant(c.label.clone()),
        );
        c.predicate.register(
            name,
            "TRUE",
            true,
            &mut module,
            &mut invariants,
            &mut properties,
        );
    }
    for (j, c) in clauses
        .iter()
        .filter(|c| c.kind == ClauseKind::Init)
        .enumerate()
    {
        let name = checks.add(
            format!("{MODULE}_InitProp{j}"),
            Check::InitialProperty(clause_label(c)),
        );
        Predicate::Property(&c.formula).register(
            name,
            &format!("{COUNTER} = 1"),
            true,
            &mut module,
            &mut invariants,
            &mut properties,
        );
    }
    // TLC builds behaviors from the next-state action's successors and stuttering steps
    // only, so a step that changes only variables outside the spec's subscript is none
    let next = info.next.clone().map_err(Failure::Unavailable)?;
    let edges = checks.add(format!("{MODULE}_Edges"), Check::Edges);
    let edges = next.boxed_action(
        &mut module,
        &edges,
        format!("[][({})]_{model_vars}", next.body),
    );
    properties.extend([holds, edges]);
    let action_constraints = model.cfg.action_bounds();
    if !action_constraints.is_empty() {
        let name = checks.add(format!("{MODULE}_ActCon"), Check::ActionConstraint);
        let _ = writeln!(
            module,
            "{name} == [][{}]_{model_vars}",
            conj(&action_constraints)
        );
        properties.push(name);
    }
    for (j, c) in clauses.iter().enumerate() {
        let ClauseKind::Action { sub } = &c.kind else {
            continue;
        };
        let name = checks.add(
            format!("{MODULE}_Act{j}"),
            Check::ActionProperty(clause_label(c)),
        );
        properties.push(c.formula.boxed_action(
            &mut module,
            &name,
            format!("[][({}) \\/ UNCHANGED ({sub})]_{all_vars}", c.formula.body),
        ));
    }
    let labelled = labels.len();
    let total = len - 1 + usize::from(closing_label.is_some());
    if !labels.is_empty() {
        let name = checks.add(format!("{MODULE}_Labels"), Check::Labels);
        let _ = writeln!(module, "{name} == [][{}]_{all_vars}", conj(&labels));
        properties.push(name);
    }
    let negated = checks.add(format!("{MODULE}_Neg"), Check::Negated);
    let _ = writeln!(
        module,
        "{negated} == ~({})",
        model.cfg.configured(&lasso.property)
    );
    properties.push(negated);
    module.push_str("====\n");

    let mut cfg = cfg_header(model, &info, &values, true);
    if !invariants.is_empty() {
        let _ = writeln!(cfg, "INVARIANT {}", invariants.join(" "));
    }
    let _ = writeln!(cfg, "PROPERTY {}", properties.join(" "));
    let run = oracle.run(model, &work.join("lasso"), &module, &cfg)?;

    let at = location(&run);
    let spec_name = model.behavior_name();
    // the counter's values in TLC's error trace; the last two are the failing step
    let counters: Vec<usize> = run
        .trace
        .iter()
        .filter_map(|s| s.vars.get(COUNTER).and_then(|v| v.trim().parse().ok()))
        .collect();
    let step = || match counters.as_slice() {
        [.., a, b] if *a == len && *b == back => {
            format!("the closing step {a} -> {b}")
        }
        [.., a, b] => format!("step {a} -> {b}"),
        _ => "a step".into(),
    };
    let label_of = |to: usize| {
        steps
            .get(to.wrapping_sub(1))
            .map_or_else(|| "?".to_string(), |s| s.action.to_string())
    };
    match &run.error {
        TlcError::None if run.distinct == Some(len as u64) => {
            if model.cfg.check_deadlock {
                // a step to the same state is a stutter, which a deadlocked state allows,
                // so each state the lasso repeats must have a successor of its own
                let mut repeated: Vec<usize> = Vec::new();
                for k in 0..len {
                    let next = if k + 1 < len { k + 1 } else { back - 1 };
                    if same_state(&steps[k].state, &steps[next].state)
                        && !repeated
                            .iter()
                            .any(|&j| same_state(&steps[j].state, &steps[k].state))
                    {
                        repeated.push(k);
                    }
                }
                for (round, &k) in repeated.iter().enumerate() {
                    let dir = if repeated.len() == 1 {
                        work.join("deadlock")
                    } else {
                        work.join(format!("deadlock{}", round + 1))
                    };
                    deadlock_free(oracle, model, &info, &values, &steps[..=k], &states, &dir)?;
                }
            }
            Ok(format!(
                "TLC confirms the lasso ({} + {}) is a fair behavior of {spec_name} that violates {}; {}",
                plural(lasso.stem.len(), "stem state", "stem states"),
                plural(lasso.cycle.len(), "cycle state", "cycle states"),
                lasso.property,
                action_names(labelled, unchecked, total)
            ))
        }
        TlcError::None => refuted(format!(
            "TLC reached {:?} states for a lasso of {len}{at}",
            run.distinct
        )),
        TlcError::InitialProperty(_) => refuted(format!(
            "state 1 is not an initial state of {spec_name}{at}"
        )),
        TlcError::ActionProperty(name) => match checks.get(name) {
            Some(Check::Labels) => {
                let to = counters.last().copied().unwrap_or(0);
                let closing =
                    counters.len() >= 2 && counters[counters.len() - 2] == len && to == back;
                let label = if closing {
                    closing_label.unwrap_or("?").to_string()
                } else {
                    label_of(to)
                };
                refuted(format!(
                    "{} is not the action {label} the lasso names{at}",
                    step()
                ))
            }
            Some(Check::ActionConstraint) => {
                refuted(format!("{} violates the ACTION_CONSTRAINT{at}", step()))
            }
            Some(Check::ActionProperty(p)) => refuted(format!(
                "{} violates the action property {p}, which TLC reports before any liveness violation{at}",
                step()
            )),
            Some(Check::Edges) => refuted(format!(
                "{} is not a step of the next-state action: it changes only variables outside the subscript of {spec_name}, and TLC builds behaviors from the action's steps and stuttering only{at}",
                step()
            )),
            _ => {
                let (a, b) = match counters.as_slice() {
                    [.., a, b] => (*a, *b),
                    _ => (0, 0),
                };
                let changed = match (steps.get(a.wrapping_sub(1)), steps.get(b.wrapping_sub(1))) {
                    (Some(x), Some(y)) => format!(" ({})", diff(&x.state, &y.state)),
                    _ => String::new(),
                };
                refuted(format!(
                    "{} is not a [Next]_vars step of {spec_name}{changed}{at}",
                    step()
                ))
            }
        },
        TlcError::Temporal(name) => match checks.get(name) {
            Some(Check::Holds) => refuted(format!(
                "the lasso is not a fair behavior: it violates the fairness conditions of {spec_name}{at}"
            )),
            Some(Check::Negated) => refuted(format!(
                "the lasso satisfies {}: it is not a counterexample{at}",
                lasso.property
            )),
            _ => refuted(format!("TLC reports temporal property {name}{at}")),
        },
        TlcError::TemporalProperties => refuted(format!(
            "TLC reports a temporal property it does not name{at}"
        )),
        TlcError::Invariant(name) | TlcError::InvariantEval(name) => {
            let state = if run.level == 1 {
                1
            } else {
                counters.last().copied().unwrap_or(0)
            };
            let eval = matches!(run.error, TlcError::InvariantEval(_));
            match checks.get(name) {
                Some(Check::Constraint(c)) => {
                    refuted(format!("lasso state {state} violates CONSTRAINT {c}{at}"))
                }
                Some(Check::Invariant(inv)) if eval => refuted(format!(
                    "evaluating {inv} in lasso state {state} is an error, which TLC reports before any liveness violation{at}"
                )),
                Some(Check::Invariant(inv)) => refuted(format!(
                    "lasso state {state} violates {inv}, which TLC reports before any liveness violation{at}"
                )),
                Some(Check::InitialProperty(p)) if eval => refuted(format!(
                    "evaluating {p} in lasso state 1 is an error, which TLC reports before any liveness violation{at}"
                )),
                Some(Check::InitialProperty(p)) => refuted(format!(
                    "lasso state 1 violates {p}, which TLC checks at the initial states{at}"
                )),
                _ => refuted(format!("TLC reports invariant {name}{at}")),
            }
        }
        TlcError::Deadlock => refuted(format!("TLC reports a deadlock in the lasso spec{at}")),
        TlcError::ActionPropertyEval(name) => {
            let what = match checks.get(name) {
                Some(Check::ActionConstraint) => "the ACTION_CONSTRAINT".to_string(),
                Some(Check::ActionProperty(p)) => format!("the action property {p}"),
                Some(Check::Edges) => "the next-state action".to_string(),
                Some(Check::Labels) => "the action the lasso names".to_string(),
                _ => format!("action property {name}"),
            };
            refuted(format!("evaluating {what} on {} is an error{at}", step()))
        }
        TlcError::Other(text) => refuted(format!("TLC: {}{at}", short(text, 300))),
    }
}

/// Validates that `prefix` is a path of the model whose last state shows that the model violates
/// its property, whatever follows; `work` holds the run's files
pub fn validate_prefix(
    oracle: &Oracle,
    model: &Model,
    prefix: &PropertyPrefix,
    work: &Path,
) -> Verdict {
    let PropertyPrefix {
        kind,
        property,
        steps,
    } = prefix;
    // TLC can name an action conjunct by source location instead of the enclosing
    // PROPERTY. Keep the configured properties and check the reported clause below
    let properties = match kind {
        PrefixKind::Action if model.cfg.properties.is_empty() => {
            return refuted("the config has no PROPERTY".into());
        }
        PrefixKind::Action => model.cfg.properties.join(" "),
        // a tableau may name several properties together, so check this one alone
        PrefixKind::SafetyTemporal if model.cfg.properties.contains(property) => property.clone(),
        PrefixKind::SafetyTemporal => {
            return refuted(format!("{property} is not a PROPERTY of the config"));
        }
    };
    let info = spec_info(oracle, model, work, None).map_err(Failure::Unavailable)?;
    check_variables(steps.iter(), &info.variables)?;
    let mut values = Values::default();
    let states: Vec<Rendered> = steps
        .iter()
        .map(|s| render(&s.state, &mut values))
        .collect();
    let mut module = header(&info, &values);
    for (k, state) in states.iter().enumerate() {
        let _ = writeln!(
            module,
            "{MODULE}_S{} == {}",
            k + 1,
            state_pred(state, false)
        );
    }
    let _ = writeln!(
        module,
        "{MODULE}_Pinned == {}\n====",
        pinned_and_after(info.tlc_get, states.len())
    );
    let mut cfg = cfg_header(model, &info, &values, false);
    let _ = writeln!(cfg, "CONSTRAINT {MODULE}_Pinned");
    for (section, names) in [
        ("CONSTRAINT", model.cfg.constraints.as_slice()),
        ("ACTION_CONSTRAINT", model.cfg.action_constraints.as_slice()),
        ("VIEW", model.cfg.view.as_slice()),
        ("SYMMETRY", model.cfg.symmetry.as_slice()),
    ] {
        if !names.is_empty() {
            let _ = writeln!(cfg, "{section} {}", names.join(" "));
        }
    }
    let _ = writeln!(cfg, "PROPERTY {properties}\nCHECK_DEADLOCK FALSE");
    let run = oracle.run(model, &work.join("prefix"), &module, &cfg)?;
    let at = location(&run);
    let len = plural(steps.len(), "state", "states");
    // an action violation exits 13 like a lasso, but must name the action
    // property and show the exact offending step, even on a pruned successor
    if *kind == PrefixKind::Action {
        let mut expected = property.clone();
        if let Some((span, root)) = property.rsplit_once(" of module ")
            && model.spec.file_stem().and_then(|s| s.to_str()) == Some(root)
        {
            expected = format!("{span} of module {MODULE}");
        }
        return match (&run.error, run.exit_code) {
            (TlcError::ActionProperty(name), 13)
                if *name == expected && steps.len() >= 2 && same_trace(&run.trace, steps) =>
            {
                Ok(format!(
                    "TLC confirms the last step of {len} violates {property}"
                ))
            }
            _ => refuted(format!(
                "TLC did not confirm that the last step of {len} violates action property {property}{at}"
            )),
        };
    }
    match (&run.error, run.exit_code) {
        (TlcError::Temporal(_) | TlcError::TemporalProperties | TlcError::Invariant(_), 12) => {
            match run.level.cmp(&steps.len()) {
                Ordering::Less => refuted(format!(
                    "state {} already violates {property}, before the end of the prefix of {len}{at}",
                    run.level
                )),
                Ordering::Greater => refuted(format!(
                    "the prefix of {len} does not violate {property}: TLC violates it only at state {}{at}",
                    run.level
                )),
                Ordering::Equal if same_trace(&run.trace, steps) => Ok(format!(
                    "TLC confirms that the prefix of {len} violates {property}"
                )),
                Ordering::Equal => refuted(format!(
                    "TLC's counterexample for {property} does not match the reported prefix{at}"
                )),
            }
        }
        (TlcError::Temporal(_) | TlcError::TemporalProperties, _) => refuted(format!(
            "the prefix of {len} does not violate {property}: TLC needs a cycle after it{at}"
        )),
        (TlcError::None, _) => refuted(format!(
            "the prefix of {len} does not violate {property}{at}"
        )),
        (TlcError::Other(text), _) => refuted(format!(
            "TLC finds no violation of {property} by itself: {}{at}",
            short(text, 300)
        )),
        (err, code) => refuted(format!(
            "TLC reports {err:?} (exit {code}) for {property}, not a violation by the prefix{at}"
        )),
    }
}

/// Checks that the last of `steps`, a state the lasso repeats, has a successor: TLC reports
/// a deadlock there before it looks for a lasso. A state the lasso leaves for another has
/// one, as the lasso's steps are the next-state action's
fn deadlock_free(
    oracle: &Oracle,
    model: &Model,
    info: &SpecInfo,
    values: &Values,
    steps: &[&Step],
    states: &[Rendered],
    dir: &Path,
) -> Result<(), Failure> {
    // a simple path to the state, as pinning levels needs
    let mut path: Vec<usize> = Vec::new();
    for (k, step) in steps.iter().enumerate() {
        if let Some(i) = path
            .iter()
            .position(|&j| same_state(&steps[j].state, &step.state))
        {
            path.truncate(i);
        }
        path.push(k);
    }
    let mut module = header(info, values);
    for (level, &k) in path.iter().enumerate() {
        let _ = writeln!(
            module,
            "{MODULE}_S{} == {}",
            level + 1,
            state_pred(&states[k], false)
        );
    }
    let _ = writeln!(
        module,
        "{MODULE}_Pinned == {}",
        pinned(info.tlc_get, path.len())
    );
    module.push_str("====\n");
    let mut cfg = cfg_header(model, info, values, false);
    let _ = writeln!(cfg, "CONSTRAINT {MODULE}_Pinned\nCHECK_DEADLOCK TRUE");
    let run = oracle.run(model, dir, &module, &cfg)?;
    let at = location(&run);
    let last = steps.len();
    match &run.error {
        TlcError::None => Ok(()),
        TlcError::Deadlock => refuted(format!(
            "lasso state {last}, which the lasso repeats, has no successor, so TLC reports a deadlock there before it looks for a lasso{at}"
        )),
        TlcError::Other(text) => refuted(format!(
            "TLC fails on the path to lasso state {last}: {}{at}",
            short(text, 300)
        )),
        err => refuted(format!(
            "TLC reports {err:?} on the path to lasso state {last}{at}"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::trace_validate::cfg::parse_cfg;

    fn live_oracle() -> Oracle {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let tools = crate::verify::trace_validate::tools_dir(root, None).unwrap();
        Oracle::in_tools(&tools, Duration::from_secs(30)).unwrap()
    }

    fn steps(xs: &[u32]) -> Vec<Step> {
        xs.iter()
            .enumerate()
            .map(|(i, x)| Step {
                action: if i == 0 {
                    Action::Initial
                } else {
                    Action::Named("Next".into())
                },
                state: State::new(BTreeMap::from([("x".into(), x.to_string())])).unwrap(),
            })
            .collect()
    }

    fn replay_model(
        body: &str,
        config: &str,
        replay: impl FnOnce(&Oracle, &Model, &Path) -> Verdict,
    ) -> Verdict {
        let oracle = live_oracle();
        let work = tempfile::tempdir().unwrap();
        let path = work.path().join("Fuzz.tla");
        fs::write(
            &path,
            format!("---- MODULE Fuzz ----\nEXTENDS Integers\nVARIABLE x\n{body}\n====\n"),
        )
        .unwrap();
        let cfg = parse_cfg(config).unwrap();
        replay(
            &oracle,
            &Model {
                spec: &path,
                cfg: &cfg,
            },
            work.path(),
        )
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn inherited_and_overlapping_bindings_preserve_the_first_failure() {
        let oracle = live_oracle();
        let work = tempfile::tempdir().unwrap();
        let path = work.path().join("Outer.tla");
        let trace = SafetyTrace {
            witness: Witness::Deadlock,
            search: Search::FirstFailure,
            steps: steps(&[0, 1, 2, 3]),
        };
        let compare = |imports: &str, inner: &str, prop: &str, checks: &str, exit: i32| {
            fs::write(
                work.path().join("Inner.tla"),
                format!("---- MODULE Inner ----\nEXTENDS Integers\nVARIABLE x\n{inner}\n===="),
            )
            .unwrap();
            let source = format!(
                r"---- MODULE Outer ----
{imports}
Q == [](x < 1)
R == [](x < 5)
Foo == TRUE
Alias == Foo
Prop == {prop}
Bad == [](x < 0)
Inv == x < 0
Init == x = 0
Next == x < 3 /\ x' = x + 1
===="
            );
            fs::write(&path, &source).unwrap();
            let config = format!("INIT Init NEXT Next {checks}");
            // run the untouched behavior under the oracle's module name before
            // asking replay to judge the same four-state deadlock claim
            let behavior = parse_cfg("INIT Init NEXT Next").unwrap();
            let original = oracle
                .run(
                    &Model {
                        spec: &path,
                        cfg: &behavior,
                    },
                    &work.path().join("original"),
                    &source.replace("MODULE Outer", "MODULE _TV"),
                    &config.replace("[Outer]", "[_TV]"),
                )
                .unwrap();
            assert_eq!(original.exit_code, exit, "{checks}: {:?}", original.error);
            let cfg = parse_cfg(&config);
            if exit == 151 {
                assert!(cfg.unwrap_err().contains("FALSE"));
                return;
            }
            let cfg = cfg.unwrap();
            let verdict = validate_safety(
                &oracle,
                &Model {
                    spec: &path,
                    cfg: &cfg,
                },
                &trace,
                work.path(),
            );
            match exit {
                11 => {
                    assert_eq!((original.error, original.level), (TlcError::Deadlock, 4));
                    verdict.unwrap();
                }
                12 => {
                    assert_eq!(original.level, 2);
                    assert!(
                        matches!(&verdict, Err(Failure::Refuted(why)) if why.contains("state 2 violates")),
                        "{checks}: {verdict:?}"
                    );
                    // WarpSpec names the replacement that supplied the failing clause
                    let violation = SafetyTrace {
                        witness: Witness::Invariant("Q".into()),
                        search: Search::FirstFailure,
                        steps: steps(&[0, 1]),
                    };
                    validate_safety(
                        &oracle,
                        &Model {
                            spec: &path,
                            cfg: &cfg,
                        },
                        &violation,
                        work.path(),
                    )
                    .unwrap();
                }
                _ => unreachable!(),
            }
        };
        let check = |imports: &str, bound: u32, checks: &str, exit: i32| {
            compare(imports, &format!("P == [](x < {bound})"), "P", checks, exit);
        };
        let extends = "EXTENDS Inner";
        for imports in [
            extends,
            "EXTENDS Integers\nVARIABLE x\nINSTANCE Inner",
            "EXTENDS Integers\nVARIABLE x\n---- MODULE Z ----\nP == [](x < 5)\n====\nINSTANCE Z",
        ] {
            check(imports, 5, "PROPERTY Prop CONSTANT P <- [Outer] Q", 12);
        }
        for (bound, bindings, exit) in [
            (1, "P <- [Outer] R", 11),
            (5, "P <- [Inner] Q", 12),
            (1, "P <- [Outer] Q P <- R", 11),
            (5, "P <- [Outer] R P <- Q", 12),
            (1, "P <- Q P <- R", 11),
            (5, "P <- R P <- Q", 12),
            (5, "P <- [Outer] Q P = [Outer] TRUE", 12),
            (1, "P <- [Outer] Q P = TRUE", 11),
            (5, "P <- Q P = TRUE", 12),
            (1, "P <- [Outer] Q P <- [Outer] R", 11),
            (5, "P <- Q Q = [Outer] TRUE", 12),
        ] {
            check(
                extends,
                bound,
                &format!("PROPERTY Prop CONSTANT {bindings}"),
                exit,
            );
        }
        for (checks, exit) in [
            ("INVARIANT Inv CONSTANT Inv = TRUE Inv = [Outer] FALSE", 11),
            ("PROPERTY Bad CONSTANT Bad = TRUE", 11),
            ("PROPERTY Bad CONSTANT Bad = FALSE", 151),
            ("INVARIANT Inv CONSTANT Inv = FALSE", 151),
        ] {
            check(extends, 5, checks, exit);
        }
        let named = "EXTENDS Integers\nVARIABLE x\nI == INSTANCE Inner";
        let bare = "EXTENDS Integers\nVARIABLE x\nINSTANCE Inner";
        let nested = "Body == []<>(x >= 0)\nP == Body";
        let scoped = "PROPERTY Prop CONSTANT Body <- [Inner] Q";
        compare(
            named,
            "P == []<>(x >= 0)",
            "I!P",
            "PROPERTY Prop CONSTANT P <- [Inner] Q",
            12,
        );
        compare(named, nested, "I!P", scoped, 12);
        compare(bare, nested, "P", scoped, 12);
        compare(
            bare,
            nested,
            "P",
            "PROPERTY P CONSTANT Body <- [Inner] Q",
            12,
        );
        compare(
            named,
            &format!(r"{nested} /\ []<>(x >= 0)"),
            "I!P",
            scoped,
            12,
        );
        // the copy of Body in Outer is a different declaration
        compare(bare, nested, "P", "PROPERTY Prop CONSTANT Body <- Q", 11);
        for prop in ["Foo", "Alias", r"Foo /\ x = 0"] {
            compare(extends, "", prop, "PROPERTY Prop CONSTANT Foo <- R", 11);
            compare(extends, "", prop, "PROPERTY Prop CONSTANT Foo <- Q", 12);
        }
    }

    /// Compare the unmodified model with replay in the same module search path
    fn original_and_replay(
        base: &str,
        root: &str,
        config: &str,
        replay: impl FnOnce(&Oracle, &Model, &Path) -> Verdict,
    ) -> (TlcRun, Verdict) {
        original_with_modules(
            &[("Base", &format!("EXTENDS Integers\n{base}"))],
            &format!("EXTENDS Base\n{root}"),
            config,
            replay,
        )
    }

    fn original_with_modules(
        modules: &[(&str, &str)],
        root: &str,
        config: &str,
        replay: impl FnOnce(&Oracle, &Model, &Path) -> Verdict,
    ) -> (TlcRun, Verdict) {
        let oracle = live_oracle();
        let work = tempfile::tempdir().unwrap();
        for (name, body) in modules {
            fs::write(
                work.path().join(format!("{name}.tla")),
                format!("---- MODULE {name} ----\n{body}\n===="),
            )
            .unwrap();
        }
        let path = work.path().join("_TV.tla");
        let source = format!("---- MODULE _TV ----\n{root}\n====");
        fs::write(&path, &source).unwrap();
        let cfg = parse_cfg(config).unwrap();
        let model = Model {
            spec: &path,
            cfg: &cfg,
        };
        let original = oracle
            .run(&model, &work.path().join("original"), &source, config)
            .unwrap();
        (original, replay(&oracle, &model, work.path()))
    }

    fn claim(witness: Witness, states: &[u32]) -> SafetyTrace {
        SafetyTrace {
            witness,
            search: Search::FirstFailure,
            steps: steps(states),
        }
    }

    fn two_state_lasso() -> Lasso {
        Lasso {
            property: "Never".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn named_instances_unfold_nested_calls_only_without_substitutions() {
        for (constant, with, substituted) in [("", "", false), ("CONSTANT N", " WITH N <- 1", true)]
        {
            let props = format!(
                "EXTENDS Integers\n{constant}\nBelow(v,n) == [](v < n)\nBounded(v,n) == Below(v,n) /\\ []<>(v >= 0)"
            );
            for cycle in [false, true] {
                let next = if cycle {
                    "x' = 1 - x"
                } else if substituted {
                    r"x < 1 /\ x' = x + 1"
                } else {
                    r"x < 3 /\ x' = x + 1"
                };
                let (run, verdict) = original_with_modules(
                    &[("Props", &props)],
                    &format!(
                        "EXTENDS Integers\nVARIABLE x\nLib == INSTANCE Props{with}\nProp == Lib!Bounded(x,1)\nNever == <>(x = 4)\nInit == x = 0\nNext == {next}"
                    ),
                    "INIT Init NEXT Next PROPERTY Prop Never",
                    |o, m, w| {
                        if cycle {
                            return validate_lasso(o, m, &two_state_lasso(), w);
                        }
                        if substituted {
                            return validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1]), w);
                        }
                        let deadlock =
                            validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w);
                        assert!(
                            matches!(&deadlock, Err(Failure::Refuted(why)) if why.contains("state 2 violates Below")),
                            "{deadlock:?}"
                        );
                        validate_safety(
                            o,
                            m,
                            &claim(Witness::Invariant("Below".into()), &[0, 1]),
                            w,
                        )
                    },
                );
                if substituted {
                    if cycle {
                        assert_eq!(run.exit_code, 12, "{:?}", run.error);
                        assert!(
                            matches!(run.error, TlcError::Other(msg) if msg.contains("Temporal properties Prop and Never were violated"))
                        );
                    } else {
                        assert_eq!((run.exit_code, run.error), (11, TlcError::Deadlock));
                    }
                } else {
                    assert_eq!(
                        (run.exit_code, run.level, run.error),
                        (12, 2, TlcError::Invariant("Below".into()))
                    );
                }
                if cycle && !substituted {
                    assert!(
                        matches!(&verdict, Err(Failure::Refuted(why)) if why.contains("lasso state 2 violates Below")),
                        "{verdict:?}"
                    );
                } else {
                    verdict.unwrap();
                }
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn lazy_arguments_retain_the_substitution_stack() {
        let (run, result) = original_with_modules(
            &[("Pass", "CONSTANT N\nId(a) == a")],
            r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
I == INSTANCE Pass WITH N <- 0
Guard(n) == [](x < n)
Prop == I!Id(Guard(1))",
            "INIT Init NEXT Next PROPERTY Prop",
            |o, m, w| validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1]), w),
        );
        assert_eq!((run.exit_code, run.error), (11, TlcError::Deadlock));
        result.unwrap();
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn community_methods_are_selected_by_module_and_arity() {
        for (module, definition, call, installed) in [
            (
                "Functions",
                "IsInjective(f) == FALSE",
                "IsInjective(<<x>>)",
                true,
            ),
            (
                "Functions",
                "IsInjective(f, n) == [](f = n)",
                "IsInjective(x, 0)",
                false,
            ),
            (
                "Custom",
                "IsInjective(f) == [](f = 0)",
                "IsInjective(x)",
                false,
            ),
        ] {
            let (run, result) = original_with_modules(
                &[(module, definition)],
                &format!(
                    "EXTENDS Integers, {module}\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nProp == {call}"
                ),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w),
            );
            if installed {
                assert_eq!((run.exit_code, run.error), (11, TlcError::Deadlock));
                result.unwrap();
            } else {
                assert_eq!(
                    (run.exit_code, run.level, run.error),
                    (12, 2, TlcError::Invariant("IsInjective".into()))
                );
                assert!(
                    matches!(&result, Err(Failure::Refuted(why)) if why.contains("state 2 violates IsInjective")),
                    "{result:?}"
                );
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn java_predicates_keep_their_method_bodies() {
        for predicate in ["IsFiniteSet({x})", r"x \in 0..3 /\ IsFiniteSet({x})"] {
            for (extra, exit) in [("", 11), (" INVARIANT Low", 12), (" Never", 13)] {
                let next = if exit == 13 {
                    "x' = 1 - x"
                } else {
                    r"x < 3 /\ x' = x + 1"
                };
                let (run, verdict) = original_with_modules(
                    &[],
                    &format!(
                        "EXTENDS Integers, FiniteSets\nVARIABLE x\nTypeOK == {predicate}\nNever == <>(x = 4)\nLow == x < 2\nInit == x = 0\nNext == {next}"
                    ),
                    &format!("INIT Init NEXT Next PROPERTY TypeOK{extra}"),
                    |o, m, w| match exit {
                        11 => validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w),
                        12 => validate_safety(
                            o,
                            m,
                            &claim(Witness::Invariant("Low".into()), &[0, 1, 2]),
                            w,
                        ),
                        13 => validate_lasso(o, m, &two_state_lasso(), w),
                        _ => unreachable!(),
                    },
                );
                assert_eq!(run.exit_code, exit, "{predicate}: {:?}", run.error);
                verdict.unwrap_or_else(|e| panic!("{predicate}{extra}: {e:?}"));
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn inherited_state_predicates_retain_their_private_bindings() {
        for (original, visible, exit) in [
            (0, "Zero == x = 1", 11),
            (1, "Zero == x = 0", 13),
            (0, "", 11),
        ] {
            let (run, result) = original_and_replay(
                &format!("VARIABLE x\nLOCAL Zero == x = {original}\nStart == Zero \\/ x > 7"),
                &format!("{visible}\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nProp == Start"),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w),
            );
            assert_eq!(run.exit_code, exit, "{:?}", run.error);
            if original == 0 {
                result.unwrap();
            } else {
                assert!(
                    matches!(&result, Err(Failure::Refuted(why)) if why.contains("state 1 violates Start")),
                    "{result:?}"
                );
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn split_checks_cannot_capture_an_unrelated_root_definition() {
        for (property, exit) in [
            ("[]Small", 12),
            (r"[][Small']_x", 13),
            ("Guard(Small)", 12),
            ("LET Test == Small IN []Test", 12),
        ] {
            let (run, result) = original_and_replay(
                &format!("VARIABLE x\nLOCAL Small == x < 1\nGuard(v) == []v\nProp == {property}"),
                "Small == x < 9\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1",
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w),
            );
            assert_eq!(run.exit_code, exit, "{property}: {:?}", run.error);
            assert!(
                matches!(&result, Err(Failure::Unavailable(why)) if why.contains("Base!Small")),
                "{property}: {result:?}"
            );
        }
        for (action, hidden) in [("Advance", false), ("Turn", true)] {
            let (run, result) = original_and_replay(
                &format!(
                    "VARIABLE x\nLOCAL Turn == x' = 1 - x\nAdvance == Turn\nInit == x = 0\nSpec == Init /\\ [][{action}]_x"
                ),
                "Turn == x' = x\nNext == Advance\nNever == <>(x = 2)",
                "SPECIFICATION Spec PROPERTY Never",
                |o, m, w| validate_lasso(o, m, &two_state_lasso(), w),
            );
            assert_eq!(run.exit_code, 13, "{:?}", run.error);
            if hidden {
                assert!(
                    matches!(&result, Err(Failure::Unavailable(why)) if why.contains("Base!Turn")),
                    "{result:?}"
                );
            } else {
                result.unwrap();
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn a_state_dependent_domain_cannot_hide_a_temporal_body() {
        for (bound, exit) in [
            ("(IF TRUE THEN {1, 2} ELSE {x})", 12),
            ("1..Len(<<x,x>>)", 255),
            (r"DOMAIN [i \in 1..2 |-> x]", 255),
        ] {
            let (run, result) = original_with_modules(
                &[],
                &format!(
                    "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nProp == \\A i \\in {bound} : [](x < i)"
                ),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| {
                    let early = validate_safety(
                        o,
                        m,
                        &claim(Witness::Invariant("Prop".into()), &[0, 1]),
                        w,
                    );
                    assert!(
                        matches!(&early, Err(Failure::Unavailable(why)) if why.contains("non-state universal")),
                        "{bound}: {early:?}"
                    );
                    validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w)
                },
            );
            assert_eq!(run.exit_code, exit, "{bound}: {:?}", run.error);
            if exit == 12 {
                assert_eq!(run.level, 2);
                assert!(matches!(run.error, TlcError::Invariant(_)));
            } else {
                assert!(
                    matches!(run.error,TlcError::Other(why) if why.contains("cannot handle the temporal formula"))
                );
            }
            assert!(
                matches!(&result, Err(Failure::Unavailable(why)) if why.contains("non-state universal")),
                "{bound}: {result:?}"
            );
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn recursive_calls_and_substituted_calls_stay_temporal() {
        let base = "VARIABLE x\nBody == []<>(x = 0)\nP == Body";
        for (definitions, binding) in [
            (
                "RECURSIVE Guard(_)\nGuard(n) == [](x < n)\nProp == Guard(1)",
                "",
            ),
            (
                "Prop == LET RECURSIVE Guard(_) Guard(n) == [](x < n) IN Guard(1)",
                "",
            ),
            (
                "I == INSTANCE Base WITH x <- x\nGuard(n) == [](x < n)\nRootOp == Guard(1)\nProp == I!P",
                "CONSTANT Body <- [Base] RootOp",
            ),
        ] {
            for (limit, props, witness, exit) in [
                (1, "Prop", Witness::Deadlock, 11),
                (3, "Prop Other", Witness::Invariant("Other".into()), 12),
            ] {
                let trace = claim(witness, if limit == 1 { &[0, 1] } else { &[0, 1, 2] });
                let (run, verdict) = original_and_replay(
                    base,
                    &format!(
                        "{definitions}\nOther == [](x < 2)\nInit == x = 0\nNext == x < {limit} /\\ x' = x + 1"
                    ),
                    &format!("INIT Init NEXT Next PROPERTY {props} {binding}"),
                    |o, m, w| validate_safety(o, m, &trace, w),
                );
                assert_eq!(run.exit_code, exit, "{definitions}: {:?}", run.error);
                assert_eq!(
                    run.error,
                    if limit == 1 {
                        TlcError::Deadlock
                    } else {
                        TlcError::Invariant("Other".into())
                    }
                );
                verdict.unwrap_or_else(|e| panic!("{definitions}: {e:?}"));
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn recursive_helpers_have_their_own_level_outside_the_cycle() {
        let trace = claim(Witness::Deadlock, &[0, 1, 2, 3]);
        for formula in [
            r"RECURSIVE F(_)
H == F(0)
F(n) == IF n = 0 THEN []<>(x = 0) ELSE H
Prop == []F(0) /\ []H",
            "Prop == LET RECURSIVE F(_) H == F(0) F(n) == IF n = 0 THEN []<>(x = 0) ELSE H IN []H",
        ] {
            let (run, verdict) = original_and_replay(
                "VARIABLE x",
                &format!("Init == x = 0\nNext == x < 3 /\\ x' = x + 1\n{formula}"),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| validate_safety(o, m, &trace, w),
            );
            assert_eq!(
                (run.exit_code, run.error, run.level),
                (11, TlcError::Deadlock, 4)
            );
            verdict.unwrap_or_else(|e| panic!("{formula}: {e:?}"));
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn quantifier_domains_decide_whether_replay_can_check_the_property() {
        let trace = claim(Witness::Deadlock, &[0, 1, 2, 3]);
        for (body, exit) in [
            (r"\A n \in {1, 2} : [](x < n)", 12),
            (r"\A n \in {} : [](x < n)", 77),
            (r"\A n \in {x} : n = x", 11),
        ] {
            let (run, verdict) = original_and_replay(
                "VARIABLE x",
                &format!("Init == x = 0\nNext == x < 3 /\\ x' = x + 1\nProp == {body}"),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| validate_safety(o, m, &trace, w),
            );
            assert_eq!(run.exit_code, exit, "{body}: {:?}", run.error);
            if exit == 11 {
                verdict.unwrap();
            } else {
                assert!(
                    matches!(verdict, Err(Failure::Unavailable(ref why)) if why.contains("constant bounds")),
                    "{verdict:?}"
                );
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn the_lasso_oracle_checks_nonempty_temporal_families_intact() {
        let lasso = Lasso {
            property: "Goal".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        for (domain, exit) in [("{2}", 13), ("{1}", 13), ("{}", 77)] {
            let (run, verdict) = original_and_replay(
                "VARIABLE x\nCONSTANT Procs",
                r"Init == x = 0
Next == x' = 1 - x
Goal == \A p \in Procs : <>(x = p)",
                &format!("INIT Init NEXT Next PROPERTY Goal CONSTANT Procs = {domain}"),
                |o, m, w| validate_lasso(o, m, &lasso, w),
            );
            assert_eq!(run.exit_code, exit, "{domain}: {:?}", run.error);
            match domain {
                "{2}" => {
                    verdict.unwrap();
                }
                "{1}" => assert!(
                    matches!(&verdict, Err(Failure::Refuted(why)) if why.contains("satisfies Goal")),
                    "{verdict:?}"
                ),
                "{}" => assert!(
                    matches!(&verdict, Err(Failure::Unavailable(why)) if why.contains("constant bounds")),
                    "{verdict:?}"
                ),
                _ => unreachable!(),
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn symbolic_and_local_calls_split_into_named_checks() {
        let trace = claim(Witness::Invariant("Prop".into()), &[0, 1]);
        for (defs, local) in [
            (
                r"a && b == [](x < a) /\ [](x < b)
Prop == 1 && 2",
                false,
            ),
            (
                "Prop == LET Limit == 1 A(n) == [](x < n + Limit) IN A(0)",
                true,
            ),
        ] {
            let (run, verdict) = original_and_replay(
                "VARIABLE x",
                &format!("Init == x = 0\nNext == x < 3 /\\ x' = x + 1\n{defs}"),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| {
                    let wrong = validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w);
                    assert!(
                        matches!(wrong, Err(Failure::Refuted(ref why)) if why.contains("state 2 violates")),
                        "{wrong:?}"
                    );
                    validate_safety(o, m, &trace, w)
                },
            );
            assert_eq!(
                (run.exit_code, run.level),
                (12, 2),
                "{defs}: {:?}",
                run.error
            );
            let TlcError::Invariant(label) = run.error else {
                panic!("{:?}", run.error)
            };
            if local {
                assert_eq!(label, "A");
            } else {
                assert!(
                    label.starts_with("line ") && label.ends_with("of module _TV"),
                    "{label}"
                );
            }
            verdict.unwrap();
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn a_duplicate_let_definition_is_not_a_witness_for_the_outer_operator() {
        let source = r"---- MODULE _TV ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Prop == LET A == [](x < 1) IN LET A(n) == []<>(x = n) IN A(0)
====";
        let work = tempfile::tempdir().unwrap();
        let path = work.path().join("_TV.tla");
        fs::write(&path, source).unwrap();
        let config = "INIT Init NEXT Next PROPERTY Prop";
        let cfg = parse_cfg(config).unwrap();
        let model = Model {
            spec: &path,
            cfg: &cfg,
        };
        let oracle = live_oracle();
        let dir = work.path().join("original");
        let original = oracle.run(&model, &dir, source, config);
        assert!(matches!(original, Err(Failure::Unavailable(_))));
        assert!(
            fs::read_to_string(dir.join("tlc.out"))
                .unwrap()
                .contains("Multiply-defined symbol 'A'")
        );
        let trace = claim(Witness::Invariant("A".into()), &[0, 1]);
        assert!(matches!(
            validate_safety(&oracle, &model, &trace, work.path()),
            Err(Failure::Unavailable(_))
        ));
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn java_action_floor_is_not_the_level_of_the_fallback_body() {
        let (run, result) = original_with_modules(
            &[],
            r"EXTENDS Integers, TLCExt
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Prop == PickSuccessor(TRUE)",
            "INIT Init NEXT Next PROPERTY Prop",
            |o, m, w| validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w),
        );
        assert_eq!(run.exit_code, 151);
        assert!(
            matches!(result, Err(Failure::Unavailable(ref why)) if why.contains("action-level")),
            "{result:?}"
        );
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn action_call_frames_preserve_the_registered_check_on_paths_and_cycles() {
        let lasso = Lasso {
            property: "Never".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        for cycle in [false, true] {
            let next = if cycle {
                "x' = 1 - x"
            } else {
                r"x < 3 /\ x' = x + 1"
            };
            let (run, result) = original_and_replay(
                "VARIABLE x",
                &format!(
                    "Init == x = 0\nNext == {next}\nGuard(n) == [][x' < n]_x\nProp == Guard(1)\nNever == <>(x = 4)"
                ),
                "INIT Init NEXT Next PROPERTY Prop Never",
                |o, m, w| {
                    if cycle {
                        validate_lasso(o, m, &lasso, w)
                    } else {
                        validate_safety(o, m, &claim(Witness::Deadlock, &[0, 1, 2, 3]), w)
                    }
                },
            );
            assert_eq!(
                (run.exit_code, run.error),
                (13, TlcError::ActionProperty("Guard".into()))
            );
            assert!(
                matches!(result, Err(Failure::Refuted(ref why)) if why.contains("violates the action property Guard")),
                "{result:?}"
            );
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn lasso_edges_keep_their_name_inside_a_specification_call() {
        let mut cycle = pair_steps("y", &[0, 1]);
        cycle[1].action = Action::Named("Up".into());
        let lasso = Lasso {
            property: "Never".into(),
            stem: vec![],
            cycle,
            closing: Closing::Named("Down".into()),
        };
        let (run, result) = original_and_replay(
            "VARIABLES x, y",
            r"Init == x = 0 /\ y = 0
Up == x' = x /\ y' = 1
Down == x' = x /\ y' = 0
Run(n) == [][x' = n /\ y' = y]_x
Spec == Init /\ Run(1)
Never == <>(y = 2)",
            "SPECIFICATION Spec PROPERTY Never",
            |o, m, w| validate_lasso(o, m, &lasso, w),
        );
        assert_eq!(run.exit_code, 13, "{:?}", run.error);
        assert!(
            matches!(result, Err(Failure::Refuted(ref why)) if why.contains("not a step of the next-state action")),
            "{result:?}"
        );
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn initial_evaluation_errors_in_call_frames_are_not_violations() {
        for prop in [
            r"Guard(n) == [](n \div x = 0)
Prop == Guard(1)",
            r"Guard(n) == [](n = x)
Prop == Guard(1 \div 0)",
        ] {
            let (run, result) = original_and_replay(
                "VARIABLE x",
                &format!("Init == x = 0\nNext == x' = x\n{prop}"),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| {
                    validate_safety(
                        o,
                        m,
                        &claim(Witness::InvariantError("Guard".into()), &[0]),
                        w,
                    )
                },
            );
            assert_eq!(run.exit_code, 75);
            result.unwrap_or_else(|e| panic!("{prop}: {e:?}"));
        }
        let lasso = Lasso {
            property: "Never".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        let (run, result) = original_and_replay(
            "VARIABLE x",
            r"Init == x = 0
Next == x' = 1 - x
Guard(n) == n \div x = 0
Prop == Guard(1)
Never == <>(x = 2)",
            "INIT Init NEXT Next PROPERTY Prop Never",
            |o, m, w| validate_lasso(o, m, &lasso, w),
        );
        assert_eq!(run.exit_code, 75);
        assert!(
            matches!(result, Err(Failure::Refuted(ref why)) if why.contains("evaluating Guard") && why.contains("lasso state 1 is an error")),
            "{result:?}"
        );
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn ordinary_property_operands_keep_their_state_checks() {
        let trace = claim(Witness::Invariant("Prop".into()), &[0, 1, 2]);
        let inner = "EXTENDS Integers\nCONSTANT N\nVARIABLE x\nSmall == x < N";
        for (imports, definitions, predicate) in [
            (
                "EXTENDS Integers, FiniteSets",
                "",
                "Cardinality({x}) + x < 3",
            ),
            (
                "EXTENDS Integers, FiniteSets",
                "",
                "IsFiniteSet({x}) /\\ x < 2",
            ),
            (
                "EXTENDS Integers, Sequences",
                "",
                r"Len(Append(<<>>, x) \o <<x>>) = 2 /\ <<x>> \in Seq(0..1)",
            ),
            (
                "EXTENDS Integers, Sequences",
                "",
                "SubSeq(<<x>>, 1, 1)[1] < 2",
            ),
            (
                "EXTENDS Integers, Bags",
                "",
                r"IsABag([i \in {x} |-> 1]) /\ x < 2",
            ),
            ("LOCAL INSTANCE Integers", "", "x + 1 < 3"),
            (
                "EXTENDS Integers",
                "RECURSIVE Sum(_)\nSum(n) == IF n = 0 THEN 0 ELSE n + Sum(n-1)",
                "Sum(x) < 3",
            ),
            (
                "EXTENDS Integers",
                "",
                "LET RECURSIVE F(_) F(n) == IF n = 0 THEN 0 ELSE 1 + F(n-1) IN F(x) < 2",
            ),
            (
                "EXTENDS Integers",
                "I == INSTANCE Inner WITH N <- 5",
                r"I!Small /\ x < 2",
            ),
            (
                "EXTENDS Integers",
                "I(n) == INSTANCE Inner WITH N <- n",
                "I(2)!Small",
            ),
            (
                "EXTENDS Integers",
                "",
                "LET I == INSTANCE Inner WITH N <- 2 IN I!Small",
            ),
        ] {
            let (run, result) = original_with_modules(
                &[("Inner", inner)],
                &format!(
                    "{imports}\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n{definitions}\nProp == []({predicate})"
                ),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| validate_safety(o, m, &trace, w),
            );
            assert_eq!(
                (run.exit_code, run.level),
                (12, 3),
                "{predicate}: {:?}",
                run.error
            );
            assert_eq!(run.error, TlcError::Invariant("Prop".into()), "{predicate}");
            result.unwrap_or_else(|e| panic!("{predicate}: {e:?}"));
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn the_box_operand_names_the_check_and_includes_only_its_own_let_definitions() {
        let trace = claim(Witness::Invariant("I!Small".into()), &[0, 1, 2]);
        let inner = "EXTENDS Integers\nCONSTANT N\nVARIABLE x\nSmall == x < N\nLive == []<>(x = 0)";
        let (run, result) = original_with_modules(
            &[("Inner", inner)],
            r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Earlier == [](LET J == INSTANCE Inner WITH N <- 1 IN J!Small)
I == INSTANCE Inner WITH N <- 2
Prop == []I!Small",
            "INIT Init NEXT Next PROPERTY Earlier Prop",
            |o, m, w| validate_safety(o, m, &trace, w),
        );
        assert_eq!((run.exit_code, run.level), (12, 3), "{:?}", run.error);
        assert_eq!(run.error, TlcError::Invariant("I!Small".into()));
        result.unwrap();
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn lasso_checks_the_state_property_of_a_substituted_instance() {
        let lasso = Lasso {
            property: "Never".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        for n in [1, 5] {
            let (run, result) = original_with_modules(
                &[(
                    "Inner",
                    "EXTENDS Integers\nCONSTANT N\nVARIABLE x\nSmall == x < N",
                )],
                &format!(
                    "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nI == INSTANCE Inner WITH N <- {n}\nSafe == []I!Small\nNever == <>(x = 2)"
                ),
                "INIT Init NEXT Next PROPERTY Safe Never",
                |o, m, w| validate_lasso(o, m, &lasso, w),
            );
            if n == 1 {
                assert_eq!((run.exit_code, run.level), (12, 2));
                assert!(
                    matches!(&result, Err(Failure::Refuted(why)) if why.contains("lasso state 2 violates")),
                    "{result:?}"
                );
            } else {
                assert_eq!(run.exit_code, 13);
                assert_eq!(run.error, TlcError::Temporal("Never".into()));
                result.unwrap();
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn let_clauses_keep_their_names_through_calls_and_conjunctions() {
        let trace = claim(Witness::Invariant("A".into()), &[0, 1, 2]);
        for body in ["A", "Id(A)", r"A /\ []<>(x >= 0)"] {
            let (run, result) = original_and_replay(
                "VARIABLE x",
                &format!(
                    "Init == x = 0\nNext == x < 3 /\\ x' = x + 1\nId(v) == v\nProp == LET A == [](x < 2) IN {body}"
                ),
                "INIT Init NEXT Next PROPERTY Prop",
                |o, m, w| validate_safety(o, m, &trace, w),
            );
            assert_eq!((run.exit_code, run.level), (12, 3), "{body}");
            assert_eq!(run.error, TlcError::Invariant("A".into()), "{body}");
            result.unwrap_or_else(|e| panic!("{body}: {e:?}"));
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn named_operator_arguments_contribute_only_when_applied_in_context() {
        let deadlock = claim(Witness::Deadlock, &[0, 1, 2, 3]);
        let violation = claim(Witness::Invariant("Prop".into()), &[0, 1]);
        for (prop, exit) in [
            ("[]Ignore(Temp)", 12),
            ("[]Ignore(Op)", 12),
            ("Apply(Temp)", 11),
            ("Apply(Op)", 11),
            ("Forward(Op)", 11),
            ("Apply(Small)", 12),
            ("[]Use(Temp)", 75),
            ("[]Use(Op)", 75),
        ] {
            let (run, result) = original_and_replay(
                "VARIABLE x\nCONSTANT Op(_)",
                &format!(
                    r"Init == x = 0
Next == x < 3 /\ x' = x + 1
Temp(n) == []<>(x = n)
Small(n) == x < n + 1
Ignore(F(_)) == x < 1
Use(F(_)) == F(0)
Apply(F(_)) == []F(0)
Forward(G(_)) == Apply(G)
Prop == {prop}"
                ),
                "INIT Init NEXT Next PROPERTY Prop CONSTANT Op <- Temp",
                |o, m, w| {
                    if exit == 12 {
                        validate_safety(o, m, &violation, w)
                            .unwrap_or_else(|e| panic!("{prop}: {e:?}"));
                    }
                    validate_safety(o, m, &deadlock, w)
                },
            );
            assert_eq!(run.exit_code, exit, "{prop}: {:?}", run.error);
            match exit {
                11 => {
                    assert_eq!((run.error, run.level), (TlcError::Deadlock, 4));
                    result.unwrap_or_else(|e| panic!("{prop}: {e:?}"));
                }
                12 => {
                    assert_eq!(run.level, 2);
                    assert!(
                        matches!(&result, Err(Failure::Refuted(why)) if why.contains("state 2 violates")),
                        "{prop}: {result:?}"
                    );
                }
                75 => {
                    assert_eq!(run.level, 1);
                    assert!(
                        matches!(&result, Err(Failure::Refuted(why)) if why.contains("in state 1 is an error")),
                        "{prop}: {result:?}"
                    );
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn implicit_substitutions_follow_declarations_not_spelling() {
        let base = "EXTENDS Integers\nVARIABLE x\nBody == []<>(x >= 0)\nP == Body";
        for binding in ["", " WITH x <- x"] {
            let middle = format!("VARIABLE y\nx == y\nI == INSTANCE Base{binding}\nAlias == I!P");
            for (moving, fixed, expected) in [("x", "y", (11, 4)), ("y", "x", (12, 2))] {
                let trace = SafetyTrace {
                    witness: Witness::Deadlock,
                    search: Search::FirstFailure,
                    steps: pair_steps(moving, &[0, 1, 2, 3]),
                };
                let (run, verdict) = original_with_modules(
                    &[("Base", base), ("Middle", &middle)],
                    &format!(
                        r"EXTENDS Base
VARIABLE y
J == INSTANCE Middle
Q == [](x < 1)
Prop == J!Alias
Init == x = 0 /\ y = 0
Next == {moving} < 3 /\ {moving}' = {moving} + 1 /\ {fixed}' = {fixed}"
                    ),
                    "INIT Init NEXT Next PROPERTY Prop CONSTANT Body <- [Base] Q",
                    |o, m, w| validate_safety(o, m, &trace, w),
                );
                assert_eq!(
                    (run.exit_code, run.level),
                    expected,
                    "{binding}: {:?}",
                    run.error
                );
                assert!(
                    matches!(&verdict, Err(Failure::Unavailable(why))
                    if why.contains("through an instance with substitutions")),
                    "{verdict:?}"
                );
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn bare_instances_use_the_selected_declarations_substitutions() {
        let trace = SafetyTrace {
            witness: Witness::Deadlock,
            search: Search::FirstFailure,
            steps: pair_steps("y", &[0, 1, 2, 3]),
        };
        for (local, exported, expected) in [("x", "y", (11, 4)), ("y", "x", (12, 2))] {
            let (run, verdict) = original_with_modules(
                &[
                    ("Shared", "EXTENDS Integers\nVARIABLE x"),
                    ("Base", "EXTENDS Shared\nBody == []<>(x >= 0)\nP == Body"),
                ],
                &format!(
                    r"EXTENDS Shared
VARIABLE y
LOCAL INSTANCE Base WITH x <- {local}
INSTANCE Base WITH x <- {exported}
Q == [](x < 1)
Prop == P
Init == x = 0 /\ y = 0
Next == y < 3 /\ y' = y + 1 /\ x' = x"
                ),
                "INIT Init NEXT Next PROPERTY Prop CONSTANT Body <- [Base] Q",
                |o, m, w| validate_safety(o, m, &trace, w),
            );
            assert_eq!((run.exit_code, run.level), expected, "{:?}", run.error);
            if local == "x" {
                verdict.unwrap();
            } else {
                assert!(
                    matches!(&verdict, Err(Failure::Unavailable(why))
                    if why.contains("through an instance with substitutions")),
                    "{verdict:?}"
                );
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn enclosing_scopes_do_not_demote_witness_order_or_initial_checks() {
        let witness = claim(Witness::Invariant("Prop".into()), &[0, 1]);
        let other = claim(Witness::Invariant("Other".into()), &[0, 1]);
        let deadlock = claim(Witness::Deadlock, &[0, 1, 2, 3]);
        for (prop, exit) in [
            ("LET Unused == Live IN [](x < 1)", 12),
            ("LET Unused == Act IN [](x < 1)", 12),
            ("Wrap(Live)", 12),
            ("Wrap(Act)", 12),
            ("LET Unused == Live IN Outer(x)", 12),
            ("LET Unused == Live IN (x = 1)", 13),
            ("LET Unused == Act IN (x = 1)", 13),
            ("Start(Live)", 13),
            ("Start(Act)", 13),
        ] {
            let (run, result) = original_and_replay(
                "VARIABLE x",
                &format!(
                    r"Init == x = 0
Next == x < 3 /\ x' = x + 1
Live == []<>(x = 0)
Act == x' = 1
Wrap(a) == [](x < 1)
Start(a) == x = 1
Inner(a) == [](a < 1)
Outer(a) == LET Unused == Act IN Inner(a)
Prop == {prop}
Other == [](x < 1)"
                ),
                "INIT Init NEXT Next PROPERTY Prop Other",
                |o, m, w| {
                    if exit == 12 {
                        validate_safety(o, m, &witness, w)
                            .unwrap_or_else(|e| panic!("{prop}: {e:?}"));
                        let early = validate_safety(o, m, &deadlock, w);
                        assert!(
                            matches!(&early, Err(Failure::Refuted(why))
                            if why.contains("state 2 violates") && !why.contains("Other")),
                            "{prop}: {early:?}"
                        );
                    }
                    validate_safety(o, m, &other, w)
                },
            );
            let (level, diagnosis) = if exit == 12 {
                (2, "already fails in state 2")
            } else {
                (1, "state 1 violates")
            };
            assert_eq!(
                (run.exit_code, run.level),
                (exit, level),
                "{prop}: {:?}",
                run.error
            );
            assert!(
                matches!(&result, Err(Failure::Refuted(why)) if why.contains(diagnosis)),
                "{prop}: {result:?}"
            );
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn lasso_replay_keeps_inner_and_outer_scopes_distinct() {
        let lasso = Lasso {
            property: "Never".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        for (prop, level) in [
            ("LET Unused == Live IN [](x < 1)", Some(2)),
            ("Wrap(Act)", Some(2)),
            ("LET Unused == Act IN (x = 1)", Some(1)),
            ("Start(Live)", Some(1)),
            ("[](LET Unused == Live IN x < 1)", None),
            ("[](LET Unused == Act IN x < 1)", None),
        ] {
            let (run, result) = original_and_replay(
                "VARIABLE x",
                &format!(
                    r"Init == x = 0
Next == x' = 1 - x
Live == []<>(x = 0)
Act == x' = 1
Wrap(a) == [](x < 1)
Start(a) == x = 1
Prop == {prop}
Never == <>(x = 2)"
                ),
                "INIT Init NEXT Next PROPERTY Prop Never",
                |o, m, w| validate_lasso(o, m, &lasso, w),
            );
            match level {
                Some(n) => {
                    assert_eq!(
                        (run.exit_code, run.level),
                        (if n == 1 { 13 } else { 12 }, n),
                        "{prop}: {:?}",
                        run.error
                    );
                    assert!(
                        matches!(&result, Err(Failure::Refuted(why)) if why.contains(&format!("lasso state {n} violates"))),
                        "{prop}: {result:?}"
                    );
                }
                None => {
                    assert_eq!(
                        (run.exit_code, run.distinct),
                        (12, Some(2)),
                        "{prop}: {:?}",
                        run.error
                    );
                    result.unwrap_or_else(|e| panic!("{prop}: {e:?}"));
                }
            }
        }
    }

    fn pair_steps(moving: &str, values: &[u32]) -> Vec<Step> {
        let fixed = if moving == "x" { "y" } else { "x" };
        let mut trace = steps(values);
        for (step, value) in trace.iter_mut().zip(values) {
            step.state = State::new(BTreeMap::from([
                (moving.into(), value.to_string()),
                (fixed.into(), "0".into()),
            ]))
            .unwrap();
        }
        trace
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn replacements_inside_an_instance_keep_the_enclosing_substitutions() {
        let q = "Q == [](x < 1)";
        for (base, root, binding, moving) in [
            ("", q, "Body <- [Base] Q", "y"),
            (q, "", "Body <- [Base] Q", "y"),
            ("S == x < 1", "Q == []S", "Body <- [Base] Q", "y"),
            ("", q, "Body <- Q", "y"),
            ("", q, "Body <- [Base] Q", "x"),
            (q, "", "Body <- [Base] Q", "x"),
            // replacing I!P itself happens before the substitution is installed
            ("", q, "P <- [Base] Q", "x"),
            ("", q, "P <- [Base] Q", "y"),
        ] {
            let fixed = if moving == "x" { "y" } else { "x" };
            let trace = SafetyTrace {
                witness: Witness::Deadlock,
                search: Search::FirstFailure,
                steps: pair_steps(moving, &[0, 1, 2, 3]),
            };
            let (run, verdict) = original_and_replay(
                &format!("VARIABLE x\nBody == []<>(x >= 0)\nP == Body\n{base}"),
                &format!(
                    r"VARIABLE y
I == INSTANCE Base WITH x <- y
{root}
Prop == I!P
Init == x = 0 /\ y = 0
Next == {moving} < 3 /\ {moving}' = {moving} + 1 /\ {fixed}' = {fixed}"
                ),
                &format!("INIT Init NEXT Next PROPERTY Prop CONSTANT {binding}"),
                |o, m, w| validate_safety(o, m, &trace, w),
            );
            let direct = binding == "P <- [Base] Q";
            let violated = if direct { moving == "x" } else { moving == "y" };
            let expected = if violated { (12, 2) } else { (11, 4) };
            assert_eq!(
                (run.exit_code, run.level),
                expected,
                "{binding}: {:?}",
                run.error
            );
            if !direct {
                assert!(
                    matches!(&verdict, Err(Failure::Unavailable(why))
                    if why.contains("through an instance with substitutions")),
                    "{binding}: {verdict:?}"
                );
            } else if violated {
                assert!(
                    matches!(&verdict, Err(Failure::Refuted(why))
                    if why.contains("state 2 violates")),
                    "{verdict:?}"
                );
            } else {
                verdict.unwrap();
            }
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn a_lasso_cannot_use_an_unsubstituted_replacement_action() {
        let lasso = Lasso {
            property: "Prop".into(),
            stem: vec![],
            cycle: pair_steps("y", &[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        let (run, verdict) = original_and_replay(
            r"VARIABLES x, y
Body == [][x' = x /\ y' = y]_<<x,y>>
P == Body",
            r"I == INSTANCE Base WITH x <- y, y <- x
Next == x' = 1 - x /\ y' = y
Q == [][Next]_<<x,y>>
Spec == y = 0 /\ x = 0 /\ I!P
Prop == <>(y = 2)",
            "SPECIFICATION Spec PROPERTY Prop CONSTANT Body <- [Base] Q",
            |o, m, w| validate_lasso(o, m, &lasso, w),
        );
        assert_eq!(
            (run.exit_code, run.distinct),
            (13, Some(2)),
            "{:?}",
            run.error
        );
        assert!(
            matches!(&verdict, Err(Failure::Unavailable(why))
            if why.contains("through an instance with substitutions")),
            "{verdict:?}"
        );
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn replay_checks_the_level_after_replacement_in_both_directions() {
        let trace = SafetyTrace {
            witness: Witness::Deadlock,
            search: Search::FirstFailure,
            steps: steps(&[0, 1, 2, 3]),
        };
        let check = |foo: &str, prop: &str, binding: &str, exit, level| {
            let (run, verdict) = original_and_replay(
                &format!(
                    r"VARIABLE x
Foo == {foo}
Body == Foo
P == Foo \/ FALSE"
                ),
                &format!(
                    r"I == INSTANCE Base
Low == x < 1
Neg == x < 0
High == x >= 0
Temp == []<>(x >= 0)
Id(a) == a
Ignore(a) == TRUE
Prop == {prop}
Init == x = 0
Next == x < 3 /\ x' = x + 1"
                ),
                &format!("INIT Init NEXT Next PROPERTY Prop CONSTANT Foo <- {binding}"),
                |o, m, w| {
                    if exit == 12 {
                        let real = SafetyTrace {
                            witness: Witness::Invariant("Prop".into()),
                            search: Search::FirstFailure,
                            steps: steps(&[0, 1]),
                        };
                        validate_safety(o, m, &real, w).unwrap();
                    }
                    validate_safety(o, m, &trace, w)
                },
            );
            assert_eq!(
                (run.exit_code, run.level),
                (exit, level),
                "{prop}: {:?}",
                run.error
            );
            if exit == 11 {
                assert_eq!(run.error, TlcError::Deadlock);
                assert!(verdict.is_ok(), "{prop}: {verdict:?}");
            } else {
                assert!(
                    matches!(&verdict, Err(Failure::Refuted(why))
                    if why.contains(&format!("state {level} violates"))),
                    "{prop}: {verdict:?}"
                );
            }
        };
        let temporal = "<>(x >= 0)";
        check(temporal, "[]Foo", "Low", 12, 2);
        check(temporal, "[]Foo", "[Base] Low", 12, 2);
        check(temporal, "[]Body", "Low", 12, 2);
        check(temporal, r"Foo \/ FALSE", "Neg", 13, 1);
        check(temporal, "~Foo", "High", 13, 1);
        for prop in [
            r"Foo \/ FALSE",
            "~Foo",
            "IF Foo THEN TRUE ELSE FALSE",
            "LET A == Foo IN A",
            "[]Foo",
            "Id(Foo)",
            "Ignore(Foo)",
        ] {
            check("TRUE", prop, "Temp", 11, 4);
        }
        check("TRUE", "I!P", "[Base] Temp", 11, 4);
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn a_lasso_cannot_replace_a_behavior_bound_to_a_value() {
        let oracle = live_oracle();
        let work = tempfile::tempdir().unwrap();
        let path = work.path().join("_TV.tla");
        let source = r"---- MODULE _TV ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Prop == <>(x = 2)
====";
        fs::write(&path, source).unwrap();
        let config = "INIT Init NEXT Next PROPERTY Prop";
        let cfg = parse_cfg(config).unwrap();
        let model = Model {
            spec: &path,
            cfg: &cfg,
        };
        let lasso = Lasso {
            property: "Prop".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        validate_lasso(&oracle, &model, &lasso, work.path()).unwrap();
        for op in ["Init", "Next"] {
            let invalid = format!("{config} CONSTANT {op} = TRUE");
            let original = oracle
                .run(&model, &work.path().join("original"), source, &invalid)
                .unwrap();
            assert_eq!(original.exit_code, 151);
            assert!(parse_cfg(&invalid).unwrap_err().contains(op));
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn scoped_bindings_cannot_add_or_remove_reachable_steps() {
        let trace = SafetyTrace {
            witness: Witness::Invariant("Prop".into()),
            search: Search::FirstFailure,
            steps: steps(&[0, 1, 2, 3]),
        };
        let replay = |state: &str, action: &str, value: &str| {
            replay_model(
                &format!(
                    r"EnabledHere == FALSE
Init == EnabledHere /\ x = 0
Next == x' = x + 1
Loose == {state}
Edge == {action}
Prop == [](x < 3)
Other == [](x < 1)"
                ),
                &format!(
                    "INIT Init NEXT Next CONSTRAINT Loose ACTION_CONSTRAINT Edge PROPERTY Prop
CONSTANT EnabledHere = [Fuzz] TRUE Init = [Fuzz] FALSE Next = [Fuzz] FALSE
Loose = [Fuzz] {value} Edge = [Fuzz] {value} Prop <- [Fuzz] Other"
                ),
                |oracle, model, work| validate_safety(oracle, model, &trace, work),
            )
        };
        replay("x < 10", "x' < 10", "FALSE").unwrap();
        assert!(matches!(replay("x < 2", "x' < 10", "TRUE"),
            Err(Failure::Refuted(why)) if why.contains("violates CONSTRAINT Loose")));
        assert!(matches!(replay("x < 10", "x' < 2", "TRUE"),
            Err(Failure::Refuted(why)) if why.contains("violates the ACTION_CONSTRAINT")));
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn scoped_bindings_preserve_configured_lasso_checks() {
        let lasso = Lasso {
            property: "Prop".into(),
            stem: vec![],
            cycle: steps(&[0, 1]),
            closing: Closing::Named("Next".into()),
        };
        let replay = |behavior: &str, binding: &str, constraint: &str, goal: u32| {
            replay_model(
                &format!(
                    r"Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Loose == {constraint}
Edge == x' < 2
Prop == <>(x = {goal})
Other == <>(x = 3 - {goal})"
                ),
                &format!(
                    "{behavior} PROPERTY Prop CONSTRAINT Loose ACTION_CONSTRAINT Edge
CONSTANT {binding} Loose = [Fuzz] FALSE Edge = [Fuzz] FALSE Prop <- [Fuzz] Other"
                ),
                |oracle, model, work| validate_lasso(oracle, model, &lasso, work),
            )
        };
        for (behavior, binding) in [
            (
                "INIT Init NEXT Next",
                "Init = [Fuzz] FALSE Next = [Fuzz] FALSE",
            ),
            ("SPECIFICATION Spec", "Spec = [Fuzz] FALSE"),
        ] {
            replay(behavior, binding, "x < 2", 2).unwrap();
            assert!(matches!(replay(behavior, binding, "x < 1", 2),
                Err(Failure::Refuted(why)) if why.contains("violates CONSTRAINT Loose")));
            assert!(matches!(replay(behavior, binding, "x < 2", 1),
                Err(Failure::Refuted(why)) if why.contains("the lasso satisfies Prop")));
        }
    }

    #[test]
    #[ignore = "requires Java and tools/tla2tools.jar"]
    fn scoped_override_replays_only_the_configured_initial_state_and_steps() {
        let oracle = live_oracle();
        let work = tempfile::tempdir().unwrap();
        let path = work.path().join("Fuzz.tla");
        let replay = |inv: &str, binding: &str, xs: &[u32]| {
            let cfg = parse_cfg(&format!(
                "INIT Init NEXT Next INVARIANT Inv CONSTANT ++ = [Fuzz] 10 {binding}"
            ))
            .unwrap();
            let model = Model {
                spec: &path,
                cfg: &cfg,
            };
            fs::write(
                &path,
                format!(
                    r#"---- MODULE Fuzz ----
EXTENDS Naturals, TLC
---- MODULE Z ----
a ++ b == b
Out == 1 ++ 2
====
INSTANCE Z
VARIABLE x
TrueDef == TRUE
Inv == {inv}
Init == x = (PrintT("arg") ++ 2)
Next == x' = x + 1
====
"#
                ),
            )
            .unwrap();
            let trace = SafetyTrace {
                witness: Witness::Invariant("Inv".into()),
                search: Search::FirstFailure,
                steps: steps(xs),
            };
            validate_safety(&oracle, &model, &trace, work.path())
        };
        replay(r"x = 2 /\ Out = 2", "", &[10]).unwrap();
        for binding in ["Inv = [Fuzz] TRUE", "Inv <- [Fuzz] TrueDef"] {
            replay("FALSE", binding, &[10]).unwrap();
        }
        for binding in [
            "Inv = [Fuzz] FALSE",
            "Inv <- TrueDef TrueDef = [Fuzz] FALSE",
        ] {
            assert!(matches!(
                replay("x = 10", binding, &[10]),
                Err(Failure::Refuted(_))
            ));
        }
        assert!(matches!(
            replay("x = 0", "", &[2]),
            Err(Failure::Refuted(_))
        ));
        replay("x = 10", "", &[10, 11]).unwrap();
        assert!(matches!(
            replay("x = 10", "", &[10, 12]),
            Err(Failure::Refuted(_))
        ));
    }

    #[test]
    fn classifies_tlc_verdicts() {
        assert_eq!(
            classify(
                "Error: Invariant Inv is violated by the initial state:\nx = 1\n",
                ""
            ),
            TlcError::Invariant("Inv".into())
        );
        assert_eq!(
            classify("Error: Evaluating invariant Inv failed.\n", ""),
            TlcError::InvariantEval("Inv".into())
        );
        assert_eq!(
            classify(
                "Error: Action property line 3, col 1 to line 3, col 9 of module M is violated.\n",
                ""
            ),
            TlcError::ActionProperty("line 3, col 1 to line 3, col 9 of module M".into())
        );
        assert_eq!(
            classify(
                "Error: Property Init is violated by the initial state:\n",
                ""
            ),
            TlcError::InitialProperty("Init".into())
        );
        assert_eq!(
            classify("Error: Temporal property _TV_Neg was violated.\n", ""),
            TlcError::Temporal("_TV_Neg".into())
        );
        assert_eq!(
            classify("Error: Temporal properties were violated.\n", ""),
            TlcError::TemporalProperties
        );
        assert_eq!(
            classify("Error: Deadlock reached.\n", ""),
            TlcError::Deadlock
        );
        assert_eq!(
            classify("Model checking completed. No error has been found.\n", ""),
            TlcError::None
        );
        assert_eq!(
            classify(
                "Error: TLC threw an unexpected exception.\nThe exception was boom\n\nmore",
                ""
            ),
            TlcError::Other(
                "Error: TLC threw an unexpected exception. The exception was boom".into()
            )
        );
    }

    #[test]
    fn checks_labels_against_arities_and_binds_their_model_values() {
        let arities = BTreeMap::from([("Send".to_string(), 2), ("Inc".to_string(), 0)]);
        let mut values = Values::default();
        let cfg = parse_cfg("INIT Init NEXT Next").unwrap();
        let mut label = |l: &str| label_expr(l, &cfg, &arities, &mut values);
        assert_eq!(label("Send(p1,0)"), Ok(Some("Send(_TV_MV_p1,0)".into())));
        assert_eq!(
            label("Send(<<1, 2>>,{3, 4})"),
            Ok(Some("Send(<<1, 2>>,{3, 4})".into()))
        );
        assert_eq!(label("Send"), Ok(None));
        assert_eq!(label("Inc"), Ok(Some("Inc".into())));
        assert_eq!(
            label("Send(p1)"),
            Err("`Send(p1)` gives Send 1 argument, but it takes 2".into())
        );
        assert_eq!(
            label("Inc(1)"),
            Err("`Inc(1)` gives Inc 1 argument, but it takes 0".into())
        );
        assert_eq!(
            label("Other"),
            Err("`Other` names no operator of the spec".into())
        );
        assert_eq!(
            label("Inc line 3"),
            Err("`Inc line 3` is not an operator call".into())
        );
        assert_eq!(values.0.into_iter().collect::<Vec<_>>(), ["p1"]);
    }

    #[test]
    fn rewrites_model_values_but_not_fields_strings_keywords_or_numbers() {
        let text = r#"[who |-> p1, n |-> 0, s |-> "q2 é", ok |-> TRUE] @@ (p3 :> {12, a_1, Nat})"#;
        let mut found = BTreeSet::new();
        bare_identifiers(text, &mut found);
        assert_eq!(
            found.into_iter().collect::<Vec<_>>(),
            ["Nat", "a_1", "p1", "p3"]
        );
        let mut values = Values::default();
        assert_eq!(
            values.rewrite(text),
            r#"[who |-> _TV_MV_p1, n |-> 0, s |-> "q2 é", ok |-> TRUE] @@ (_TV_MV_p3 :> {12, _TV_MV_a_1, _TV_MV_Nat})"#
        );
    }
}
