//! A counterexample as TLC's `-dumpTrace json` and `-dumpTrace tla` write it, and the trace
//! TLC's `-difftrace` prints
//!
//! Both dumps hold the trace's states, each numbered and given as a record of its variables,
//! and its steps, each a state, the action taken with where the spec defines it, and the next
//! state. A lasso's closing step is a step too, back to an earlier state or, when it
//! stutters, from its last state to itself, as in TLC. A step of an action with parameters
//! records the values it was called with. The JSON file is `{"counterexample": {"action": [...],
//! "state": [...]}, "vars": [...]}`, with each value converted as TLC's `Json` module converts
//! it: sets and sequences as arrays, records as objects, other functions as objects keyed by
//! their arguments as TLC prints them. The TLA+ file is a module named after the file that
//! defines `CounterExample` as the same record. A state's variables are listed in the order the
//! spec declares them, as warpspec prints a trace; TLC lists them in the order of SANY's symbol
//! table, which can differ.
//!
//! TLC writes a dump for an invariant or property violation and for a deadlock, not for an
//! error evaluating the spec, nor under `-continue` or `-dfid`

use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde::Serialize;
use serde_json::{Map, Value, json};
use warpspec_syntax::Range;
use warpspec_syntax::ast::{DefKind, Expr, ExprKind, Module, Unit};

use crate::outcome::{AfterKind, Verdict};
use crate::postcondition::Holds;
use crate::report::Draft;

/// A counterexample file format of TLC's `-dumpTrace`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum TraceFormat {
    Json,
    Tla,
}

impl TraceFormat {
    /// The format TLC's `-dumpTrace` names `name`, in any case as TLC reads it, among those
    /// warpspec writes
    pub fn parse(name: &str) -> Option<Self> {
        match name.to_ascii_lowercase().as_str() {
            "json" => Some(Self::Json),
            "tla" => Some(Self::Tla),
            _ => None,
        }
    }
}

/// A path for a TLA+ counterexample named after its file, which must name a module SANY
/// reads: letters, digits and underscores, with a letter among them, before `.tla`
pub fn module_path(s: &str) -> Result<PathBuf, String> {
    let path = PathBuf::from(s);
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or_default();
    let named = stem.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && stem.bytes().any(|b| b.is_ascii_alphabetic());
    match named {
        true => Ok(path),
        false => Err(format!(
            "{stem:?} is no TLA+ module name; name the file with letters, digits and underscores, such as Trace.tla"
        )),
    }
}

/// How a TLA+ counterexample file names its module
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleName {
    /// The path as given without its first `.tla`, as CommunityModules'
    /// `_TLAPlusCounterExample` names it for TLC, even when that is no module name
    AsTlc,
    /// The file's name without its extension, so the file parses as a module
    Stem,
}

/// A counterexample file to write, at one of the places TLC writes it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceDump {
    pub format: TraceFormat,
    /// As given, relative to the working directory as in TLC
    pub path: PathBuf,
    pub module: ModuleName,
    /// How many of the command line's `-postCondition`s precede it: TLC writes the file as
    /// a POSTCONDITION of its own among them, so one that fails before it leaves it unwritten
    pub after_postconditions: usize,
}

/// A counterexample file to write, with its text, or why it has none
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rendered {
    pub dump: TraceDump,
    pub text: Result<String, String>,
}

/// A counterexample file the check wrote, or why it could not
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Written {
    pub format: TraceFormat,
    pub path: PathBuf,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    /// Whether the POSTCONDITIONs' output already says it was written, as TLC's own PrintT
    /// among them did
    #[serde(skip)]
    pub announced: bool,
}

/// The file one format's counterexample is written to
#[derive(Clone, Debug, PartialEq, Eq)]
struct Target {
    format: TraceFormat,
    path: PathBuf,
    module: ModuleName,
}

/// How a check prints and saves its counterexample: TLC's `-difftrace` and `-dumpTrace`
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TraceOutput {
    /// Print each state after the first with only the variables that changed
    pub diff: bool,
    /// Print each state as the cfg's VIEW of it, TLC's `-view`
    pub view: bool,
    /// Each format's file, at most one per format: TLC holds it in one CONSTANT, which the
    /// last `-dumpTrace` of that format sets
    targets: Vec<Target>,
    /// Where TLC writes them, once for each `-dumpTrace`: the format and how many of the
    /// command line's `-postCondition`s precede it
    slots: Vec<(TraceFormat, usize)>,
}

impl TraceOutput {
    /// A `-dumpTrace format path` after `after_postconditions` of the command line's
    /// `-postCondition`s: the format's file from now on, at every place it is written
    pub fn add(
        &mut self,
        format: TraceFormat,
        path: PathBuf,
        module: ModuleName,
        after_postconditions: usize,
    ) {
        self.targets.retain(|t| t.format != format);
        self.targets.push(Target {
            format,
            path,
            module,
        });
        self.slots.push((format, after_postconditions));
    }

    /// Whether no counterexample file is written
    pub fn no_dumps(&self) -> bool {
        self.slots.is_empty()
    }

    /// Writes no counterexample file
    pub fn clear_dumps(&mut self) {
        self.targets.clear();
        self.slots.clear();
    }

    /// The file the last `-dumpTrace` named
    pub fn last_path(&self) -> Option<&Path> {
        let (format, _) = self.slots.last()?;
        self.target(*format).map(|t| t.path.as_path())
    }

    fn target(&self, format: TraceFormat) -> Option<&Target> {
        self.targets.iter().find(|t| t.format == format)
    }

    /// Each counterexample file written, in the order TLC writes them: once for each
    /// `-dumpTrace`, to its format's file
    pub fn dumps(&self) -> Vec<TraceDump> {
        (self.slots.iter())
            .filter_map(|&(format, after_postconditions)| {
                let t = self.target(format)?;
                Some(TraceDump {
                    format,
                    path: t.path.clone(),
                    module: t.module,
                    after_postconditions,
                })
            })
            .collect()
    }

    /// Why two of these files, or one of them and the state dump at `state_dump`, would be
    /// one file the last writer overwrites, as TLC overwrites it without a word
    pub fn collision(&self, state_dump: Option<&Path>) -> Option<String> {
        let resolved = |p: &Path| std::path::absolute(p).unwrap_or_else(|_| p.to_path_buf());
        let mut paths: Vec<(PathBuf, String)> = self
            .targets
            .iter()
            .map(|t| {
                (
                    resolved(&t.path),
                    format!(
                        "the {} counterexample",
                        json!(t.format).as_str().unwrap_or_default()
                    ),
                )
            })
            .collect();
        if let Some(p) = state_dump {
            paths.push((resolved(p), "the state dump".into()));
        }
        paths.iter().enumerate().find_map(|(i, (p, what))| {
            paths[i + 1..]
                .iter()
                .find(|(q, _)| q == p)
                .map(|(_, other)| {
                    format!(
                        "{what} and {other} would both be written to {}",
                        p.display()
                    )
                })
        })
    }

    /// The dumps of the finished check's counterexample, rendered from the spec's modules,
    /// read from `libs`; none when it has no counterexample TLC dumps
    pub fn render(&self, libs: &[PathBuf], draft: &Draft, verdict: &Verdict) -> Vec<Rendered> {
        if self.no_dumps() {
            return Vec::new();
        }
        let (Some(trace), Some(spec)) = (counterexample(draft, verdict), &draft.spec) else {
            return Vec::new();
        };
        let info = SpecInfo::load(spec, libs);
        (self.dumps().into_iter())
            .map(|d| Rendered {
                text: render(&trace, &info, &d),
                dump: d,
            })
            .collect()
    }

    /// Applies these to a finished check: writes `pending`, the rendered dumps the
    /// POSTCONDITIONs' evaluation did not write among them, and diffs the traces it prints;
    /// a `simulated` trace diffs its last state too, as TLC's simulator prints it
    pub fn apply(
        &self,
        pending: &[Rendered],
        simulated: bool,
        draft: &mut Draft,
        verdict: &mut Verdict,
    ) {
        // the command line's POSTCONDITIONs come first, so those that held before the first
        // that did not are a prefix of what was checked
        let held = draft.postcondition.as_ref().map_or(usize::MAX, |r| {
            r.checked
                .iter()
                .take_while(|c| c.kind == AfterKind::Postcondition && c.holds == Holds::True)
                .count()
        });
        let due: Vec<&Rendered> = (pending.iter())
            .filter(|r| r.dump.after_postconditions <= held)
            .collect();
        draft.trace_dumps.extend(write_all(&due));
        if self.diff {
            if let Some(t) = &mut draft.trace_text {
                *t = diff_trace(t, !simulated);
            }
            if let Verdict::Violations { found, .. } = verdict {
                for f in found.all_mut() {
                    if let Some(t) = &mut f.trace_text {
                        *t = diff_trace(t, !simulated);
                    }
                }
            }
        }
    }
}

/// The counterexample TLC would dump for `verdict`: a violation's or a deadlock's, not an
/// evaluation error's, nor any of a `--continue` search, which TLC writes no file for
fn counterexample(draft: &Draft, verdict: &Verdict) -> Option<Trace> {
    match verdict {
        Verdict::LivenessViolated { .. } => draft.lasso_trace.as_ref().and_then(Trace::lasso),
        Verdict::Violated { .. } | Verdict::Deadlock | Verdict::PropertyViolated { .. } => {
            match &draft.lasso_trace {
                Some(l) => Trace::lasso(l),
                None => {
                    let trace = draft.trace.as_ref()?;
                    // DoInitFunctor prints evalAlias(state) but saves the
                    // original errState for the counterexample
                    if draft.simulation.is_none()
                        && !matches!(verdict, Verdict::Deadlock)
                        && let [step] = trace.as_array()?.as_slice()
                        && let Some(raw) = step.get("unaliased")
                    {
                        return Some(Trace {
                            states: vec![state_fields(step, raw)?],
                            steps: Vec::new(),
                        });
                    }
                    Trace::safety(trace)
                }
            }
        }
        _ => None,
    }
}

/// One state of a trace: its number and each variable with its value as TLC prints it, in
/// the order the spec declares them
#[derive(Clone, Debug, PartialEq)]
struct State {
    n: u64,
    vars: Vec<(String, String)>,
    // TLC prints record keys unquoted. Only the structured state preserves their boundaries
    values: Option<Map<String, Value>>,
}

/// One step of a trace, between two of its states by index
#[derive(Clone, Debug, PartialEq)]
struct Step {
    from: usize,
    action: StepAction,
    to: usize,
}

/// The action a step records
#[derive(Clone, Debug, PartialEq)]
enum StepAction {
    /// An action of the spec, by name, with the arguments it was called with as TLC prints
    /// them
    Named { name: String, args: Vec<String> },
    /// A lasso's stuttering close on an initial state, which no action reached, so TLC
    /// records it as `UnnamedAction` at no place
    Unnamed,
}

/// How a dump records a step's action: its name, where it is defined, and, for an action
/// with parameters, each parameter with the value it was called with
struct Label {
    name: String,
    at: Option<Location>,
    context: Vec<(String, String)>,
}

impl StepAction {
    /// The action `call` names, as the report gives it (`Send(p1, 0)`), by its name `name`
    fn named(name: &str, call: Option<&str>) -> Self {
        Self::Named {
            name: name.to_string(),
            args: call.map(call_args).unwrap_or_default(),
        }
    }

    /// The step's action as TLC records it
    fn label(&self, info: &SpecInfo) -> Label {
        match self {
            Self::Named { name, args } => {
                let params = info.params.get(name).map_or(&[][..], Vec::as_slice);
                let context = match params.len() == args.len() {
                    true => params.iter().cloned().zip(args.iter().cloned()).collect(),
                    false => Vec::new(),
                };
                Label {
                    name: name.clone(),
                    at: info.definition(name).map(|(_, body)| body.clone()),
                    context,
                }
            }
            Self::Unnamed => Label {
                name: "UnnamedAction".into(),
                context: Vec::new(),
                at: Some(Location {
                    range: Range {
                        begin_line: 0,
                        begin_col: 0,
                        end_line: 0,
                        end_col: 0,
                    },
                    module: "--TLA+ BUILTINS--".into(),
                }),
            },
        }
    }
}

/// The arguments of the call `call` (`Send(p1, <<0, 1>>)`), each as written, split at the
/// commas outside any brackets or string
fn call_args(call: &str) -> Vec<String> {
    let Some(inner) = call
        .split_once('(')
        .and_then(|(_, rest)| rest.strip_suffix(')'))
    else {
        return Vec::new();
    };
    let (mut out, mut depth, mut start, mut quoted) = (Vec::new(), 0i32, 0, false);
    let b = inner.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'\\' if quoted => i += 1,
            b'"' => quoted = !quoted,
            _ if quoted => {}
            b'<' if b.get(i + 1) == Some(&b'<') => {
                depth += 1;
                i += 1;
            }
            b'>' if b.get(i + 1) == Some(&b'>') => {
                depth -= 1;
                i += 1;
            }
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                out.push(inner[start..i].trim().to_string());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(inner[start..].trim().to_string());
    out
}

/// A counterexample's states and steps
#[derive(Clone, Debug, PartialEq)]
pub struct Trace {
    states: Vec<State>,
    steps: Vec<Step>,
}

impl Trace {
    /// A safety counterexample from the report's `trace`: its states, each stepped to from
    /// the one before by its `action`
    pub fn safety(v: &Value) -> Option<Self> {
        let states: Vec<(State, StepAction)> =
            v.as_array()?.iter().map(state).collect::<Option<_>>()?;
        let steps = (1..states.len())
            .map(|i| Step {
                from: i - 1,
                action: states[i].1.clone(),
                to: i,
            })
            .collect();
        Some(Self {
            states: states.into_iter().map(|(s, _)| s).collect(),
            steps,
        })
    }

    /// A liveness counterexample from the report's `lasso_trace`: its stem and cycle, and the
    /// step that closes it, back into the cycle or, when it stutters, from its last state to
    /// itself, recorded as TLC records it with the action that reached that state
    pub fn lasso(v: &Value) -> Option<Self> {
        let list = |k: &str| v.get(k)?.as_array().cloned();
        let all: Vec<Value> = list("stem")?.into_iter().chain(list("cycle")?).collect();
        let mut trace = Self::safety(&Value::Array(all))?;
        let back = v.get("back_to")?;
        let action = back.get("action")?.as_str()?;
        let last = trace.states.len().checked_sub(1)?;
        let step = match action {
            "Stuttering" => Step {
                from: last,
                action: match last {
                    0 => StepAction::Unnamed,
                    _ => trace.steps[last - 1].action.clone(),
                },
                to: last,
            },
            _ => {
                let n = back.get("state")?.as_u64()?;
                Step {
                    from: last,
                    action: StepAction::named(action, back.get("call").and_then(Value::as_str)),
                    to: trace.states.iter().position(|s| s.n == n)?,
                }
            }
        };
        trace.steps.push(step);
        Some(trace)
    }
}

/// A trace state's number, variables and the action that reached it
fn state(v: &Value) -> Option<(State, StepAction)> {
    let action = v.get("action").and_then(Value::as_str).unwrap_or_default();
    let call = v.get("call").and_then(Value::as_str);
    Some((state_fields(v, v)?, StepAction::named(action, call)))
}

fn state_fields(step: &Value, fields: &Value) -> Option<State> {
    let vars = fields
        .get("tla")?
        .as_object()?
        .iter()
        .map(|(k, v)| Some((k.clone(), v.as_str()?.to_string())))
        .collect::<Option<_>>()?;
    Some(State {
        n: step.get("state")?.as_u64()?,
        vars,
        values: fields.get("vars").and_then(Value::as_object).cloned(),
    })
}

/// Where the spec defines an action: its body, as TLC locates a step's action
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
    pub range: Range,
    pub module: String,
}

/// Where the spec defines each operator, which the dumps and TLC's coverage name
#[derive(Clone, Debug, Default)]
pub struct SpecInfo {
    /// Each top-level definition by name, its name's place and its body's, as the root module
    /// and the modules it extends define it, the root's first
    defs: HashMap<String, (Location, Location)>,
    /// Each top-level definition's first conjunct that is a bare name, which for a
    /// specification `Init /\ [][Next]_v` names its initial predicate
    first_names: HashMap<String, String>,
    /// Each name in the root module by the order it first appears, outside comments and
    /// strings, which approximates the order TLC interns names and so orders a set of them
    seen_order: HashMap<String, usize>,
    /// Each top-level operator's parameters by name
    params: HashMap<String, Vec<String>>,
    /// Where each named instance, `I == INSTANCE M`, names it
    instances: HashMap<String, Location>,
    /// The modules read, the root's first and then those it extends in the order it names
    /// them, which is the order TLC lists a module's coverage in
    modules: Vec<String>,
}

impl SpecInfo {
    /// Where module `name` comes among the modules read, the root's at 0
    pub fn module_place(&self, name: &str) -> Option<usize> {
        self.modules.iter().position(|m| m == name)
    }

    /// The definitions of the spec at `spec` and of the modules it extends found beside it or
    /// in `libs`
    pub fn load(spec: &Path, libs: &[PathBuf]) -> Self {
        let mut info = Self::default();
        let dir = spec.parent().unwrap_or(Path::new("."));
        let mut queue = vec![spec.to_path_buf()];
        let mut seen = Vec::new();
        if let Ok(src) = std::fs::read_to_string(spec) {
            info.seen_order = names_in_order(&src);
        }
        while let Some(path) = queue.pop() {
            if seen.contains(&path) {
                continue;
            }
            seen.push(path.clone());
            let Some((module, src)) = parse_module(&path) else {
                continue;
            };
            for e in &module.extends {
                let file = format!("{}.tla", e.name);
                if let Some(found) = std::iter::once(dir)
                    .chain(libs.iter().map(PathBuf::as_path))
                    .map(|d| d.join(&file))
                    .find(|p| p.is_file())
                {
                    queue.insert(0, found);
                }
            }
            info.add(&module, &src);
        }
        info
    }

    /// The definitions of `module`, read from `src`, behind those already found
    fn add(&mut self, module: &Module, src: &str) {
        self.modules.push(module.name.name.to_string());
        for unit in &module.units {
            let Unit::Def(def) = unit else { continue };
            let (body, params) = match &def.kind {
                DefKind::Op { body, params } => (body, params.as_slice()),
                DefKind::Fcn { body, .. } => (body, &[][..]),
                DefKind::Instance { .. } => {
                    let at = Location {
                        range: def.name.range,
                        module: module.name.name.to_string(),
                    };
                    self.instances
                        .entry(def.name.name.to_string())
                        .or_insert(at);
                    continue;
                }
            };
            // TLC places a definition by its name and parameter list, `Step(i)`
            let head = match params.last() {
                Some(last) => closing_paren(src, last.range).map_or(def.name.range, |end| Range {
                    end_line: end.0,
                    end_col: end.1,
                    ..def.name.range
                }),
                None => def.name.range,
            };
            let at = |range| Location {
                range,
                module: module.name.name.to_string(),
            };
            let name = def.name.name.to_string();
            if !self.defs.contains_key(&name) {
                if let Some(first) = first_name(body) {
                    self.first_names.insert(name.clone(), first);
                }
                let names = params.iter().map(|p| p.name.name.to_string()).collect();
                self.params.insert(name.clone(), names);
            }
            self.defs.entry(name).or_insert((at(head), at(body.range)));
        }
    }

    /// Where `action` is defined: its name and its body
    pub fn definition(&self, action: &str) -> Option<&(Location, Location)> {
        self.defs.get(action)
    }

    /// Where the spec names the instance `name`, as TLC places an action reached through it
    pub fn instance(&self, name: &str) -> Option<&Location> {
        self.instances.get(name)
    }

    /// The initial predicate of the specification `spec` defines, when its first conjunct
    /// names one, as TLC names it in its coverage
    pub fn initial_predicate(&self, spec: &str) -> Option<&str> {
        self.first_names.get(spec).map(String::as_str)
    }
}

/// Each identifier of the TLA+ source `src`, numbered by its first appearance outside
/// comments and strings
fn names_in_order(src: &str) -> HashMap<String, usize> {
    let b = src.as_bytes();
    let mut order = HashMap::new();
    let (mut i, mut depth) = (0, 0usize);
    while i < b.len() {
        let at = |k: usize, t: &str| b[k..].starts_with(t.as_bytes());
        if at(i, "(*") {
            depth += 1;
            i += 2;
        } else if depth > 0 && at(i, "*)") {
            depth -= 1;
            i += 2;
        } else if depth > 0 {
            i += 1;
        } else if at(i, "\\*") {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
        } else if b[i].is_ascii_alphanumeric() || b[i] == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let word = &src[start..i];
            if word.bytes().any(|c| c.is_ascii_alphabetic()) {
                let n = order.len();
                order.entry(word.to_string()).or_insert(n);
            }
        } else {
            i += 1;
        }
    }
    order
}

/// The first conjunct of `e` that is a bare name
fn first_name(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Paren(inner) => first_name(inner),
        ExprKind::Conj(items) => items.first().and_then(first_name),
        ExprKind::Infix(op, left, _) if &*op.name == "\\land" => first_name(left),
        ExprKind::Name(id) => id.simple().map(|i| i.name.to_string()),
        _ => None,
    }
}

/// The module in the file at `path`, when it reads and parses, and its source
fn parse_module(path: &Path) -> Option<(Module, String)> {
    let src = std::fs::read_to_string(path).ok()?;
    let stem = path.file_stem()?.to_string_lossy();
    let module = warpspec_syntax::parse(&stem, &src).ok()?;
    Some((module, src))
}

/// The line and column of the first `)` in `src` after `after`, the last parameter of a
/// definition's head
fn closing_paren(src: &str, after: Range) -> Option<(u32, u32)> {
    let mut skip = after.end_col as usize;
    let lines = src.lines().skip(after.end_line as usize - 1);
    for (line, text) in (after.end_line..).zip(lines) {
        let at = text
            .chars()
            .enumerate()
            .skip(skip)
            .find(|&(_, c)| c == ')')
            .map(|(i, _)| i as u32 + 1);
        if let Some(col) = at {
            return Some((line, col));
        }
        skip = 0;
    }
    None
}

/// `trace` in `format`, as TLC writes the file at `path`
pub fn render(trace: &Trace, info: &SpecInfo, dump: &TraceDump) -> Result<String, String> {
    match dump.format {
        TraceFormat::Json => to_json(trace, info).map(|v| v.to_string()),
        TraceFormat::Tla => {
            let module = match dump.module {
                ModuleName::AsTlc => dump.path.to_string_lossy().replacen(".tla", "", 1),
                ModuleName::Stem => dump
                    .path
                    .file_stem()
                    .map_or_else(String::new, |s| s.to_string_lossy().into_owned()),
            };
            Ok(format!(
                "---- MODULE {module} ----\nLOCAL INSTANCE TLC\n\nCounterExample == \n\t{}\n\n====",
                to_tla(trace, info)
            ))
        }
    }
}

/// Writes each of `dumps`, saying what became of each
pub fn write_all(dumps: &[&Rendered]) -> Vec<Written> {
    dumps
        .iter()
        .map(|r| {
            let d = &r.dump;
            let error = (r.text.as_ref())
                .map_err(Clone::clone)
                .and_then(|text| {
                    // TLC creates the directories the path names
                    let dirs = match d.path.parent() {
                        Some(dir) if !dir.as_os_str().is_empty() => std::fs::create_dir_all(dir),
                        _ => Ok(()),
                    };
                    dirs.and_then(|()| std::fs::write(&d.path, text))
                        .map_err(|e| format!("cannot write {}: {e}", d.path.display()))
                })
                .err();
            Written {
                format: d.format,
                path: d.path.clone(),
                error,
                announced: false,
            }
        })
        .collect()
}

// only functions on composite or mixed keys need the printed graph. The report
// represents them as pairs, but TLC uses each key's TLA+ text as a JSON property
fn contains_pairs(v: &Value) -> bool {
    match v {
        Value::Array(xs) => {
            (!xs.is_empty()
                && xs
                    .iter()
                    .all(|x| x.as_array().is_some_and(|a| a.len() == 2)))
                || xs.iter().any(contains_pairs)
        }
        Value::Object(fs) => fs.values().any(contains_pairs),
        _ => false,
    }
}

// the report can use a string for a set that it could not list. Only a
// quoted TLA+ string or a model value can be copied as a JSON string
fn needs_listing(v: &Value) -> bool {
    match v {
        Value::Array(xs) => xs.iter().any(needs_listing),
        Value::Object(fs) => fs.values().any(needs_listing),
        Value::String(s) => {
            matches!(s.as_str(), "Nat" | "Int" | "STRING")
                || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        }
        _ => false,
    }
}

fn state_value(text: &str, value: Option<&Value>) -> Result<Value, String> {
    let Some(value) = value else {
        if text.contains('[') {
            return Err("a record in a trace without structured values".into());
        }
        return parse_value(text).map(|v| tlc_json(&v));
    };
    if !text.contains(":>") || !contains_pairs(value) {
        if needs_listing(value) {
            // the report quotes neither model values nor set descriptions in
            // its string payload. Verify each one against the original value
            let parsed = parse_with_fields(text, Some(value))?;
            if tlc_json(&parsed) != *value {
                return Err("a trace value whose JSON shape differs from its printed value".into());
            }
        }
        return Ok(value.clone());
    }
    // a field name can itself contain function or record syntax. Never take
    // record boundaries from text when the original keys can change its parse
    fn unquoted_key(v: &Value) -> bool {
        match v {
            Value::Array(xs) => xs.iter().any(unquoted_key),
            Value::Object(fs) => fs
                .iter()
                .any(|(k, x)| !warpspec_intern::is_name(k) || unquoted_key(x)),
            _ => false,
        }
    }
    if unquoted_key(value) {
        // a quoted string can contain :> inside an ordinary sequence of
        // pairs. Only use the original object if the entire shape agrees
        let parsed = parse_with_fields(text, Some(value))?;
        if tlc_json(&parsed) == *value {
            return Ok(value.clone());
        }
        return Err("a trace value that needs parsing and contains non-identifier keys".into());
    }
    parse_value(text).map(|v| tlc_json(&v))
}

fn to_json(trace: &Trace, info: &SpecInfo) -> Result<Value, String> {
    let record = |s: &State| -> Result<Value, String> {
        let mut out = Map::new();
        for (name, text) in &s.vars {
            let value = s.values.as_ref().and_then(|vs| vs.get(name));
            out.insert(name.clone(), state_value(text, value)?);
        }
        Ok(Value::Object(out))
    };
    let numbered = |i: usize| -> Result<Value, String> {
        let s = &trace.states[i];
        Ok(json!([s.n, record(s)?]))
    };
    let states = (0..trace.states.len())
        .map(numbered)
        .collect::<Result<Vec<_>, _>>()?;
    let actions = trace
        .steps
        .iter()
        .map(|st| {
            let label = st.action.label(info);
            let mut a = Map::new();
            a.insert("name".into(), json!(label.name));
            if let Some(loc) = &label.at {
                let r = &loc.range;
                a.insert(
                    "location".into(),
                    json!({"beginLine": r.begin_line, "beginColumn": r.begin_col, "endLine": r.end_line, "endColumn": r.end_col, "module": loc.module}),
                );
            }
            // an action with parameters records the values it was called with
            if !label.context.is_empty() {
                let mut context = Map::new();
                for (param, arg) in &label.context {
                    context.insert(param.clone(), tlc_json(&parse_value(arg)?));
                }
                let params: Vec<&String> = label.context.iter().map(|(p, _)| p).collect();
                a.insert("context".into(), Value::Object(context));
                a.insert("parameters".into(), json!(params));
            }
            Ok(json!([numbered(st.from)?, a, numbered(st.to)?]))
        })
        .collect::<Result<Vec<_>, String>>()?;
    // TLC writes the names as a set of strings, which it orders as it interned them
    let mut vars: Vec<&str> = trace
        .states
        .first()
        .map(|s| s.vars.iter().map(|(n, _)| n.as_str()).collect())
        .unwrap_or_default();
    vars.sort_by_key(|v| info.seen_order.get(*v).copied().unwrap_or(usize::MAX));
    Ok(json!({"counterexample": {"action": actions, "state": states}, "vars": vars}))
}

fn to_tla(trace: &Trace, info: &SpecInfo) -> String {
    let numbered = |i: usize| {
        let s = &trace.states[i];
        let fields: Vec<String> = s
            .vars
            .iter()
            .map(|(name, text)| format!("{name} |-> {}", one_line(text)))
            .collect();
        format!("<<{}, [{}]>>", s.n, fields.join(", "))
    };
    let actions: Vec<String> = trace
        .steps
        .iter()
        .map(|st| {
            let label = st.action.label(info);
            let mut a = format!("[name |-> {}", tla_string(&label.name));
            if let Some(loc) = &label.at {
                let r = &loc.range;
                let _ = write!(
                    a,
                    ", location |-> [beginLine |-> {}, beginColumn |-> {}, endLine |-> {}, endColumn |-> {}, module |-> {}]",
                    r.begin_line,
                    r.begin_col,
                    r.end_line,
                    r.end_col,
                    tla_string(&loc.module)
                );
            }
            if !label.context.is_empty() {
                let fields: Vec<String> = label
                    .context
                    .iter()
                    .map(|(p, arg)| format!("{p} |-> {}", one_line(arg)))
                    .collect();
                let params: Vec<String> = label.context.iter().map(|(p, _)| tla_string(p)).collect();
                let _ = write!(
                    a,
                    ", context |-> [{}], parameters |-> <<{}>>",
                    fields.join(", "),
                    params.join(", ")
                );
            }
            a.push(']');
            format!("<<{}, {a}, {}>>", numbered(st.from), numbered(st.to))
        })
        .collect();
    let states: Vec<String> = (0..trace.states.len()).map(numbered).collect();
    format!(
        "[action |-> {{{}}}, state |-> {{{}}}]",
        actions.join(", "),
        states.join(", ")
    )
}

/// A value TLC printed across lines, as it prints it on one
fn one_line(text: &str) -> String {
    text.lines().map(str::trim).collect::<Vec<_>>().join(" ")
}

/// `s` as a TLA+ string literal, as TLC prints it
fn tla_string(s: &str) -> String {
    let mut out = String::from('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{c}' => out.push_str("\\f"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A value as TLC prints it, read back
#[derive(Clone, Debug, PartialEq)]
enum Tv {
    Int(i64),
    Bool(bool),
    Str(String),
    Model(String),
    Set(Vec<Tv>),
    Seq(Vec<Tv>),
    Rec(Vec<(String, Tv)>),
    /// Each argument as TLC prints it, the argument and the value
    Fun(Vec<(String, Tv, Tv)>),
}

/// The value as TLC's `Json` module converts it
fn tlc_json(v: &Tv) -> Value {
    match v {
        Tv::Int(i) => json!(i),
        Tv::Bool(b) => json!(b),
        Tv::Str(s) | Tv::Model(s) => json!(s),
        Tv::Set(xs) | Tv::Seq(xs) => Value::Array(xs.iter().map(tlc_json).collect()),
        Tv::Rec(fs) => Value::Object(fs.iter().map(|(k, v)| (k.clone(), tlc_json(v))).collect()),
        Tv::Fun(kv) => Value::Object(
            kv.iter()
                .map(|(text, k, v)| {
                    let key = match k {
                        Tv::Str(s) => s.clone(),
                        _ => text.clone(),
                    };
                    (key, tlc_json(v))
                })
                .collect(),
        ),
    }
}

/// Reads `text`, a value as TLC prints it
fn parse_value(text: &str) -> Result<Tv, String> {
    parse_with_fields(text, None)
}

fn parse_with_fields(text: &str, known: Option<&Value>) -> Result<Tv, String> {
    let mut p = ValueParser {
        s: text.as_bytes(),
        text,
        i: 0,
    };
    let v = p.value(known)?;
    p.ws();
    match p.i == p.s.len() {
        true => Ok(v),
        false => Err(p.fail("the end of the value")),
    }
}

struct ValueParser<'a> {
    s: &'a [u8],
    text: &'a str,
    i: usize,
}

impl ValueParser<'_> {
    fn fail(&self, wanted: &str) -> String {
        format!(
            "cannot convert the value {} to JSON: expected {wanted} at column {}",
            self.text,
            self.i + 1
        )
    }

    fn ws(&mut self) {
        while self.s.get(self.i).is_some_and(u8::is_ascii_whitespace) {
            self.i += 1;
        }
    }

    fn eat(&mut self, tok: &str) -> bool {
        self.ws();
        if self.s[self.i..].starts_with(tok.as_bytes()) {
            self.i += tok.len();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, tok: &str) -> Result<(), String> {
        match self.eat(tok) {
            true => Ok(()),
            false => Err(self.fail(&format!("`{tok}`"))),
        }
    }

    /// Values separated by commas up to `close`
    fn list(&mut self, close: &str, known: Option<&Value>) -> Result<Vec<Tv>, String> {
        let mut out = Vec::new();
        if self.eat(close) {
            return Ok(out);
        }
        loop {
            out.push(self.value(known.and_then(|a| a.get(out.len())))?);
            if self.eat(close) {
                return Ok(out);
            }
            self.expect(",")?;
        }
    }

    fn word(&mut self) -> &str {
        let start = self.i;
        while self
            .s
            .get(self.i)
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        {
            self.i += 1;
        }
        &self.text[start..self.i]
    }

    fn int(&mut self) -> Result<i64, String> {
        self.ws();
        let neg = self.eat("-");
        let digits = self.word();
        let n: i64 = digits.parse().map_err(|_| self.fail("an integer"))?;
        Ok(if neg { -n } else { n })
    }

    fn value(&mut self, known: Option<&Value>) -> Result<Tv, String> {
        self.ws();
        let Some(&c) = self.s.get(self.i) else {
            return Err(self.fail("a value"));
        };
        if self.eat("<<") {
            return self.list(">>", known).map(Tv::Seq);
        }
        if self.eat("{") {
            return self.list("}", known).map(Tv::Set);
        }
        if self.eat("[") {
            let mut fields = Vec::new();
            loop {
                let name = if let Some(fs) = known.and_then(Value::as_object) {
                    // a JSON key can itself contain separators, brackets or
                    // arrows. Advance only over a complete, known field name
                    let rest = &self.text[self.i..];
                    let name = fs
                        .keys()
                        .filter(|n| {
                            rest.strip_prefix(n.as_str())
                                .is_some_and(|s| s.starts_with(" |->"))
                        })
                        .max_by_key(|n| n.len())
                        .ok_or_else(|| self.fail("a known field name"))?;
                    self.i += name.len();
                    name.clone()
                } else {
                    self.ws();
                    let name = self.word().to_string();
                    if name.is_empty() {
                        return Err(self.fail("a field name"));
                    }
                    name
                };
                self.expect("|->")?;
                let v = self.value(known.and_then(|fs| fs.get(&name)))?;
                fields.push((name, v));
                if self.eat("]") {
                    return Ok(Tv::Rec(fields));
                }
                self.expect(",")?;
                if known.is_some() && self.s.get(self.i) == Some(&b' ') {
                    self.i += 1;
                }
            }
        }
        if self.eat("(") {
            let mut pairs = Vec::new();
            loop {
                self.ws();
                let start = self.i;
                let k = self.value(None)?;
                let text = one_line(&self.text[start..self.i]);
                self.expect(":>")?;
                let range = known.and_then(|v| match v {
                    Value::Object(fs) => fs.get(match &k {
                        Tv::Str(s) => s,
                        _ => &text,
                    }),
                    Value::Array(xs) => xs.get(pairs.len())?.get(1),
                    _ => None,
                });
                pairs.push((text, k, self.value(range)?));
                if self.eat(")") {
                    return Ok(Tv::Fun(pairs));
                }
                self.expect("@@")?;
            }
        }
        if c == b'"' {
            self.i += 1;
            let mut out = String::new();
            let mut chars = self.text[self.i..].char_indices();
            while let Some((k, ch)) = chars.next() {
                match ch {
                    '"' => {
                        self.i += k + 1;
                        return Ok(Tv::Str(out));
                    }
                    '\\' => match chars.next().map(|(_, e)| e) {
                        Some('n') => out.push('\n'),
                        Some('t') => out.push('\t'),
                        Some('r') => out.push('\r'),
                        Some('f') => out.push('\u{c}'),
                        Some(e) => out.push(e),
                        None => break,
                    },
                    ch => out.push(ch),
                }
            }
            return Err(self.fail("the end of the string"));
        }
        // a model value such as `4B` starts with a digit too
        let numeral = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        let at = self.i;
        if c.is_ascii_digit() && !numeral(self.word()) {
            self.i = at;
            return Ok(Tv::Model(self.word().to_string()));
        }
        self.i = at;
        if c == b'-' || c.is_ascii_digit() {
            let lo = self.int()?;
            if self.eat("..") {
                let hi = self.int()?;
                return Ok(Tv::Set((lo..=hi).map(Tv::Int).collect()));
            }
            return Ok(Tv::Int(lo));
        }
        let w = self.word().to_string();
        match w.as_str() {
            "" => Err(self.fail("a value")),
            "TRUE" => Ok(Tv::Bool(true)),
            "FALSE" => Ok(Tv::Bool(false)),
            "Nat" | "Int" | "STRING" => Err(self.fail("a finite set")),
            _ => Ok(Tv::Model(w)),
        }
    }
}

/// One state of a printed trace: its header line, the line after its variables, and each
/// variable's name and lines
struct StateBlock {
    header: usize,
    end: usize,
    vars: Vec<(String, String)>,
}

/// The TLC-format trace `text` as TLC's `-difftrace` prints it: the first state whole, each
/// later state only with the variables whose values differ from the state before, except
/// that with `whole_last` a trace that ends at a failing state, not a lasso, prints its last
/// state whole, as TLC's model checker does and its simulator does not
pub fn diff_trace(text: &str, whole_last: bool) -> String {
    let lasso = is_lasso(text);
    let lines: Vec<&str> = text.lines().collect();
    let mut blocks: Vec<StateBlock> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i];
        let is_state = l.starts_with("State ") && l.contains(": ") && !l.ends_with(": Stuttering");
        if !is_state {
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        let mut chunks: Vec<(String, String)> = Vec::new();
        while i < lines.len() && !lines[i].trim().is_empty() {
            let line = lines[i];
            // a value runs on over indented lines, while an ALIAS's `_format` writes each
            // variable on lines of its own, which TLC diffs one by one
            let continues = line.starts_with(char::is_whitespace);
            match line.strip_prefix("/\\ ") {
                Some(rest) => chunks.push((var_name(rest), line.to_string())),
                None if chunks.is_empty() || !continues => {
                    chunks.push((var_name(line), line.to_string()))
                }
                None => {
                    let last = chunks.last_mut().expect("a chunk");
                    last.1.push('\n');
                    last.1.push_str(line);
                }
            }
            i += 1;
        }
        blocks.push(StateBlock {
            header: start,
            end: i,
            vars: chunks,
        });
    }
    let Some(last) = blocks.len().checked_sub(1) else {
        return text.to_string();
    };
    let mut out: Vec<String> = Vec::new();
    let mut next = 0;
    for (b, block) in blocks.iter().enumerate() {
        out.extend(lines[next..block.header].iter().map(|l| l.to_string()));
        out.push(lines[block.header].to_string());
        let whole = b == 0 || (b == last && whole_last && !lasso);
        for (name, chunk) in &block.vars {
            let same = !whole
                && blocks[b - 1]
                    .vars
                    .iter()
                    .any(|(n, c)| n == name && c == chunk);
            if !same {
                out.push(chunk.clone());
            }
        }
        next = block.end;
    }
    out.extend(lines[next..].iter().map(|l| l.to_string()));
    let mut joined = out.join("\n");
    if text.ends_with('\n') {
        joined.push('\n');
    }
    joined
}

/// Whether the TLC-format trace `text` is a lasso, which goes back to a state or stutters
pub fn is_lasso(text: &str) -> bool {
    text.lines().any(|l| {
        l.starts_with("Back to state ") || (l.starts_with("State ") && l.ends_with(": Stuttering"))
    })
}

/// The variable a state's line `x = v` gives
fn var_name(line: &str) -> String {
    line.split_once(" = ")
        .map_or(line, |(n, _)| n)
        .trim()
        .to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_quoted_descriptions_are_strings() {
        let rec = json!({"a |-> 1, b":"Nat", "":"a b"});
        assert_eq!(
            state_value(r#"[a |-> 1, b |-> "Nat",  |-> "a b"]"#, Some(&rec)),
            Ok(rec)
        );
        for s in ["Nat", "Int", "STRING", "Seq({1})", "SUBSET (1..13)"] {
            let value = json!([s]);
            assert!(state_value(&format!("<<{s}>>"), Some(&value)).is_err());
            assert_eq!(state_value(&format!("<<{s:?}>>"), Some(&value)), Ok(value));
        }
    }

    #[test]
    fn function_ranges_and_quoted_arrows_keep_structured_fields() {
        let function = json!({"0":{"a b":"hello world"}});
        assert_eq!(
            state_value(r#"("0" :> [a b |-> "hello world"])"#, Some(&function)),
            Ok(function)
        );
        let record = json!({"a b":[["x :> y",1]]});
        assert_eq!(
            state_value(r#"[a b |-> <<<<"x :> y", 1>>>>]"#, Some(&record)),
            Ok(record)
        );
    }

    #[test]
    fn only_a_function_graph_needs_printed_pair_keys() {
        let pairs = json!([[[1, 2], -1]]);
        assert_eq!(
            state_value("(<<1, 2>> :> -1)", Some(&pairs)),
            Ok(json!({"<<1, 2>>": -1}))
        );
        assert_eq!(
            state_value("<<<<<<1, 2>>, -1>>>>", Some(&pairs)),
            Ok(pairs.clone())
        );
        let text = "[a |-> 1, b |-> (<<1, 2>> :> -1)]";
        let ambiguous = json!({"a |-> 1, b": pairs});
        assert!(state_value(text, Some(&ambiguous)).is_err());
        assert!(state_value(text, None).is_err());
    }

    #[test]
    fn reads_values_as_tlc_prints_them_into_tlcs_json() {
        let cases = [
            ("0", json!(0)),
            ("-3", json!(-3)),
            ("\"x\\\"y\"", json!("x\"y")),
            ("TRUE", json!(true)),
            ("M", json!("M")),
            ("{}", json!([])),
            ("<<>>", json!([])),
            ("{{}, 1..3}", json!([[], [1, 2, 3]])),
            (
                "[p |-> 1, q |-> <<TRUE, \"a\">>]",
                json!({"p": 1, "q": [true, "a"]}),
            ),
            ("(1 :> 1 @@ 3 :> 3)", json!({"1": 1, "3": 3})),
            ("(<<1, 2>> :> -1)", json!({"<<1, 2>>": -1})),
            ("(\"a\" :> 1 @@ M :> 2)", json!({"a": 1, "M": 2})),
            ("[a |-> 1,\n   b |-> 2]", json!({"a": 1, "b": 2})),
        ];
        for (text, want) in cases {
            let got = parse_value(text).map(|v| tlc_json(&v));
            assert_eq!(got, Ok(want), "{text}");
        }
        assert_eq!(
            parse_value("{4B, 12}").map(|v| tlc_json(&v)),
            Ok(json!(["4B", 12]))
        );
        assert!(parse_value("[S -> T]").is_err());
        assert!(parse_value("1 2").is_err());
    }

    #[test]
    fn diffs_a_trace_as_tlc_difftrace_does() {
        let safety = "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ a = 0\n/\\ b = {M}\n\nState 2: <Step>\n/\\ a = 1\n/\\ b = {M}\n\nState 3: <Step>\n/\\ a = 2\n/\\ b = {M}";
        assert_eq!(
            diff_trace(safety, true),
            "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ a = 0\n/\\ b = {M}\n\nState 2: <Step>\n/\\ a = 1\n\nState 3: <Step>\n/\\ a = 2\n/\\ b = {M}"
        );
        // each line an ALIAS's `_format` writes is diffed apart
        let formatted = "State 1: <Initial predicate>\n0 <- count\n\"start\" <- pc\n\nState 2: <Bump>\n1 <- count\n\"busy\" <- pc\n\nState 3: <Bump>\n2 <- count\n\"busy\" <- pc\n\nState 4: <Bump>\n3 <- count\n\"busy\" <- pc";
        assert_eq!(
            diff_trace(formatted, true),
            "State 1: <Initial predicate>\n0 <- count\n\"start\" <- pc\n\nState 2: <Bump>\n1 <- count\n\"busy\" <- pc\n\nState 3: <Bump>\n2 <- count\n\nState 4: <Bump>\n3 <- count\n\"busy\" <- pc"
        );
        // TLC's simulator diffs the failing state too
        assert!(diff_trace(safety, false).ends_with("State 3: <Step>\n/\\ a = 2"));
        // a lasso diffs its last state too, and a value across lines is one variable
        let lasso = "State 1: <Initial predicate>\n/\\ a = 0\n/\\ w = [p |->\n      1]\n\nState 2: <Step>\n/\\ a = 1\n/\\ w = [p |->\n      1]\n\nBack to state 1: <Back>\n";
        assert_eq!(
            diff_trace(lasso, true),
            "State 1: <Initial predicate>\n/\\ a = 0\n/\\ w = [p |->\n      1]\n\nState 2: <Step>\n/\\ a = 1\n\nBack to state 1: <Back>\n"
        );
    }

    #[test]
    fn reads_a_lasso_with_its_closing_step() {
        let v = json!({
            "stem": [{"state": 1, "tla": {"a": "0"}, "action": "Initial predicate"}],
            "cycle": [
                {"state": 2, "tla": {"a": "1"}, "action": "Step"},
                {"state": 3, "tla": {"a": "2"}, "action": "Step"}
            ],
            "back_to": {"state": 2, "action": "Back"}
        });
        let t = Trace::lasso(&v).expect("a lasso");
        assert_eq!(t.states.len(), 3);
        assert_eq!(
            t.steps.last(),
            Some(&Step {
                from: 2,
                action: StepAction::named("Back", None),
                to: 1
            })
        );
        let info = SpecInfo::default();
        assert_eq!(
            to_tla(&t, &info),
            "[action |-> {<<<<1, [a |-> 0]>>, [name |-> \"Step\"], <<2, [a |-> 1]>>>>, <<<<2, [a |-> 1]>>, [name |-> \"Step\"], <<3, [a |-> 2]>>>>, <<<<3, [a |-> 2]>>, [name |-> \"Back\"], <<2, [a |-> 1]>>>>}, state |-> {<<1, [a |-> 0]>>, <<2, [a |-> 1]>>, <<3, [a |-> 2]>>}]"
        );
        // a lasso that stutters closes with a step from its last state to itself, by the
        // action that reached it, or by no action on an initial state
        let stutter = json!({"stem": [], "cycle": [{"state": 1, "tla": {"a": "0"}, "action": "Initial predicate"}], "back_to": {"state": 1, "action": "Stuttering"}});
        assert_eq!(
            to_tla(&Trace::lasso(&stutter).expect("a lasso"), &info),
            "[action |-> {<<<<1, [a |-> 0]>>, [name |-> \"UnnamedAction\", location |-> [beginLine |-> 0, beginColumn |-> 0, endLine |-> 0, endColumn |-> 0, module |-> \"--TLA+ BUILTINS--\"]], <<1, [a |-> 0]>>>>}, state |-> {<<1, [a |-> 0]>>}]"
        );
        let later = json!({"stem": [{"state": 1, "tla": {"a": "0"}, "action": "Initial predicate"}], "cycle": [{"state": 2, "tla": {"a": "1"}, "action": "Step", "call": "Step(1)"}], "back_to": {"state": 2, "action": "Stuttering"}});
        let t = Trace::lasso(&later).expect("a lasso");
        assert_eq!(
            t.steps.last(),
            Some(&Step {
                from: 1,
                action: StepAction::named("Step", Some("Step(1)")),
                to: 1
            })
        );
    }

    #[test]
    fn splits_a_calls_arguments_as_tlc_prints_them() {
        assert_eq!(
            call_args("Send(p1, <<0, \"a,b\">>, [k |-> {1, 2}], (1 :> 2 @@ 3 :> 4))"),
            [
                "p1",
                "<<0, \"a,b\">>",
                "[k |-> {1, 2}]",
                "(1 :> 2 @@ 3 :> 4)"
            ]
        );
        assert!(call_args("Next").is_empty());
    }
}
