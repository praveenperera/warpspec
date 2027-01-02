//! In-process step-by-step parity oracle over small compiling safety models in `specs/regress/`.
//!
//! Discovers `.tla`/`.cfg` pairs in `specs/regress/` that compile cleanly for the CPU verdict
//! pipeline, have bounded BFS state spaces, and use only the safety/BFS features modeled by the
//! step-by-step probe harness (explicit `INIT`/`NEXT`, no `SYMMETRY`, no temporal `PROPERTY`,
//! no `ALIAS`/`POSTCONDITION`, no action composition `\cdot`, and no stateful/nondeterministic
//! runtime effects across probe invocations). Each discovered model is compared step by step on
//! both the LIR interpreter and Cranelift (raw and optimized LIR) against the TLA+ interpreter.
//! A candidate it does not compare must be recorded with its reason in
//! `fixtures/steps_regress_skips.txt`, and no time limit can add one.

#[path = "support/parity.rs"]
mod parity;
#[path = "support/steps.rs"]
mod steps;

use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use parity::{CPU, on_checker_stack};
use steps::{Concrete, DiskSpec, ENGINES, Outside, Stops, Tally, Unwalked, compare_spec};
use warpspec_gen::pipeline::{self, CompileOptions};
use warpspec_interp::{Limits, RunConfig, StartupOutcome, startup};
use warpspec_lir::VerifiedModule;

/// Maximum distinct states a discovered regression model may reach.
const MAX_STATES: usize = 32;

/// Maximum generated states a discovered regression model may produce.
const MAX_GENERATED: u64 = 256;

/// Fewest models the test may compare, so that a scope filter cannot silently leave it empty
const MIN_COMPARED: usize = 200;

/// The candidates [`Skip`] leaves out, each with its reason as the test prints it. An entry no
/// longer true fails like a missing one
const SKIPS: &str = include_str!("fixtures/steps_regress_skips.txt");

/// Why the harness disagrees on a spec where the engines do not
#[derive(Clone, Copy, Debug)]
enum Limit {
    /// A probe starts from a state's text, which interns its strings in another order than the
    /// spec's Init and Next do
    InternOrder,
    /// A probe starts from a state's text, and `<<>>` or `<<0>>` written out is a tuple where
    /// the spec built a function, which a key that is no integer tells apart
    TupleForm,
    /// A probe takes the key of each state, and the VIEW fails on the state that ends the check
    ViewFails,
    /// A comparison of mixed kinds stops the engines for the host's `warpspec-value` classifier
    /// to settle, which [`steps`] does not run
    HostClassifier,
}

/// The specs a [`Limit`] keeps from agreeing. Every other disagreement is a failure, and so is
/// one of these that agrees
const LIMITS: &[(&str, Limit)] = &[
    ("EmptyExcept", Limit::TupleForm),
    ("EnumExceptDomain", Limit::InternOrder),
    ("MapEmptyBag", Limit::InternOrder),
    ("SeqFunctionModelKey", Limit::TupleForm),
    ("SeqMember", Limit::HostClassifier),
    ("SeqRecordEq", Limit::HostClassifier),
    ("SparseClashMiss", Limit::HostClassifier),
    ("SparseEmptyEq", Limit::HostClassifier),
    ("SparseEqClass", Limit::HostClassifier),
    ("SparseEqSizeKind", Limit::HostClassifier),
    ("SparseNestedElemsMiss", Limit::HostClassifier),
    ("SparseNestedMiss", Limit::HostClassifier),
    ("SparseSetFieldMiss", Limit::HostClassifier),
    ("SparseVarMiss", Limit::HostClassifier),
    ("ViewEvalError", Limit::ViewFails),
];

/// Parsed safety-BFS subset of a `.cfg` file supported by the step-by-step probe.
struct ParsedCfg {
    init_op: String,
    next_op: String,
    invariants: Vec<String>,
    constraints: Vec<String>,
    action_constraints: Vec<String>,
    view: Option<String>,
    extra_cfg: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CfgSection {
    None,
    Constants,
    Invariants,
    Constraints,
    ActionConstraints,
}

fn strip_cfg_comment(line: &str) -> &str {
    let without_line = line.split("\\*").next().unwrap_or(line);
    // Single-line block comments `(* ... *)`
    if let Some(start) = without_line.find("(*")
        && without_line[start + 2..].contains("*)")
    {
        return without_line[..start].trim();
    }
    without_line.trim()
}

/// Parses the subset of TLC `.cfg` directives supported by the step-by-step probe.
/// Returns `None` for configs using features outside the safety-BFS probe (`SPECIFICATION`,
/// `PROPERTY`/`PROPERTIES`, `SYMMETRY`, `ALIAS`, `POSTCONDITION`/`POSTCONDITIONS`, or multi-line
/// block comments).
fn parse_safety_cfg(text: &str) -> Option<ParsedCfg> {
    let mut init_op = None;
    let mut next_op = None;
    let mut invariants = Vec::new();
    let mut constraints = Vec::new();
    let mut action_constraints = Vec::new();
    let mut view = None;
    let mut extra_lines = Vec::new();
    let mut section = CfgSection::None;

    for raw in text.lines() {
        let trimmed = raw.trim();
        if trimmed.contains("(*") && !trimmed.contains("*)") {
            return None;
        }
        let line = strip_cfg_comment(raw);
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split_whitespace();
        let first = parts.next()?;
        match first {
            "SPECIFICATION" | "PROPERTY" | "PROPERTIES" | "SYMMETRY" | "ALIAS"
            | "POSTCONDITION" | "POSTCONDITIONS" | "POSSIBLE" | "ACTION_PROPERTY"
            | "INIT_CONSTRAINT" => return None,
            "CHECK_DEADLOCK" => {
                section = CfgSection::None;
            }
            "INIT" => {
                section = CfgSection::None;
                init_op = Some(parts.next()?.to_string());
                if parts.next().is_some() {
                    return None;
                }
            }
            "NEXT" => {
                section = CfgSection::None;
                next_op = Some(parts.next()?.to_string());
                if parts.next().is_some() {
                    return None;
                }
            }
            "VIEW" => {
                section = CfgSection::None;
                view = Some(parts.next()?.to_string());
                if parts.next().is_some() {
                    return None;
                }
            }
            "INVARIANT" | "INVARIANTS" => {
                section = CfgSection::Invariants;
                invariants.extend(parts.map(str::to_string));
            }
            "CONSTRAINT" | "CONSTRAINTS" => {
                section = CfgSection::Constraints;
                constraints.extend(parts.map(str::to_string));
            }
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => {
                section = CfgSection::ActionConstraints;
                action_constraints.extend(parts.map(str::to_string));
            }
            "CONSTANT" | "CONSTANTS" => {
                section = CfgSection::Constants;
                extra_lines.push(line.to_string());
            }
            _ => match section {
                CfgSection::Constants => extra_lines.push(line.to_string()),
                CfgSection::Invariants => {
                    invariants.push(first.to_string());
                    invariants.extend(parts.map(str::to_string));
                }
                CfgSection::Constraints => {
                    constraints.push(first.to_string());
                    constraints.extend(parts.map(str::to_string));
                }
                CfgSection::ActionConstraints => {
                    action_constraints.push(first.to_string());
                    action_constraints.extend(parts.map(str::to_string));
                }
                CfgSection::None => return None,
            },
        }
    }

    Some(ParsedCfg {
        init_op: init_op?,
        next_op: next_op?,
        invariants,
        constraints,
        action_constraints,
        view,
        extra_cfg: extra_lines.join("\n"),
    })
}

/// Filters out specs whose source relies on features outside the stateless per-state probe:
/// action composition (`\cdot`), stateful TLC registers (`TLCSet`/`TLCGet`), nondeterministic
/// draws (`RandomElement`/`RandomSubset`), or host I/O modules.
fn probe_compatible_source(tla: &str) -> bool {
    const EXCLUDED_TOKENS: &[&str] = &[
        "\\cdot",
        "TLCSet",
        "TLCGet",
        "RandomElement",
        "RandomSubset",
        "IOExec",
        "IOEnv",
        "CSV",
        "Json",
        "Serialize",
        "Deserialize",
        "Print(",
        "PrintT(",
    ];
    !EXCLUDED_TOKENS.iter().any(|tok| tla.contains(tok))
}

fn regress_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/regress")
}

/// Discovers candidate `.tla`/`.cfg` pairs in `specs/regress/` with matching stems.
fn candidate_specs() -> Vec<(String, PathBuf, PathBuf, ParsedCfg)> {
    let dir = regress_dir();
    let mut cfgs: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("read specs/regress")
        .filter_map(|e| {
            let path = e.ok()?.path();
            (path.extension().and_then(|s| s.to_str()) == Some("cfg")).then_some(path)
        })
        .collect();
    cfgs.sort();

    let mut out = Vec::new();
    for cfg in cfgs {
        let Some(stem) = cfg.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        let tla = dir.join(format!("{stem}.tla"));
        if !tla.is_file() {
            continue;
        }
        let cfg_text = std::fs::read_to_string(&cfg).expect("read the cfg");
        let Some(parsed) = parse_safety_cfg(&cfg_text) else {
            continue;
        };
        let tla_text = std::fs::read_to_string(&tla).expect("read the spec");
        if !probe_compatible_source(&tla_text) {
            continue;
        }
        out.push((stem.to_string(), tla, cfg, parsed));
    }
    out
}

/// Why a candidate spec is not compared
#[derive(Clone, Debug, PartialEq, Eq)]
enum Skip {
    /// Startup stops, or settles the check before a search
    Startup(String),
    /// The compiler takes no input from this startup
    Input(String),
    Declined(String),
    /// [`steps`] decodes packed words alone, and has no arena to resolve a handle in
    Interned,
    NoVariables,
    /// A packed set of integers decodes as `{1, 2, 3}` where the interpreter prints `1..3`
    Interval,
    Outside(Outside),
}

impl fmt::Display for Skip {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (what, detail) = match self {
            Self::Startup(why) => ("startup stops", Some(why)),
            Self::Input(why) => ("no compiler input", Some(why)),
            Self::Declined(why) => ("the compiler declines", Some(why)),
            Self::Interned => ("its states hold interned values", None),
            Self::NoVariables => ("it has no variables", None),
            Self::Interval => ("its states print intervals", None),
            Self::Outside(Outside::TooLarge) => ("its state space is too large", None),
            Self::Outside(Outside::Verdict) => ("its verdict is not modeled", None),
            Self::Outside(Outside::NoStates) => ("it has no states", None),
            Self::Outside(Outside::Stopped(why)) => ("the interpreter stops", Some(why)),
        };
        f.write_str(what)?;
        if let Some(why) = detail {
            // a message of several lines stays on the entry's one line
            write!(
                f,
                ": {}",
                why.split_whitespace().collect::<Vec<_>>().join(" ")
            )?;
        }
        Ok(())
    }
}

enum Outcome {
    Compared(Tally),
    Skipped(Skip),
    Disagrees(String),
}

fn compile_disk_spec(spec: &DiskSpec) -> Result<(VerifiedModule, warpspec_trace::Layout), Skip> {
    let snapshot = startup(
        &spec.spec,
        &spec.cfg,
        RunConfig::recorded(spec.options(), Limits::default()),
        |outcome| {
            Ok(match outcome {
                StartupOutcome::Ready(ready) => ready
                    .snapshot()
                    .cloned()
                    .map_err(|why| Skip::Input(format!("{why:?}"))),
                StartupOutcome::Settled(_) => Err(Skip::Startup("settled".into())),
            })
        },
    )
    .map_err(|stop| Skip::Startup(stop.message().into_owned()))??;
    let input = snapshot
        .compiler_input(CPU)
        .map_err(|why| Skip::Input(format!("{why:?}")))?;
    let package = pipeline::compile(&input, CompileOptions::default())
        .map_err(|why| Skip::Declined(why.to_string()))?;
    let layout = package.layout();
    if layout.variables().is_empty() {
        return Err(Skip::NoVariables);
    }
    if layout.uses_intern() {
        return Err(Skip::Interned);
    }
    let lir = package.lir().expect("a CPU package has LIR");
    Ok((lir.clone(), layout.clone()))
}

/// Compares one spec step by step on every engine
fn compare(name: &str, tla: &Path, cfg: &Path, parsed: &ParsedCfg) -> Outcome {
    let mut disk = DiskSpec {
        name: name.to_string(),
        module: name.to_string(),
        spec: tla.to_path_buf(),
        cfg: cfg.to_path_buf(),
        init_op: parsed.init_op.clone(),
        next_op: parsed.next_op.clone(),
        variables: Vec::new(),
        invariants: parsed.invariants.clone(),
        constraints: parsed.constraints.clone(),
        action_constraints: parsed.action_constraints.clone(),
        view: parsed.view.clone(),
        extra_cfg: parsed.extra_cfg.clone(),
        max_set_size: None,
        int_bits: None,
    };
    let (lir, layout) = match compile_disk_spec(&disk) {
        Ok(compiled) => compiled,
        Err(skip) => return Outcome::Skipped(skip),
    };
    disk.variables = layout.var_names().map(str::to_string).collect();
    let reference = match disk.try_reference(MAX_STATES, MAX_GENERATED) {
        Ok(reference) => reference,
        Err(Unwalked::Broken(why)) => return Outcome::Disagrees(format!("{name}: {why}")),
        Err(Unwalked::Outside(outside)) => return Outcome::Skipped(Skip::Outside(outside)),
    };
    let interval = |state: &Concrete| state.0.iter().any(|v| v.contains(".."));
    if reference.steps.iter().any(|s| {
        interval(&s.state)
            || (s.expansion.iter()).any(|e| e.successors.iter().any(|k| interval(&k.state)))
    }) {
        return Outcome::Skipped(Skip::Interval);
    }
    let mut tally = Tally::default();
    for engine in ENGINES {
        match compare_spec(&disk, &reference, &lir, &layout, engine, Stops::Allowed) {
            Ok(walked) => tally += walked,
            Err(diff) => return Outcome::Disagrees(diff.to_string()),
        }
    }
    Outcome::Compared(tally)
}

/// The entries of [`SKIPS`], a spec and its reason
fn recorded_skips() -> BTreeMap<&'static str, &'static str> {
    let mut skips = BTreeMap::new();
    for line in SKIPS.lines().filter(|l| !l.starts_with('#')) {
        let (name, why) = line.split_once(": ").expect("a `Name: reason` entry");
        assert!(skips.insert(name, why).is_none(), "duplicate entry: {name}");
    }
    skips
}

#[test]
fn regress_small_compiling_models_match_interp_step_by_step() {
    const WORKERS: usize = 4;
    let candidates = candidate_specs();
    let next = AtomicUsize::new(0);
    let outcomes = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                on_checker_stack(|| {
                    while let Some((name, tla, cfg, parsed)) =
                        candidates.get(next.fetch_add(1, Ordering::Relaxed))
                    {
                        let outcome = compare(name, tla, cfg, parsed);
                        let mut outcomes = outcomes.lock().expect("outcomes lock");
                        outcomes.insert(name.as_str(), outcome);
                    }
                });
            });
        }
    });
    let outcomes = outcomes.into_inner().expect("outcomes lock");

    let mut limits: BTreeMap<&str, Limit> = LIMITS.iter().copied().collect();
    let mut recorded = recorded_skips();
    let (mut compared, mut tally) = (0, Tally::default());
    let mut wrong = Vec::new();
    for (name, outcome) in outcomes {
        match outcome {
            Outcome::Compared(walked) => {
                compared += 1;
                tally += walked;
            }
            Outcome::Skipped(skip) => {
                let why = skip.to_string();
                if recorded.remove(name) != Some(why.as_str()) {
                    wrong.push(format!("not recorded as skipped:\n{name}: {why}"));
                }
            }
            Outcome::Disagrees(why) => {
                if limits.remove(name).is_none() {
                    wrong.push(format!("the engines disagree: {why}"));
                }
            }
        }
    }
    wrong.extend(
        (recorded.iter())
            .map(|(name, why)| format!("recorded, but not skipped so:\n{name}: {why}")),
    );
    wrong.extend(
        (limits.iter()).map(|(name, limit)| format!("{name} has no disagreement from {limit:?}")),
    );

    eprintln!(
        "steps_regress: compared {compared} of {} candidates ({} state-engine steps, {} kept, \
         {} rejected, {} violated, {} faults, {} withheld)",
        candidates.len(),
        tally.states,
        tally.kept,
        tally.rejected,
        tally.violated,
        tally.faults,
        tally.withheld,
    );
    assert!(
        wrong.is_empty(),
        "{} specs are not as tests/fixtures/steps_regress_skips.txt and LIMITS say. Record a skip \
         only for a new spec, or for one the compiler is meant to decline now:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
    assert!(
        compared >= MIN_COMPARED,
        "compared too few models: {compared} < {MIN_COMPARED}"
    );
}
