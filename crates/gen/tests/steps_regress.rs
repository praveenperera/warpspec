//! In-process step-by-step parity oracle over small compiling safety models in `specs/regress/`.
//!
//! Discovers `.tla`/`.cfg` pairs in `specs/regress/` that compile cleanly for the CPU verdict
//! pipeline, have bounded BFS state spaces, and use only the safety/BFS features modeled by the
//! step-by-step probe harness (explicit `INIT`/`NEXT`, no `SYMMETRY`, no temporal `PROPERTY`,
//! no `ALIAS`/`POSTCONDITION`, no action composition `\cdot`, and no stateful/nondeterministic
//! runtime effects across probe invocations). Each discovered model is compared step by step on
//! both the LIR interpreter and Cranelift (raw and optimized LIR) against the TLA+ interpreter.

#[path = "support/parity.rs"]
mod parity;
#[path = "support/steps.rs"]
mod steps;

use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use parity::{CPU, on_checker_stack};
use steps::{DiskSpec, ENGINES, Stops, Tally, compare_spec};
use warpspec_gen::pipeline::{self, CompileOptions};
use warpspec_interp::{Limits, RunConfig, StartupOutcome, startup};
use warpspec_lir::VerifiedModule;

/// Maximum distinct states a discovered regression model may reach.
const MAX_STATES: usize = 32;

/// Maximum generated states a discovered regression model may produce.
const MAX_GENERATED: u64 = 256;

/// Concrete lower bound on the number of discovered models so filtering cannot silently go empty.
const MIN_DISCOVERED_MODELS: usize = 150;

/// Specs in `specs/regress/` excluded from the stateless in-process step probe, with reason:
/// - `EnumExceptDomain`: `ProbeInit == x = [b |-> 2]` interns `"b"` before `"a"`, inverting TLC's
///   string-intern order for `{[a |-> 1], [b |-> 2]}` relative to the real spec's `Init`.
/// - `SeqMember`, `SeqRecordEq`, `SparseClashMiss`, `SparseEmptyEq`, `SparseEqClass`,
///   `SparseEqSizeKind`, `SparseNestedElemsMiss`, `SparseNestedMiss`, `SparseSetFieldMiss`,
///   `SparseVarMiss`: mixed-kind comparisons intentionally emit `INV_EVAL_ERROR` so the host's
///   `warpspec-value` classifier stops as `unsettled`; the in-process LIR harness does not run
///   the host classifier.
const UNPROBED_REGRESS: &[&str] = &[
    "EnumExceptDomain",
    "SeqMember",
    "SeqRecordEq",
    "SparseClashMiss",
    "SparseEmptyEq",
    "SparseEqClass",
    "SparseEqSizeKind",
    "SparseNestedElemsMiss",
    "SparseNestedMiss",
    "SparseSetFieldMiss",
    "SparseVarMiss",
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
    for name in UNPROBED_REGRESS {
        assert!(
            dir.join(format!("{name}.tla")).is_file(),
            "stale UNPROBED_REGRESS entry: {name}"
        );
    }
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
        if UNPROBED_REGRESS.contains(&stem) {
            continue;
        }
        let tla = dir.join(format!("{stem}.tla"));
        if !tla.is_file() {
            continue;
        }
        let Ok(cfg_text) = std::fs::read_to_string(&cfg) else {
            continue;
        };
        let Some(parsed) = parse_safety_cfg(&cfg_text) else {
            continue;
        };
        let Ok(tla_text) = std::fs::read_to_string(&tla) else {
            continue;
        };
        if !probe_compatible_source(&tla_text) {
            continue;
        }
        out.push((stem.to_string(), tla, cfg, parsed));
    }
    out
}

fn compile_disk_spec(spec: &DiskSpec) -> Option<(VerifiedModule, warpspec_trace::Layout)> {
    let options = spec.options();
    let snapshot = startup(
        &spec.spec,
        &spec.cfg,
        RunConfig::recorded(options, Limits::default()),
        |outcome| match outcome {
            StartupOutcome::Ready(ready) => Ok(ready.snapshot().ok().cloned()),
            StartupOutcome::Settled(_) => Ok(None),
        },
    )
    .ok()??;

    let input = snapshot.compiler_input(CPU).ok()?;
    let package = pipeline::compile(&input, CompileOptions::default()).ok()?;
    // `steps.rs`'s `Decoder::state` decodes packed state words directly without an intern arena.
    if package.layout().variables().is_empty() || package.layout().uses_intern() {
        return None;
    }
    let lir = package.lir()?.clone();
    let layout = package.layout().clone();
    Some((lir, layout))
}

#[test]
fn regress_small_compiling_models_match_interp_step_by_step() {
    let candidates = candidate_specs();
    assert!(
        candidates.len() >= MIN_DISCOVERED_MODELS,
        "expected at least {MIN_DISCOVERED_MODELS} candidate specs in specs/regress, found {}",
        candidates.len()
    );

    const WORKERS: usize = 4;
    let next = AtomicUsize::new(0);
    let tested = AtomicUsize::new(0);
    let totals = Mutex::new(Tally::default());
    let failures = Mutex::new(Vec::<String>::new());

    std::thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                on_checker_stack(|| {
                    while let Some((name, tla, cfg, parsed)) =
                        candidates.get(next.fetch_add(1, Ordering::Relaxed))
                    {
                        let mut disk = DiskSpec {
                            name: name.clone(),
                            module: name.clone(),
                            spec: tla.clone(),
                            cfg: cfg.clone(),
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

                        let Some((lir, layout)) = compile_disk_spec(&disk) else {
                            continue;
                        };
                        disk.variables = layout.var_names().map(str::to_string).collect();

                        let Some(reference) = disk.try_reference(MAX_STATES, MAX_GENERATED) else {
                            continue;
                        };
                        // Packed bitset layouts decode intervals as `{a, ..., b}` while the
                        // interpreter prints `a..b`; skip specs whose state strings contain `..`.
                        let has_interval_literal = reference.steps.iter().any(|s| {
                            s.state.0.iter().any(|v| v.contains(".."))
                                || s.expansion.as_ref().is_some_and(|e| {
                                    e.successors
                                        .iter()
                                        .any(|k| k.state.0.iter().any(|v| v.contains("..")))
                                })
                        });
                        if has_interval_literal {
                            continue;
                        }

                        let mut local_failed = Vec::new();
                        for engine in ENGINES {
                            match compare_spec(
                                &disk,
                                &reference,
                                &lir,
                                &layout,
                                engine,
                                Stops::Allowed,
                            ) {
                                Ok(tally) => {
                                    *totals.lock().expect("tally lock") += tally;
                                }
                                Err(diff) => local_failed.push(diff.to_string()),
                            }
                        }

                        tested.fetch_add(1, Ordering::Relaxed);
                        if !local_failed.is_empty() {
                            failures.lock().expect("failures lock").extend(local_failed);
                        }
                    }
                });
            });
        }
    });

    let tested_count = tested.load(Ordering::Relaxed);
    let tally = totals.into_inner().expect("tally lock");
    let failed = failures.into_inner().expect("failures lock");

    eprintln!(
        "steps_regress: tested {tested_count} models from {} candidates ({} state-engine steps, {} kept, {} rejected, {} violated, {} faults, {} withheld)",
        candidates.len(),
        tally.states,
        tally.kept,
        tally.rejected,
        tally.violated,
        tally.faults,
        tally.withheld,
    );

    assert!(
        failed.is_empty(),
        "step-by-step divergences ({}):\n{}",
        failed.len(),
        failed.join("\n")
    );
    assert!(
        tested_count >= MIN_DISCOVERED_MODELS,
        "discovered too few compiling small regress models: {tested_count} < {MIN_DISCOVERED_MODELS}"
    );
}
