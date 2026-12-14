//! A check's report, printed as a TLC-style summary or as one JSON object

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use crate::alias::AliasReport;
use crate::eligibility::Ineligible;
use crate::outcome::{
    Diagnostics, EvalError, Failure, Found, OverflowSite, PostFailure, SimRun, Stats, Verdict,
};
use crate::postcondition::PostReport;
use crate::runner::Simulate;

/// The cache entry a check used
#[derive(Debug)]
pub struct CacheInfo {
    pub key: String,
    /// The spec, cfg, modules and generator matched a recorded generation, so the generator
    /// did not run
    pub inputs_hit: bool,
    /// The runner was already compiled
    pub hit: bool,
    /// `None` under `--no-cache`, whose scratch entry is gone after the run
    pub dir: Option<PathBuf>,
}

/// Whether a check searches every reachable state, only the behaviors up to a depth (`--dfid`),
/// or walks random behaviors (`--simulate`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Exhaustive,
    Dfid,
    Simulate,
}

impl Mode {
    fn name(self) -> &'static str {
        match self {
            Self::Exhaustive => "exhaustive",
            Self::Dfid => "dfid",
            Self::Simulate => "simulate",
        }
    }
}

/// A `--simulate` check: what it asked for, and what the runner measured once it ran
#[derive(Debug)]
pub struct Simulation {
    pub plan: Simulate,
    pub run: Option<SimRun>,
}

impl Simulation {
    fn to_json(&self) -> Value {
        let mut v = json!({
            "seed": self.plan.seed,
            "traces": self.plan.traces,
            "depth": self.plan.depth,
        });
        if let (Some(o), Ok(Value::Object(run))) =
            (v.as_object_mut(), serde_json::to_value(&self.run))
        {
            o.extend(run);
        }
        v
    }
}

/// Wall-clock seconds of each phase
#[derive(Debug, Default)]
pub struct Timings {
    pub generate_s: f64,
    pub build_s: f64,
    /// The runner process, including table allocation
    pub run_s: f64,
    /// The breadth-first search alone, as the runner measured it
    pub search_s: f64,
    pub total_s: f64,
}

/// Everything known about a check before its verdict
#[derive(Debug)]
pub struct Draft {
    /// The spec as given, until it resolves; `None` when the arguments did not parse
    pub spec_arg: Option<PathBuf>,
    pub spec: Option<PathBuf>,
    pub cfg: Option<PathBuf>,
    pub backend: Option<&'static str>,
    /// What compiled the model a CPU check ran
    pub cpu_backend: Option<crate::cpu_backend::CpuBackend>,
    pub threads: Option<usize>,
    pub device: Option<String>,
    pub mode: Mode,
    /// Set for a `--simulate` check once its options parsed, from before it runs
    pub simulation: Option<Simulation>,
    pub notes: Vec<String>,
    /// What the ASSUMEs and constant definitions printed through Print and PrintT
    pub prints: Vec<String>,
    /// Why the check did not run on its GPU backend, when it could not
    pub gpu_ineligible: Option<Ineligible>,
    /// ASSUMEs the generator left unchecked, which TLC would evaluate
    pub unchecked_assumptions: Vec<String>,
    pub model_summary: Option<String>,
    pub cache: Option<CacheInfo>,
    pub timings: Timings,
    pub runner_log: Vec<String>,
    pub runner: Option<Value>,
    /// Counterexample trace steps as JSON, when a violation or deadlock was traced
    pub trace: Option<Value>,
    /// A liveness counterexample's decoded stem, cycle and closing step, when one was traced
    pub lasso_trace: Option<Value>,
    /// TLC-formatted counterexample trace text for human output
    pub trace_text: Option<String>,
    /// The check ran with `--continue`, so the JSON report lists every failure
    pub continue_search: bool,
    /// What `--coverage` and `--dump-dot` reported
    pub diagnostics: Diagnostics,
    /// The cfg's ALIAS, which the traces are printed through
    pub alias: Option<AliasReport>,
    /// What the cfg's POSTCONDITIONs gave once the run ended, when it names any
    pub postcondition: Option<PostReport>,
}

/// A finished check
#[derive(Debug)]
pub struct Report {
    pub draft: Draft,
    pub verdict: Verdict,
}

impl Draft {
    pub fn new(spec: Option<&Path>) -> Self {
        Self {
            spec_arg: spec.map(Path::to_path_buf),
            spec: None,
            cfg: None,
            backend: None,
            cpu_backend: None,
            threads: None,
            device: None,
            mode: Mode::Exhaustive,
            simulation: None,
            notes: Vec::new(),
            prints: Vec::new(),
            gpu_ineligible: None,
            unchecked_assumptions: Vec::new(),
            model_summary: None,
            cache: None,
            timings: Timings::default(),
            runner_log: Vec::new(),
            runner: None,
            trace: None,
            lasso_trace: None,
            trace_text: None,
            continue_search: false,
            diagnostics: Diagnostics::default(),
            alias: None,
            postcondition: None,
        }
    }
}

impl Report {
    pub fn to_json(&self) -> Value {
        // a --continue run reports its first failure as the default run reports its only one
        let primary = match &self.verdict {
            Verdict::Violations { found, .. } => Some(found.primary().failure.verdict()),
            _ => None,
        };
        let verdict = primary.as_ref().unwrap_or(&self.verdict);
        let (violation, error) = match verdict {
            Verdict::Passed(_)
            | Verdict::Simulated
            | Verdict::Deadlock
            | Verdict::Built
            | Verdict::Paused { .. } => (Value::Null, Value::Null),
            Verdict::Violated { property } => (json!({ "property": property }), Value::Null),
            Verdict::PropertyViolated { kind, property, .. } => {
                (json!({ "kind": kind, "property": property }), Value::Null)
            }
            Verdict::LivenessViolated {
                property, lasso, ..
            } => (
                json!({ "kind": "temporal", "property": property, "lasso": lasso }),
                Value::Null,
            ),
            Verdict::Postcondition(p) => (
                json!({
                    "kind": "postcondition",
                    "property": p.name,
                    "location": p.location,
                    "result": match p.failure { PostFailure::False => "false", PostFailure::Error(_) => "error" },
                    "message": match &p.failure { PostFailure::False => None, PostFailure::Error(m) => Some(m) },
                }),
                Value::Null,
            ),
            Verdict::Error(e) => {
                let (kind, invariant) = match e {
                    EvalError::Assumption(_) => ("assumption", None),
                    EvalError::Invariant(n) => ("evaluation", Some(n.clone())),
                    EvalError::EncodingOverflow(OverflowSite::Invariant(n)) => {
                        ("encoding_overflow", Some(n.clone()))
                    }
                    EvalError::EncodingOverflow(OverflowSite::Next { .. }) => {
                        ("encoding_overflow", None)
                    }
                };
                let mut error = json!({ "kind": kind, "invariant": invariant, "message": describe(verdict), "hint": eval_hint(e) });
                if let EvalError::EncodingOverflow(OverflowSite::Next { action }) = e {
                    error["action"] = json!(action);
                }
                (Value::Null, error)
            }
            Verdict::Stopped(s) => (
                Value::Null,
                json!({ "kind": s.kind, "message": s.message, "hint": s.hint }),
            ),
            Verdict::Violations { .. } => unreachable!("replaced by its primary failure"),
        };
        let stats = self
            .verdict
            .stats()
            .and_then(|s| serde_json::to_value(s).ok())
            .unwrap_or(Value::Null);
        let path = |p: &Option<PathBuf>| p.as_ref().map(|p| p.display().to_string());
        let mut out = json!({
            "tool": "warpspec",
            "version": env!("CARGO_PKG_VERSION"),
            "result": self.verdict.label(),
            "exit_code": self.verdict.exit_code(),
            "mode": self.draft.mode.name(),
            "spec": path(&self.draft.spec).or_else(|| path(&self.draft.spec_arg)),
            "cfg": path(&self.draft.cfg),
            "backend": self.draft.backend,
            "cpu_backend": self.draft.cpu_backend.map(crate::cpu_backend::CpuBackend::name),
            "threads": self.draft.threads,
            "device": self.draft.device,
            "stats": stats,
            "simulation": self.draft.simulation.as_ref().map(Simulation::to_json),
            "violation": violation,
            "trace": self.draft.trace,
            "lasso_trace": self.draft.lasso_trace,
            "error": error,
            "notes": self.draft.notes,
            "prints": self.draft.prints,
            "gpu_ineligible": self.draft.gpu_ineligible,
            "unchecked_assumptions": self.draft.unchecked_assumptions,
            "model": self.draft.model_summary,
            "cache": self.draft.cache.as_ref().map(|c| json!({ "key": c.key, "inputs_hit": c.inputs_hit, "hit": c.hit, "dir": c.dir.as_ref().map(|d| d.display().to_string()) })),
            "timings": {
                "generate_s": self.draft.timings.generate_s,
                "build_s": self.draft.timings.build_s,
                "run_s": self.draft.timings.run_s,
                "search_s": self.draft.timings.search_s,
                "total_s": self.draft.timings.total_s,
            },
            "checkpoint": self.draft.runner.as_ref().and_then(|r| r.get("checkpoint")).cloned(),
            "runner_log": self.draft.runner_log,
            "runner": self.draft.runner,
        });
        if let Some(a) = &self.draft.alias {
            out["alias"] = a.to_json();
        }
        if let Some(p) = &self.draft.postcondition {
            out["postconditions"] = p.to_json();
        }
        if self.draft.continue_search {
            out["violations"] = match &self.verdict {
                Verdict::Violations { found, .. } => found
                    .all()
                    .iter()
                    .map(found_json)
                    .collect::<Vec<_>>()
                    .into(),
                Verdict::Passed(_) => json!([]),
                _ => Value::Null,
            };
        }
        // present only when asked for, so the default report keeps its shape
        let d = &self.draft.diagnostics;
        if let Some(c) = &d.coverage {
            out["coverage"] = json!(c.actions);
            out["coverage_constraint_pruned"] = json!(c.constraint_pruned);
        }
        if let Some(dump) = &d.dump_dot {
            out["dump_dot"] = json!(dump);
        }
        out
    }

    /// What the POSTCONDITIONs printed, then the one that failed or went unchecked
    fn print_postconditions(&self) {
        if let Some(p) = &self.draft.postcondition {
            // a stop already names the POSTCONDITION it could not evaluate
            let lines = match self.verdict {
                Verdict::Stopped(_) => Vec::new(),
                _ => p.lines(),
            };
            for line in p.printed.iter().chain(&lines) {
                println!("{line}");
            }
        }
    }

    pub fn print_human(&self) {
        let name = |p: &Option<PathBuf>| {
            p.as_ref()
                .and_then(|p| p.file_name())
                .map(|f| f.to_string_lossy().into_owned())
        };
        if let (Some(spec), Some(cfg), Some(backend)) = (
            name(&self.draft.spec),
            name(&self.draft.cfg),
            self.draft.backend,
        ) {
            let with = self
                .draft
                .cpu_backend
                .map(|b| format!(" with the {b}"))
                .unwrap_or_default();
            let on = match (backend, self.draft.threads, &self.draft.device) {
                (_, _, Some(dev)) => format!("on {dev}"),
                (_, Some(1), None) => format!("on the CPU (1 thread){with}"),
                (_, Some(t), None) => format!("on the CPU ({t} threads){with}"),
                _ => format!("on the CPU{with}"),
            };
            let verb = match self.draft.mode {
                Mode::Simulate => "simulating",
                Mode::Exhaustive | Mode::Dfid => "checking",
            };
            println!(
                "warpspec {}: {verb} {spec} with {cfg} {on}",
                env!("CARGO_PKG_VERSION")
            );
        }
        // TLC prints these as it evaluates the ASSUMEs and constants, before its search
        for line in &self.draft.prints {
            println!("{line}");
        }
        for line in &self.draft.runner_log {
            println!("{line}");
        }
        if let Some(a) = &self.draft.alias {
            if let Some(e) = &a.error {
                println!("Error: {e}.");
            }
            for w in &a.warnings {
                println!("Warning: {w}.");
            }
        }

        // TLC evaluates the POSTCONDITIONs before it says a run found no error, and after it
        // printed the error it found
        let post_first = matches!(
            self.verdict,
            Verdict::Passed(_) | Verdict::Simulated | Verdict::Postcondition(_)
        );
        if post_first {
            self.print_postconditions();
        }
        match &self.verdict {
            Verdict::Postcondition(p) => {
                if let Some(s) = &p.stats {
                    print_totals(s);
                }
                for a in &self.draft.unchecked_assumptions {
                    println!(
                        "Warning: {a}. TLC evaluates every ASSUME first, so this result holds only if it is TRUE."
                    );
                }
            }
            Verdict::Passed(s) => {
                print_stats(s);
                for a in &self.draft.unchecked_assumptions {
                    println!(
                        "Warning: {a}. TLC evaluates every ASSUME first, so this result holds only if it is TRUE."
                    );
                }
            }
            Verdict::Paused { stats, checkpoint } => {
                println!("{}", describe(&self.verdict));
                println!(
                    "{} states generated, {} distinct states found so far, to depth {}.",
                    stats.generated, stats.distinct, stats.depth
                );
                println!("Resume with: --recover {checkpoint}");
            }
            Verdict::Simulated => {
                if let Some(sim) = &self.draft.simulation {
                    print_simulation(sim);
                }
                for a in &self.draft.unchecked_assumptions {
                    println!(
                        "Warning: {a}. TLC evaluates every ASSUME first, so this result holds only if it is TRUE."
                    );
                }
            }
            Verdict::Stopped(s) => {
                println!("warpspec: {}", describe(&self.verdict));
                if let Some(h) = &s.hint {
                    println!("hint: {h}");
                }
            }
            Verdict::Error(e) => {
                // the runner keeps only a trace that leads to this error, under its own heading
                match &self.draft.trace_text {
                    Some(t) => println!("{t}"),
                    None => println!("{}", describe(&self.verdict)),
                }
                if let Some(h) = eval_hint(e) {
                    println!("hint: {h}");
                }
            }
            Verdict::Violations { found, stats } => {
                for f in found.all() {
                    match &f.trace_text {
                        Some(t) => println!("{t}\n"),
                        None => println!("{}", describe(&f.failure.verdict())),
                    }
                    if let Some(e) = &f.trace_error {
                        println!("No counterexample trace: {e}");
                    }
                }
                // a state can fail in more than one way, so the kinds' states are not summed
                println!(
                    "Model checking completed. Found {} kind{} of error:",
                    found.all().len(),
                    plural(found.all().len() as u64)
                );
                for f in found.all() {
                    println!("  {}", found_line(f));
                }
                if found
                    .all()
                    .iter()
                    .any(|f| f.failure == Failure::EncodingOverflow(None))
                {
                    println!(
                        "The search skipped the successors it could not build, so these totals cover only the states it reached."
                    );
                }
                print_totals(stats);
            }
            Verdict::Violated { .. }
            | Verdict::Deadlock
            | Verdict::PropertyViolated { .. }
            | Verdict::LivenessViolated { .. } => {
                if let Some(t) = &self.draft.trace_text {
                    println!("{t}");
                } else {
                    println!("{}", describe(&self.verdict));
                }
            }
            v => println!("{}", describe(v)),
        }
        if !post_first {
            self.print_postconditions();
        }

        if let Some(sim) = &self.draft.simulation {
            print_seed(sim);
        }

        print_diagnostics(&self.draft.diagnostics);
        let t = &self.draft.timings;
        if let Some(c) = &self.draft.cache {
            let compile = if c.hit {
                "compile cached".to_string()
            } else {
                format!("compile {}", secs(t.build_s))
            };
            let generate = if c.inputs_hit {
                "generate cached".to_string()
            } else {
                format!("generate {}", secs(t.generate_s))
            };
            println!(
                "Times: {generate}, {compile}, run {}, total {}.",
                secs(t.run_s),
                secs(t.total_s)
            );
        }
    }
}

fn print_stats(s: &Stats) {
    match &s.dfid {
        None => {
            println!("Model checking completed. No error has been found.");
            print_totals(s);
        }
        // TLC's -dfid summary has no queue; a search the bound cut short says so
        Some(b) if b.complete => {
            println!("Model checking completed. No error has been found.");
            println!(
                "{} states generated, {} distinct states found.",
                s.generated, s.distinct
            );
            println!(
                "The depth of the complete state graph search is {}.",
                s.depth
            );
            print_search_time(s);
        }
        Some(b) => {
            // a state at the bound is found but not expanded, so its deadlock goes unseen
            let deadlock = match b.deadlock {
                true => format!(" (a deadlock only in their first {})", b.max_depth - 1),
                false => String::new(),
            };
            println!(
                "No error has been found in behaviors of up to {} states{deadlock}; deeper states were not explored.",
                b.max_depth
            );
            println!(
                "{} states generated, {} distinct states found.",
                s.generated, s.distinct
            );
            print_search_time(s);
        }
    }
}

/// TLC's closing totals for a search that ran to the end
fn print_totals(s: &Stats) {
    println!(
        "{} states generated, {} distinct states found, 0 states left on queue.",
        s.generated, s.distinct
    );
    println!(
        "The depth of the complete state graph search is {}.",
        s.depth
    );
    print_search_time(s);
}

/// How long the search took and how fast it went
fn print_search_time(s: &Stats) {
    println!(
        "Search took {} ({} states/s, {} distinct states/s).",
        secs(s.search.seconds),
        rate(s.search.generated_per_s),
        rate(s.search.distinct_per_s)
    );
}

fn plural(n: u64) -> &'static str {
    if n == 1 { "" } else { "s" }
}

/// One failure of a `--continue` search, how often and how deep it first occurred
fn found_line(f: &Found) -> String {
    let n = f.states;
    let what = match &f.failure {
        Failure::Invariant(name) => format!("Invariant {name} is violated in"),
        Failure::Evaluation(name) => format!("Evaluating invariant {name} failed in"),
        Failure::EncodingOverflow(Some(name)) => {
            format!("Encoding overflow while evaluating invariant {name} in")
        }
        Failure::EncodingOverflow(None) => {
            "A successor overflows the state encoding, or an action fails to evaluate, in"
                .to_string()
        }
        Failure::Deadlock => "Deadlock reached in".to_string(),
    };
    format!(
        "{what} {n} state{}; the shortest trace has {} state{}.",
        plural(n),
        f.depth,
        plural(f.depth)
    )
}

/// One failure of a `--continue` search in the JSON report
fn found_json(f: &Found) -> Value {
    json!({
        "kind": f.failure.kind(),
        "name": f.failure.name(),
        "states": f.states,
        "depth": f.depth,
        "trace": f.trace,
        "trace_error": f.trace_error,
    })
}

fn print_simulation(sim: &Simulation) {
    let p = &sim.plan;
    println!(
        "Simulation completed. No error has been found in {} behaviors of up to {} steps.",
        p.traces, p.depth
    );
    if let Some(r) = &sim.run {
        println!(
            "{} states generated; a behavior took {:.1} steps on average, the longest {}.",
            r.states_generated, r.mean_depth, r.max_depth_reached
        );
        println!(
            "Simulation took {} ({} states/s).",
            secs(r.seconds),
            rate(r.states_per_s)
        );
    }
}

/// The seed a simulation ran with and how to repeat it, once the runner walked its behaviors
fn print_seed(sim: &Simulation) {
    let seed = sim.plan.seed;
    let Some(run) = &sim.run else { return };
    match run.failing_trace {
        Some(i) => println!(
            "The simulation with seed {seed} found this in behavior {i} (counting from 0), after {} behaviors passed and {} states were generated; rerun with --seed {seed} to reproduce it.",
            run.traces_completed, run.states_generated
        ),
        None => println!(
            "Simulation seed: {seed} (rerun with --seed {seed} to repeat these behaviors)."
        ),
    }
}

/// The coverage table as TLC prints it, `<Action>: distinct:generated`, with actions that
/// generated no state flagged, and where the state graph went
fn print_diagnostics(d: &Diagnostics) {
    if let Some(c) = &d.coverage {
        // a pruned successor is in no action's count, so an action at 0 may have fired
        let (flag, none) = if c.constraint_pruned == 0 {
            ("never generated a state", "generated no states")
        } else {
            (
                "generated no state the CONSTRAINT kept",
                "generated no states the CONSTRAINT kept",
            )
        };
        println!("Coverage (distinct states found:states generated, per action):");
        for a in &c.actions {
            if a.generated == 0 {
                println!(
                    "  <{}>: {}:{}  <- {flag}",
                    a.action, a.distinct, a.generated
                );
            } else {
                println!("  <{}>: {}:{}", a.action, a.distinct, a.generated);
            }
        }
        let zero: Vec<&str> = c
            .actions
            .iter()
            .filter(|a| a.generated == 0)
            .map(|a| a.action.as_str())
            .collect();
        if !zero.is_empty() {
            println!(
                "Warning: {} {none} (zero coverage): {}.",
                if zero.len() == 1 {
                    "1 action"
                } else {
                    "these actions"
                },
                zero.join(", ")
            );
        }
        if c.constraint_pruned > 0 {
            println!(
                "{} generated successors the CONSTRAINT pruned are not in any action's count (TLC counts them under the action that generated them).",
                c.constraint_pruned
            );
        }
    }
    if let Some(dump) = &d.dump_dot {
        println!(
            "Wrote the state graph ({} states, {} transitions) to {}.",
            dump.nodes,
            dump.edges,
            dump.path.display()
        );
    }
}

/// One line naming what happened, in TLC's words where TLC has them
pub fn describe(v: &Verdict) -> String {
    match v {
        Verdict::Passed(_) => "No error has been found.".to_string(),
        Verdict::Simulated => "No error has been found in the simulated behaviors.".to_string(),
        Verdict::Built => "Compiled the model; no search ran (--build-only).".to_string(),
        Verdict::Paused { checkpoint, .. } => {
            format!("Paused: the search is saved in the checkpoint at {checkpoint}.")
        }
        Verdict::Violated { property } => format!("Error: Invariant {property} is violated."),
        Verdict::PropertyViolated { kind, property, .. } => {
            format!("Error: Property {property} ({kind}) is violated.")
        }
        Verdict::LivenessViolated {
            property, lasso, ..
        } => match lasso {
            Some(l) => format!(
                "Error: Temporal property {property} is violated (lasso: stem {}, cycle {}).",
                l.stem, l.cycle
            ),
            None => format!("Error: Temporal property {property} is violated."),
        },
        Verdict::Postcondition(p) => {
            crate::postcondition::failure_line(&p.name, p.location.as_deref(), &p.failure)
        }
        Verdict::Deadlock => "Error: Deadlock reached.".to_string(),
        Verdict::Error(EvalError::Assumption(m)) => format!("Error: {m}."),
        Verdict::Error(EvalError::Invariant(n)) => format!("Error: Evaluating invariant {n} failed."),
        Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Invariant(n))) => format!("Error: Encoding overflow while evaluating invariant {n}."),
        Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { action: None })) => "Error: Encoding overflow: a successor holds a value outside the state encoding, or evaluating an action failed.".to_string(),
        Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { action: Some(a) })) => format!("Error: Encoding overflow computing a successor with action {a}: a value fell outside the state encoding, or evaluating the action failed."),
        Verdict::Stopped(s) => format!("{}: {}", serde_json::to_value(s.kind).ok().and_then(|k| k.as_str().map(str::to_string)).unwrap_or_default().replace('_', " "), s.message),
        Verdict::Violations { found, .. } => describe(&found.primary().failure.verdict()),
    }
}

fn eval_hint(e: &EvalError) -> Option<&'static str> {
    match e {
        EvalError::EncodingOverflow(_) => Some(
            "if TLC accepts the spec, an integer outgrew its inferred range: bound it in TypeOK or rerun with a larger --int-bits",
        ),
        EvalError::Invariant(_) => Some(
            "TLC reports an error evaluating this invariant too, such as a failed Assert or a function applied outside its domain",
        ),
        EvalError::Assumption(_) => None,
    }
}

fn secs(s: f64) -> String {
    if s < 10.0 {
        format!("{s:.2} s")
    } else {
        format!("{s:.1} s")
    }
}

fn rate(r: f64) -> String {
    match r {
        r if r >= 1e9 => format!("{:.2}G", r / 1e9),
        r if r >= 1e6 => format!("{:.1}M", r / 1e6),
        r if r >= 1e3 => format!("{:.1}K", r / 1e3),
        r => format!("{r:.0}"),
    }
}
