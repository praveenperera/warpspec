//! `cargo xtask verify traces`: compares the counterexample `warpspec check` prints with
//! TLC's for each cfg whose single-worker TLC log prints one, from a compiled CPU engine or
//! from Metal, which reconstructs the trace on the GPU

mod value;

pub(crate) use value::Printed;
pub use value::canon_tla;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, ensure};
use regex::Regex;
use serde_json::Value;

use crate::util::{self, Captured, Catalog, Waited, capture, say};
use crate::verify::checked::{Answer, Checked, EvaluationFailure, check_command};
use crate::verify::conformance::Engine;
use crate::verify::trace_validate::oracle::bare_identifiers;

/// The header of `results/gen/trace-check.tsv`
pub const TRACE_HEADER: &str = "cfg\ttlc states\tour states\tnote\tverdict";

/// The fixtures' TLC logs, by cfg; corpus cfgs find theirs by slug in `results/tlc/examples/`
const FIXTURE_LOGS: &[(&str, &str)] = &[
    ("TraceDeadlock", "trace_deadlock"),
    ("TraceRich", "trace_rich"),
    ("TraceActionNames", "trace_action_names"),
    ("InvBoundLt", "inv_bound_lt"),
    ("InvBoundLe", "inv_bound_le"),
    ("InvBoundIn", "inv_bound_in"),
    ("InvBoundNat", "inv_bound_nat"),
    ("InvBoundInit", "inv_bound_init"),
    ("InvBoundCon", "inv_bound_con"),
    ("InvBoundConViol", "inv_bound_con_viol"),
    ("InvBoundSeen", "inv_bound_seen"),
    ("TraceValues", "trace_values"),
    ("ParamStateTrace", "param_state_trace"),
    ("VariantMsgsTrace", "variant_msgs_trace"),
    ("MapZSeqTrace", "map_zseq_trace"),
    ("MapBound", "map_bound"),
    ("MapMixedTrace", "map_mixed_trace"),
    ("TracePruned", "trace_pruned"),
    ("PrunedVariant", "pruned_variant"),
    ("ChooseNoneInv", "choose_none_inv"),
    ("ChooseNoneTuple", "choose_none_tuple"),
    ("ViewViolation", "view_violation"),
    ("SparseSetTrace", "sparse_set_trace"),
    ("SparseCompTrace", "sparse_comp_trace"),
    ("RuntimeFcnTrace", "runtime_fcn_trace"),
    ("SparseNestedTrace", "sparse_nested_trace"),
    ("IntBelowInitInv", "int_below_init_inv"),
    ("MixedEnumBoolEq", "mixed_enum_bool_eq"),
    ("GuardedEnumCounter", "guarded_enum_counter"),
];

/// What must find each counterexample
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checker {
    Cpu(Engine),
    Metal,
}

/// Options for `cargo xtask verify traces`
#[derive(Clone, Debug)]
pub struct TraceOpts {
    /// Check these cfg paths instead of every cfg with a counterexample log (`TRACE_CFGS`)
    pub cfgs: Option<Vec<String>>,
    /// The output file (default `results/gen/trace-check.tsv`, `TRACE_TSV`)
    pub tsv: PathBuf,
    /// Per-model timeout
    pub timeout: Duration,
    /// The `warpspec` binary
    pub warpspec: PathBuf,
    pub checker: Checker,
}

/// One state in a parsed TLC counterexample trace
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlcState {
    pub action: String,
    pub vars: BTreeMap<String, String>,
}

fn log_of(root: &Path, cfg: &str) -> PathBuf {
    if let Some(stem) = cfg
        .strip_prefix("specs/regress/")
        .and_then(|s| s.strip_suffix(".cfg"))
        && let Some((_, log)) = FIXTURE_LOGS.iter().find(|(name, _)| *name == stem)
    {
        return root.join(format!("results/tlc/regress/{log}-w1.log"));
    }

    root.join(format!("results/tlc/examples/{}-w1.log", util::slug(cfg)))
}

static SAFETY_TRACE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"Error: (?:Invariant (\S+) is violated|Evaluating invariant (\S+) failed|Deadlock reached)",
    )
    .expect("static regex")
});

/// The safety failure a counterexample ends at
#[derive(Clone, Debug, PartialEq, Eq)]
enum Violation {
    Invariant(String),
    /// Evaluating the invariant raised an error
    EvalError(String),
    Deadlock,
}

impl std::fmt::Display for Violation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invariant(name) => write!(f, "invariant {name}"),
            Self::EvalError(name) => write!(f, "error evaluating invariant {name}"),
            Self::Deadlock => f.write_str("deadlock"),
        }
    }
}

fn parse_tlc_violation(text: &str) -> Option<Violation> {
    let caps = SAFETY_TRACE.captures(text)?;
    if let Some(name) = caps.get(1) {
        return Some(Violation::Invariant(name.as_str().to_string()));
    }
    if let Some(name) = caps.get(2) {
        // TLC ends the sentence with a period the name does not include
        return Some(Violation::EvalError(
            name.as_str().trim_end_matches('.').to_string(),
        ));
    }
    Some(Violation::Deadlock)
}

/// The counterexample `warpspec check` printed for `cfg`, or why there is none to compare
fn run_check(
    catalog: &Catalog,
    opts: &TraceOpts,
    cfg: &str,
) -> Result<Result<(Violation, Vec<Value>), String>> {
    let model = match catalog.get(cfg) {
        Ok(m) => m,
        Err(e) => return Ok(Err(e.to_string())),
    };
    let mut cmd = check_command(&opts.warpspec);
    // TLC's counterexamples here are safety ones, which a cfg's liveness PROPERTIES leave as
    // they are, and Metal checks safety only
    cmd.arg(&model.spec)
        .arg(&model.cfg)
        .args(["--skip-liveness", "--json"]);
    match opts.checker {
        Checker::Cpu(engine) => {
            cmd.args(["--cpu", "--threads", "4", "--cpu-backend", engine.label()]);
        }
        Checker::Metal => {
            cmd.arg("--gpu");
        }
    }
    let out = match capture(&mut cmd, Some(opts.timeout))? {
        Waited::Done(out) => out,
        Waited::TimedOut => return Ok(Err(format!("over {} s", opts.timeout.as_secs()))),
    };
    Ok(counterexample(opts.checker, &out).map_err(|e| e.to_string()))
}

/// The safety failure and trace in a finished check's report, which `checker` must have given
fn counterexample(checker: Checker, out: &Captured) -> Result<(Violation, Vec<Value>)> {
    let checked = Checked::of(out)?;
    let report: Value = serde_json::from_str(out.stdout.trim())?;
    match checker {
        Checker::Cpu(engine) => checked.answered_by(engine)?,
        Checker::Metal => ensure!(
            report["backend"] == "metal",
            "not checked on Metal: {} {}",
            checked.answer,
            report["notes"]
        ),
    }
    let violation = match checked.answer {
        Answer::Invariant(name) => Violation::Invariant(name),
        Answer::Deadlock => Violation::Deadlock,
        Answer::Evaluation(EvaluationFailure {
            subject: Some(name),
            ..
        }) => Violation::EvalError(name),
        other @ (Answer::Success(_)
        | Answer::Property(..)
        | Answer::Evaluation(_)
        | Answer::Stopped { .. }) => bail!("no safety failure: {other}"),
    };
    let Some(trace) = report["trace"].as_array() else {
        bail!("no trace: {}", report["notes"]);
    };
    Ok((violation, trace.clone()))
}

fn has_safety_trace(root: &Path, cfg: &str) -> bool {
    let log = log_of(root, cfg);
    let Ok(bytes) = fs::read(&log) else {
        return false;
    };
    let text = String::from_utf8_lossy(&bytes);
    parse_tlc_violation(&text).is_some()
}

/// The operator an action header names: TLC 1.8 and later print a split action with its
/// constant arguments (`Send(p1,0)`), TLC 1.7 and warpspec the bare operator (`Send`)
fn bare_action(header: &str) -> String {
    header
        .split_once('(')
        .map_or(header, |(op, _)| op)
        .to_string()
}

/// Parses the states of the counterexample a TLC log prints
pub fn parse_tlc_trace(text: &str) -> Vec<TlcState> {
    let mut states: Vec<TlcState> = Vec::new();
    let mut last: Option<String> = None;
    let mut on = false;
    for line in text.lines() {
        // a deadlock can be followed by a second, unrelated temporal counterexample
        if on && line.starts_with("Error: ") {
            break;
        }
        if line.starts_with("Error: The behavior up to this point is:")
            || line.starts_with("Error: The following behavior constitutes a counter-example:")
        {
            on = true;
            continue;
        }
        // an initial state that violates an invariant is printed alone, with no State header
        if line == "While working on the initial state:"
            || ((line.starts_with("Error: Invariant ") || line.starts_with("Error: Property "))
                && line.ends_with(" is violated by the initial state:"))
        {
            on = true;
            states.push(TlcState {
                action: "Initial predicate".into(),
                vars: BTreeMap::new(),
            });
            continue;
        }
        if !on {
            continue;
        }
        if line.split_once(' ').is_some_and(|(n, rest)| {
            n.parse::<u64>().is_ok() && rest.starts_with("states generated,")
        }) || line.starts_with("Progress(")
            || line.starts_with("The depth of the complete state graph")
            || line.starts_with("Checking temporal properties")
            || line.starts_with("Finished")
            || line.starts_with("Model checking completed.")
        {
            break;
        }
        if let Some(after_colon) = state_header_body(line) {
            let action = if after_colon.is_empty() {
                // DFID prints the state number without an action
                String::new()
            } else if let Some((_, after)) = after_colon.split_once('<') {
                let inner = after.trim_end_matches('>');
                bare_action(inner.split(" line ").next().unwrap_or(inner))
            } else {
                continue;
            };
            states.push(TlcState {
                action,
                vars: BTreeMap::new(),
            });
            last = None;
        } else if line.trim().is_empty() {
            last = None;
        } else if let Some((name, value)) = line
            .strip_prefix("/\\ ")
            .unwrap_or(line)
            .split_once(" = ")
            .filter(|_| line.starts_with("/\\ ") || last.is_none())
        {
            if let Some(st) = states.last_mut() {
                st.vars.insert(name.to_string(), value.to_string());
                last = Some(name.to_string());
            }
        } else if line.starts_with(char::is_whitespace)
            && let (Some(st), Some(var)) = (states.last_mut(), &last)
        {
            // TLC wraps a long value onto more lines
            if let Some(val) = st.vars.get_mut(var) {
                val.push(' ');
                val.push_str(line.trim());
            }
        }
    }
    states
}

/// Returns the text after `State <n>: ` when `line` is a TLC trace state header, so a
/// TLA+ variable named `State` (such as `State = <<"INIT", "INIT">>`) is not mistaken for one
fn state_header_body(line: &str) -> Option<&str> {
    let rest = line.strip_prefix("State ")?;
    let (num, body) = rest.split_once(':')?;
    (!num.is_empty() && num.bytes().all(|b| b.is_ascii_digit())).then_some(body.trim_start())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StateMatch {
    /// The two share no variable, as where only one of them printed an ALIAS's fields
    Alias,
    /// Every shared variable matches canonically on every step
    Exact,
    /// At least one shared variable differs
    Differ,
}

fn compare_states(steps: &[Value], tlc: &[TlcState]) -> StateMatch {
    // under an ALIAS TLC prints the alias's fields, so only the names both print compare
    let mut shared = 0usize;
    let mut all_same = true;
    for (step, tlc_step) in steps.iter().zip(tlc) {
        if let Some(tla) = step.get("tla").and_then(Value::as_object) {
            for (var, expected) in &tlc_step.vars {
                if let Some(got) = tla.get(var).and_then(Value::as_str) {
                    shared += 1;
                    if canon_tla(got) != canon_tla(expected) {
                        all_same = false;
                    }
                }
            }
        }
    }
    if shared == 0 {
        StateMatch::Alias
    } else if all_same {
        StateMatch::Exact
    } else {
        StateMatch::Differ
    }
}

/// A step's variables as TLA+ text: under an ALIAS, `tla` holds the ALIAS's fields and
/// `unaliased` the state's own
fn state_tla(step: &Value) -> Option<&serde_json::Map<String, Value>> {
    step.get("unaliased")
        .and_then(|u| u.get("tla"))
        .or_else(|| step.get("tla"))
        .and_then(Value::as_object)
}

/// Extracts bare TLA+ identifiers from printed state values that are model values (excluding
/// string literals, booleans and record field names before `|->`)
fn model_values_in(steps: &[Value]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for step in steps {
        let Some(tla) = state_tla(step) else {
            continue;
        };
        for val in tla.values().filter_map(Value::as_str) {
            bare_identifiers(val, &mut out);
        }
    }
    out
}

/// Checks an alternate shortest invariant trace by asking TLC to replay the exact printed
/// TLA+ states under `CONSTRAINT`/`ACTION_CONSTRAINT` on the original spec and cfg
fn verify_alternate_with_tlc(
    root: &Path,
    cfg: &str,
    steps: &[Value],
    expected: &Violation,
    timeout: Duration,
) -> std::result::Result<(), String> {
    if !matches!(expected, Violation::Invariant(_)) {
        return Err("alternate path verification supports invariants only".into());
    }
    let jar = root.join("tools/tla2tools.jar");
    if !jar.is_file() {
        return Err("tools/tla2tools.jar missing".into());
    }
    let catalog = Catalog::load(root).map_err(|e| format!("catalog: {e}"))?;
    let model = catalog.get(cfg).map_err(|e| format!("model lookup: {e}"))?;
    let spec_dir = model
        .spec
        .parent()
        .ok_or_else(|| "spec has no parent dir".to_string())?;
    let module = model
        .spec
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| "spec name is not utf-8".to_string())?;

    let mut cfg_src = fs::read_to_string(&model.cfg).map_err(|e| format!("reading cfg: {e}"))?;
    // declare any model values appearing in the printed trace that are not already constants in cfg
    let mvs: Vec<String> = model_values_in(steps)
        .into_iter()
        .filter(|mv| {
            !cfg_src.lines().any(|l| {
                let t = l.trim_start();
                t.strip_prefix(mv.as_str())
                    .is_some_and(|rest| rest.trim_start().starts_with(['=', '<']))
            })
        })
        .collect();

    let mut tla_src = format!("---- MODULE _TC ----\nEXTENDS {module}\n");
    if !mvs.is_empty() {
        tla_src.push_str(&format!("CONSTANTS {}\n", mvs.join(", ")));
    }
    for (idx, step) in steps.iter().enumerate() {
        let Some(tla) = state_tla(step) else {
            return Err(format!("state {} missing tla map", idx + 1));
        };
        if tla.is_empty() {
            return Err(format!("state {} has empty tla map", idx + 1));
        }
        let mut conj = Vec::with_capacity(tla.len());
        for (var, val) in tla {
            let Some(expr) = val.as_str() else {
                return Err(format!("state {} var {var} is not a string", idx + 1));
            };
            conj.push(format!("({var} = ({expr}))"));
        }
        tla_src.push_str(&format!("_TC_S{} == {}\n", idx + 1, conj.join(" /\\ ")));
    }
    let state_disj: Vec<String> = (1..=steps.len()).map(|i| format!("_TC_S{i}")).collect();
    tla_src.push_str(&format!("_TC_State == {}\n", state_disj.join(" \\/ ")));
    if steps.len() > 1 {
        let step_disj: Vec<String> = (1..steps.len())
            .map(|i| format!("(_TC_S{i} /\\ (_TC_S{})')", i + 1))
            .collect();
        tla_src.push_str(&format!("_TC_Step == {}\n", step_disj.join(" \\/ ")));
    }
    tla_src.push_str("====\n");

    if !cfg_src.ends_with('\n') {
        cfg_src.push('\n');
    }
    if !mvs.is_empty() {
        cfg_src.push_str("CONSTANTS\n");
        for mv in &mvs {
            cfg_src.push_str(&format!("  {mv} = {mv}\n"));
        }
    }
    cfg_src.push_str("CONSTRAINT _TC_State\n");
    if steps.len() > 1 {
        cfg_src.push_str("ACTION_CONSTRAINT _TC_Step\n");
    }

    let tmp = std::env::temp_dir().join(format!(
        "warpspec-trace-check-{}-{}",
        std::process::id(),
        util::slug(cfg)
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).map_err(|e| format!("creating temp dir: {e}"))?;
    let res = (|| -> std::result::Result<(), String> {
        let tla_path = tmp.join("_TC.tla");
        let cfg_path = tmp.join("_TC.cfg");
        let meta = tmp.join("meta");
        fs::write(&tla_path, &tla_src).map_err(|e| format!("writing _TC.tla: {e}"))?;
        fs::write(&cfg_path, &cfg_src).map_err(|e| format!("writing _TC.cfg: {e}"))?;

        let mut cp = vec![jar.to_path_buf()];
        for extra in ["tools/CommunityModules-deps.jar", "tools/tlapm-lib"] {
            let p = root.join(extra);
            if p.exists() {
                cp.push(p);
            }
        }
        // the platform's separator, `;` on Windows
        let cp = std::env::join_paths(cp).map_err(|e| format!("joining the classpath: {e}"))?;
        let mut cmd = Command::new("java");
        cmd.arg(format!("-DTLA-Library={}", spec_dir.display()))
            .args([
                "-XX:+UseParallelGC".as_ref(),
                "-Xmx2g".as_ref(),
                "-cp".as_ref(),
                cp.as_os_str(),
            ])
            // warnings stay on: -nowarning also switches TLC's successor walk once every
            // variable is assigned, away from the default warpspec matches
            .args(["tlc2.TLC", "-workers", "1", "-cleanup"])
            .arg("-metadir")
            .arg(&meta)
            .arg("-config")
            .arg(&cfg_path)
            .arg(&tla_path)
            .current_dir(&tmp);
        let c = match capture(&mut cmd, Some(timeout)).map_err(|e| format!("spawning java: {e}"))? {
            Waited::Done(c) => c,
            Waited::TimedOut => {
                return Err(format!(
                    "TLC replay timed out after {} s",
                    timeout.as_secs()
                ));
            }
        };
        let combined = c.both();
        let got_viol = parse_tlc_violation(&combined)
            .ok_or_else(|| "TLC replay did not reproduce a safety violation".to_string())?;
        if &got_viol != expected {
            return Err(format!("TLC replay hit {got_viol}, expected {expected}"));
        }
        let replayed = parse_tlc_trace(&combined);
        if replayed.len() != steps.len() {
            return Err(format!(
                "TLC replay length {} differs from {}",
                replayed.len(),
                steps.len()
            ));
        }
        for (k, (step, r)) in steps.iter().zip(&replayed).enumerate() {
            let action = step.get("action").and_then(Value::as_str).unwrap_or("");
            if action != r.action {
                return Err(format!(
                    "TLC replay state {}: action {action} vs {}",
                    k + 1,
                    r.action
                ));
            }
        }
        if compare_states(steps, &replayed) != StateMatch::Exact {
            return Err("TLC replay states did not match printed values".into());
        }
        Ok(())
    })();
    let _ = fs::remove_dir_all(&tmp);
    res
}

fn check_one(root: &Path, catalog: &Catalog, cfg: &str, opts: &TraceOpts) -> Result<String> {
    let timeout = opts.timeout;
    let log = log_of(root, cfg);
    let raw = fs::read(&log).wrap_err_with(|| format!("reading TLC log {}", log.display()))?;
    let log_text = String::from_utf8_lossy(&raw);
    let tlc_viol = parse_tlc_violation(&log_text);
    let tlc = parse_tlc_trace(&log_text);
    let (got, steps) = match run_check(catalog, opts, cfg)? {
        Ok(found) => found,
        Err(why) => {
            let why = why.replace(['\t', '\n'], " ");
            return Ok(format!("{cfg}\t{}\t-\t{why}\tFAIL", tlc.len()));
        }
    };
    if let Some(expected) = tlc_viol.as_ref().filter(|expected| **expected != got) {
        return Ok(format!(
            "{cfg}\t{}\t-\tviolation {got} where TLC has {expected}\tFAIL",
            tlc.len()
        ));
    }
    let steps = steps.as_slice();
    if steps.len() != tlc.len() {
        return Ok(format!(
            "{cfg}\t{}\t{}\tlength differs\tFAIL",
            tlc.len(),
            steps.len()
        ));
    }
    for (k, (step, tlc_step)) in steps.iter().zip(&tlc).enumerate() {
        let action = step.get("action").and_then(Value::as_str).unwrap_or("");
        if action != tlc_step.action {
            return Ok(format!(
                "{cfg}\t{}\t{}\tstate {}: action {action} where TLC has {}\tFAIL",
                tlc.len(),
                steps.len(),
                k + 1,
                tlc_step.action
            ));
        }
    }
    match compare_states(steps, &tlc) {
        StateMatch::Alias => Ok(format!(
            "{cfg}\t{}\t{}\tTLC prints an ALIAS; length and actions agree\tPASS",
            tlc.len(),
            steps.len()
        )),
        StateMatch::Exact => Ok(format!(
            "{cfg}\t{}\t{}\tsame states\tPASS",
            tlc.len(),
            steps.len()
        )),
        StateMatch::Differ => match tlc_viol
            .as_ref()
            .ok_or_else(|| "no TLC violation".to_string())
            .and_then(|v| verify_alternate_with_tlc(root, cfg, steps, v, timeout))
        {
            Ok(()) => Ok(format!(
                "{cfg}\t{}\t{}\tverified alternate shortest path\tPASS",
                tlc.len(),
                steps.len()
            )),
            Err(why) => Ok(format!(
                "{cfg}\t{}\t{}\tstate values differ ({why})\tFAIL",
                tlc.len(),
                steps.len()
            )),
        },
    }
}

/// Runs the counterexample trace parity check and writes `opts.tsv`; returns whether all passed
pub fn trace_check(root: &Path, opts: &TraceOpts) -> Result<bool> {
    let cfgs = match &opts.cfgs {
        Some(c) => c.clone(),
        None => {
            let rows = util::read_tsv(&root.join("results/gen/sweep-check.tsv"))?;
            let seen: BTreeSet<String> = rows.iter().map(|r| r[0].clone()).collect();
            let mut out: Vec<String> = rows
                .into_iter()
                .map(|r| r[0].clone())
                .filter(|c| has_safety_trace(root, c))
                .collect();
            for (cfg, _) in FIXTURE_LOGS {
                let path = format!("specs/regress/{cfg}.cfg");
                if !seen.contains(&path) {
                    out.push(path);
                }
            }
            out
        }
    };

    let catalog = Catalog::load(root)?;
    let mut lines = vec![TRACE_HEADER.to_string()];
    let mut passed = 0usize;
    for cfg in &cfgs {
        let line = check_one(root, &catalog, cfg, opts)?;
        if line.ends_with("\tPASS") {
            passed += 1;
        }
        say(&line);
        lines.push(line);
    }
    util::write_lines(&opts.tsv, &lines)?;
    say(&format!("{passed}/{} traces agree with TLC", cfgs.len()));
    Ok(passed == cfgs.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_values_share_function_domains_and_keep_incomplete_input_distinct() {
        let members = (0..=300)
            .rev()
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(",");
        assert_eq!(
            canon_tla("<<[z |-> 0..300, a |-> 1], FALSE>>"),
            canon_tla(&format!(
                r#"(2 :> FALSE @@ 1 :> ("a" :> 1 @@ "z" :> {{{members}}}))"#
            ))
        );
        for malformed in ["()", "(1 :> 9 @@ 1 :> 0)", "<<9", "<<9 0>>"] {
            assert_eq!(canon_tla(malformed), malformed);
        }
    }

    #[test]
    fn compares_bounded_intervals_as_sets() {
        assert_eq!(
            canon_tla("<<{1, 2}, 0..2, 0..0, 3..2>>"),
            "<<{1, 2}, {0, 1, 2}, {0}, {}>>"
        );
        assert_eq!(canon_tla("-2 .. 0"), canon_tla("{0, -2, -1}"));
        assert_eq!(canon_tla("9..11"), canon_tla("{9, 10, 11}"));
        assert_eq!(canon_tla("<<1..1000000>>"), "<<1..1000000>>");
        assert_ne!(canon_tla("0..2"), canon_tla("{0, 2}"));
    }

    #[test]
    fn canon_tla_keeps_compound_keys_bound_to_their_mapping_values() {
        // tuple keys
        assert_eq!(
            canon_tla("(<<1, 2>> :> 3 @@ <<3, 4>> :> 5)"),
            canon_tla("(<<3, 4>> :> 5 @@ <<1, 2>> :> 3)")
        );
        assert_ne!(
            canon_tla("(<<1, 2>> :> 3 @@ <<3, 4>> :> 5)"),
            canon_tla("(<<1, 2>> :> 5 @@ <<3, 4>> :> 3)")
        );

        // set keys
        assert_eq!(
            canon_tla(r#"({1, 2} :> "a" @@ {3} :> "b")"#),
            canon_tla(r#"({3} :> "b" @@ {2, 1} :> "a")"#)
        );
        assert_ne!(
            canon_tla(r#"({1, 2} :> "a" @@ {3} :> "b")"#),
            canon_tla(r#"({1, 2} :> "b" @@ {3} :> "a")"#)
        );

        // record keys
        assert_eq!(
            canon_tla("([a |-> 1] :> 10 @@ [a |-> 2] :> 20)"),
            canon_tla("([a |-> 2] :> 20 @@ [a |-> 1] :> 10)")
        );
        assert_ne!(
            canon_tla("([a |-> 1] :> 10 @@ [a |-> 2] :> 20)"),
            canon_tla("([a |-> 1] :> 20 @@ [a |-> 2] :> 10)")
        );

        // interval keys
        assert_eq!(
            canon_tla("(1..2 :> 10 @@ 3..4 :> 20)"),
            canon_tla("(3..4 :> 20 @@ 1..2 :> 10)")
        );
        assert_eq!(
            canon_tla("(1..2 :> 10 @@ 3..4 :> 20)"),
            canon_tla("({2, 1} :> 10 @@ {4, 3} :> 20)")
        );
        assert_ne!(
            canon_tla("(1..2 :> 10 @@ 3..4 :> 20)"),
            canon_tla("(1..2 :> 20 @@ 3..4 :> 10)")
        );
    }

    #[test]
    fn print_between_states_does_not_end_the_trace() {
        for end in [
            "3 states generated, 3 distinct states found",
            "Error: Deadlock reached.",
            "Finished in 01s",
        ] {
            let log = format!(
                "Error: The behavior up to this point is:\nState 1: <Init>\nx = 0\n\nState 2: <Next>\nx = 1\n1\nState 3: <Next>\nx = 2\n\n{end}\nState 4: <Other>\nx = 3\n"
            );
            let trace = parse_tlc_trace(&log);
            assert_eq!(
                trace
                    .iter()
                    .map(|s| s.vars["x"].as_str())
                    .collect::<Vec<_>>(),
                ["0", "1", "2"]
            );
        }
    }

    #[test]
    fn parses_tlc_initial_state_violation() {
        let log = "\
Computing initial states...
Error: Invariant Inv is violated by the initial state:
x = 5

Finished in 00s at (2026-12-02 11:39:48)
";
        let trace = parse_tlc_trace(log);
        assert_eq!(trace.len(), 1);
        assert_eq!(trace[0].action, "Initial predicate");
        assert_eq!(trace[0].vars["x"], "5");
        assert_eq!(
            parse_tlc_violation(log),
            Some(Violation::Invariant("Inv".into()))
        );
    }

    #[test]
    fn parses_tlc_trace_with_multiline_values() {
        let log = "\
Error: Invariant Safe is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ x = {1, 2}
/\\ r = [a |-> 1,
        b |-> 2]

State 2: <Step line 10, col 1 to line 12, col 5 of module M>
/\\ x = {2, 1}
/\\ r = [b |-> 2, a |-> 1]

State 3: <Send(p1,\"a\") line 14, col 1 to line 15, col 5 of module M>
/\\ x = {2, 1}
/\\ r = [b |-> 2, a |-> 1]

4 states generated, 3 distinct states found
";
        let trace = parse_tlc_trace(log);
        assert_eq!(trace.len(), 3);
        assert_eq!(trace[0].action, "Initial predicate");
        assert_eq!(trace[0].vars["r"], "[a |-> 1, b |-> 2]");
        assert_eq!(trace[1].action, "Step");
        assert_eq!(trace[2].action, "Send");
        assert_eq!(
            canon_tla(&trace[0].vars["x"]),
            canon_tla(&trace[1].vars["x"])
        );
        assert_eq!(
            canon_tla(&trace[0].vars["r"]),
            canon_tla(&trace[1].vars["r"])
        );
        assert_eq!(
            parse_tlc_violation(log),
            Some(Violation::Invariant("Safe".into()))
        );
        assert_eq!(
            parse_tlc_violation("Error: Deadlock reached."),
            Some(Violation::Deadlock)
        );
    }

    #[test]
    fn compare_states_distinguishes_exact_differ_and_alias() {
        let tlc = vec![TlcState {
            action: "Initial predicate".into(),
            vars: BTreeMap::from([("x".into(), "{1, 2}".into())]),
        }];
        let exact =
            vec![serde_json::json!({"action": "Initial predicate", "tla": {"x": "{2, 1}"}})];
        let differ =
            vec![serde_json::json!({"action": "Initial predicate", "tla": {"x": "{1, 3}"}})];
        let alias = vec![serde_json::json!({"action": "Initial predicate", "tla": {"y": "1"}})];
        assert_eq!(compare_states(&exact, &tlc), StateMatch::Exact);
        assert_eq!(compare_states(&differ, &tlc), StateMatch::Differ);
        assert_eq!(compare_states(&alias, &tlc), StateMatch::Alias);
    }

    #[test]
    fn variable_named_state_with_tuple_value_is_not_a_state_header() {
        let violated = "\
Error: Property Init is violated by the initial state:
State = <<\"INIT\", \"INIT\">>

Finished in 00s
";
        let trace = parse_tlc_trace(violated);
        assert_eq!(trace.len(), 1);
        assert_eq!(trace[0].action, "Initial predicate");
        assert_eq!(
            trace[0].vars.get("State").map(String::as_str),
            Some("<<\"INIT\", \"INIT\">>")
        );

        let working = "\
While working on the initial state:
State = <<\"INIT\", \"INIT\">>

Error: The error occurred when TLC was evaluating the nested
";
        let trace = parse_tlc_trace(working);
        assert_eq!(trace.len(), 1);
        assert_eq!(
            trace[0].vars.get("State").map(String::as_str),
            Some("<<\"INIT\", \"INIT\">>")
        );
    }
}
