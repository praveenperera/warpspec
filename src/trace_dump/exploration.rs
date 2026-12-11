//! A replayable TLC trace exploration spec, with the expression and trace inlined so
//! readers that load one module per file can use the same spec as TLC

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use warpspec_syntax::ast::Unit;
use warpspec_syntax::cfg::{self, Constant, Value};

use super::{Fields, Trace, TraceOutput, counterexample, one_line, parse_module};
use crate::outcome::Verdict;
use crate::report::Draft;

impl TraceOutput {
    /// Write only a final counterexample, using the complete states behind the display
    pub fn explore(&self, draft: &mut Draft, verdict: &Verdict) -> Result<()> {
        let Some(dir) = &self.exploration else {
            return Ok(());
        };
        let Some(mut trace) = counterexample(draft, verdict, Fields::Variables) else {
            return Ok(());
        };
        let spec = draft
            .spec
            .as_deref()
            .ok_or_else(|| eyre!("missing spec path"))?;
        let cfg = draft
            .cfg
            .as_deref()
            .ok_or_else(|| eyre!("missing config path"))?;
        // a runner can return JSON fields in key order instead of declaration order
        let (module, _) =
            parse_module(spec).ok_or_else(|| eyre!("cannot read {}", spec.display()))?;
        let root = &module.name.name;
        let order: HashMap<_, _> = module
            .units
            .iter()
            .filter_map(|u| match u {
                Unit::Variables { names, .. } => Some(names),
                _ => None,
            })
            .flatten()
            .enumerate()
            .map(|(i, v)| (v.name.as_ref(), i))
            .collect();
        for state in &mut trace.states {
            state
                .vars
                .sort_by_key(|(k, _)| order.get(k.as_str()).copied());
        }
        let dir = spec.parent().unwrap_or(Path::new(".")).join(dir);
        fs::create_dir_all(&dir).wrap_err_with(|| dir.display().to_string())?;
        let (body, config) = render(
            root,
            &cfg::parse_file(cfg).map_err(|e| eyre!("{e}"))?,
            &trace,
        )?;
        draft.exploration = Some(save(&dir, root, &body, &config)?);
        Ok(())
    }
}

// keep earlier traces when two checks finish in the same second
fn save(dir: &Path, root: &str, body: &str, config: &str) -> Result<PathBuf> {
    let mut stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    loop {
        let name = format!("{root}_TTrace_{stamp}");
        let path = dir.join(format!("{name}.tla"));
        let cfg = path.with_extension("cfg");
        stamp += 1;
        if cfg.exists() {
            continue;
        }
        let mut file = match fs::File::create_new(&path) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e).wrap_err_with(|| path.display().to_string()),
        };
        let mut write = || -> std::io::Result<()> {
            writeln!(file, "---- MODULE {name} ----\n{body}")?;
            let mut sidecar = fs::File::create_new(&cfg)?;
            sidecar.write_all(config.as_bytes()).inspect_err(|_| {
                let _ = fs::remove_file(&cfg);
            })
        };
        write().inspect_err(|_| {
            let _ = fs::remove_file(&path);
        })?;
        return Ok(path);
    }
}

fn model_names(value: &Value, names: &mut BTreeSet<String>) {
    match value {
        Value::Model(name) => {
            names.insert(name.clone());
        }
        Value::Set(items) | Value::Tuple(items) => {
            for item in items {
                model_names(item, names);
            }
        }
        _ => {}
    }
}

// the original constraints, invariants, and postconditions must not run during replay
fn constants(cfg: &cfg::Config, body: &mut String, config: &mut String) -> Result<()> {
    if cfg.constants.is_empty() {
        return Ok(());
    }
    let mut models = BTreeSet::new();
    writeln!(config, "CONSTANTS")?;
    for c in &cfg.constants {
        write!(config, "    {}", c.name())?;
        if let Constant::Point { args, .. } = c {
            for arg in args {
                model_names(arg, &mut models);
            }
            write!(
                config,
                "({})",
                args.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            )?;
        }
        let (op, scope, rhs) = match c {
            Constant::Replace { module, by, .. } => ("<-", module, by.to_string()),
            Constant::Value { module, value, .. } | Constant::Point { module, value, .. } => {
                model_names(value, &mut models);
                ("=", module, value.to_string())
            }
        };
        write!(config, " {op} ")?;
        if let Some(module) = scope {
            write!(config, "[{module}] ")?;
        }
        writeln!(config, "{rhs}")?;
    }
    for m in models {
        if !cfg.constants.iter().any(|c| c.name().as_str() == m) {
            writeln!(body, "CONSTANT {m}")?;
            writeln!(config, "    {m} = {m}")?;
        }
    }
    Ok(())
}

fn render(root: &str, cfg: &cfg::Config, trace: &Trace) -> Result<(String, String)> {
    let states = &trace.states;
    let first = states.first().ok_or_else(|| eyre!("empty trace"))?;
    let vars = first
        .vars
        .iter()
        .map(|(k, _)| k.as_str())
        .collect::<Vec<_>>();
    ensure!(!vars.is_empty(), "missing trace variables");
    let mut body =
        format!("EXTENDS Sequences, TLCExt, {root}, Toolbox, Naturals, Integers, TLC\n\n");
    let mut config = String::new();
    constants(cfg, &mut body, &mut config)?;
    let expression = vars
        .iter()
        .map(|k| format!("{k} |-> {k}"))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        body,
        "_expression == [{expression}]\n----\n\n_trace ==\n    <<"
    )?;
    for (index, state) in states.iter().enumerate() {
        ensure!(
            state
                .vars
                .iter()
                .map(|(k, _)| k.as_str())
                .eq(vars.iter().copied()),
            "incomplete trace state {}",
            state.n
        );
        let fields = state
            .vars
            .iter()
            .map(|(k, v)| format!("{k} |-> {}", one_line(v)))
            .collect::<Vec<_>>()
            .join(", ");
        let sep = if index + 1 == states.len() { "" } else { "," };
        writeln!(body, "    ([{fields}]){sep}")?;
    }
    body.push_str("    >>\n----\n\n");
    let close = trace.steps.last().filter(|step| step.to <= step.from);
    let lasso = close.filter(|step| step.to < step.from);
    if let Some(step) = lasso {
        writeln!(body, "CONSTANTS _TTraceLassoStart, _TTraceLassoEnd")?;
        writeln!(
            config,
            "CONSTANTS\n    _TTraceLassoStart = {}\n    _TTraceLassoEnd = {}",
            step.to + 1,
            states.len()
        )?;
    }
    let tuple = vars.join(", ");
    let at = |i: &str| {
        vars.iter()
            .map(|v| format!("_TETrace[{i}].{v}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let last = at("Len(_TETrace)");
    // TLC uses this check to redisplay the trace. Leave it opt-in for a clean replay
    match close {
        None => writeln!(
            body,
            "_inv == ~(TLCGet(\"level\") = Len(_TETrace) /\\ <<{tuple}>> = <<{last}>>)"
        )?,
        Some(_) if lasso.is_none() => writeln!(body, "_prop == ~<>[](<<{tuple}>> = <<{last}>>)")?,
        Some(_) => writeln!(
            body,
            "_prop == ~(([]<>(<<{tuple}>> = <<{last}>>)) /\\ ([]<>(<<{tuple}>> = <<{}>>)))",
            at("_TTraceLassoStart")
        )?,
    }
    writeln!(
        config,
        "\\* {}",
        if close.is_some() {
            "PROPERTY _prop"
        } else {
            "INVARIANT _inv"
        }
    )?;
    body.push_str("----\n\n_init ==\n");
    for v in &vars {
        writeln!(body, "    /\\ {v} = _TETrace[1].{v}")?;
    }
    body.push_str(
        r#"----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
"#,
    );
    if lasso.is_some() {
        body.push_str(
            "           \\/ /\\ i = _TTraceLassoEnd\n              /\\ j = _TTraceLassoStart\n",
        );
    }
    for v in &vars {
        writeln!(
            body,
            "        /\\ {v}  = _TETrace[i].{v}\n        /\\ {v}' = _TETrace[j].{v}"
        )?;
    }
    config.push_str("CHECK_DEADLOCK FALSE\nINIT _init\nNEXT _next\n");
    if lasso.is_some() {
        writeln!(
            body,
            "\n_view == <<{tuple}, IF TLCGet(\"level\") = _TTraceLassoEnd + 1 THEN _TTraceLassoStart ELSE TLCGet(\"level\")>>"
        )?;
        config.push_str("VIEW _view\n");
    }
    config.push_str("CONSTANT _TETrace <- _trace\nALIAS _expression\n");
    body.push_str("====");
    Ok((body, config))
}
