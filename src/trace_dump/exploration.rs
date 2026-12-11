//! A replayable TLC trace exploration spec, with the expression and trace inlined so
//! readers that load one module per file can use the same spec as TLC

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use warpspec_syntax::ast::Unit;
use warpspec_syntax::cfg::{self, Constant, Value};

use super::{Fields, Trace, Tv, counterexample, parse_module, parse_value, tla_string};
use crate::check::CheckOptions;
use crate::outcome::{Stop, StopKind, Verdict};
use crate::report::{Draft, Report};

/// A requested trace module and the source search path of the original check
pub(crate) struct Exploration {
    dir: PathBuf,
    library: warpspec_syntax::Library,
}

impl CheckOptions {
    /// Capture the output request before the search consumes its options
    pub(crate) fn exploration(&self) -> Option<Exploration> {
        self.trace_output
            .exploration
            .as_ref()
            .map(|dir| Exploration {
                dir: dir.clone(),
                library: self.library(),
            })
    }
}

impl Report {
    /// Emit only the final counterexample, after TLC has resolved any continued failures
    pub(crate) fn with_exploration(mut self, request: Option<Exploration>) -> Self {
        if let Some(request) = request
            && self.draft.rebuild.is_none()
            && let Err(why) = request.write(&mut self.draft, &self.verdict)
        {
            self.draft.clear_verdict_outputs();
            self.verdict = Verdict::Stopped(Stop::new(
                StopKind::Runner,
                format!("cannot write trace exploration spec: {why}"),
            ));
        }
        self
    }
}

impl Exploration {
    fn write(&self, draft: &mut Draft, verdict: &Verdict) -> Result<()> {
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
        let dir = spec.parent().unwrap_or(Path::new(".")).join(&self.dir);
        fs::create_dir_all(&dir).wrap_err_with(|| dir.display().to_string())?;
        let names = warpspec_syntax::tlc_interned_names(spec, &self.library);
        let mut pos = "_TTracePosition".to_owned();
        while names.contains(&pos) {
            pos.push('_');
        }
        let (body, config) = render(
            root,
            &pos,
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

// config strings are literal. A tab written as a Rust escape is rejected by TLC
fn cfg_value(v: &Value) -> String {
    match v {
        Value::Str(s) => format!("\"{s}\""),
        Value::Set(xs) | Value::Tuple(xs) => {
            let items = xs.iter().map(cfg_value).collect::<Vec<_>>().join(", ");
            if matches!(v, Value::Set(_)) {
                format!("{{{items}}}")
            } else {
                format!("<<{items}>>")
            }
        }
        _ => v.to_string(),
    }
}

// model values need not be declared in the config and can share a name with a definition
fn literal(v: &Tv) -> Result<String> {
    Ok(match v {
        Tv::Int(n) => n.to_string(),
        Tv::Bool(b) => b.to_string().to_uppercase(),
        Tv::Str(s) => tla_string(s),
        Tv::Model(name) => {
            ensure!(
                !matches!(name.as_str(), "Nat" | "Int" | "STRING"),
                "cannot distinguish the infinite set {name} from a model value of the same name"
            );
            format!("TLCModelValue({})", tla_string(name))
        }
        Tv::Interval(lo, hi) => format!("{lo}..{hi}"),
        Tv::Set(xs) | Tv::Seq(xs) => {
            let items = xs
                .iter()
                .map(literal)
                .collect::<Result<Vec<_>>>()?
                .join(", ");
            if matches!(v, Tv::Set(_)) {
                format!("{{{items}}}")
            } else {
                format!("<<{items}>>")
            }
        }
        Tv::Rec(fs) => format!(
            "[{}]",
            fs.iter()
                .map(|(k, v)| Ok(format!("{k} |-> {}", literal(v)?)))
                .collect::<Result<Vec<_>>>()?
                .join(", ")
        ),
        Tv::Fun(kvs) => format!(
            "({})",
            kvs.iter()
                .map(|(_, k, v)| Ok(format!("{} :> {}", literal(k)?, literal(v)?)))
                .collect::<Result<Vec<_>>>()?
                .join(" @@ ")
        ),
    })
}

// the original constraints, invariants, and postconditions must not run during replay
fn constants(cfg: &cfg::Config, config: &mut String) -> Result<()> {
    if cfg.constants.is_empty() {
        return Ok(());
    }
    writeln!(config, "CONSTANTS")?;
    for c in &cfg.constants {
        write!(config, "    {}", c.name())?;
        if let Constant::Point { args, .. } = c {
            write!(
                config,
                "({})",
                args.iter().map(cfg_value).collect::<Vec<_>>().join(", ")
            )?;
        }
        let (op, scope, rhs) = match c {
            Constant::Replace { module, by, .. } => ("<-", module, by.to_string()),
            Constant::Value { module, value, .. } | Constant::Point { module, value, .. } => {
                ("=", module, cfg_value(value))
            }
        };
        write!(config, " {op} ")?;
        if let Some(module) = scope {
            write!(config, "[{module}] ")?;
        }
        writeln!(config, "{rhs}")?;
    }
    Ok(())
}

fn render(root: &str, pos: &str, cfg: &cfg::Config, trace: &Trace) -> Result<(String, String)> {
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
    constants(cfg, &mut config)?;
    writeln!(body, "VARIABLE {pos}")?;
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
            .map(|(k, v)| {
                let value = parse_value(v).map_err(|e| eyre!("{e}"))?;
                Ok(format!("{k} |-> {}", literal(&value)?))
            })
            .collect::<Result<Vec<_>>>()?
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
    // the same state can occur at several positions before the loop closes
    match close {
        None => writeln!(body, "_inv == ~({pos} = Len(_TETrace))")?,
        Some(_) if lasso.is_none() => writeln!(body, "_prop == ~<>[]({pos} = Len(_TETrace))")?,
        Some(_) => writeln!(
            body,
            "_prop == ~(([]<>({pos} = _TTraceLassoEnd)) /\\ ([]<>({pos} = _TTraceLassoStart)))"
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
    writeln!(body, "    /\\ {pos} = 1\n----\n\n_next ==")?;
    if lasso.is_some() {
        writeln!(
            body,
            "    /\\ {pos}' = IF {pos} = _TTraceLassoEnd THEN _TTraceLassoStart ELSE {pos} + 1"
        )?;
    } else {
        writeln!(
            body,
            "    /\\ {pos} < Len(_TETrace)\n    /\\ {pos}' = {pos} + 1"
        )?;
    }
    for v in &vars {
        writeln!(body, "    /\\ {v}' = _TETrace[{pos}'].{v}")?;
    }
    config.push_str("CHECK_DEADLOCK FALSE\nINIT _init\nNEXT _next\n");
    config.push_str("CONSTANT _TETrace <- _trace\nALIAS _expression\n");
    body.push_str("====");
    Ok((body, config))
}
