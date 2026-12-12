//! A replayable TLC trace exploration spec, with the expression and trace inlined so
//! readers that load one module per file can use the same spec as TLC

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use warpspec_syntax::ast::Unit;
use warpspec_syntax::cfg::{self, Constant, Value};

use super::{Fields, Trace, Tv, counterexample, parse_module, tla_string};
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
                // the check loads the modules built into warpspec, so its replay finds them too
                library: warpspec_modules::add_to(
                    self.library(),
                    warpspec_modules::Standard::Generator,
                ),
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
        let (module, src) =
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
        let cfg = cfg::parse_file(cfg).map_err(|e| eyre!("{e}"))?;
        let declarations = warpspec_syntax::hidden_declarations(&module, &src)
            .ok_or_else(|| eyre!("cannot read local definitions in {root}"))?;
        let checked = warpspec_syntax::check_file(spec, &self.library);
        let resolved = checked
            .spec()
            .ok_or_else(|| eyre!("cannot resolve names in {root}"))?;
        // the definitions each unnamed LOCAL INSTANCE brings in, in declaration order
        let provided: Vec<HashSet<&str>> = resolved
            .root()
            .instances()
            .filter(|i| i.is_local() && i.name().is_none())
            .map(|i| {
                i.module()
                    .definitions()
                    .filter(|d| !d.is_local())
                    .map(|d| d.name())
                    .collect()
            })
            .collect();
        let hidden = Hidden::new(&declarations, &provided, &cfg)?;
        let mut reserved: HashSet<_> =
            warpspec_syntax::tlc_interned_names_with_spec_te(spec, &self.library, false)
                .into_iter()
                .collect();
        ensure!(!reserved.is_empty(), "cannot resolve names in {root}");
        let names = ReplayNames::reserve(&mut reserved);
        let (body, config) = render(root, &names, &hidden, &cfg, &trace)?;
        let path = save(&dir, root, &reserved, &body, &config)?;
        // a copied local can clash with a name the replay module extends, and the original
        // module's directory keeps its place ahead of the libraries
        let library = self
            .library
            .clone()
            .with_dir_before_root(spec.parent().unwrap_or(Path::new(".")).to_path_buf());
        if let Some(error) = warpspec_syntax::check_file(&path, &library)
            .errors()
            .first()
        {
            let _ = fs::remove_file(path.with_extension("cfg"));
            let _ = fs::remove_file(&path);
            return Err(eyre!("{error}"));
        }
        draft.exploration = Some(path);
        Ok(())
    }
}

// keep earlier traces when two checks finish in the same second
fn save(
    dir: &Path,
    root: &str,
    reserved: &HashSet<String>,
    body: &str,
    config: &str,
) -> Result<PathBuf> {
    let mut stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    loop {
        let name = format!("{root}_TTrace_{stamp}");
        let path = dir.join(format!("{name}.tla"));
        let cfg = path.with_extension("cfg");
        stamp += 1;
        if reserved.contains(&name) || cfg.exists() {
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

// a cfg name such as `M!Op` resolves through its first part
fn head(name: &cfg::Name) -> &str {
    head_str(name.as_str())
}

fn head_str(name: &str) -> &str {
    name.split('!').next().unwrap_or_default()
}

/// The root module's LOCAL declarations that its config reaches, which the replay module
/// cannot see through EXTENDS
struct Hidden<'a> {
    /// Copies of the declarations that a replacement uses, directly or through another copy,
    /// in declaration order
    copies: Vec<&'a str>,
    /// Names of the copied definitions
    copied: HashSet<&'a str>,
    /// Names of every hidden definition
    defined: HashSet<&'a str>,
}

impl<'a> Hidden<'a> {
    // TLC resolves a replacement's right side in the root module, even with a module scope
    fn new(
        declarations: &[warpspec_syntax::HiddenDeclaration<'a>],
        provided: &[HashSet<&'a str>],
        cfg: &'a cfg::Config,
    ) -> Result<Self> {
        let unnamed = declarations.iter().filter(|d| d.name.is_none()).count();
        ensure!(
            unnamed == provided.len(),
            "cannot match local instances to their modules"
        );
        let mut instances = provided.iter();
        // what each declaration defines: its own name, or an unnamed instance's definitions
        let defines: Vec<Vec<&str>> = declarations
            .iter()
            .map(|d| match d.name {
                Some(name) => vec![name],
                None => instances
                    .next()
                    .map(|names| names.iter().copied().collect())
                    .unwrap_or_default(),
            })
            .collect();
        let mut needed: HashSet<&str> = cfg
            .constants
            .iter()
            .filter_map(|c| match c {
                Constant::Replace { by, .. } => Some(head(by)),
                _ => None,
            })
            .collect();
        let mut keep = vec![false; declarations.len()];
        for (i, d) in declarations.iter().enumerate().rev() {
            keep[i] = defines[i]
                .iter()
                .any(|n| needed.contains(n) || needed.contains(head_str(n)));
            if keep[i] {
                needed.extend(d.mentions.iter().copied());
            }
        }
        Ok(Self {
            copies: (declarations.iter().zip(&keep))
                .filter(|(_, k)| **k)
                .map(|(d, _)| d.text)
                .collect(),
            copied: (defines.iter().zip(&keep))
                .filter(|(_, k)| **k)
                .flat_map(|(names, _)| names.iter().flat_map(|&n| [n, head_str(n)]))
                .collect(),
            defined: defines
                .into_iter()
                .flatten()
                .flat_map(|n| [n, head_str(n)])
                .collect(),
        })
    }
}

// the original constraints, invariants, and postconditions must not run during replay
fn constants(
    root: &str,
    hidden: &Hidden<'_>,
    cfg: &cfg::Config,
    config: &mut String,
) -> Result<()> {
    if cfg.constants.is_empty() {
        return Ok(());
    }
    writeln!(config, "CONSTANTS")?;
    for c in &cfg.constants {
        let (op, scope, rhs) = match c {
            Constant::Replace { module, by, .. } => ("<-", module.as_ref(), by.to_string()),
            Constant::Value { module, value, .. } | Constant::Point { module, value, .. } => {
                ("=", module.as_ref(), cfg_value(value))
            }
        };
        let name = head(c.name());
        // an unscoped entry for a hidden definition reaches the root's own definition only
        // through the root's scope, and a copy only without one
        let scopes = match scope.map(cfg::Name::as_str) {
            None if hidden.copied.contains(name) => vec![Some(root), None],
            None if hidden.defined.contains(name) => vec![Some(root)],
            scope => vec![scope],
        };
        for scope in scopes {
            write!(config, "    {}", c.name())?;
            if let Constant::Point { args, .. } = c {
                write!(
                    config,
                    "({})",
                    args.iter().map(cfg_value).collect::<Vec<_>>().join(", ")
                )?;
            }
            write!(config, " {op} ")?;
            if let Some(module) = scope {
                write!(config, "[{module}] ")?;
            }
            writeln!(config, "{rhs}")?;
        }
    }
    Ok(())
}

/// Operators that the generated actions and value literals apply
const REPLAY_OPERATORS: &[&str] = &["+", "<", "-.", "..", ":>", "@@", "TLCModelValue"];

struct ReplayNames {
    pos: String,
    expression: String,
    trace: String,
    binding: String,
    init: String,
    next: String,
    inv: String,
    prop: String,
    start: String,
    end: String,
    toolbox: bool,
}

impl ReplayNames {
    fn reserve(reserved: &mut HashSet<String>) -> Self {
        // Toolbox exports both names. A spec can already define either of them
        let toolbox = !reserved.contains("_TETrace") && !reserved.contains("_TEPosition");
        let mut fresh = |base: &str| {
            let mut name = base.to_owned();
            while !reserved.insert(name.clone()) {
                name.push('_');
            }
            name
        };
        Self {
            pos: fresh("_TTracePosition"),
            expression: fresh("_expression"),
            trace: fresh("_trace"),
            binding: fresh("_TETrace"),
            init: fresh("_init"),
            next: fresh("_next"),
            inv: fresh("_inv"),
            prop: fresh("_prop"),
            start: fresh("_TTraceLassoStart"),
            end: fresh("_TTraceLassoEnd"),
            toolbox,
        }
    }
}

fn render(
    root: &str,
    names: &ReplayNames,
    hidden: &Hidden<'_>,
    cfg: &cfg::Config,
    trace: &Trace,
) -> Result<(String, String)> {
    let ReplayNames {
        pos,
        expression,
        trace: trace_name,
        binding,
        init,
        next,
        inv,
        prop,
        start,
        end,
        toolbox,
    } = names;
    let states = &trace.states;
    // a config entry for Len would change the length of the trace
    let count = states.len();
    if let Some(c) = cfg
        .constants
        .iter()
        .find(|c| REPLAY_OPERATORS.contains(&c.name().as_str()))
    {
        return Err(eyre!(
            "the config overrides {}, which the replay module applies",
            c.name()
        ));
    }
    let first = states.first().ok_or_else(|| eyre!("empty trace"))?;
    let vars = first
        .vars
        .iter()
        .map(|(k, _)| k.as_str())
        .collect::<Vec<_>>();
    ensure!(!vars.is_empty(), "missing trace variables");
    let extra = if *toolbox { ", Toolbox" } else { "" };
    let mut body = format!("EXTENDS Sequences, TLCExt, {root}{extra}, Naturals, Integers, TLC\n\n");
    for copy in &hidden.copies {
        writeln!(body, "{copy}")?;
    }
    if !toolbox {
        writeln!(body, "CONSTANT {binding}")?;
    }
    let mut config = String::new();
    constants(root, hidden, cfg, &mut config)?;
    writeln!(body, "VARIABLE {pos}")?;
    let fields = vars
        .iter()
        .map(|k| format!("{k} |-> {k}"))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        body,
        "{expression} == [{fields}]\n----\n\n{trace_name} ==\n    <<"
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
                let value = state.value(k, v).map_err(|e| eyre!("{e}"))?;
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
        writeln!(body, "CONSTANTS {start}, {end}")?;
        writeln!(
            config,
            "CONSTANTS\n    {start} = {}\n    {end} = {}",
            step.to + 1,
            states.len()
        )?;
    }
    // the same state can occur at several positions before the loop closes
    match close {
        None => writeln!(body, "{inv} == ~({pos} = {count})")?,
        Some(_) if lasso.is_none() => writeln!(body, "{prop} == ~<>[]({pos} = {count})")?,
        Some(_) => writeln!(
            body,
            "{prop} == ~(([]<>({pos} = {end})) /\\ ([]<>({pos} = {start})))"
        )?,
    }
    if close.is_some() {
        writeln!(config, "\\* PROPERTY {prop}")?;
    } else {
        writeln!(config, "\\* INVARIANT {inv}")?;
    }
    writeln!(body, "----\n\n{init} ==")?;
    for v in &vars {
        writeln!(body, "    /\\ {v} = {binding}[1].{v}")?;
    }
    writeln!(body, "    /\\ {pos} = 1\n----\n\n{next} ==")?;
    if lasso.is_some() {
        writeln!(
            body,
            "    /\\ {pos}' = IF {pos} = {end} THEN {start} ELSE {pos} + 1"
        )?;
    } else {
        writeln!(body, "    /\\ {pos} < {count}\n    /\\ {pos}' = {pos} + 1")?;
    }
    for v in &vars {
        writeln!(body, "    /\\ {v}' = {binding}[{pos}'].{v}")?;
    }
    writeln!(config, "CHECK_DEADLOCK FALSE\nINIT {init}\nNEXT {next}")?;
    writeln!(
        config,
        "CONSTANT {binding} <- {trace_name}\nALIAS {expression}"
    )?;
    body.push_str("====");
    Ok((body, config))
}
