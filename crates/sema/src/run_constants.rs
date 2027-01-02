//! Single owner of run-constant `TLCGet` keys and their values.
//!
//! `TLCGet("-D<property>")` and `TLCGet("config")` (and its fields) depend only on the run's
//! command-line settings and never change while a check runs. Both the interpreter and the
//! compiler read this module so they agree on which keys are run constants, what value each
//! has, which reads raise evaluation errors or refuse, and which cache inputs a model depends
//! on.

use std::collections::{BTreeSet, HashSet};

use warpspec_abi::finalization::narrow_stat_u64;

use crate::hir::{BuiltinId, Expr, ExprKind, Literal, Names, OpDef, OpId};
use crate::jvm::{JvmProperties, JvmPropertyError};
use crate::startup::{CheckerOptions, StateAdmission, WalkKind};

const BFS_CONFIG_DOMAIN: &[&str] = &[
    "mode",
    "deadlock",
    "worker",
    "seed",
    "fingerprint",
    "install",
];

const SIMULATE_CONFIG_DOMAIN: &[&str] = &[
    "mode", "depth", "traces", "deadlock", "worker", "seed", "sched", "aril", "install",
];

/// Category of a string key passed to `TLCGet(key)` when its value is fixed for the whole run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunConstantKey {
    /// `TLCGet("-D<name>")`
    JvmProperty,
    /// `TLCGet("config")`
    Config,
}

/// Classifies a string key passed to `TLCGet(key)`.
///
/// Returns `Some` only for keys whose value is fixed for the entire run (`"config"` and
/// `"-D..."`). Dynamic keys (`"level"`, `"distinct"`, `"generated"`, `"diameter"`, `"queue"`,
/// `"duration"`, `"stats"`, `"action"`, `"spec"`, `"revision"`, `"all"`, `"all:named"`, named
/// `"s:..."` registers, and unknown strings) return `None`.
pub fn classify_tlc_get_key(key: &str) -> Option<RunConstantKey> {
    if key == "config" {
        Some(RunConstantKey::Config)
    } else if key.starts_with("-D") {
        Some(RunConstantKey::JvmProperty)
    } else {
        None
    }
}

/// Known fields of `TLCGet("config")` across breadth-first and simulation/generation runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ConfigField {
    Mode,
    Deadlock,
    Worker,
    Seed,
    Fingerprint,
    Depth,
    Traces,
    Sched,
    Aril,
    Install,
}

impl ConfigField {
    pub fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "mode" => Self::Mode,
            "deadlock" => Self::Deadlock,
            "worker" => Self::Worker,
            "seed" => Self::Seed,
            "fingerprint" => Self::Fingerprint,
            "depth" => Self::Depth,
            "traces" => Self::Traces,
            "sched" => Self::Sched,
            "aril" => Self::Aril,
            "install" => Self::Install,
            _ => return None,
        })
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Mode => "mode",
            Self::Deadlock => "deadlock",
            Self::Worker => "worker",
            Self::Seed => "seed",
            Self::Fingerprint => "fingerprint",
            Self::Depth => "depth",
            Self::Traces => "traces",
            Self::Sched => "sched",
            Self::Aril => "aril",
            Self::Install => "install",
        }
    }
}

/// One run constant whose value a compiled model read and folded into generated code.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RunConstant {
    /// `TLCGet("-D<name>")`, holding the full `"-D..."` key string.
    JvmProperty(String),
    /// `TLCGet("config").<field>` or `TLCGet("config")["<field>"]`.
    ConfigField(ConfigField),
    /// `DOMAIN TLCGet("config")`.
    ConfigDomain,
}

/// Resolved value of a [`RunConstant`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RunConstantValue {
    Bool(bool),
    Int(i64),
    Str(String),
    StrSet(Vec<String>),
}

/// Failure when resolving a run-constant `TLCGet` read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunConstantError {
    /// Evaluation error matching TLC's runtime exception (exit 75).
    Eval(String),
    /// Value depends on the JVM or TLC host and cannot be synthesized soundly (exit 1).
    Unsupported(String),
}

/// Deterministic outcome of resolving a run constant for a specific run: either a value or a
/// TLC evaluation error (for example, selecting a simulate-only config field in BFS mode).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RunConstantOutcome {
    Value(RunConstantValue),
    EvalError(String),
}

/// Single-owner view over the run's JVM properties and checker options.
#[derive(Clone, Copy, Debug)]
pub struct RunConstants<'a> {
    jvm: &'a JvmProperties,
    config: &'a CheckerOptions,
}

impl<'a> RunConstants<'a> {
    pub const fn new(jvm: &'a JvmProperties, config: &'a CheckerOptions) -> Self {
        Self { jvm, config }
    }

    fn is_simulate(&self) -> bool {
        self.config.admission == StateAdmission::RandomWalk
    }

    /// The string TLC's checker or simulator stores in `TLCGet("config").mode` when constructed
    /// (`AbstractChecker.createConfig` / `Simulator.createConfig`).
    pub fn mode_name(&self) -> &'static str {
        if self.is_simulate() {
            if self
                .config
                .walk
                .is_some_and(|w| w.kind == WalkKind::Generate)
            {
                "generate"
            } else {
                "simulate"
            }
        } else {
            "bfs"
        }
    }

    /// Resolves `TLCGet("-D<name>")` through [`JvmProperties::get_tlc`].
    pub fn resolve_jvm_property(&self, key: &str) -> Result<RunConstantValue, RunConstantError> {
        match self.jvm.get_tlc(key) {
            Ok(v) => Ok(RunConstantValue::Str(v)),
            Err(JvmPropertyError::EmptyKey) => {
                Err(RunConstantError::Eval("key can't be empty".into()))
            }
            Err(JvmPropertyError::Unsupported(why)) => Err(RunConstantError::Unsupported(why)),
        }
    }

    /// The field names present in `DOMAIN TLCGet("config")` for this run's mode.
    pub fn config_domain(&self) -> &'static [&'static str] {
        if self.is_simulate() {
            SIMULATE_CONFIG_DOMAIN
        } else {
            BFS_CONFIG_DOMAIN
        }
    }

    /// Resolves field `name` of `TLCGet("config")`.
    ///
    /// Returns the typed [`ConfigField`] and its [`RunConstantValue`], an [`RunConstantError::Eval`]
    /// for nonexistent fields, or [`RunConstantError::Unsupported`] for host- or random-chosen
    /// fields warpspec cannot know without TLC.
    pub fn resolve_config_field(
        &self,
        name: &str,
    ) -> Result<(ConfigField, RunConstantValue), RunConstantError> {
        let long = |v: i64| RunConstantValue::Str(v.to_string());
        let unknown = |what: &str, option: &str| {
            RunConstantError::Unsupported(format!(
                "TLCGet(\"config\").{name}: TLC picks its {what} at random unless the command line gives one, so the value it reports is not known; give warpspec tlc {option}"
            ))
        };
        let no_field = || {
            RunConstantError::Eval(format!(
                "Attempted to select nonexistent field \"{name}\" from TLCGet(\"config\")"
            ))
        };
        let unmodeled = || {
            RunConstantError::Unsupported(format!(
                "TLCGet(\"config\").{name}, a field of the run's settings the interpreter does not report"
            ))
        };

        if self.is_simulate() {
            let walk = self.config.walk;
            match name {
                "mode" => Ok((
                    ConfigField::Mode,
                    RunConstantValue::Str(self.mode_name().into()),
                )),
                "depth" => match walk {
                    Some(w) => {
                        let depth = if w.depth >= i32::MAX as u64 {
                            -1
                        } else {
                            narrow_stat_u64(w.depth)
                        };
                        Ok((ConfigField::Depth, RunConstantValue::Int(depth)))
                    }
                    None => Err(unmodeled()),
                },
                "traces" => match walk {
                    Some(w) => Ok((
                        ConfigField::Traces,
                        RunConstantValue::Int(i64::from(w.traces as i32)),
                    )),
                    None => Err(unmodeled()),
                },
                "deadlock" => Ok((
                    ConfigField::Deadlock,
                    RunConstantValue::Bool(self.config.check_deadlock),
                )),
                "worker" => Ok((
                    ConfigField::Worker,
                    RunConstantValue::Int(i64::from(self.config.workers)),
                )),
                "seed" => walk
                    .and_then(|w| w.seed)
                    .map(|s| (ConfigField::Seed, long(s as i64)))
                    .ok_or_else(|| unknown("seed", "-seed N")),
                "sched" => Ok((ConfigField::Sched, RunConstantValue::Str("random".into()))),
                // Simulator.<init> initializes aril = 0L before createConfig(), formatted as a
                // StringValue
                "aril" => Ok((ConfigField::Aril, long(0))),
                "install" => Err(unmodeled()),
                _ => Err(no_field()),
            }
        } else {
            // AbstractChecker.createConfig() (shared by BFS and DFID) builds a 6-field record:
            // mode, deadlock, worker, seed, fingerprint, install.
            match name {
                "mode" => Ok((
                    ConfigField::Mode,
                    RunConstantValue::Str(self.mode_name().into()),
                )),
                "deadlock" => Ok((
                    ConfigField::Deadlock,
                    RunConstantValue::Bool(self.config.check_deadlock),
                )),
                "worker" => Ok((
                    ConfigField::Worker,
                    RunConstantValue::Int(i64::from(self.config.workers)),
                )),
                "seed" => self
                    .config
                    .seed
                    .map(|s| (ConfigField::Seed, long(s as i64)))
                    .ok_or_else(|| unknown("seed", "-seed N")),
                "fingerprint" => self
                    .config
                    .fp
                    .and_then(|f| warpspec_modules::fp64::POLYS.get(usize::from(f)))
                    .map(|&p| (ConfigField::Fingerprint, long(p)))
                    .ok_or_else(|| unknown("fingerprint polynomial", "-fp N")),
                "install" => Err(unmodeled()),
                _ => Err(no_field()),
            }
        }
    }

    /// Resolves any previously recorded [`RunConstant`] under this run's settings.
    pub fn resolve(&self, constant: &RunConstant) -> Result<RunConstantValue, RunConstantError> {
        match constant {
            RunConstant::JvmProperty(key) => self.resolve_jvm_property(key),
            RunConstant::ConfigField(field) => {
                self.resolve_config_field(field.as_str()).map(|(_, v)| v)
            }
            RunConstant::ConfigDomain => Ok(RunConstantValue::StrSet(
                self.config_domain()
                    .iter()
                    .map(|&s| s.to_string())
                    .collect(),
            )),
        }
    }

    /// Resolves `constant` to a deterministic [`RunConstantOutcome`] (value or TLC eval error),
    /// returning `Err(why)` only when the value cannot be synthesized soundly.
    pub fn resolve_outcome(&self, constant: &RunConstant) -> Result<RunConstantOutcome, String> {
        match self.resolve(constant) {
            Ok(v) => Ok(RunConstantOutcome::Value(v)),
            Err(RunConstantError::Eval(msg)) => Ok(RunConstantOutcome::EvalError(msg)),
            Err(RunConstantError::Unsupported(why)) => Err(why),
        }
    }
}

/// Which run constants a search may read, used to isolate compiler cache keys without
/// over-splitting plain specs that never read `TLCGet`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RunConstantScan {
    pub reads_config: bool,
    pub reads_all_jvm: bool,
    pub jvm_keys: BTreeSet<String>,
}

impl RunConstantScan {
    pub fn any(&self) -> bool {
        self.reads_config || self.reads_all_jvm || !self.jvm_keys.is_empty()
    }
}

type StringEnv = Vec<Vec<Option<String>>>;

const MAX_STATIC_DEPTH: u8 = 12;
const MAX_VISITED_CALLS: usize = 256;

/// Returns whether `e` directly evaluates a `TLCGet(...)` expression (unwrapping labels,
/// `LET` bodies, and non-recursive wrapper calls up to `depth`).
pub fn expr_targets_tlc_get(e: &Expr, ops: &crate::hir::Ops, depth: usize) -> bool {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::TlcGet, _) => true,
        ExprKind::Label(inner) => expr_targets_tlc_get(inner, ops, depth),
        ExprKind::Let(_, body) => expr_targets_tlc_get(body, ops, depth),
        ExprKind::Call(op, _) if depth > 0 => {
            let def = &ops[*op];
            !def.recursive && expr_targets_tlc_get(&def.body, ops, depth - 1)
        }
        _ => false,
    }
}

/// Evaluates an HIR expression to a constant string when it is built only from string
/// literals, `\o` concatenation, lexical bindings to constant strings, and non-recursive
/// operator calls.
pub fn static_string_expr(
    e: &Expr,
    names: &Names,
    ops: &[OpDef],
    env: &StringEnv,
    depth: u8,
) -> Option<String> {
    if depth == 0 {
        return None;
    }
    match &e.kind {
        ExprKind::Lit(Literal::Str(n)) => Some(names.text(*n).to_string()),
        ExprKind::Label(inner) => static_string_expr(inner, names, ops, env, depth - 1),
        ExprKind::Builtin(BuiltinId::Concat, args) => {
            let [a, b] = args.as_slice() else {
                return None;
            };
            let left = static_string_expr(a, names, ops, env, depth - 1)?;
            let right = static_string_expr(b, names, ops, env, depth - 1)?;
            Some(format!("{left}{right}"))
        }
        ExprKind::Local(slot) => {
            let idx = env.len().checked_sub(1 + slot.depth as usize)?;
            env.get(idx)?.get(slot.idx as usize)?.clone()
        }
        ExprKind::Call(op, args) => {
            let def = ops.get(op.index())?;
            if def.recursive || def.params.len() != args.len() {
                return None;
            }
            let frame: Vec<Option<String>> = args
                .iter()
                .map(|a| static_string_expr(a, names, ops, env, depth - 1))
                .collect();
            let call_env = vec![frame];
            static_string_expr(&def.body, names, ops, &call_env, depth - 1)
        }
        ExprKind::Let(group, body) => {
            let mut next_env = env.clone();
            next_env.push(vec![None; group.defs.len()]);
            for (idx, d) in group.defs.iter().enumerate() {
                if d.params.is_empty() {
                    let val = static_string_expr(&d.body, names, ops, &next_env, depth - 1);
                    if let Some(frame) = next_env.last_mut() {
                        frame[idx] = val;
                    }
                }
            }
            static_string_expr(body, names, ops, &next_env, depth - 1)
        }
        _ => None,
    }
}

/// Whether a single `Expr` is a `TLCGet` call whose argument is statically a run-constant key
/// (without any surrounding local bindings).
pub fn expr_is_static_run_constant_tlc_get(e: &Expr, names: &Names, ops: &[OpDef]) -> bool {
    let ExprKind::Builtin(BuiltinId::TlcGet, args) = &e.kind else {
        return false;
    };
    let [arg] = args.as_slice() else {
        return false;
    };
    static_string_expr(arg, names, ops, &Vec::new(), MAX_STATIC_DEPTH)
        .is_some_and(|k| classify_tlc_get_key(&k).is_some())
}

/// Whether searching from `roots` can reach any impure built-in other than run-constant
/// `TLCGet` calls (`"-D..."` and `"config"`), propagating constant string arguments through
/// operator calls and `LET` bindings.
pub fn roots_observe_runtime<'a>(
    names: &Names,
    ops: &[OpDef],
    roots: impl IntoIterator<Item = &'a Expr>,
) -> bool {
    let mut visited: HashSet<(OpId, Vec<Option<String>>)> = HashSet::new();
    let mut env = StringEnv::new();
    for root in roots {
        if walk_observes_runtime(root, names, ops, &mut env, &mut visited) {
            return true;
        }
    }
    false
}

fn walk_observes_runtime(
    e: &Expr,
    names: &Names,
    ops: &[OpDef],
    env: &mut StringEnv,
    visited: &mut HashSet<(OpId, Vec<Option<String>>)>,
) -> bool {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::TlcGet, args) => {
            if args
                .iter()
                .any(|a| walk_observes_runtime(a, names, ops, env, visited))
            {
                return true;
            }
            let [arg] = args.as_slice() else {
                return true;
            };
            !static_string_expr(arg, names, ops, env, MAX_STATIC_DEPTH)
                .is_some_and(|k| classify_tlc_get_key(&k).is_some())
        }
        ExprKind::Builtin(b, _) if b.impure() => true,
        ExprKind::Call(op, args) => {
            if args
                .iter()
                .any(|a| walk_observes_runtime(a, names, ops, env, visited))
            {
                return true;
            }
            let Some(def) = ops.get(op.index()) else {
                return false;
            };
            let frame: Vec<Option<String>> = args
                .iter()
                .map(|a| static_string_expr(a, names, ops, env, MAX_STATIC_DEPTH))
                .collect();
            let key = (*op, frame.clone());
            if !visited.insert(key) {
                return false;
            }
            if visited.len() > MAX_VISITED_CALLS {
                return true;
            }
            let mut call_env = vec![frame];
            walk_observes_runtime(&def.body, names, ops, &mut call_env, visited)
        }
        ExprKind::OpRef(op) => {
            let Some(def) = ops.get(op.index()) else {
                return false;
            };
            let frame = vec![None; def.params.len()];
            let key = (*op, frame.clone());
            if !visited.insert(key) {
                return false;
            }
            if visited.len() > MAX_VISITED_CALLS {
                return true;
            }
            let mut call_env = vec![frame];
            walk_observes_runtime(&def.body, names, ops, &mut call_env, visited)
        }
        ExprKind::Let(group, body) => {
            env.push(vec![None; group.defs.len()]);
            for (idx, def) in group.defs.iter().enumerate() {
                if def.params.is_empty() {
                    let val = static_string_expr(&def.body, names, ops, env, MAX_STATIC_DEPTH);
                    if let Some(frame) = env.last_mut() {
                        frame[idx] = val;
                    }
                    if walk_observes_runtime(&def.body, names, ops, env, visited) {
                        env.pop();
                        return true;
                    }
                } else {
                    env.push(vec![None; def.params.len()]);
                    let hit = walk_observes_runtime(&def.body, names, ops, env, visited);
                    env.pop();
                    if hit {
                        env.pop();
                        return true;
                    }
                }
            }
            let hit = walk_observes_runtime(body, names, ops, env, visited);
            env.pop();
            hit
        }
        ExprKind::Lambda(lam) => {
            env.push(vec![None; lam.params as usize]);
            let hit = walk_observes_runtime(&lam.body, names, ops, env, visited);
            env.pop();
            hit
        }
        ExprKind::Quant(_, binds, body)
        | ExprKind::FuncCons(binds, body)
        | ExprKind::SetMap(body, binds) => {
            for b in binds {
                if walk_observes_runtime(&b.set, names, ops, env, visited) {
                    return true;
                }
            }
            for b in binds {
                env.push(vec![None; b.n as usize]);
            }
            let hit = walk_observes_runtime(body, names, ops, env, visited);
            for _ in binds {
                env.pop();
            }
            hit
        }
        ExprKind::Choose(bind, body) | ExprKind::SetFilter(bind, body) => {
            if walk_observes_runtime(&bind.set, names, ops, env, visited) {
                return true;
            }
            env.push(vec![None; bind.n as usize]);
            let hit = walk_observes_runtime(body, names, ops, env, visited);
            env.pop();
            hit
        }
        ExprKind::Except(base, specs) => {
            if walk_observes_runtime(base, names, ops, env, visited) {
                return true;
            }
            for (path, val) in specs {
                for el in path {
                    if let crate::hir::PathEl::Idx(xs) = el
                        && xs
                            .iter()
                            .any(|x| walk_observes_runtime(x, names, ops, env, visited))
                    {
                        return true;
                    }
                }
                env.push(vec![None]);
                let hit = walk_observes_runtime(val, names, ops, env, visited);
                env.pop();
                if hit {
                    return true;
                }
            }
            false
        }
        _ => {
            let mut hit = false;
            e.each_child(&mut |child| {
                if !hit && walk_observes_runtime(child, names, ops, env, visited) {
                    hit = true;
                }
            });
            hit
        }
    }
}

/// Scans reachable non-kept code from `roots` to determine which run constants the search may
/// read, so compiler cache keys include only the run settings the model can observe.
pub fn scan_run_constants<'a>(
    names: &Names,
    ops: &[OpDef],
    roots: impl IntoIterator<Item = &'a Expr>,
    is_kept: impl Fn(OpId) -> bool,
) -> RunConstantScan {
    let mut scan = RunConstantScan::default();
    let mut visited: HashSet<(OpId, Vec<Option<String>>)> = HashSet::new();
    let mut env = StringEnv::new();
    for root in roots {
        walk_scan(
            root,
            names,
            ops,
            &is_kept,
            &mut env,
            &mut visited,
            &mut scan,
        );
    }
    scan
}

fn walk_scan(
    e: &Expr,
    names: &Names,
    ops: &[OpDef],
    is_kept: &impl Fn(OpId) -> bool,
    env: &mut StringEnv,
    visited: &mut HashSet<(OpId, Vec<Option<String>>)>,
    scan: &mut RunConstantScan,
) {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::TlcGet, args) => {
            for a in args {
                walk_scan(a, names, ops, is_kept, env, visited, scan);
            }
            match args.as_slice() {
                [
                    Expr {
                        kind: ExprKind::Lit(Literal::Int(_)),
                        ..
                    },
                ] => {}
                [arg] => {
                    if let Some(key) = static_string_expr(arg, names, ops, env, MAX_STATIC_DEPTH) {
                        match classify_tlc_get_key(&key) {
                            Some(RunConstantKey::Config) => scan.reads_config = true,
                            Some(RunConstantKey::JvmProperty) => {
                                scan.jvm_keys.insert(key);
                            }
                            None => {}
                        }
                    } else {
                        scan.reads_config = true;
                        scan.reads_all_jvm = true;
                    }
                }
                _ => {
                    scan.reads_config = true;
                    scan.reads_all_jvm = true;
                }
            }
        }
        ExprKind::Call(op, args) => {
            for a in args {
                walk_scan(a, names, ops, is_kept, env, visited, scan);
            }
            if is_kept(*op) {
                return;
            }
            let Some(def) = ops.get(op.index()) else {
                return;
            };
            let frame: Vec<Option<String>> = args
                .iter()
                .map(|a| static_string_expr(a, names, ops, env, MAX_STATIC_DEPTH))
                .collect();
            let key = (*op, frame.clone());
            if !visited.insert(key) {
                return;
            }
            if visited.len() > MAX_VISITED_CALLS {
                scan.reads_config = true;
                scan.reads_all_jvm = true;
                return;
            }
            let mut call_env = vec![frame];
            walk_scan(&def.body, names, ops, is_kept, &mut call_env, visited, scan);
        }
        ExprKind::OpRef(op) => {
            if is_kept(*op) {
                return;
            }
            let Some(def) = ops.get(op.index()) else {
                return;
            };
            let frame = vec![None; def.params.len()];
            let key = (*op, frame.clone());
            if !visited.insert(key) {
                return;
            }
            if visited.len() > MAX_VISITED_CALLS {
                scan.reads_config = true;
                scan.reads_all_jvm = true;
                return;
            }
            let mut call_env = vec![frame];
            walk_scan(&def.body, names, ops, is_kept, &mut call_env, visited, scan);
        }
        ExprKind::Let(group, body) => {
            env.push(vec![None; group.defs.len()]);
            for (idx, def) in group.defs.iter().enumerate() {
                if def.params.is_empty() {
                    let val = static_string_expr(&def.body, names, ops, env, MAX_STATIC_DEPTH);
                    if let Some(frame) = env.last_mut() {
                        frame[idx] = val;
                    }
                    walk_scan(&def.body, names, ops, is_kept, env, visited, scan);
                } else {
                    env.push(vec![None; def.params.len()]);
                    walk_scan(&def.body, names, ops, is_kept, env, visited, scan);
                    env.pop();
                }
            }
            walk_scan(body, names, ops, is_kept, env, visited, scan);
            env.pop();
        }
        ExprKind::Lambda(lam) => {
            env.push(vec![None; lam.params as usize]);
            walk_scan(&lam.body, names, ops, is_kept, env, visited, scan);
            env.pop();
        }
        ExprKind::Quant(_, binds, body)
        | ExprKind::FuncCons(binds, body)
        | ExprKind::SetMap(body, binds) => {
            for b in binds {
                walk_scan(&b.set, names, ops, is_kept, env, visited, scan);
            }
            for b in binds {
                env.push(vec![None; b.n as usize]);
            }
            walk_scan(body, names, ops, is_kept, env, visited, scan);
            for _ in binds {
                env.pop();
            }
        }
        ExprKind::Choose(bind, body) | ExprKind::SetFilter(bind, body) => {
            walk_scan(&bind.set, names, ops, is_kept, env, visited, scan);
            env.push(vec![None; bind.n as usize]);
            walk_scan(body, names, ops, is_kept, env, visited, scan);
            env.pop();
        }
        ExprKind::Except(base, specs) => {
            walk_scan(base, names, ops, is_kept, env, visited, scan);
            for (path, val) in specs {
                for el in path {
                    if let crate::hir::PathEl::Idx(xs) = el {
                        for x in xs {
                            walk_scan(x, names, ops, is_kept, env, visited, scan);
                        }
                    }
                }
                env.push(vec![None]);
                walk_scan(val, names, ops, is_kept, env, visited, scan);
                env.pop();
            }
        }
        _ => {
            e.each_child(&mut |child| {
                walk_scan(child, names, ops, is_kept, env, visited, scan);
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evaluation::AfterAssigned;
    use crate::startup::{ExpansionPolicy, IntegerPolicy, WalkOptions};

    fn bfs_options() -> CheckerOptions {
        CheckerOptions {
            admission: StateAdmission::Fingerprint,
            expansion: ExpansionPolicy::StopOnViolation,
            integers: IntegerPolicy::Math,
            after_assigned: AfterAssigned::Test,
            workers: 1,
            fp: None,
            seed: None,
            check_deadlock: true,
            max_set_size: 1_000_000,
            walk: None,
        }
    }

    fn sim_options(kind: WalkKind, depth: u64, traces: i64, seed: Option<u64>) -> CheckerOptions {
        CheckerOptions {
            admission: StateAdmission::RandomWalk,
            walk: Some(WalkOptions {
                kind,
                traces,
                depth,
                seed,
            }),
            ..bfs_options()
        }
    }

    #[test]
    fn classifies_run_constants_and_excludes_dynamic_keys() {
        assert_eq!(classify_tlc_get_key("config"), Some(RunConstantKey::Config));
        assert_eq!(
            classify_tlc_get_key("-Dtlc2.tool.impl.Tool.cdot"),
            Some(RunConstantKey::JvmProperty)
        );
        assert_eq!(
            classify_tlc_get_key("-Dcustom.flag"),
            Some(RunConstantKey::JvmProperty)
        );
        assert_eq!(
            classify_tlc_get_key("-D"),
            Some(RunConstantKey::JvmProperty)
        );

        for dynamic in [
            "level",
            "distinct",
            "generated",
            "diameter",
            "queue",
            "duration",
            "stats",
            "action",
            "spec",
            "revision",
            "all",
            "all:named",
            "s:reg",
            "other",
            "",
        ] {
            assert_eq!(classify_tlc_get_key(dynamic), None, "key {dynamic:?}");
        }
    }

    #[test]
    fn resolves_jvm_properties_under_native_and_java_profiles() {
        let cfg = bfs_options();

        let native = JvmProperties::default();
        let rc = RunConstants::new(&native, &cfg);
        assert_eq!(
            rc.resolve_jvm_property("-Dtlc2.tool.impl.Tool.cdot"),
            Ok(RunConstantValue::Str("true".into()))
        );
        assert_eq!(
            rc.resolve_jvm_property("-Dmy.unset"),
            Ok(RunConstantValue::Str("-Dmy.unset".into()))
        );
        assert_eq!(
            rc.resolve_jvm_property("-D"),
            Err(RunConstantError::Eval("key can't be empty".into()))
        );
        assert!(matches!(
            rc.resolve_jvm_property("-Djava.version"),
            Err(RunConstantError::Unsupported(_))
        ));
        assert!(matches!(
            rc.resolve_jvm_property("-Dtlc2.unknown"),
            Err(RunConstantError::Unsupported(_))
        ));

        let mut java = JvmProperties::java();
        java.set("my.prop", "hello");
        let rc_java = RunConstants::new(&java, &cfg);
        assert_eq!(
            rc_java.resolve_jvm_property("-Dtlc2.tool.impl.Tool.cdot"),
            Ok(RunConstantValue::Str("-Dtlc2.tool.impl.Tool.cdot".into()))
        );
        assert_eq!(
            rc_java.resolve_jvm_property("-Dmy.prop"),
            Ok(RunConstantValue::Str("hello".into()))
        );
    }

    #[test]
    fn resolves_bfs_config_fields() {
        let jvm = JvmProperties::default();
        let mut cfg = bfs_options();
        cfg.workers = 4;
        cfg.check_deadlock = false;
        let rc = RunConstants::new(&jvm, &cfg);

        assert_eq!(rc.config_domain(), BFS_CONFIG_DOMAIN);
        assert_eq!(
            rc.resolve_config_field("mode"),
            Ok((ConfigField::Mode, RunConstantValue::Str("bfs".into())))
        );
        assert_eq!(
            rc.resolve_config_field("deadlock"),
            Ok((ConfigField::Deadlock, RunConstantValue::Bool(false)))
        );
        assert_eq!(
            rc.resolve_config_field("worker"),
            Ok((ConfigField::Worker, RunConstantValue::Int(4)))
        );
        assert!(matches!(
            rc.resolve_config_field("seed"),
            Err(RunConstantError::Unsupported(_))
        ));
        assert!(matches!(
            rc.resolve_config_field("fingerprint"),
            Err(RunConstantError::Unsupported(_))
        ));
        assert!(matches!(
            rc.resolve_config_field("install"),
            Err(RunConstantError::Unsupported(_))
        ));
        assert!(matches!(
            rc.resolve_config_field("sched"),
            Err(RunConstantError::Eval(_))
        ));
        assert!(matches!(
            rc.resolve_config_field("bogus"),
            Err(RunConstantError::Eval(_))
        ));

        cfg.seed = Some(42);
        cfg.fp = Some(0);
        let rc_seeded = RunConstants::new(&jvm, &cfg);
        assert_eq!(
            rc_seeded.resolve_config_field("seed"),
            Ok((ConfigField::Seed, RunConstantValue::Str("42".into())))
        );
        assert_eq!(
            rc_seeded.resolve_config_field("fingerprint"),
            Ok((
                ConfigField::Fingerprint,
                RunConstantValue::Str(warpspec_modules::fp64::POLYS[0].to_string())
            ))
        );
    }

    #[test]
    fn resolves_simulate_and_generate_config_fields() {
        let jvm = JvmProperties::default();
        let cfg = sim_options(WalkKind::Simulate, 7, 12, Some(99));
        let rc = RunConstants::new(&jvm, &cfg);

        assert_eq!(rc.config_domain(), SIMULATE_CONFIG_DOMAIN);
        assert_eq!(
            rc.resolve_config_field("mode"),
            Ok((ConfigField::Mode, RunConstantValue::Str("simulate".into())))
        );
        assert_eq!(
            rc.resolve_config_field("depth"),
            Ok((ConfigField::Depth, RunConstantValue::Int(7)))
        );
        assert_eq!(
            rc.resolve_config_field("traces"),
            Ok((ConfigField::Traces, RunConstantValue::Int(12)))
        );
        assert_eq!(
            rc.resolve_config_field("seed"),
            Ok((ConfigField::Seed, RunConstantValue::Str("99".into())))
        );
        assert_eq!(
            rc.resolve_config_field("sched"),
            Ok((ConfigField::Sched, RunConstantValue::Str("random".into())))
        );
        assert_eq!(
            rc.resolve_config_field("aril"),
            Ok((ConfigField::Aril, RunConstantValue::Str("0".into())))
        );
        assert!(matches!(
            rc.resolve_config_field("fingerprint"),
            Err(RunConstantError::Eval(_))
        ));

        let gen_cfg = sim_options(WalkKind::Generate, i32::MAX as u64, 5, None);
        let rc_gen = RunConstants::new(&jvm, &gen_cfg);
        assert_eq!(
            rc_gen.resolve_config_field("mode"),
            Ok((ConfigField::Mode, RunConstantValue::Str("generate".into())))
        );
        assert_eq!(
            rc_gen.resolve_config_field("depth"),
            Ok((ConfigField::Depth, RunConstantValue::Int(-1)))
        );
        assert!(matches!(
            rc_gen.resolve_config_field("seed"),
            Err(RunConstantError::Unsupported(_))
        ));
    }

    #[test]
    fn resolve_outcome_distinguishes_values_eval_errors_and_unsupported() {
        let jvm = JvmProperties::default();
        let cfg = bfs_options();
        let rc = RunConstants::new(&jvm, &cfg);

        assert_eq!(
            rc.resolve_outcome(&RunConstant::ConfigField(ConfigField::Mode)),
            Ok(RunConstantOutcome::Value(RunConstantValue::Str(
                "bfs".into()
            )))
        );
        assert!(matches!(
            rc.resolve_outcome(&RunConstant::ConfigField(ConfigField::Sched)),
            Ok(RunConstantOutcome::EvalError(_))
        ));
        assert!(
            rc.resolve_outcome(&RunConstant::ConfigField(ConfigField::Install))
                .is_err()
        );
        assert!(matches!(
            rc.resolve_outcome(&RunConstant::JvmProperty("-D".into())),
            Ok(RunConstantOutcome::EvalError(_))
        ));
        assert_eq!(
            rc.resolve_outcome(&RunConstant::ConfigDomain),
            Ok(RunConstantOutcome::Value(RunConstantValue::StrSet(
                BFS_CONFIG_DOMAIN.iter().map(|s| (*s).into()).collect()
            )))
        );
    }

    #[test]
    fn scan_and_runtime_observation_track_concat_operator_args_and_dynamic_keys() {
        use crate::evaluation::Startup;
        use crate::hir::{Expr, ExprKind, Literal, LocalSlot, NameTable, OpDef, OpId, Reference};
        use crate::order::Interner;

        let interner = Interner::default();
        let table = NameTable::default();
        let n_con = table.name(&interner, "con");
        let n_fig = table.name(&interner, "fig");
        let n_d = table.name(&interner, "-D");
        let n_foo = table.name(&interner, "my.foo");
        let n_level = table.name(&interner, "level");
        let names = table.recorded();

        let make_concat_config = || {
            Expr::new(ExprKind::Builtin(
                BuiltinId::Concat,
                vec![
                    Expr::new(ExprKind::Lit(Literal::Str(n_con))),
                    Expr::new(ExprKind::Lit(Literal::Str(n_fig))),
                ],
            ))
        };
        let make_concat_jvm = || {
            Expr::new(ExprKind::Builtin(
                BuiltinId::Concat,
                vec![
                    Expr::new(ExprKind::Lit(Literal::Str(n_d))),
                    Expr::new(ExprKind::Lit(Literal::Str(n_foo))),
                ],
            ))
        };
        let tlc_get_concat_config = Expr::new(ExprKind::Builtin(
            BuiltinId::TlcGet,
            vec![make_concat_config()],
        ));
        let tlc_get_concat_jvm = Expr::new(ExprKind::Builtin(
            BuiltinId::TlcGet,
            vec![make_concat_jvm()],
        ));
        let tlc_get_level = Expr::new(ExprKind::Builtin(
            BuiltinId::TlcGet,
            vec![Expr::new(ExprKind::Lit(Literal::Str(n_level)))],
        ));
        let tlc_get_var = Expr::new(ExprKind::Builtin(
            BuiltinId::TlcGet,
            vec![Expr::new(ExprKind::Var(crate::hir::VarId::from_index(0)))],
        ));

        // ReadKey(k) == TLCGet(k)
        let read_key_op = OpDef {
            name: "ReadKey".into(),
            literal_body: false,
            written_operands: None,
            params: vec![0],
            body: Expr::new(ExprKind::Builtin(
                BuiltinId::TlcGet,
                vec![Expr::with_reference(
                    ExprKind::Local(LocalSlot { depth: 0, idx: 0 }),
                    Reference::direct(),
                )],
            )),
            constant: false,
            startup: Startup::PerUse,
            startup_reads_state: false,
            least_level: 0,
            read_once: Vec::new(),
            uses_cfg_replace: false,
            recursive: false,
            library: false,
            rec_fn: false,
            rec_dom_owner: None,
        };
        let ops = vec![read_key_op];

        assert!(expr_is_static_run_constant_tlc_get(
            &tlc_get_concat_config,
            &names,
            &ops
        ));
        assert!(expr_is_static_run_constant_tlc_get(
            &tlc_get_concat_jvm,
            &names,
            &ops
        ));
        assert!(!expr_is_static_run_constant_tlc_get(
            &tlc_get_level,
            &names,
            &ops
        ));
        assert!(!expr_is_static_run_constant_tlc_get(
            &tlc_get_var,
            &names,
            &ops
        ));

        // Passing constant strings into ReadKey(k) is recognized as non-runtime and scanned accurately
        let call_config = Expr::with_reference(
            ExprKind::Call(OpId::from_index(0), vec![make_concat_config()]),
            Reference::direct(),
        );
        let call_jvm = Expr::with_reference(
            ExprKind::Call(OpId::from_index(0), vec![make_concat_jvm()]),
            Reference::direct(),
        );
        assert!(!roots_observe_runtime(
            &names,
            &ops,
            [&call_config, &call_jvm]
        ));
        assert!(roots_observe_runtime(&names, &ops, [&tlc_get_level]));
        assert!(roots_observe_runtime(&names, &ops, [&tlc_get_var]));

        let scan_cfg = scan_run_constants(&names, &ops, [&call_config], |_| false);
        assert!(scan_cfg.reads_config);
        assert!(!scan_cfg.reads_all_jvm);
        assert!(scan_cfg.jvm_keys.is_empty());

        let scan_jvm = scan_run_constants(&names, &ops, [&call_jvm], |_| false);
        assert!(!scan_jvm.reads_config);
        assert!(!scan_jvm.reads_all_jvm);
        assert_eq!(
            scan_jvm.jvm_keys.into_iter().collect::<Vec<_>>(),
            vec!["-Dmy.foo".to_string()]
        );

        let scan_dyn = scan_run_constants(&names, &ops, [&tlc_get_var], |_| false);
        assert!(scan_dyn.reads_config);
        assert!(scan_dyn.reads_all_jvm);
    }
}
