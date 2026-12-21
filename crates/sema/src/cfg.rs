//! Shared TLC `.cfg` parsing, operator tables, and normalized override entries.
//!
//! TLC reads `X = [M]v` as the value `v` for the definition `X` of module `M`, which replaces
//! `X`'s body wherever `M` is extended or instantiated, as `X <-[M] Y` replaces it by the
//! definition `Y`.
//!
//! TLC reads `F(a, b) = v` for an operator constant `F` as a table, which a call `F(x, y)`
//! looks up: the first entry for the arguments gives the value, and a call with arguments no
//! entry names is an error.

use std::collections::BTreeSet;
use std::fmt;
use std::path::Path;
use std::sync::Arc;

use warpspec_syntax::cfg::{self as syntax, Config, Constant, Name};
use warpspec_syntax::lower::{Ast, Def, Module};

pub use warpspec_syntax::cfg::Value;

/// Errors raised while parsing or validating a TLC `.cfg` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CfgError {
    /// A syntax or semantic `.cfg` error that TLC reports as a configuration error.
    Config(String),
    /// A numeral outside TLC's 32-bit integers (reported as a general error under `--tlc-ints`).
    TooBig(String),
    /// A valid TLC `.cfg` construct that the lowering consumer does not support.
    Unsupported(String),
}

impl fmt::Display for CfgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CfgError::Config(m) | CfgError::Unsupported(m) => f.write_str(m),
            CfgError::TooBig(n) => write!(f, "numeral {n} is outside TLC's 32-bit integers"),
        }
    }
}

impl std::error::Error for CfgError {}

/// `X = [M]v`: the value `v` of module `M`'s definition `X`.
#[derive(Debug, Clone)]
pub struct ScopedValue {
    pub module: String,
    pub name: String,
    pub value: Value,
}

/// The entries `F(a, b) = v` for one operator constant `F`, in order.
#[derive(Debug, Clone)]
pub struct Table {
    pub name: String,
    /// How many arguments every entry gives.
    pub arity: usize,
    /// Each entry's arguments and value.
    pub rows: Vec<(Vec<Value>, Value)>,
}

/// The cfg's sections normalized with TLC's last-entry-wins table rules, keeping scoped
/// values apart.
#[derive(Debug, Clone)]
pub struct CfgBase {
    pub spec: Option<String>,
    pub init: Option<String>,
    pub next: Option<String>,
    /// The unscoped `X = v`, in order (last entry per key kept).
    pub constants: Vec<(String, Value)>,
    /// The unscoped `X <- Y`, in order (last entry per key kept).
    pub substitutions: Vec<(String, String)>,
    /// Each `X <-[M] Y`, as `(M, X, Y)` (last entry per `(M, X)` kept).
    pub scoped_substitutions: Vec<(String, String, String)>,
    /// The `F(a, b) = v` tables, in the order of each `F`'s first entry.
    pub tables: Vec<Table>,
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub symmetry: Option<String>,
    pub view: Option<String>,
    /// `ALIAS`: the operator each counterexample state is printed through.
    pub alias: Option<String>,
    /// `POSTCONDITION`s, in order.
    pub postconditions: Vec<String>,
    /// `_POSSIBLE`s, in order.
    pub possible: Vec<String>,
    /// `_RL_REWARD`: reward operator validated by TLC's `SpecProcessor` and evaluated only by
    /// TLC's RL simulation worker.
    pub rl_reward: Option<String>,
    pub check_deadlock: bool,
}

impl CfgBase {
    /// Operators evaluated during search, excluding trace and postcondition finalizers
    pub fn search_roots(&self) -> impl Iterator<Item = &str> {
        let defaults = self.spec.is_none();
        [
            self.spec.as_deref(),
            self.init.as_deref().or(defaults.then_some("Init")),
            self.next.as_deref().or(defaults.then_some("Next")),
            self.symmetry.as_deref(),
            self.view.as_deref(),
        ]
        .into_iter()
        .flatten()
        .chain(self.invariants.iter().map(String::as_str))
        .chain(self.properties.iter().map(String::as_str))
        .chain(self.constraints.iter().map(String::as_str))
        .chain(self.action_constraints.iter().map(String::as_str))
        .chain(self.possible.iter().map(String::as_str))
    }

    /// The names of the operators the cfg has TLC evaluate: its SPECIFICATION, INIT, NEXT,
    /// INVARIANTs, PROPERTYs, CONSTRAINTs, ACTION_CONSTRAINTs, SYMMETRY, VIEW, ALIAS,
    /// POSTCONDITIONs and `_POSSIBLE`s.
    pub fn named(&self) -> impl Iterator<Item = &str> {
        [
            &self.spec,
            &self.init,
            &self.next,
            &self.symmetry,
            &self.view,
            &self.alias,
        ]
        .into_iter()
        .flatten()
        .chain(&self.invariants)
        .chain(&self.properties)
        .chain(&self.constraints)
        .chain(&self.action_constraints)
        .chain(&self.postconditions)
        .chain(&self.possible)
        .map(String::as_str)
    }
}

/// A parsed and lowered cfg.
#[derive(Debug, Clone)]
pub struct Cfg {
    pub base: CfgBase,
    pub scoped_values: Vec<ScopedValue>,
}

/// Whether `n` is a plain identifier, not a qualified name `I!D`, an operator symbol such as
/// `++`, or a number.
pub fn plain(n: &Name) -> bool {
    n.as_str().chars().all(|c| c.is_alphanumeric() || c == '_')
        && n.as_str().chars().any(|c| c.is_alphabetic())
}

/// A cfg as TLC reads it before parsing the spec, its entries not yet checked against what
/// the evaluator supports.
pub struct ParsedCfg {
    config: Config,
    tables: Vec<Table>,
}

/// Reads and parses the cfg in `path`. A cfg that does not parse, or gives a table entries of
/// different arities, is rejected before the model is loaded
pub fn parse_file(path: &Path, integers: crate::IntegerPolicy) -> Result<ParsedCfg, CfgError> {
    let config = syntax::parse_file_with_range(path, integers.range()).map_err(|e| {
        match syntax::out_of_range_numeral(&e.diagnostic) {
            Some(numeral) if integers == crate::IntegerPolicy::Tlc32 => {
                CfgError::TooBig(numeral.to_string())
            }
            Some(numeral) => {
                CfgError::Unsupported(format!("integer {numeral} exceeds the signed 64-bit range"))
            }
            None => CfgError::Config(e.to_string()),
        }
    })?;
    let tables = tables(&config)?;
    Ok(ParsedCfg { config, tables })
}

impl ParsedCfg {
    /// Lowers the parsed cfg, refusing entries not supported by the generator.
    pub fn lower(self) -> Result<Cfg, CfgError> {
        from_config_with_tables(self.config, self.tables)
    }

    /// Access the raw parsed `warpspec_syntax::cfg::Config`.
    pub fn raw(&self) -> &Config {
        &self.config
    }
}

/// The unscoped `F(a, b) = v` entries, grouped by `F`.
pub fn tables(c: &Config) -> Result<Vec<Table>, CfgError> {
    let mut tables: Vec<Table> = Vec::new();
    for entry in &c.constants {
        let Constant::Point {
            name,
            args,
            module: None,
            value,
        } = entry
        else {
            continue;
        };
        let row = (args.clone(), value.clone());
        match tables.iter_mut().find(|t| t.name == name.as_str()) {
            Some(t) if t.arity != args.len() => {
                return Err(CfgError::Config(format!(
                    "the cfg gives the operator {name} {} and {} arguments",
                    t.arity,
                    args.len()
                )));
            }
            Some(t) => t.rows.push(row),
            None => tables.push(Table {
                name: name.as_str().to_string(),
                arity: args.len(),
                rows: vec![row],
            }),
        }
    }
    Ok(tables)
}

/// Keeps only the last entry for each key in one of TLC's override tables: values `X = v` and
/// substitutions `X <- Y` by name, and each module's `X = [M]v` and `X <-[M] Y` by module and
/// name. The later entry keeps its position in the order of winning entries.
pub fn last_by<T, K: PartialEq>(entries: impl Iterator<Item = T>, key: impl Fn(&T) -> K) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for e in entries {
        let k = key(&e);
        out.retain(|o| key(o) != k);
        out.push(e);
    }
    out
}

/// Lowers a parsed `Config` into [`Cfg`], preserving operator point tables and refusing
/// unsupported constructs.
pub fn from_config(c: Config) -> Result<Cfg, CfgError> {
    let tbls = tables(&c)?;
    from_config_with_tables(c, tbls)
}

fn from_config_with_tables(c: Config, tbls: Vec<Table>) -> Result<Cfg, CfgError> {
    if let Some(n) = &c.periodic {
        return Err(CfgError::Unsupported(format!(
            "_PERIODIC {n} is not supported"
        )));
    }
    for entry in &c.constants {
        let name = entry.name();
        match entry {
            Constant::Point {
                module: Some(m), ..
            } => {
                return Err(CfgError::Unsupported(format!(
                    "CONSTANT {name}(..) = [{m}] v: a value of module {m}'s operator at given arguments is not supported"
                )));
            }
            Constant::Replace { by, .. } if !plain(by) && !by.is_operator_symbol() => {
                return Err(CfgError::Unsupported(format!(
                    "CONSTANT {name} <- {by}: a replacement by {by}, which is not a plain name, is not supported"
                )));
            }
            // `++ <- Plus`, `++ <- **` and `++ <-[M] Plus` replace the definition of the
            // operator `++`, which the lowered modules name by its symbol
            Constant::Replace { .. } if name.is_operator_symbol() => {}
            _ if !plain(name) => {
                return Err(CfgError::Unsupported(format!(
                    "CONSTANT {name}: an entry for {name}, which is not a plain name, is not supported"
                )));
            }
            _ => {}
        }
    }
    let s = |n: &Name| n.as_str().to_string();
    let names = |v: &[Name]| v.iter().map(s).collect::<Vec<_>>();
    Ok(Cfg {
        base: CfgBase {
            spec: c.specification.as_ref().map(s),
            init: c.init.as_ref().map(s),
            next: c.next.as_ref().map(s),
            constants: last_by(c.values().map(|(n, v)| (s(n), v.clone())), |(n, _)| {
                n.clone()
            }),
            substitutions: last_by(c.replacements().map(|(x, y)| (s(x), s(y))), |(x, _)| {
                x.clone()
            }),
            scoped_substitutions: last_by(
                c.scoped_replacements().map(|(m, x, y)| (s(m), s(x), s(y))),
                |(m, x, _)| (m.clone(), x.clone()),
            ),
            tables: tbls,
            invariants: names(&c.invariants),
            properties: names(&c.properties),
            constraints: names(&c.constraints),
            action_constraints: names(&c.action_constraints),
            symmetry: c.symmetry.as_ref().map(s),
            view: c.view.as_ref().map(s),
            alias: c.alias.as_ref().map(s),
            postconditions: names(&c.postconditions),
            possible: names(&c.possible),
            rl_reward: c.rl_reward.as_ref().map(s),
            check_deadlock: c.check_deadlock(),
        },
        scoped_values: last_by(
            c.scoped_values().map(|(m, x, v)| ScopedValue {
                module: s(m),
                name: s(x),
                value: v.clone(),
            }),
            |v| (v.module.clone(), v.name.clone()),
        ),
    })
}

/// The name the definition `X` of module `M` reads its cfg value under; no TLA+ name holds `[`.
pub fn value_name(module: &str, name: &str) -> String {
    format!("[{module}]{name}")
}

/// The prefix of [`def_value_name`], which no TLA+ name holds
const DEF_VALUE: &str = "[=]";

/// The name of the constant holding the value the cfg gives the definition `name`.
pub fn def_value_name(name: &str) -> String {
    format!("{DEF_VALUE}{name}")
}

/// Whether `n` names the constant holding the value the cfg gives a definition, which the
/// definition's body then reads in place of the body the module wrote
pub fn is_def_value_name(n: &str) -> bool {
    n.starts_with(DEF_VALUE)
}

/// The name of the constant that holds the table of the operator `name`, as a function from
/// the tuple of its arguments.
pub fn table_name(name: &str) -> String {
    format!("[cfg]{name}")
}

/// Defines `[cfg]F(p1, ..., pn) == [cfg]F[<<p1, ..., pn>>]` beside the declaration of the
/// operator constant `F`, and gives its name, which replaces `F`. TLC refuses a table for a
/// name the spec does not declare, and one whose arity is not the declared one.
pub fn install_table(modules: &mut [Module], t: &Table) -> Result<String, CfgError> {
    let Some(md) = modules.iter_mut().find(|m| m.constants.contains(&t.name)) else {
        let defined = modules
            .iter()
            .any(|m| m.defs.iter().any(|d| d.name == t.name));
        return Err(if defined {
            CfgError::Unsupported(format!(
                "CONSTANT {}(..) = v: a value of the definition {} at given arguments is not supported",
                t.name, t.name
            ))
        } else {
            CfgError::Config(format!(
                "the cfg gives a value of {} at given arguments, but the spec declares no constant {}",
                t.name, t.name
            ))
        });
    };
    let declared = md.constant_arity.get(&t.name).copied().unwrap_or(0);
    if declared != t.arity {
        return Err(CfgError::Config(format!(
            "the cfg gives the operator {} {} arguments, but the spec declares it with {declared}",
            t.name, t.arity
        )));
    }
    let name = table_name(&t.name);
    let params: Vec<String> = (1..=t.arity).map(|i| format!("p{i}")).collect();
    let args = params.iter().cloned().map(Ast::Ident).collect();
    md.defs.push(Arc::new(Def {
        name: format!("{name}()"),
        op_arity: vec![0; t.arity],
        params,
        body: Ast::App(Box::new(Ast::Ident(name.clone())), vec![Ast::Tuple(args)]),
        in_recursive: false,
        origin: None,
        instance: Default::default(),
    }));
    Ok(format!("{name}()"))
}

/// The definition `x <- y` names when `y` is one of TLA+'s built-in constant operators, which
/// TLC takes on the right of a substitution as it takes a definition: `[cfg]y == y`, beside
/// the declaration or definition of `x`, else in the root module, and its name. `None` when
/// `y` is no such operator or is already defined by a module.
pub fn install_builtin_subst(modules: &mut [Module], x: &str, y: &str) -> Option<String> {
    let body = match y {
        "TRUE" => Ast::Bool(true),
        "FALSE" => Ast::Bool(false),
        "BOOLEAN" | "STRING" => Ast::Ident(y.to_string()),
        _ => return None,
    };
    if modules.iter().any(|m| m.defs.iter().any(|d| d.name == y)) {
        return None;
    }
    let at = modules
        .iter()
        .position(|m| m.constants.iter().any(|c| c == x) || m.defs.iter().any(|d| d.name == x))
        .or(modules.len().checked_sub(1))?;
    let md = &mut modules[at];
    let name = table_name(y);
    if !md.defs.iter().any(|d| d.name == name) {
        md.defs.push(Arc::new(Def {
            name: name.clone(),
            op_arity: vec![],
            params: vec![],
            body,
            in_recursive: false,
            origin: None,
            instance: Default::default(),
        }));
    }
    Some(name)
}

/// The strings and model values of a parsed [`Config`], in the order TLC interns them before
/// reading the spec's names.
pub fn cfg_names(cfg: &Config) -> Vec<String> {
    fn values(v: &Value, out: &mut Vec<String>) {
        match v {
            Value::Str(s) | Value::Model(s) => out.push(s.clone()),
            Value::Set(xs) | Value::Tuple(xs) => xs.iter().for_each(|x| values(x, out)),
            Value::Int(_) | Value::Bool(_) => {}
        }
    }
    let mut names = Vec::new();
    for c in &cfg.constants {
        match c {
            Constant::Value { value, .. } => values(value, &mut names),
            Constant::Point { args, value, .. } => {
                args.iter().for_each(|a| values(a, &mut names));
                values(value, &mut names);
            }
            Constant::Replace { .. } => {}
        }
    }
    names
}

/// Every model value named in a [`CfgBase`] and its [`ScopedValue`]s.
pub fn cfg_models(cfg: &CfgBase, scoped: &[ScopedValue]) -> BTreeSet<String> {
    fn walk(v: &Value, out: &mut BTreeSet<String>) {
        match v {
            Value::Model(m) => {
                out.insert(m.clone());
            }
            Value::Set(xs) | Value::Tuple(xs) => xs.iter().for_each(|x| walk(x, out)),
            Value::Int(_) | Value::Str(_) | Value::Bool(_) => {}
        }
    }
    let mut out = BTreeSet::new();
    for (_, v) in &cfg.constants {
        walk(v, &mut out);
    }
    for s in scoped {
        walk(&s.value, &mut out);
    }
    for t in &cfg.tables {
        for (args, v) in &t.rows {
            for a in args {
                walk(a, &mut out);
            }
            walk(v, &mut out);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cfg_names_walks_values_and_points_in_order() {
        let c = syntax::parse(
            "Main.cfg",
            "CONSTANTS\n  A = {\"s1\", m1}\n  F(<<\"k\">>) = m2\n  B <- C\nINIT Init\n",
        )
        .unwrap();
        assert_eq!(cfg_names(&c), vec!["s1", "m1", "k", "m2"]);
    }

    #[test]
    fn last_by_keeps_last_entry_for_each_key_in_order() {
        let out = last_by(
            [("A", 1), ("B", 2), ("A", 3), ("C", 4)].into_iter(),
            |(k, _)| *k,
        );
        assert_eq!(out, vec![("B", 2), ("A", 3), ("C", 4)]);
    }

    #[test]
    fn from_config_preserves_operator_point_tables() {
        let parsed =
            syntax::parse("Main.cfg", "CONSTANTS\n  F(1) = 2\n  F(2) = 3\nINIT Init\n").unwrap();
        let cfg = from_config(parsed).unwrap();
        assert_eq!(cfg.base.tables.len(), 1);
        assert_eq!(cfg.base.tables[0].name, "F");
        assert_eq!(cfg.base.tables[0].arity, 1);
        assert_eq!(cfg.base.tables[0].rows.len(), 2);
    }
}
