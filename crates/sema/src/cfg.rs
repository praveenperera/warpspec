//! Shared TLC `.cfg` parsing, operator tables, and normalized override entries.
//!
//! TLC reads `X = [M]v` as the value `v` for the definition `X` of module `M`, which replaces
//! `X`'s body wherever `M` is extended or instantiated, as `X <-[M] Y` replaces it by the
//! definition `Y`.
//!
//! TLC reads `F(a, b) = v` for an operator constant `F` as a table, which a call `F(x, y)`
//! looks up: the first entry for the arguments gives the value, and a call with arguments no
//! entry names is an error.

use std::collections::{BTreeSet, HashSet};
use std::fmt;
use std::path::Path;

use warpspec_syntax::cfg::{self as syntax, Config, Constant, Name};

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
    /// A row `F(a) = v` after a value `F = v` of the same name, where TLC's cfg reader stops
    /// on a ClassCastException (exit 255) that no engine reproduces
    TableRowAfterValue { name: String },
}

impl fmt::Display for CfgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CfgError::Config(m) | CfgError::Unsupported(m) => f.write_str(m),
            CfgError::TooBig(n) => write!(f, "numeral {n} is outside TLC's 32-bit integers"),
            CfgError::TableRowAfterValue { name } => write!(
                f,
                "CONSTANT {name}(..) = v after CONSTANT {name} = v, where TLC stops reading the cfg on a ClassCastException"
            ),
        }
    }
}

impl std::error::Error for CfgError {}

/// `X = [M]v`: the value `v` of module `M`'s definition `X`.
#[derive(Debug, Clone)]
pub struct ScopedValue {
    pub module: String,
    pub name: String,
    pub value: ScopedAssignment,
}

/// The value installed on a module body
#[derive(Debug, Clone)]
pub enum ScopedAssignment {
    /// One value for all uses
    Scalar(Value),
    /// One row per argument tuple
    Table(Table),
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

impl Table {
    fn first(name: &Name, args: &[Value], value: &Value) -> Self {
        Self {
            name: name.as_str().to_owned(),
            arity: args.len(),
            rows: vec![(args.to_vec(), value.clone())],
        }
    }

    fn append(&mut self, args: &[Value], value: &Value) -> Result<(), CfgError> {
        if self.arity != args.len() {
            return Err(CfgError::Config(format!(
                "the cfg gives the operator {} {} and {} arguments",
                self.name,
                self.arity,
                args.len()
            )));
        }
        self.rows.push((args.to_vec(), value.clone()));
        Ok(())
    }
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
    identifier(n.as_str())
}

fn identifier(s: &str) -> bool {
    s.chars().all(|c| c.is_alphanumeric() || c == '_') && s.chars().any(|c| c.is_alphabetic())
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
    parsed(
        syntax::parse_file_with_range(path, integers.range()),
        integers,
    )
}

/// Parses and validates a configuration supplied as text, using the given diagnostic name.
pub fn parse_source(name: &str, src: &str, tlc_ints: bool) -> Result<ParsedCfg, CfgError> {
    let integers = crate::IntegerPolicy::from_tlc_flag(tlc_ints);
    parsed(
        syntax::parse_with_range(name, src, integers.range()),
        integers,
    )
}

fn parsed(
    result: Result<Config, syntax::Error>,
    integers: crate::IntegerPolicy,
) -> Result<ParsedCfg, CfgError> {
    let config = result.map_err(|e| match syntax::out_of_range_numeral(&e.diagnostic) {
        Some(numeral) if integers == crate::IntegerPolicy::Tlc32 => {
            CfgError::TooBig(numeral.to_string())
        }
        Some(numeral) => {
            CfgError::Unsupported(format!("integer {numeral} exceeds the signed 64-bit range"))
        }
        None => CfgError::Config(e.to_string()),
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

/// The unscoped `F(a, b) = v` entries, grouped by `F`. TLC's cfg reader adds a row to the
/// value an earlier `F = v` gave `F` and fails on that value, which is no table, so a row
/// after such a value is refused
pub fn tables(c: &Config) -> Result<Vec<Table>, CfgError> {
    let mut tables: Vec<Table> = Vec::new();
    let mut valued: HashSet<&str> = HashSet::new();
    for entry in &c.constants {
        let (name, args, value) = match entry {
            Constant::Value {
                name, module: None, ..
            } => {
                valued.insert(name.as_str());
                continue;
            }
            Constant::Point {
                name,
                args,
                module: None,
                value,
            } => (name, args, value),
            Constant::Value { .. } | Constant::Point { .. } | Constant::Replace { .. } => continue,
        };
        if valued.contains(name.as_str()) {
            return Err(CfgError::TableRowAfterValue {
                name: name.as_str().to_string(),
            });
        }
        match tables.iter_mut().find(|t| t.name == name.as_str()) {
            Some(t) => t.append(args, value)?,
            None => tables.push(Table::first(name, args, value)),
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
    for entry in &c.constants {
        let name = entry.name();
        match entry {
            Constant::Replace { by, .. } if !plain(by) && !by.is_operator_symbol() => {
                return Err(CfgError::Unsupported(format!(
                    "CONSTANT {name} <- {by}: a replacement by {by}, which is not a plain name, is not supported"
                )));
            }
            // `++ <- Plus`, `++ <- **` and `++ <-[M] Plus` replace the definition of the
            // operator `++`, which the lowered modules name by its symbol
            Constant::Replace { .. } if name.is_operator_symbol() => {}
            // `\oplus = [M] v` sets the body of `M`'s `\oplus` with no check of the name,
            // so a synonym such as `(+)` sets nothing
            Constant::Value {
                module: Some(_), ..
            } if name.is_operator_symbol() => {}
            _ if !name.as_str().split('!').all(identifier) => {
                return Err(CfgError::Unsupported(format!(
                    "CONSTANT {name}: an entry for {name}, which is not a plain name, is not supported"
                )));
            }
            _ => {}
        }
    }
    let s = |n: &Name| n.as_str().to_string();
    let names = |v: &[Name]| v.iter().map(s).collect::<Vec<_>>();
    let mut scoped_values: Vec<ScopedValue> = Vec::new();
    for entry in &c.constants {
        let (module, name, value) = match entry {
            Constant::Value {
                module: Some(m),
                name,
                value,
            } => (s(m), s(name), ScopedAssignment::Scalar(value.clone())),
            Constant::Point {
                module: Some(m),
                name,
                args,
                value,
            } => {
                if let Some(old) = scoped_values
                    .iter_mut()
                    .find(|v| v.module == m.as_str() && v.name == name.as_str())
                {
                    let ScopedAssignment::Table(table) = &mut old.value else {
                        return Err(CfgError::TableRowAfterValue { name: s(name) });
                    };
                    table.append(args, value)?;
                    continue;
                }
                (
                    s(m),
                    s(name),
                    ScopedAssignment::Table(Table::first(name, args, value)),
                )
            }
            _ => continue,
        };
        scoped_values.retain(|v| v.name != name || v.module != module);
        scoped_values.push(ScopedValue {
            module,
            name,
            value,
        });
    }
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
        scoped_values,
    })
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
    let tables = scoped
        .iter()
        .filter_map(|s| match &s.value {
            ScopedAssignment::Scalar(v) => {
                walk(v, &mut out);
                None
            }
            ScopedAssignment::Table(t) => Some(t),
        })
        .collect::<Vec<_>>();
    for t in cfg.tables.iter().chain(tables) {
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

    /// TLC's cfg reader fails on a row for `F` after `F = v` (exit 255, ClassCastException),
    /// and lets the value win where it follows every row
    #[test]
    fn a_table_row_after_a_scalar_value_of_the_same_name_is_refused() {
        let refusal = Err(CfgError::TableRowAfterValue {
            name: "F".to_string(),
        });
        for text in [
            "CONSTANTS\n  F = 7\n  F(1) = 99\nINIT Init\n",
            "CONSTANTS\n  F(1) = 99\n  F = 7\n  F(2) = 5\nINIT Init\n",
        ] {
            let parsed = syntax::parse("Main.cfg", text).unwrap();
            assert_eq!(from_config(parsed).map(|_| ()), refusal, "{text}");
        }
        let parsed =
            syntax::parse("Main.cfg", "CONSTANTS\n  F(1) = 99\n  F = 7\nINIT Init\n").unwrap();
        let cfg = from_config(parsed).unwrap();
        assert_eq!(cfg.base.constants, vec![("F".to_string(), Value::Int(7))]);
        assert_eq!(cfg.base.tables.len(), 1);
        assert_eq!(cfg.base.tables[0].rows.len(), 1);
        // a scoped value names the body of another module's definition, apart from the table
        let parsed = syntax::parse(
            "Main.cfg",
            "CONSTANTS\n  F = [M] 7\n  F(1) = 99\nINIT Init\n",
        )
        .unwrap();
        assert_eq!(from_config(parsed).unwrap().base.tables.len(), 1);
    }
}
