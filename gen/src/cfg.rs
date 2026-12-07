//! The TLC config, as `warpspec_syntax::cfg` reads it, narrowed to the entries the generator
//! supports
//!
//! TLC reads `X = [M]v` as the value v for the definition X of module M, which replaces X's
//! body wherever M is extended or instantiated, as `X <-[M] Y` replaces it by the definition Y
//!
//! TLC reads the entries `F(a, b) = v` for an operator constant F as a table, which a call
//! `F(x, y)` looks up: the first entry for the arguments gives the value, and a call with
//! arguments no entry names is an error

use color_eyre::eyre::{Result, eyre};
use std::path::Path;
use std::rc::Rc;
use warpspec_syntax::cfg::{self as syntax, Constant, Name};
use warpspec_syntax::lower::{Ast, Def, Module};

use crate::config_error;

pub use warpspec_syntax::cfg::Value;

/// `X = [M]v`: the value v of module M's definition X
#[derive(Debug, Clone)]
pub struct ScopedValue {
    pub module: String,
    pub name: String,
    pub value: Value,
}

/// The entries `F(a, b) = v` for one operator constant F, in order
#[derive(Debug, Clone)]
pub struct Table {
    pub name: String,
    /// How many arguments every entry gives
    pub arity: usize,
    /// Each entry's arguments and value
    pub rows: Vec<(Vec<Value>, Value)>,
}

/// The cfg's sections the generator reads, without the scoped values, which are kept apart
pub struct Base {
    pub spec: Option<String>,
    pub init: Option<String>,
    pub next: Option<String>,
    /// the unscoped `X = v`, in order
    pub constants: Vec<(String, Value)>,
    /// the unscoped `X <- Y`, in order
    pub substitutions: Vec<(String, String)>,
    /// each `X <-[M] Y`, as (M, X, Y)
    pub scoped_substitutions: Vec<(String, String, String)>,
    /// the `F(a, b) = v` tables, in the order of each F's first entry
    pub tables: Vec<Table>,
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub symmetry: Option<String>,
    pub view: Option<String>,
    /// `ALIAS`: the operator each counterexample state is printed through; it changes no
    /// generated code, only the traces `--eval-alias` rewrites
    pub alias: Option<String>,
    /// `POSTCONDITION`s, in order: operators evaluated once the check has finished, which
    /// change no generated code; `--eval-postcondition` evaluates them over the run's counts
    pub postconditions: Vec<String>,
    /// `_POSSIBLE`s, in order: state and action predicates the search must witness at least
    /// once, which change no generated code; `--eval-postcondition` counts them over the
    /// witness log the run wrote
    pub possible: Vec<String>,
    pub check_deadlock: bool,
}

impl Base {
    /// The names of the operators the cfg has TLC evaluate: its SPECIFICATION, INIT, NEXT,
    /// INVARIANTs, PROPERTYs, CONSTRAINTs, ACTION_CONSTRAINTs, SYMMETRY, VIEW, ALIAS,
    /// POSTCONDITIONs and `_POSSIBLE`s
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

/// A parsed cfg
pub struct Cfg {
    pub base: Base,
    pub scoped_values: Vec<ScopedValue>,
}

/// Whether `n` is a plain identifier, not a qualified name `I!D`, an operator symbol such as
/// `++`, or a number
fn plain(n: &Name) -> bool {
    n.as_str().chars().all(|c| c.is_alphanumeric() || c == '_')
        && n.as_str().chars().any(|c| c.is_alphabetic())
}

/// A cfg as TLC reads it before it parses the spec, its entries not yet checked against what
/// the generator evaluates
pub struct Parsed {
    config: syntax::Config,
    tables: Vec<Table>,
}

/// Reads and parses the cfg in `path`. A cfg that does not parse, or gives a table entries of
/// different arities, is rejected as TLC rejects it; with `tlc_ints`, so is a number outside
/// TLC's 32-bit integers, as TLC's general error
pub fn parse(path: &Path, tlc_ints: bool) -> Result<Parsed> {
    let config = syntax::parse_file(path).map_err(|e| {
        // TLC fails reading such a number with a general error, not a cfg error
        match syntax::out_of_range_numeral(&e.diagnostic) {
            Some(numeral) if tlc_ints => crate::Rejected::TooBig {
                numeral: numeral.to_string(),
                in_cfg: true,
            }
            .into(),
            _ => config_error(e.to_string()),
        }
    })?;
    let tables = tables(&config)?;
    Ok(Parsed { config, tables })
}

impl Parsed {
    /// The cfg, refusing the entries the generator does not evaluate, which a spec that fails
    /// to parse is reported before, as TLC would report it
    pub fn lower(self) -> Result<Cfg> {
        let mut cfg = from_config(self.config).map_err(|e| eyre!(e))?;
        cfg.base.tables = self.tables;
        Ok(cfg)
    }
}

/// The unscoped `F(a, b) = v` entries, grouped by F
fn tables(c: &syntax::Config) -> Result<Vec<Table>> {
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
                return Err(config_error(format!(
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

/// The cfg's entries of one of TLC's override tables with only the last for each key, which
/// TLC keeps as it reads them one after another into that table: the values `X = v` and the
/// substitutions `X <- Y` by name, and each module's `X = [M]v` and `X <-[M] Y` by module and
/// name. The later entry keeps its place, so what TLC never holds is never checked
fn last_by<T, K: PartialEq>(entries: impl Iterator<Item = T>, key: impl Fn(&T) -> K) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for e in entries {
        let k = key(&e);
        out.retain(|o| key(o) != k);
        out.push(e);
    }
    out
}

fn from_config(c: syntax::Config) -> Result<Cfg, String> {
    if let Some(n) = &c.periodic {
        return Err(format!("_PERIODIC {n} is not supported"));
    }
    for entry in &c.constants {
        let name = entry.name();
        match entry {
            Constant::Point {
                module: Some(m), ..
            } => {
                return Err(format!(
                    "CONSTANT {name}(..) = [{m}] v: a value of module {m}'s operator at given arguments is not supported"
                ));
            }
            Constant::Replace { by, .. } if !plain(by) && !by.is_operator_symbol() => {
                return Err(format!(
                    "CONSTANT {name} <- {by}: a replacement by {by}, which is not a plain name, is not supported"
                ));
            }
            // `++ <- Plus`, `++ <- **` and `++ <-[M] Plus` replace the definition of the
            // operator `++`, which the lowered modules name by its symbol
            Constant::Replace { .. } if name.is_operator_symbol() => {}
            _ if !plain(name) => {
                return Err(format!(
                    "CONSTANT {name}: an entry for {name}, which is not a plain name, is not supported"
                ));
            }
            _ => {}
        }
    }
    let s = |n: &Name| n.as_str().to_string();
    let names = |v: &[Name]| v.iter().map(s).collect::<Vec<_>>();
    Ok(Cfg {
        base: Base {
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
            tables: Vec::new(),
            invariants: names(&c.invariants),
            properties: names(&c.properties),
            constraints: names(&c.constraints),
            action_constraints: names(&c.action_constraints),
            symmetry: c.symmetry.as_ref().map(s),
            view: c.view.as_ref().map(s),
            alias: c.alias.as_ref().map(s),
            postconditions: names(&c.postconditions),
            possible: names(&c.possible),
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

/// The name the definition X of module M reads its cfg value under; no TLA+ name holds a `[`
pub fn value_name(module: &str, name: &str) -> String {
    format!("[{module}]{name}")
}

/// The name of the constant holding the value the cfg gives the definition `name`
pub fn def_value_name(name: &str) -> String {
    format!("[=]{name}")
}

/// The name of the constant that holds the table of the operator `name`, as a function from
/// the tuple of its arguments
pub fn table_name(name: &str) -> String {
    format!("[cfg]{name}")
}

/// Defines `[cfg]F(p1, ..., pn) == [cfg]F[<<p1, ..., pn>>]` beside the declaration of the
/// operator constant F, and gives its name, which replaces F. TLC refuses a table for a name
/// the spec does not declare, and one whose arity is not the declared one
pub fn install_table(modules: &mut [Module], t: &Table) -> Result<String> {
    let Some(md) = modules.iter_mut().find(|m| m.constants.contains(&t.name)) else {
        let defined = modules
            .iter()
            .any(|m| m.defs.iter().any(|d| d.name == t.name));
        return Err(if defined {
            eyre!(
                "CONSTANT {}(..) = v: a value of the definition {} at given arguments is not supported",
                t.name,
                t.name
            )
        } else {
            config_error(format!(
                "the cfg gives a value of {} at given arguments, but the spec declares no constant {}",
                t.name, t.name
            ))
        });
    };
    let declared = md.constant_arity.get(&t.name).copied().unwrap_or(0);
    if declared != t.arity {
        return Err(config_error(format!(
            "the cfg gives the operator {} {} arguments, but the spec declares it with {declared}",
            t.name, t.arity
        )));
    }
    let name = table_name(&t.name);
    let params: Vec<String> = (1..=t.arity).map(|i| format!("p{i}")).collect();
    let args = params.iter().cloned().map(Ast::Ident).collect();
    md.defs.push(Rc::new(Def {
        name: format!("{name}()"),
        op_arity: vec![0; t.arity],
        params,
        body: Ast::App(Box::new(Ast::Ident(name.clone())), vec![Ast::Tuple(args)]),
    }));
    Ok(format!("{name}()"))
}

/// The definition `x <- y` names when y is one of TLA+'s built-in constant operators, which
/// TLC takes on the right of a substitution as it takes a definition: `[cfg]y == y`, beside
/// the declaration or definition of x, else in the root module, and its name. None when y is
/// no such operator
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
    // the root module, loaded last, when only an INSTANCE copy of x is loaded
    let at = modules
        .iter()
        .position(|m| m.constants.iter().any(|c| c == x) || m.defs.iter().any(|d| d.name == x))
        .or(modules.len().checked_sub(1))?;
    let md = &mut modules[at];
    let name = table_name(y);
    if !md.defs.iter().any(|d| d.name == name) {
        md.defs.push(Rc::new(Def {
            name: name.clone(),
            op_arity: vec![],
            params: vec![],
            body,
        }));
    }
    Some(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(src: &str) -> Result<Cfg, String> {
        from_config(syntax::parse("Main.cfg", src).map_err(|e| e.to_string())?)
    }

    #[test]
    fn scoped_values_are_kept_apart_in_order() {
        let c = read(
            "CONSTANTS\n  A = 1\n  B = [M]b\n  F <- G\n  C = [N]{1, 2}\n  D = {x}\nCONSTANT E = [M]2\n  T = {NEXT, INIT}\n  N = NEXT\n  V = [M]3\nINIT Init\nNEXT Next\n",
        )
        .unwrap();
        let plain: Vec<String> = c
            .base
            .constants
            .iter()
            .map(|(n, v)| format!("{n}={v:?}"))
            .collect();
        assert_eq!(
            plain,
            vec![
                "A=Int(1)".to_string(),
                "D=Set([Model(\"x\")])".to_string(),
                "T=Set([Model(\"NEXT\"), Model(\"INIT\")])".to_string(),
                "N=Model(\"NEXT\")".to_string(),
            ]
        );
        let scoped: Vec<String> = c
            .scoped_values
            .iter()
            .map(|s| format!("{}.{}={:?}", s.module, s.name, s.value))
            .collect();
        assert_eq!(
            scoped,
            vec![
                "M.B=Model(\"b\")".to_string(),
                "N.C=Set([Int(1), Int(2)])".to_string(),
                "M.E=Int(2)".to_string(),
                "M.V=Int(3)".to_string(),
            ]
        );
        assert_eq!(c.base.substitutions, vec![("F".into(), "G".into())]);
        assert_eq!(c.base.init.as_deref(), Some("Init"));
        let err = read("CONSTANT Val = [M]{1 2}\nINIT Init\n").err().unwrap();
        assert!(err.contains("Main.cfg"), "{err}");
    }

    /// The `F(a, b) = v` entries make one table per operator, in the order of their first
    /// entries, and entries of two arities for one operator are a cfg error, as in TLC
    #[test]
    fn point_values_make_tables() {
        let src = "CONSTANTS\n  F(1, a) = 2\n  G(<<1>>) = -1\n  F(2, b) = {}\nINIT Init\n";
        let parsed = tables(&syntax::parse("Main.cfg", src).unwrap()).unwrap();
        let shown: Vec<String> = parsed
            .iter()
            .map(|t| {
                let rows: Vec<String> = t
                    .rows
                    .iter()
                    .map(|(args, v)| {
                        let args: Vec<String> = args.iter().map(ToString::to_string).collect();
                        format!("({}) = {v}", args.join(", "))
                    })
                    .collect();
                format!("{}/{}: {}", t.name, t.arity, rows.join("; "))
            })
            .collect();
        assert_eq!(shown, ["F/2: (1, a) = 2; (2, b) = {}", "G/1: (<<1>>) = -1"]);
        let mixed = syntax::parse("Main.cfg", "CONSTANTS\n  F(1) = 2\n  F(1, 2) = 3\n").unwrap();
        let err = tables(&mixed).expect_err("two arities");
        assert_eq!(
            err.to_string(),
            "the cfg gives the operator F 1 and 2 arguments"
        );
        assert!(err.downcast_ref::<crate::Rejected>().is_some());
    }

    /// POSTCONDITIONs are read in order, for `--eval-postcondition` to evaluate after a run
    #[test]
    fn postconditions_are_kept_in_order() {
        let c = syntax::parse(
            "Main.cfg",
            "INIT Init\nNEXT Next\nPOSTCONDITION Done\nPOSTCONDITIONS Checked Again\n",
        )
        .unwrap();
        let cfg = from_config(c).expect("POSTCONDITION is read");
        assert_eq!(cfg.base.postconditions, ["Done", "Checked", "Again"]);
    }

    /// Entries TLC reads that the generator does not evaluate are refused, not dropped
    #[test]
    fn unsupported_entries_are_refused() {
        let cases = [
            ("INIT Init\nNEXT Next\n_PERIODIC Tick\n", "_PERIODIC Tick"),
            ("CONSTANT F(1) = [M] 2\nINIT Init\n", "F(..) = [M] v"),
            ("CONSTANT I!D = 2\nINIT Init\n", "I!D"),
            ("CONSTANT I!D <- E\nINIT Init\n", "I!D"),
            ("CONSTANT ++ = 3\nINIT Init\n", "++"),
            ("CONSTANT N <- 3\nINIT Init\n", "replacement by 3"),
        ];
        for (src, want) in cases {
            let err = read(src)
                .err()
                .unwrap_or_else(|| panic!("{src} must be refused"));
            assert!(err.contains(want), "{src}: {err}");
        }
    }
}
