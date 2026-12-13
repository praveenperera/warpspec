//! The TLC config, as `warpspec_syntax::cfg` reads it, narrowed to the entries the generator
//! supports
//!
//! TLC reads `X = [M]v` as the value v for the definition X of module M, which replaces X's
//! body wherever M is extended or instantiated, as `X <-[M] Y` replaces it by the definition Y

use std::collections::HashMap;
use std::path::Path;
use std::rc::Rc;
use warpspec_syntax::cfg::{self as syntax, Constant, Name};
use warpspec_syntax::lower::{Ast, Def, Module};

pub use warpspec_syntax::cfg::Value;

/// `X = [M]v`: the value v of module M's definition X
#[derive(Debug, Clone)]
pub struct ScopedValue {
    pub module: String,
    pub name: String,
    pub value: Value,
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
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub symmetry: Option<String>,
    pub view: Option<String>,
    /// `ALIAS`: the operator each counterexample state is printed through; it changes no
    /// generated code, only the traces `--eval-alias` rewrites
    pub alias: Option<String>,
    /// `POSTCONDITION`s, in order: operators evaluated once after the run
    /// (`--eval-postcondition`), which change no generated code
    pub postconditions: Vec<String>,
    pub check_deadlock: bool,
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

/// Reads and parses the cfg in `path`, refusing the entries the generator does not evaluate
pub fn parse(path: &Path) -> Result<Cfg, String> {
    let c = syntax::parse_file(path).map_err(|e| e.to_string())?;
    from_config(c)
}

fn from_config(c: syntax::Config) -> Result<Cfg, String> {
    if let Some(n) = &c.periodic {
        return Err(format!("_PERIODIC {n} is not supported"));
    }
    for entry in &c.constants {
        let name = entry.name();
        match entry {
            Constant::Point { .. } => {
                return Err(format!(
                    "CONSTANT {name}(..) = v: a value of an operator constant at given arguments is not supported"
                ));
            }
            Constant::Replace { by, .. } if !plain(by) => {
                return Err(format!(
                    "CONSTANT {name} <- {by}: a replacement by {by}, which is not a plain name, is not supported"
                ));
            }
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
            constants: c.values().map(|(n, v)| (s(n), v.clone())).collect(),
            substitutions: c.replacements().map(|(x, y)| (s(x), s(y))).collect(),
            scoped_substitutions: c
                .scoped_replacements()
                .map(|(m, x, y)| (s(m), s(x), s(y)))
                .collect(),
            invariants: names(&c.invariants),
            properties: names(&c.properties),
            constraints: names(&c.constraints),
            action_constraints: names(&c.action_constraints),
            symmetry: c.symmetry.as_ref().map(s),
            view: c.view.as_ref().map(s),
            alias: c.alias.as_ref().map(s),
            postconditions: names(&c.postconditions),
            check_deadlock: c.check_deadlock(),
        },
        scoped_values: c
            .scoped_values()
            .map(|(m, x, v)| ScopedValue {
                module: s(m),
                name: s(x),
                value: v.clone(),
            })
            .collect(),
    })
}

/// The name the definition X of module M reads its cfg value under; no TLA+ name holds a `[`
pub fn value_name(module: &str, name: &str) -> String {
    format!("[{module}]{name}")
}

/// Replaces the body of module `s.module`'s definition `s.name`, in every module that
/// extends or instantiates it, by a read of the constant `value_name(..)`. M must define the
/// name without parameters, as TLC requires; `instance_params` gives, by (module, definition),
/// how many leading parameters a definition takes from parameterized instances
pub fn scope_value(
    modules: &mut [Module],
    instance_params: &HashMap<(String, String), usize>,
    s: &ScopedValue,
) -> Result<(), String> {
    let (m, x) = (&s.module, &s.name);
    let mut found = false;
    for md in modules.iter_mut() {
        for d in md.defs.iter_mut() {
            let ours = match md.origins.get(&d.name) {
                Some((om, on)) => om == m && on == x,
                None => md.name == *m && d.name == *x,
            };
            if !ours {
                continue;
            }
            // a definition of a parameterized instance `P(a, b)!X` takes a and b first
            let leading = instance_params
                .get(&(md.name.clone(), d.name.clone()))
                .copied()
                .unwrap_or(0);
            if d.params.len() != leading {
                return Err(format!(
                    "CONSTANT {x} = [{m}]: {} takes arguments, so it cannot be given a value",
                    d.name
                ));
            }
            found = true;
            *d = Rc::new(Def {
                name: d.name.clone(),
                params: d.params.clone(),
                op_arity: d.op_arity.clone(),
                body: Ast::Ident(value_name(m, x)),
            });
        }
    }
    if !found {
        let loaded = modules
            .iter()
            .any(|md| md.name == *m || md.origins.values().any(|(om, _)| om == m));
        let elsewhere = modules.iter().any(|md| {
            md.defs.iter().any(|d| match md.origins.get(&d.name) {
                Some((_, on)) => on == x,
                None => d.name == *x,
            })
        });
        // TLC also reaches a definition M takes from a module it extends or instantiates,
        // which the definitions' origins do not tell apart from that module's own
        return Err(if loaded && elsewhere {
            format!(
                "CONSTANT {x} = [{m}]: {m} does not define {x} itself; a value for a definition {m} takes from another module is not supported"
            )
        } else {
            format!("CONSTANT {x} = [{m}]: no loaded module {m} defines {x}")
        });
    }
    Ok(())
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

    /// POSTCONDITIONs are kept in order, for the evaluation after the run
    #[test]
    fn postconditions_are_kept_in_order() {
        let c = read("INIT Init\nNEXT Next\nPOSTCONDITION Done\nPOSTCONDITION Counted\n")
            .expect("a cfg with POSTCONDITIONs");
        assert_eq!(c.base.postconditions, vec!["Done", "Counted"]);
    }

    /// Entries TLC reads that the generator does not evaluate are refused, not dropped
    #[test]
    fn unsupported_entries_are_refused() {
        let cases = [
            ("INIT Init\nNEXT Next\n_PERIODIC Tick\n", "_PERIODIC Tick"),
            ("CONSTANT F(1) = 2\nINIT Init\n", "F(..) = v"),
            ("CONSTANT I!D = 2\nINIT Init\n", "I!D"),
            ("CONSTANT I!D <- E\nINIT Init\n", "I!D"),
            ("CONSTANT ++ <- Plus\nINIT Init\n", "++"),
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
