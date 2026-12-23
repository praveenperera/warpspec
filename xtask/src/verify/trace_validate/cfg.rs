//! The parts of a TLC config the trace validator keeps, rewrites or drops, read with
//! `warpspec-syntax`'s config parser, which reads a config as TLC does

use warpspec_syntax::cfg::{self, Constant, Value};

/// How the config gives the behavior: `INIT` and `NEXT`, or a `SPECIFICATION` formula
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Behavior {
    InitNext { init: String, next: String },
    Specification(String),
}

/// A `CONSTANT name <- by` entry, which makes TLC use the definition of `by` for `name`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Replacement {
    pub name: String,
    /// The module whose `name` it replaces, for `name <- [M] by`
    pub module: Option<String>,
    pub by: String,
}

/// The parts of a TLC config the validator needs
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlcCfg {
    /// Each `CONSTANT` entry, written back as config text
    pub constants: Vec<String>,
    /// The `<-` entries among the constants
    pub replacements: Vec<Replacement>,
    pub behavior: Behavior,
    /// `INVARIANT` names in config order
    pub invariants: Vec<String>,
    /// `PROPERTY` names in config order
    pub properties: Vec<String>,
    /// `CONSTRAINT` names in config order
    pub constraints: Vec<String>,
    /// `ACTION_CONSTRAINT` names in config order
    pub action_constraints: Vec<String>,
    /// The `VIEW` TLC tells states apart by
    pub view: Option<String>,
    /// The `SYMMETRY` set
    pub symmetry: Option<String>,
    /// Whether TLC reports deadlocks: `CHECK_DEADLOCK`, TRUE when the config does not say
    pub check_deadlock: bool,
}

/// A config value as config text
fn value(v: &Value) -> String {
    match v {
        Value::Int(n) => n.to_string(),
        // a config string has no escapes, as in TLC, so it never holds a quote
        Value::Str(s) => format!("\"{s}\""),
        Value::Bool(b) => if *b { "TRUE" } else { "FALSE" }.to_string(),
        Value::Model(m) => m.clone(),
        Value::Set(items) => {
            let items: Vec<String> = items.iter().map(value).collect();
            format!("{{{}}}", items.join(", "))
        }
        Value::Tuple(items) => {
            let items: Vec<String> = items.iter().map(value).collect();
            format!("<<{}>>", items.join(", "))
        }
    }
}

fn scope(module: Option<&cfg::Name>) -> String {
    module.map_or_else(String::new, |m| format!("[{}] ", m.name))
}

/// A `CONSTANT` entry as config text
fn constant(c: &Constant) -> String {
    match c {
        Constant::Value {
            name,
            module,
            value: v,
        } => format!("{} = {}{}", name.name, scope(module.as_ref()), value(v)),
        Constant::Replace { name, module, by } => {
            format!("{} <- {}{}", name.name, scope(module.as_ref()), by.name)
        }
        Constant::Point {
            name,
            args,
            module,
            value: v,
        } => {
            let args: Vec<String> = args.iter().map(value).collect();
            format!(
                "{}({}) = {}{}",
                name.name,
                args.join(", "),
                scope(module.as_ref()),
                value(v)
            )
        }
    }
}

fn names(list: &[cfg::Name]) -> Vec<String> {
    list.iter().map(|n| n.name.clone()).collect()
}

/// Parses a TLC config; an `Err` says what is wrong with it
pub fn parse_cfg(text: &str) -> Result<TlcCfg, String> {
    let config = cfg::parse("cfg", text).map_err(|e| e.to_string())?;
    let name = |n: &Option<cfg::Name>| n.as_ref().map(|n| n.name.clone());
    let behavior = match (
        name(&config.init),
        name(&config.next),
        name(&config.specification),
    ) {
        (_, _, Some(spec)) => Behavior::Specification(spec),
        (Some(init), Some(next), None) => Behavior::InitNext { init, next },
        _ => return Err("the config has neither SPECIFICATION nor INIT and NEXT".into()),
    };
    Ok(TlcCfg {
        constants: config.constants.iter().map(constant).collect(),
        replacements: config
            .constants
            .iter()
            .filter_map(|c| match c {
                Constant::Replace { name, module, by } => Some(Replacement {
                    name: name.name.clone(),
                    module: module.as_ref().map(|m| m.name.clone()),
                    by: by.name.clone(),
                }),
                _ => None,
            })
            .collect(),
        behavior,
        invariants: names(&config.invariants),
        properties: names(&config.properties),
        constraints: names(&config.constraints),
        action_constraints: names(&config.action_constraints),
        view: name(&config.view),
        symmetry: name(&config.symmetry),
        check_deadlock: config.deadlock.unwrap_or(true),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_sections_constants_and_deadlock_checking() {
        let cfg = parse_cfg(
            "\\* a comment naming INIT\nCONSTANTS Procs = {p1, p2} (* INVARIANT Bad, café *)\n  N = 3\n  F <- Def\n  \
             S = \"a b\"\n  G = [M] g\nINIT Init NEXT Next\nINVARIANTS TypeOK\n Safe\nPROPERTY Live\n\
             CONSTRAINT Bound\nSYMMETRY Perms\nVIEW Seen\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("parses");
        assert_eq!(
            cfg.behavior,
            Behavior::InitNext {
                init: "Init".into(),
                next: "Next".into()
            }
        );
        assert_eq!(cfg.invariants, ["TypeOK", "Safe"]);
        assert_eq!(cfg.properties, ["Live"]);
        assert_eq!(cfg.constraints, ["Bound"]);
        assert_eq!(cfg.symmetry.as_deref(), Some("Perms"));
        assert_eq!(cfg.view.as_deref(), Some("Seen"));
        assert_eq!(
            cfg.constants,
            [
                "Procs = {p1, p2}",
                "N = 3",
                "F <- Def",
                "S = \"a b\"",
                "G = [M] g"
            ]
        );
        assert_eq!(
            cfg.replacements,
            [Replacement {
                name: "F".into(),
                module: None,
                by: "Def".into()
            }]
        );
        assert!(!cfg.check_deadlock);
        let plain = parse_cfg("INIT Init NEXT Next").expect("parses");
        assert!(plain.check_deadlock);
        assert_eq!((plain.view, plain.symmetry), (None, None));
    }

    #[test]
    fn reads_a_keyword_after_an_equals_sign_as_a_model_value() {
        let cfg = parse_cfg("CONSTANT A = NEXT\nINIT Init\nNEXT Next\n").expect("parses");
        assert_eq!(cfg.constants, ["A = NEXT"]);
        assert_eq!(
            cfg.behavior,
            Behavior::InitNext {
                init: "Init".into(),
                next: "Next".into()
            }
        );
    }

    #[test]
    fn prefers_specification_and_requires_a_behavior() {
        let cfg = parse_cfg("SPECIFICATION Spec\nPROPERTY P").expect("parses");
        assert_eq!(cfg.behavior, Behavior::Specification("Spec".into()));
        assert!(parse_cfg("INVARIANT Inv").is_err());
    }
}
