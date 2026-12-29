//! The parts of a TLC config the trace validator keeps, rewrites or drops, read with
//! `warpspec-syntax`'s config parser, which reads a config as TLC does

use std::borrow::Cow;
use std::collections::BTreeMap;

use warpspec_syntax::cfg::{self, Constant, Value};
use warpspec_syntax::resolved::{BodyKey, DeclKey, ModuleRef, Spec};

/// How the config gives the behavior: `INIT` and `NEXT`, or a `SPECIFICATION` formula
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Behavior {
    InitNext { init: String, next: String },
    Specification(String),
}

/// The parts of a TLC config the validator needs
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlcCfg {
    constants: Vec<Constant>,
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

/// An override of a whole definition, not a table entry for specific arguments
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Binding<'a> {
    Definition(&'a str),
    Value(&'a Value),
}

/// TLC attaches global bindings to declarations, scoped ones to bodies. A
/// copied declaration can share its body without sharing its global binding
#[derive(Default)]
pub(super) struct CallBindings<'a> {
    declarations: BTreeMap<DeclKey, Binding<'a>>,
    bodies: BTreeMap<BodyKey, Binding<'a>>,
}

impl<'a> CallBindings<'a> {
    /// Look up the symbol in the module where the call was written
    pub(super) fn get(&self, module: ModuleRef<'_>, name: &str) -> Option<Binding<'a>> {
        let symbol = module.symbol(name)?;
        self.declarations.get(&symbol.key()).copied().or_else(|| {
            symbol
                .definition()?
                .body_layers()
                .iter()
                .find_map(|key| self.bodies.get(key).copied())
        })
    }

    /// Whether a call could take its level from a different definition
    pub(super) fn has_replacements(&self) -> bool {
        self.declarations
            .values()
            .chain(self.bodies.values())
            .any(|binding| matches!(binding, Binding::Definition(_)))
    }
}

/// A config entry names a definition, not a call in the root module
pub(super) struct ConfiguredOp<'a> {
    pub name: &'a str,
    pub target: Binding<'a>,
    pub expr: Cow<'a, str>,
}

impl std::fmt::Display for ConfiguredOp<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.expr)
    }
}

impl TlcCfg {
    /// TLC follows global replacements, then checks the body with scoped bindings
    /// in effect only for calls inside that body
    pub(super) fn configured<'a>(&'a self, name: &'a str) -> ConfiguredOp<'a> {
        let target = self.global(name).unwrap_or(Binding::Definition(name));
        let expr = match target {
            Binding::Value(v) => Cow::Owned(value(v)),
            Binding::Definition(def) if self.overrides(def).any(|(m, _)| m.is_some()) => {
                // the selector bypasses all bindings, so never use it for a global value
                Cow::Owned(format!("{def}!:"))
            }
            Binding::Definition(def) => Cow::Borrowed(def),
        };
        ConfiguredOp { name, target, expr }
    }

    /// The state constraints in evaluation order
    pub(super) fn state_bounds(&self) -> Vec<ConfiguredOp<'_>> {
        self.constraints
            .iter()
            .map(|c| self.configured(c))
            .collect()
    }

    /// The action constraints in evaluation order
    pub(super) fn action_bounds(&self) -> Vec<ConfiguredOp<'_>> {
        self.action_constraints
            .iter()
            .map(|c| self.configured(c))
            .collect()
    }

    /// A label can name NEXT itself or an ordinary call inside the next-state action
    pub(super) fn action_expr(&self, label: &str) -> String {
        if let Behavior::InitNext { next, .. } = &self.behavior {
            let op = self.configured(next);
            if label == next || op.target == Binding::Definition(label) {
                return op.expr.into_owned();
            }
        }
        label.to_owned()
    }

    /// TLC keeps separate replacement and value tables. The last entry wins in
    /// each table, then a replacement takes precedence over a value
    fn binding(&self, name: &str, scope: Option<&str>) -> Option<Binding<'_>> {
        self.overrides(name)
            .filter_map(|(module, binding)| (module == scope).then_some(binding))
            .max_by_key(|b| matches!(b, Binding::Definition(_)))
    }

    fn global(&self, name: &str) -> Option<Binding<'_>> {
        let binding = self.binding(name, None)?;
        // the right side of a replacement comes from the global table, not
        // from a call to the replacement in its defining module
        if let Binding::Definition(by) = binding
            && let Some(v @ Binding::Value(_)) = self.binding(by, None)
        {
            return Some(v);
        }
        Some(binding)
    }

    /// Resolve each scope's own spelling before looking up calls such as I!P
    pub(super) fn calls(&self, spec: Spec<'_>) -> CallBindings<'_> {
        let mut calls = CallBindings::default();
        for (name, scope, _) in self.assignments() {
            if scope.is_none()
                && let Some(binding) = self.global(name)
                && let Some(symbol) = spec.root().symbol(name)
            {
                calls.declarations.insert(symbol.key(), binding);
            }
        }
        // TLC installs values first, then replacements, in module analysis
        // order. The last assignment to a shared body wins in each pass
        for replacements in [false, true] {
            for module in spec.modules() {
                for (name, scope, binding) in self.assignments() {
                    if scope != Some(module.name())
                        || matches!(binding, Binding::Definition(_)) != replacements
                    {
                        continue;
                    }
                    if let Some(def) = module.definition(name)
                        && let Some(body) = def.body_layers().first()
                    {
                        let target = match binding {
                            Binding::Definition(by) => self.global(by).unwrap_or(binding),
                            Binding::Value(_) => binding,
                        };
                        calls.bodies.insert(*body, target);
                    }
                }
            }
        }
        calls
    }

    fn overrides<'a>(&'a self, name: &str) -> impl Iterator<Item = (Option<&'a str>, Binding<'a>)> {
        self.assignments()
            .filter_map(move |(target, module, binding)| {
                (target == name).then_some((module, binding))
            })
    }

    fn assignments(&self) -> impl Iterator<Item = (&str, Option<&str>, Binding<'_>)> {
        self.constants.iter().filter_map(|entry| {
            let (module, binding) = match entry {
                Constant::Replace { module, by, .. } => (module, Binding::Definition(by.as_str())),
                Constant::Value { module, value, .. } => (module, Binding::Value(value)),
                Constant::Point { .. } => return None,
            };
            Some((
                entry.name().as_str(),
                module.as_ref().map(cfg::Name::as_str),
                binding,
            ))
        })
    }

    /// Render bindings for a renamed root without changing imported modules or values
    pub(super) fn bindings(&self, root: &str, wrapper: &str) -> impl Iterator<Item = String> {
        self.constants
            .iter()
            .map(move |c| constant(c, root, wrapper))
    }
}

/// A `CONSTANT` entry as config text
fn constant(c: &Constant, root: &str, wrapper: &str) -> String {
    let scope = |module: Option<&cfg::Name>| match module {
        Some(m) if m.as_str() == root => format!("[{wrapper}] "),
        Some(m) => format!("[{m}] "),
        None => String::new(),
    };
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
    let cfg = TlcCfg {
        constants: config.constants,
        behavior,
        invariants: names(&config.invariants),
        properties: names(&config.properties),
        constraints: names(&config.constraints),
        action_constraints: names(&config.action_constraints),
        view: name(&config.view),
        symmetry: name(&config.symmetry),
        check_deadlock: config.deadlock.unwrap_or(true),
    };
    // the lasso wrapper supplies its own behavior, so TLC will not see an
    // invalid value binding on the original behavior there
    let require_definition = |name: &str| {
        if matches!(cfg.global(name), Some(Binding::Value(_))) {
            Err(format!(
                "TLC requires a definition for the behavior operator {name}"
            ))
        } else {
            Ok(())
        }
    };
    match &cfg.behavior {
        Behavior::InitNext { init, next } => {
            require_definition(init)?;
            require_definition(next)?;
        }
        Behavior::Specification(spec) => require_definition(spec)?,
    }
    // TLC rejects a non-TRUE value before search. It is not an invariant
    // violation or a constraint that prunes the entire state graph
    for name in cfg
        .invariants
        .iter()
        .chain(&cfg.properties)
        .chain(&cfg.constraints)
        .chain(&cfg.action_constraints)
    {
        if let Some(Binding::Value(v)) = cfg.global(name)
            && v != &Value::Bool(true)
        {
            return Err(format!(
                "TLC rejects the configured check {name} = {}",
                value(v)
            ));
        }
    }
    Ok(cfg)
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
            cfg.bindings("Root", "_TV").collect::<Vec<_>>(),
            [
                "Procs = {p1, p2}",
                "N = 3",
                "F <- Def",
                "S = \"a b\"",
                "G = [M] g"
            ]
        );
        assert_eq!(cfg.configured("F").target, Binding::Definition("Def"));
        assert!(!cfg.check_deadlock);
        let plain = parse_cfg("INIT Init NEXT Next").expect("parses");
        assert!(plain.check_deadlock);
        assert_eq!((plain.view, plain.symmetry), (None, None));
    }

    #[test]
    fn reads_a_keyword_after_an_equals_sign_as_a_model_value() {
        let cfg = parse_cfg("CONSTANT A = NEXT\nINIT Init\nNEXT Next\n").expect("parses");
        assert_eq!(
            cfg.bindings("Root", "_TV").collect::<Vec<_>>(),
            ["A = NEXT"]
        );
        assert_eq!(
            cfg.behavior,
            Behavior::InitNext {
                init: "Init".into(),
                next: "Next".into()
            }
        );
    }

    #[test]
    fn behavior_requires_definitions_even_for_lasso_replay() {
        for (behavior, op) in [
            ("INIT Init NEXT Next", "Init"),
            ("INIT Init NEXT Next", "Next"),
            ("SPECIFICATION Spec", "Spec"),
        ] {
            for value in ["TRUE", "FALSE", "1"] {
                let invalid = format!("{behavior} CONSTANT {op} = {value}");
                assert!(parse_cfg(&invalid).unwrap_err().contains(op));
            }
            let scoped = parse_cfg(&format!("{behavior} CONSTANT {op} = [M] TRUE")).unwrap();
            assert_eq!(scoped.configured(op).expr, format!("{op}!:"));
        }
    }

    #[test]
    fn global_checks_use_the_winning_value_or_definition() {
        let cfg = parse_cfg(
            "INIT I NEXT N PROPERTY P INVARIANT Inv
             CONSTANT P = FALSE P = TRUE P = [Outer] FALSE
             Inv <- [Outer] Scoped Inv <- First Inv <- Last Inv = FALSE",
        )
        .unwrap();
        assert_eq!(cfg.configured("P").expr, "TRUE");
        assert_eq!(cfg.configured("Inv").expr, "Last");
        for section in ["PROPERTY", "INVARIANT", "CONSTRAINT", "ACTION_CONSTRAINT"] {
            let error = parse_cfg(&format!(
                "INIT I NEXT N {section} P CONSTANT P = TRUE P = FALSE P = [Outer] TRUE"
            ))
            .unwrap_err();
            assert!(error.contains("P = FALSE"), "{section}: {error}");
        }
    }

    #[test]
    fn only_the_root_scope_follows_the_replay_module() {
        let cfg = parse_cfg(
            "INIT Init NEXT Next CONSTANTS ++ = [Fuzz] 10 F(1) = [Fuzz] \"[Fuzz]\" \
             G <- [Fuzz] Def H <- [Inner] Fuzz K = Fuzz",
        )
        .unwrap();
        assert_eq!(
            cfg.bindings("Fuzz", "_TV").collect::<Vec<_>>(),
            [
                "++ = [_TV] 10",
                "F(1) = [_TV] \"[Fuzz]\"",
                "G <- [_TV] Def",
                "H <- [Inner] Fuzz",
                "K = Fuzz"
            ]
        );
        assert_eq!(
            cfg.binding("G", Some("Fuzz")),
            Some(Binding::Definition("Def"))
        );
        assert_eq!(cfg.binding("G", Some("Inner")), None);
        assert_eq!(cfg.configured("G").expr, "G!:");
        assert_eq!(cfg.configured("K").expr, "Fuzz");
        let alias = parse_cfg("INIT I NEXT N CONSTANT Inv <- P P = [Fuzz] TRUE").unwrap();
        assert_eq!(alias.configured("Inv").expr, "P!:");
    }

    #[test]
    fn prefers_specification_and_requires_a_behavior() {
        let cfg = parse_cfg("SPECIFICATION Spec\nPROPERTY P").expect("parses");
        assert_eq!(cfg.behavior, Behavior::Specification("Spec".into()));
        assert!(parse_cfg("INVARIANT Inv").is_err());
    }
}
