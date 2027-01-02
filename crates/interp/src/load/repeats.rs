//! What each loaded definition is to the others of its name. The loaded modules share one
//! namespace, which a module reaches twice by extending it along two paths, and in which a bare
//! INSTANCE can put an operator its module also writes
//!
//! [`LoadedNames::of`] is the one place that decides it, once for every name before any is
//! loaded, and [`Repeat`] is the whole answer

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_sema::hir::StandardOperators;
use warpspec_sema::level::{self, Global, JavaOp, Level, LevelSemantics};
use warpspec_sema::overrides::{JavaOverride, installed_method};
use warpspec_syntax::lower::{self, Ast, Def, InstanceRole, Module, Name};

use super::distinct_declarations;

/// What a definition is to the first loaded one of its name
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Repeat {
    /// The same declaration imported again, or another of one operator, which no use can tell
    /// apart. SANY keeps one
    SameMeaning,
    /// Another of one constant without parameters, which the kept one stands for unless startup,
    /// which computes only one of them, shows more than its value
    /// ([`Loader::check_dropped`](super::Loader::check_dropped))
    SameValue,
    /// A declaration something may tell apart, so a use of the name reads the kept one only where
    /// its module's declaration says what that one does ([`Loader::kept`](super::Loader::kept))
    Distinct(Difference),
}

/// What may tell two declarations of one name apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Difference {
    /// Their texts
    Text,
    /// The Java method TLC computes one of them by
    Method,
    /// The cfg alone, which binds their name. As written they are one operator, which a use
    /// the cfg does not reach may read from either
    Binding,
    /// A name they read that the cfg binds
    Bound(String),
    /// A name they read that has distinct declarations itself
    Reads(String),
    /// A name they read that each module declares for itself
    Declared(String),
}

impl Difference {
    /// Why a use of `name` is refused
    pub(super) fn refusal(&self, name: &str) -> String {
        let distinct = distinct_declarations(name);
        match self {
            Self::Text => distinct,
            Self::Method => format!("{distinct}, which a Java method of TLC's tells apart"),
            Self::Binding => format!("{distinct}, which the cfg's {name} may tell apart"),
            Self::Bound(bound) => format!("{distinct}, which the cfg's {bound} may tell apart"),
            Self::Reads(read) => format!("{distinct}, which read the distinct ones of {read}"),
            Self::Declared(read) => format!("{distinct}, which read the constant {read}"),
        }
    }
}

/// Where a definition stands among those of its name, in the order the modules load
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Place {
    First,
    Again(Repeat),
}

/// What the cfg does to a name
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CfgUse {
    /// Nothing
    Unbound,
    /// Gives the declaration of it the root sees a value or another operator
    Declaration,
    /// Replaces its body in one module
    Body,
}

/// A definition where one module holds it
pub(super) struct Declaration<'m> {
    pub(super) def: &'m Arc<Def>,
    /// The module and name it was written as
    pub(super) origin: (String, String),
    pub(super) place: Place,
    /// Whether an INSTANCE made the module a declaration of its own, which a cfg can bind apart
    /// from the one it copies
    redeclared: bool,
    text: Text,
}

/// What a declaration says to the module that holds it
struct Text {
    /// The definition, where each name an INSTANCE passes on reads as the name it passes
    def: Arc<Def>,
    /// The names its body reads that mean what the holding module means by them
    held: HashSet<String>,
}

/// Every name the loaded modules define or declare
pub(super) struct LoadedNames<'m> {
    /// By module, in the order each writes them
    declarations: Vec<Vec<Declaration<'m>>>,
    /// With how many modules declare each
    constants: HashMap<&'m str, usize>,
    variables: HashSet<&'m str>,
}

impl<'m> LoadedNames<'m> {
    /// The names of `modules`, where `renamed` gives the module and name a LOCAL definition
    /// renamed apart was written as, TLC may compute what a `library` module defines in Java,
    /// `standard` holds the standard modules' operators, and `cfg` is what the cfg does to
    /// each name
    pub(super) fn beside(
        modules: &'m [Module],
        renamed: &HashMap<String, (String, String)>,
        library: &HashSet<String>,
        standard: &StandardOperators,
        cfg: impl Fn(&str) -> CfgUse,
    ) -> Self {
        let mut constants = HashMap::new();
        for name in modules.iter().flat_map(|m| &m.constants) {
            *constants.entry(name.as_str()).or_default() += 1;
        }
        let mut names = Self {
            declarations: modules
                .iter()
                .map(|m| {
                    let helpers = helpers_of(m);
                    m.defs
                        .iter()
                        .map(|def| Declaration::of(m, def, &helpers, renamed))
                        .collect()
                })
                .collect(),
            constants,
            variables: modules
                .iter()
                .flat_map(|m| m.variables.iter().map(String::as_str))
                .collect(),
        };
        let places = Comparison::of(&names, library, standard, cfg).places();
        for (declaration, place) in names.declarations.iter_mut().flatten().zip(places) {
            declaration.place = place;
        }
        names
    }

    /// Whether some module declares `name` a constant or variable
    pub(super) fn declares(&self, name: &str) -> bool {
        self.constants.contains_key(name) || self.variables.contains(name)
    }

    /// Each module's definitions, in the order the modules load
    pub(super) fn into_declarations(self) -> Vec<Vec<Declaration<'m>>> {
        self.declarations
    }
}

impl<'m> Declaration<'m> {
    fn of(
        module: &'m Module,
        def: &'m Arc<Def>,
        helpers: &[&'m Def],
        renamed: &HashMap<String, (String, String)>,
    ) -> Self {
        let (om, on) = warpspec_sema::scoped::written_as(module, def);
        Self {
            def,
            // a LOCAL definition renamed apart is still its module's, by the name it was
            // written as, which a scoped override names
            origin: match renamed.get(&on) {
                Some((owner, x)) if *owner == om => (om, x.clone()),
                _ => (om, on),
            },
            place: Place::First,
            redeclared: (def.origin.as_ref())
                .is_some_and(|from| from.named || from.copied_by.is_some()),
            text: Text::of(def, helpers),
        }
    }

    /// Whether an INSTANCE of the holding module made it
    pub(super) fn is_copy(&self) -> bool {
        self.def.origin.is_some()
    }
}

impl Text {
    /// What `def` says, where `helpers` are the [`helpers_of`] the module that holds it
    fn of(def: &Arc<Def>, helpers: &[&Def]) -> Self {
        let mut text = Self {
            def: def.clone(),
            held: match def.origin {
                Some(_) => HashSet::new(),
                None => lower::free_names_of(def),
            },
        };
        let mut helpers = helpers.to_vec();
        // a helper that passes on another's name leads to it, and no helper leads back
        while let Some(at) = {
            let read = lower::free_names_of(&text.def);
            helpers.iter().position(|d| read.contains(&d.name))
        } {
            let helper = helpers.swap_remove(at);
            if let Some(passed) = passed_name(helper) {
                text.follow(&helper.name, passed);
            }
        }
        text
    }

    /// Reads `helper` as the name `passed` of the holding module, unless a binder around it or
    /// another reading of that name would take its place
    fn follow(&mut self, helper: &str, passed: &str) {
        if self.def.params.iter().any(|p| p == passed)
            || (!self.held.contains(passed) && lower::free_names_of(&self.def).contains(passed))
        {
            return;
        }
        if let Ok(body) = lower::rename(&self.def.body, helper, passed) {
            self.def = Arc::new(self.def.with_body(body));
            self.held.insert(passed.to_owned());
        }
    }
}

/// The definitions expansion made for what the INSTANCEs of `module` substitute, those that share
/// a name left out
fn helpers_of(module: &Module) -> Vec<&Def> {
    let mut named: HashMap<&str, usize> = HashMap::new();
    for d in &module.defs {
        *named.entry(&d.name).or_default() += 1;
    }
    module
        .defs
        .iter()
        .filter(|d| d.instance == InstanceRole::Substitution && named[d.name.as_str()] == 1)
        .map(|d| &**d)
        .collect()
}

/// The name an INSTANCE passes on through `helper`, the definition expansion made for what it
/// substitutes
fn passed_name(helper: &Def) -> Option<&Name> {
    match &helper.body {
        Ast::Ident(name) if helper.params.is_empty() => Some(name),
        _ => lower::passed_operator(helper),
    }
}

/// The comparison of each name's declarations
struct Comparison<'n, 'm, C> {
    names: &'n LoadedNames<'m>,
    /// Each name's first loaded declaration
    first: HashMap<&'m str, &'n Declaration<'m>>,
    library: &'n HashSet<String>,
    standard: &'n StandardOperators,
    cfg: C,
    /// The names found to have distinct declarations
    distinct: HashMap<&'m str, Apart>,
}

/// How far apart the declarations of one name are
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Apart {
    /// Only the cfg tells them apart, by which of them it binds ([`Difference::Binding`])
    Bound,
    /// What they say does
    Written,
}

impl<'n, 'm, C: Fn(&str) -> CfgUse> Comparison<'n, 'm, C> {
    /// Compares until no name's answer changes another's. Each name starts as one operator, so
    /// recursive definitions of one text stay one unless what tells them apart is found: their
    /// calls unfold alike
    fn of(
        names: &'n LoadedNames<'m>,
        library: &'n HashSet<String>,
        standard: &'n StandardOperators,
        cfg: C,
    ) -> Self {
        let mut first = HashMap::new();
        for declaration in names.declarations.iter().flatten() {
            first
                .entry(declaration.def.name.as_str())
                .or_insert(declaration);
        }
        let mut comparison = Self {
            names,
            first,
            library,
            standard,
            cfg,
            distinct: HashMap::new(),
        };
        loop {
            let mut found = comparison.distinct.clone();
            for d in names.declarations.iter().flatten() {
                let apart = match comparison.place(d) {
                    Place::Again(Repeat::Distinct(Difference::Binding)) => Apart::Bound,
                    Place::Again(Repeat::Distinct(_)) => Apart::Written,
                    Place::First | Place::Again(Repeat::SameMeaning | Repeat::SameValue) => {
                        continue;
                    }
                };
                let known = found.entry(d.def.name.as_str()).or_insert(apart);
                *known = apart.max(*known);
            }
            if found == comparison.distinct {
                return comparison;
            }
            comparison.distinct = found;
        }
    }

    /// Where each declaration stands, in load order
    fn places(&self) -> Vec<Place> {
        self.names
            .declarations
            .iter()
            .flatten()
            .map(|d| self.place(d))
            .collect()
    }

    fn place(&self, declaration: &Declaration<'m>) -> Place {
        let first = self.first[declaration.def.name.as_str()];
        if std::ptr::eq(first, declaration) {
            return Place::First;
        }
        let same_declaration =
            first.origin == declaration.origin && !first.redeclared && !declaration.redeclared;
        Place::Again(if same_declaration && first.def == declaration.def {
            Repeat::SameMeaning
        } else if first.text.def != declaration.text.def {
            Repeat::Distinct(Difference::Text)
        } else if method(first) != method(declaration) {
            Repeat::Distinct(Difference::Method)
        } else if let Some(difference) = self.difference(&first.text, &declaration.text) {
            Repeat::Distinct(difference)
        } else if first.def.params.is_empty() && self.is_constant(first.def) {
            Repeat::SameValue
        } else {
            Repeat::SameMeaning
        })
    }

    fn is_constant(&self, d: &'m Def) -> bool {
        level::module_level(self, &d.body, LevelSemantics::TlcBound) == Level::Constant
    }

    /// What may tell apart two declarations of one text
    fn difference(&self, a: &Text, b: &Text) -> Option<Difference> {
        let mut reads: Vec<String> = lower::free_names_of(&a.def).into_iter().collect();
        reads.sort_unstable();
        let read = reads.into_iter().find_map(|n| self.told_apart_by(n, a, b));
        let bound = (self.cfg)(&a.def.name) != CfgUse::Unbound;
        read.or_else(|| bound.then_some(Difference::Binding))
    }

    /// What may tell two bodies apart by the name `n` both read. Every loaded module shares a
    /// variable by name, and the one declaration of a constant where each body means by it what
    /// the module holding it does. The cfg binds alike what two copies recorded as one
    /// declaration
    fn told_apart_by(&self, n: String, a: &Text, b: &Text) -> Option<Difference> {
        let name = n.as_str();
        let held = a.held.contains(name) && b.held.contains(name);
        let one_declaration = match (&a.def.origin, &b.def.origin) {
            (Some(a), Some(b)) => a.read(name).is_some() && a.read(name) == b.read(name),
            _ => false,
        };
        let cfg = (self.cfg)(name);
        let one_constant = held && self.names.constants.get(name) == Some(&1);
        if one_constant && cfg != CfgUse::Body {
            None
        } else if cfg != CfgUse::Unbound && !one_declaration {
            Some(Difference::Bound(n))
        } else if self.distinct.get(name) == Some(&Apart::Written) {
            Some(Difference::Reads(n))
        } else if self.names.variables.contains(name) || self.first.contains_key(name) {
            None
        } else if self.names.constants.contains_key(name) || self.standard.get(name).is_none() {
            Some(Difference::Declared(n))
        } else {
            None
        }
    }
}

/// The Java method TLC computes `declaration` by in place of its text
fn method(declaration: &Declaration<'_>) -> Option<JavaOverride> {
    let (module, name) = &declaration.origin;
    installed_method(module, name, lower::pinst::written_arity(declaration.def))
}

/// The level TLC's startup reads, where a name the cfg binds counts as the value it may have
impl<'m, C: Fn(&str) -> CfgUse> level::ModuleNames<'m> for &Comparison<'_, 'm, C> {
    fn global(&self, n: &Name) -> Global<'m> {
        let name = n.as_str();
        let java = |op: Option<JavaOp>| op.map_or(Global::Opaque(Level::Constant), Global::Java);
        if (self.cfg)(name) != CfgUse::Unbound || self.names.constants.contains_key(name) {
            return Global::Constant;
        }
        if self.names.variables.contains(name) {
            return Global::Variable;
        }
        let Some(declaration) = self.first.get(name) else {
            return java((self.standard.get(name)).and_then(|op| JavaOp::of(op.method?)));
        };
        let (module, written) = &declaration.origin;
        match JavaOp::in_module(module, written) {
            Some(op) if self.library.contains(module) => Global::Java(op),
            Some(_) | None => Global::Def(declaration.def),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    impl<'m> LoadedNames<'m> {
        fn of(
            modules: &'m [Module],
            renamed: &HashMap<String, (String, String)>,
            library: &HashSet<String>,
            cfg: impl Fn(&str) -> CfgUse,
        ) -> Self {
            Self::beside(
                modules,
                renamed,
                library,
                &StandardOperators::default(),
                cfg,
            )
        }
    }

    #[test]
    fn a_text_repeated_beside_the_module_tlc_computes_in_java_is_another_operator() {
        let text = "TLCFP(var) == CHOOSE i \\in Int: TRUE\nG(a) == TLCFP(a)";
        let modules = [module("TLCExt", text), module("B", text)];
        let names = LoadedNames::of(&modules, &HashMap::new(), &HashSet::new(), |_| {
            CfgUse::Unbound
        });
        let places: Vec<Place> = names.into_declarations()[1]
            .iter()
            .map(|d| d.place.clone())
            .collect();
        assert_eq!(
            places,
            [
                distinct(Difference::Method),
                distinct(Difference::Reads("TLCFP".to_owned()))
            ]
        );
    }

    fn module(name: &str, body: &str) -> Module {
        let text = format!("---- MODULE {name} ----\n{body}\n====\n");
        lower::parse_module(name, &text).expect("the module parses")
    }

    /// Where module `B`'s `F` stands after module `A`'s, under a cfg that binds `bound`
    fn repeat(a: &str, b: &str, bound: &[&str]) -> Place {
        let modules = [module("A", a), module("B", b)];
        let names = LoadedNames::of(&modules, &HashMap::new(), &HashSet::new(), |n| match bound
            .contains(&n)
        {
            true => CfgUse::Declaration,
            false => CfgUse::Unbound,
        });
        let [_, of_b] = names
            .into_declarations()
            .try_into()
            .ok()
            .expect("two modules");
        of_b.into_iter()
            .find(|d| d.def.name == "F")
            .expect("F is defined")
            .place
    }

    fn distinct(why: Difference) -> Place {
        Place::Again(Repeat::Distinct(why))
    }

    #[test]
    fn a_repeated_text_is_one_operator_unless_something_tells_its_declarations_apart() {
        let name = str::to_owned;
        let same = Place::Again(Repeat::SameMeaning);
        for (text, want) in [
            ("F(n) == n + 1", same.clone()),
            ("F(n) == \\E k \\in {1}: k = n", same.clone()),
            ("VARIABLE x\nF == <<x>>", same.clone()),
            ("G(n) == n\nF(n) == G(n)", same.clone()),
            ("VARIABLE x\nG == x\nF == G", same.clone()),
            // TLC reads a LET's definitions for its level whether its body uses them or not
            ("VARIABLE x\nF == LET y == x IN 1 + 1", same.clone()),
            (
                "RECURSIVE F(_)\nF(n) == IF n = 0 THEN 0 ELSE F(n - 1)",
                same.clone(),
            ),
            ("F == 1 + 1", Place::Again(Repeat::SameValue)),
            ("G(n) == n\nF == G(1)", Place::Again(Repeat::SameValue)),
            ("K == 1 + 1\nF(n) == n + K", same.clone()),
            ("K == 1 + 1\nG(n) == n + K\nF(n) == G(n)", same.clone()),
            (
                "CONSTANT C\nF(n) == n + C",
                distinct(Difference::Declared(name("C"))),
            ),
        ] {
            assert_eq!(repeat(text, text, &[]), want, "{text:?}");
        }
    }

    #[test]
    fn a_read_definition_written_twice_or_bound_by_the_cfg_tells_its_readers_apart() {
        let (a, b) = ("G(n) == n\nF(n) == G(n)", "G(n) == n + 1\nF(n) == G(n)");
        let reads = Difference::Reads("G".to_owned());
        assert_eq!(repeat(a, b, &[]), distinct(reads));
        assert_eq!(
            repeat("F(n) == n + 1", "F(n) == n + 2", &[]),
            distinct(Difference::Text)
        );
        let own = distinct(Difference::Binding);
        assert_eq!(repeat(a, a, &["F"]), own);
        let read = distinct(Difference::Bound("G".to_owned()));
        assert_eq!(repeat(a, a, &["G"]), read);
        assert_eq!(repeat(a, a, &["F", "G"]), read);
    }

    #[test]
    fn a_module_imported_twice_gives_one_declaration() {
        let a = module("A", "F == 1 + 1");
        let modules = [a.clone(), a];
        let names = LoadedNames::of(&modules, &HashMap::new(), &HashSet::new(), |_| CfgUse::Body);
        let places: Vec<Place> = names
            .into_declarations()
            .into_iter()
            .flatten()
            .map(|d| d.place)
            .collect();
        assert_eq!(places, [Place::First, Place::Again(Repeat::SameMeaning)]);
    }
}
