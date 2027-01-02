//! What each loaded definition is to the others of its name. The loaded modules share one
//! namespace, which a module reaches twice by extending it along two paths, and in which a bare
//! INSTANCE can put an operator its module also writes
//!
//! [`LoadedNames::of`] is the one place that decides it, once for every name before any is
//! loaded, and [`Repeat`] is the whole answer

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_sema::level::{self, Global, JavaOp, Level, LevelSemantics};
use warpspec_syntax::lower::{self, Def, Module, Name};

use super::{distinct_declarations, is_standard_op};

/// What a definition is to the first loaded one of its name
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Repeat {
    /// The same declaration imported again, or another of one operator, which no use can tell
    /// apart. SANY keeps one
    SameMeaning,
    /// A declaration something may tell apart, so every use of the name is refused
    Distinct(Difference),
}

/// What may tell two declarations of one name apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Difference {
    /// Their texts
    Text,
    /// The cfg, which binds this name: theirs, or one they read
    Bound(String),
    /// Startup, which computes a value for each
    StartupValue,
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
            Self::Bound(bound) => format!("{distinct}, which the cfg's {bound} may tell apart"),
            Self::StartupValue => format!("{distinct}, each of which TLC computes at startup"),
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

/// A definition where one module holds it
pub(super) struct Declaration<'m> {
    pub(super) def: &'m Arc<Def>,
    /// The module and name it was written as
    pub(super) origin: (String, String),
    pub(super) place: Place,
    /// Whether an INSTANCE made the module a declaration of its own, which a cfg can bind apart
    /// from the one it copies
    redeclared: bool,
}

/// Every name the loaded modules define or declare
pub(super) struct LoadedNames<'m> {
    /// By module, in the order each writes them
    declarations: Vec<Vec<Declaration<'m>>>,
    constants: HashSet<&'m str>,
    variables: HashSet<&'m str>,
}

impl<'m> LoadedNames<'m> {
    /// The names of `modules`, where `renamed` gives the module and name a LOCAL definition
    /// renamed apart was written as, TLC may compute what a `library` module defines in Java,
    /// and the cfg binds the names `bound` picks
    pub(super) fn of(
        modules: &'m [Module],
        renamed: &HashMap<String, (String, String)>,
        library: &HashSet<String>,
        bound: impl Fn(&str) -> bool,
    ) -> Self {
        let mut names = Self {
            declarations: modules
                .iter()
                .map(|m| {
                    m.defs
                        .iter()
                        .map(|def| Declaration::of(m, def, renamed))
                        .collect()
                })
                .collect(),
            constants: modules
                .iter()
                .flat_map(|m| m.constants.iter().map(String::as_str))
                .collect(),
            variables: modules
                .iter()
                .flat_map(|m| m.variables.iter().map(String::as_str))
                .collect(),
        };
        let places = Comparison::of(&names, library, bound).places();
        for (declaration, place) in names.declarations.iter_mut().flatten().zip(places) {
            declaration.place = place;
        }
        names
    }

    /// Whether some module declares `name` a constant or variable
    pub(super) fn declares(&self, name: &str) -> bool {
        self.constants.contains(name) || self.variables.contains(name)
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
            redeclared: module.named_copies.contains(&def.name)
                || module.copied_by.contains_key(&def.name),
        }
    }
}

/// The comparison of each name's declarations
struct Comparison<'n, 'm, B> {
    names: &'n LoadedNames<'m>,
    /// Each name's first loaded declaration
    first: HashMap<&'m str, &'n Declaration<'m>>,
    library: &'n HashSet<String>,
    bound: B,
    /// The names found to have distinct declarations
    distinct: HashSet<&'m str>,
}

impl<'n, 'm, B: Fn(&str) -> bool> Comparison<'n, 'm, B> {
    /// Compares until no name's answer changes another's. Each name starts as one operator, so
    /// recursive definitions of one text stay one unless what tells them apart is found: their
    /// calls unfold alike
    fn of(names: &'n LoadedNames<'m>, library: &'n HashSet<String>, bound: B) -> Self {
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
            bound,
            distinct: HashSet::new(),
        };
        loop {
            let found: Vec<&'m str> = names
                .declarations
                .iter()
                .flatten()
                .filter(|d| !comparison.distinct.contains(d.def.name.as_str()))
                .filter(|d| matches!(comparison.place(d), Place::Again(Repeat::Distinct(_))))
                .map(|d| d.def.name.as_str())
                .collect();
            if found.is_empty() {
                return comparison;
            }
            comparison.distinct.extend(found);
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
        let difference = if first.def != declaration.def {
            Some(Difference::Text)
        } else if same_declaration {
            None
        } else {
            self.difference(first.def)
        };
        Place::Again(difference.map_or(Repeat::SameMeaning, Repeat::Distinct))
    }

    /// What may tell apart two declarations of the text `d`
    fn difference(&self, d: &'m Def) -> Option<Difference> {
        if (self.bound)(&d.name) {
            return Some(Difference::Bound(d.name.clone()));
        }
        let mut reads: Vec<String> = lower::free_names_of(d).into_iter().collect();
        reads.sort_unstable();
        reads.into_iter().find_map(|n| self.told_apart_by(n)).or({
            let at_startup = d.params.is_empty()
                && level::module_level(self, &d.body, LevelSemantics::TlcBound) == Level::Constant;
            at_startup.then_some(Difference::StartupValue)
        })
    }

    /// What may tell two bodies apart by the name `n` both read. Every loaded module shares a
    /// variable by name
    fn told_apart_by(&self, n: String) -> Option<Difference> {
        let name = n.as_str();
        if (self.bound)(name) {
            Some(Difference::Bound(n))
        } else if self.distinct.contains(name) {
            Some(Difference::Reads(n))
        } else if self.names.variables.contains(name) || self.first.contains_key(name) {
            None
        } else if self.names.constants.contains(name) || !is_standard_op(name) {
            Some(Difference::Declared(n))
        } else {
            None
        }
    }
}

/// The level TLC's startup reads, where a name the cfg binds counts as the value it may have
impl<'m, B: Fn(&str) -> bool> level::ModuleNames<'m> for &Comparison<'_, 'm, B> {
    fn global(&self, n: &Name) -> Global<'m> {
        let name = n.as_str();
        let java = |op: Option<JavaOp>| op.map_or(Global::Opaque(Level::Constant), Global::Java);
        if (self.bound)(name) || self.names.constants.contains(name) {
            return Global::Constant;
        }
        if self.names.variables.contains(name) {
            return Global::Variable;
        }
        let Some(declaration) = self.first.get(name) else {
            return java(JavaOp::named(name));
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

    fn module(name: &str, body: &str) -> Module {
        let text = format!("---- MODULE {name} ----\n{body}\n====\n");
        lower::parse_module(name, &text).expect("the module parses")
    }

    /// Where module `B`'s `F` stands after module `A`'s, under a cfg that binds `bound`
    fn repeat(a: &str, b: &str, bound: &[&str]) -> Place {
        let modules = [module("A", a), module("B", b)];
        let names = LoadedNames::of(&modules, &HashMap::new(), &HashSet::new(), |n| {
            bound.contains(&n)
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
                same,
            ),
            // each declaration keeps a value of its own at startup
            ("F == 1 + 1", distinct(Difference::StartupValue)),
            ("G(n) == n\nF == G(1)", distinct(Difference::StartupValue)),
            (
                "K == 1 + 1\nF(n) == n + K",
                distinct(Difference::Reads(name("K"))),
            ),
            (
                "K == 1 + 1\nG(n) == n + K\nF(n) == G(n)",
                distinct(Difference::Reads(name("G"))),
            ),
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
        for bound in ["F", "G"] {
            let want = distinct(Difference::Bound(bound.to_owned()));
            assert_eq!(repeat(a, a, &[bound]), want);
        }
    }

    #[test]
    fn a_module_imported_twice_gives_one_declaration() {
        let a = module("A", "F == 1 + 1");
        let modules = [a.clone(), a];
        let names = LoadedNames::of(&modules, &HashMap::new(), &HashSet::new(), |_| true);
        let places: Vec<Place> = names
            .into_declarations()
            .into_iter()
            .flatten()
            .map(|d| d.place)
            .collect();
        assert_eq!(places, [Place::First, Place::Again(Repeat::SameMeaning)]);
    }
}
