//! Local copies of the `STANDARD` modules, which SANY's search order finds before the built-in
//! ones. The generator never lowers a `STANDARD` module: it evaluates a standard module's
//! operators natively and skips a proof module, so a copy is accepted only when that loses
//! nothing TLC evaluates in it
//!
//! A module outside `STANDARD` whose operators TLC replaces with Java (Bags, the
//! CommunityModules) is lowered from the local copy, but `bundled::java_differs` refuses each
//! such operator of a copy that changed the built-in definitions, as TLC runs its Java

use std::fmt;
use std::rc::Rc;

use warpspec_syntax::SourceFile;
use warpspec_syntax::ast::{DefKind, Unit};

use crate::{STANDARD, STANDARD_OPS, bundled};

/// The modules of `STANDARD` that hold TLAPS theorems and proofs, which no model evaluates;
/// every other one is a standard module whose operators are evaluated natively
const PROOF: &[&str] = &[
    "TLAPS",
    "NaturalsInduction",
    "WellFoundedInduction",
    "FiniteSetTheorems",
    "SequenceTheorems",
    "SequencesExtTheorems",
    "FunctionTheorems",
];

/// What the generator does with a module the spec loads, decided once from its source
#[derive(Debug)]
pub enum Loaded {
    /// A module outside `STANDARD`, lowered from its source
    Lowered,
    /// A `STANDARD` module with its built-in text, read from the built-in module or from a
    /// copy on disk that differs from it only in comments and layout that moves no token
    /// (`warpspec_syntax::same_module_text`), which the generator stands in for
    BuiltIn,
    /// A local proof module whose text differs from the built-in one but holds only
    /// theorems, proofs and definitions of names the evaluator computes no operator for, so a
    /// call of one is refused as unknown, and reaches no TLC module, so what TLC evaluates of
    /// them at startup prints nothing
    Theorems,
    /// A local copy holding something TLC evaluates that the generator would ignore
    Ignored(Ignored),
}

/// Why a local copy of a `STANDARD` module is refused
#[derive(Debug)]
pub struct Ignored {
    module: Rc<str>,
    why: Why,
}

#[derive(Debug)]
enum Why {
    /// a standard module whose text is not the built-in one
    Modified,
    /// a proof module's top-level ASSUME, ASSUMPTION or AXIOM
    Assume,
    /// a proof module's INSTANCE, as a unit, a named instance or within a definition
    Instance,
    /// a module nested in a proof module
    Nested,
    /// a proof module's CONSTANT or VARIABLE, which TLC's cfg and states must account for
    Declares(Rc<str>),
    /// a proof module's EXTENDS of a module outside `STANDARD`, which is skipped with it
    Extends(Rc<str>),
    /// a proof module's EXTENDS of TLC, whose Print and PrintT TLC calls at startup in every
    /// definition without parameters, which the generator skips
    Prints,
    /// a proof module's definition of an operator the evaluator computes itself, which the
    /// spec's calls would reach in place of the skipped definition
    Shadows(Rc<str>),
    /// a proof module's definition of an operator symbol, which the generator only reads as
    /// a standard operator
    Symbol(Rc<str>),
}

impl Loaded {
    /// How the generator treats `file`
    pub fn of(file: &SourceFile) -> Self {
        let name = &*file.name;
        if !STANDARD.contains(&name) {
            return Self::Lowered;
        }
        let proof = PROOF.contains(&name);
        let builtin = if proof {
            warpspec_modules::source(name)
        } else {
            warpspec_syntax::standard_source(name)
        };
        if builtin.is_some_and(|b| same_text(b, &file.text)) {
            return Self::BuiltIn;
        }
        let why = if proof {
            skipped_proof(file)
        } else {
            Some(Why::Modified)
        };
        why.map_or(Self::Theorems, |why| {
            Self::Ignored(Ignored {
                module: file.name.clone(),
                why,
            })
        })
    }
}

/// Whether two module texts are the same module, so a copy whose only change is its
/// comments, blank lines or line endings still counts as the built-in text, while any change
/// of a token or its column, which may move a junction list's bullets, does not
fn same_text(a: &str, b: &str) -> bool {
    warpspec_syntax::same_module_text(a, b)
}

/// The first unit of proof module `file` whose meaning TLC evaluates or the generator would
/// misread, if any
fn skipped_proof(file: &SourceFile) -> Option<Why> {
    let module = &file.module;
    if let Some(m) = module
        .extends
        .iter()
        .find(|m| !STANDARD.contains(&&*m.name))
    {
        return Some(Why::Extends(m.name.clone()));
    }
    // a proof module reaches no other module that prints: an INSTANCE is refused below, and
    // each module it extends is built in or a local copy checked as this one is
    if module.extends.iter().any(|m| &*m.name == "TLC") {
        return Some(Why::Prints);
    }
    // `instantiated` also holds the instances in LET and in proofs
    if !module.instantiated.is_empty() {
        return Some(Why::Instance);
    }
    module.units.iter().find_map(|unit| match unit {
        Unit::Assume { .. } => Some(Why::Assume),
        Unit::Instance { .. } => Some(Why::Instance),
        Unit::Module(_) => Some(Why::Nested),
        Unit::Variables { names, .. } => names.first().map(|n| Why::Declares(n.name.clone())),
        Unit::Constants { decls, .. } => decls.first().map(|d| Why::Declares(d.name.name.clone())),
        Unit::Def(def) if matches!(def.kind, DefKind::Instance { .. }) => Some(Why::Instance),
        Unit::Def(def) => defines(&def.name.name),
        Unit::Theorem(t) => t.name.as_ref().and_then(|n| defines(&n.name)),
        Unit::Recursive(_) | Unit::UseOrHide(_) | Unit::Separator => None,
    })
}

/// Why a proof module may not define `name`, if it may not
fn defines(name: &Rc<str>) -> Option<Why> {
    if STANDARD_OPS.contains(&&**name) || bundled::evaluated_natively(name) {
        Some(Why::Shadows(name.clone()))
    } else if !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        Some(Why::Symbol(name.clone()))
    } else {
        None
    }
}

impl fmt::Display for Ignored {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let m = &self.module;
        match &self.why {
            Why::Modified => write!(
                f,
                "local copy of standard module {m} differs from the built-in one; the generator evaluates the built-in {m} natively and would ignore the copy, which TLC loads, so remove it or keep it unmodified"
            ),
            Why::Assume => write!(
                f,
                "local proof module {m} contains an ASSUME, which the generator skips"
            ),
            Why::Instance => write!(
                f,
                "local proof module {m} contains an INSTANCE, which the generator skips"
            ),
            Why::Nested => write!(
                f,
                "local proof module {m} contains a nested module, which the generator skips"
            ),
            Why::Declares(x) => write!(
                f,
                "local proof module {m} declares {x}, which the generator skips"
            ),
            Why::Extends(x) => write!(
                f,
                "local proof module {m} EXTENDS {x}, which the generator skips"
            ),
            Why::Prints => write!(
                f,
                "local proof module {m} EXTENDS TLC, and TLC evaluates its definitions at startup, printing what they print, while the generator skips them"
            ),
            Why::Shadows(x) => write!(
                f,
                "local proof module {m} defines {x}, which shadows an operator the generator evaluates itself"
            ),
            Why::Symbol(x) => write!(
                f,
                "local proof module {m} defines operator {x}, which the generator only evaluates as a standard operator"
            ),
        }
    }
}
