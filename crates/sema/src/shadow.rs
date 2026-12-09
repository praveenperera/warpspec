//! Shared module ownership and built-in identity checks.
//!
//! Both the loader (`warpspec-syntax`) and the evaluators (`warpspec-gen`, `warpspec-interp`)
//! must agree on every module: a local copy of a standard or proof module is either the
//! built-in text (per [`warpspec_syntax::same_module_text`], where only comments and layout
//! that moves no token may differ) or refused — never silently replaced by the built-in.

use std::fmt;
use std::rc::Rc;

use warpspec_syntax::SourceFile;
use warpspec_syntax::ast::{DefKind, Unit};

/// Modules TLC builds in and the TLAPS proof modules, whose operators are evaluated natively
/// or skipped rather than lowered from source.
pub const STANDARD: &[&str] = &[
    "Naturals",
    "Integers",
    "Sequences",
    "FiniteSets",
    "TLC",
    "TLAPS",
    "NaturalsInduction",
    "WellFoundedInduction",
    "FiniteSetTheorems",
    "SequenceTheorems",
    "SequencesExtTheorems",
    "FunctionTheorems",
    "Reals",
];

/// Modules of [`STANDARD`] whose operators TLC overrides with Java methods in `tlc2.module.*`:
/// TLC loads these methods into its top-level `defns` table even for a named `INSTANCE` and
/// skips arity checks when one appears on the right of `<-`. Proof modules and `Reals` have no
/// Java module in TLC and behave as ordinary TLA+ definitions.
pub const JAVA_STANDARD: &[&str] = &["Naturals", "Integers", "Sequences", "FiniteSets", "TLC"];

/// Modules of [`STANDARD`] that hold TLAPS theorems and proofs, which no model evaluates;
/// every other one (other than `Reals`) is a standard module whose operators are evaluated
/// natively.
pub const PROOF: &[&str] = &[
    "TLAPS",
    "NaturalsInduction",
    "WellFoundedInduction",
    "FiniteSetTheorems",
    "SequenceTheorems",
    "SequencesExtTheorems",
    "FunctionTheorems",
];

/// The standard modules TLC has no Java methods for, whose definitions TLC evaluates as written
/// and the evaluator skips (`PROOF` plus `Reals`).
pub const PROOF_OR_REALS: &[&str] = &[
    "TLAPS",
    "NaturalsInduction",
    "WellFoundedInduction",
    "FiniteSetTheorems",
    "SequenceTheorems",
    "SequencesExtTheorems",
    "FunctionTheorems",
    "Reals",
];

/// Operators of the modules in [`STANDARD`] evaluated natively rather than from source.
pub const STANDARD_OPS: &[&str] = &[
    "Nat",
    "Int",
    "Real",
    "Infinity",
    "Seq",
    "Len",
    "Head",
    "Tail",
    "Append",
    "SubSeq",
    "SelectSeq",
    "Cardinality",
    "IsFiniteSet",
    "Print",
    "PrintT",
    "Assert",
    "JavaTime",
    "TLCGet",
    "TLCSet",
    "Permutations",
    "SortSeq",
    "RandomElement",
    "Any",
    "ToString",
    "TLCEval",
];

/// Operators TLC overrides in Java whose TLA+ module definitions mean something else for some
/// arguments or cannot be evaluated, by module.
pub const JAVA_DIFFERS: &[(&str, &str)] = &[
    ("Graphs", "AreConnectedIn"),
    ("Bitwise", "^^"),
    ("Bitwise", "&"),
    ("Bitwise", "|"),
    ("Bitwise", "shiftR"),
    ("Bitwise", "Not"),
];

/// Whether `name` is one of [`STANDARD`].
#[inline]
pub fn is_standard_module(name: &str) -> bool {
    STANDARD.contains(&name)
}

/// Whether `name` is one of [`JAVA_STANDARD`].
#[inline]
pub fn is_java_standard(name: &str) -> bool {
    JAVA_STANDARD.contains(&name)
}

/// Whether `name` is one of [`PROOF`].
#[inline]
pub fn is_proof_module(name: &str) -> bool {
    PROOF.contains(&name)
}

/// Whether `name` is one of [`PROOF_OR_REALS`].
#[inline]
pub fn is_non_java_standard(name: &str) -> bool {
    PROOF_OR_REALS.contains(&name)
}

/// Whether `name` is one of [`STANDARD_OPS`].
#[inline]
pub fn is_standard_op(name: &str) -> bool {
    STANDARD_OPS.contains(&name)
}

/// Whether two module texts are the same module: only comments and layout that moves no token
/// may differ. Every engine compares built-in module identity through this helper.
#[inline]
pub fn same_module_text(a: &str, b: &str) -> bool {
    warpspec_syntax::same_module_text(a, b)
}

/// Checks whether a local copy of a [`STANDARD`] module matches its built-in text. Returns
/// `Some(module_name)` if `file` is a local copy of a standard module whose text differs from
/// the built-in text (comparing strictly through [`same_module_text`]).
pub fn modified_standard_copy(
    file: &SourceFile,
    bundled_source: impl Fn(&str) -> Option<&'static str>,
) -> Option<&str> {
    let name = &*file.name;
    if !is_standard_module(name) || file.standard {
        return None;
    }
    let builtin = warpspec_syntax::standard_source(name).or_else(|| bundled_source(name));
    if builtin.is_some_and(|b| same_module_text(b, &file.text)) {
        None
    } else {
        Some(name)
    }
}

/// Checks whether a local copy of a non-[`STANDARD`] bundled module (such as `Bags` or
/// CommunityModules) differs from its built-in text. Returns `Some(module_name)` if it differs.
pub fn modified_bundled_copy(
    file: &SourceFile,
    bundled_source: impl Fn(&str) -> Option<&'static str>,
) -> Option<&str> {
    let name = &*file.name;
    if is_standard_module(name) {
        return None;
    }
    if bundled_source(name).is_some_and(|b| !same_module_text(b, &file.text)) {
        Some(name)
    } else {
        None
    }
}

/// What an evaluator does with a module the spec loads, decided once from its source.
#[derive(Debug)]
pub enum Loaded {
    /// A module outside [`STANDARD`], lowered from its source.
    Lowered,
    /// A [`STANDARD`] module with its built-in text, read from the built-in module or from a
    /// copy on disk that differs from it only in comments and layout that moves no token
    /// ([`same_module_text`]), which the evaluator stands in for.
    BuiltIn,
    /// A local proof module whose text differs from the built-in one but holds only
    /// theorems, proofs and definitions of names the evaluator computes no operator for, so a
    /// call of one is refused as unknown, and reaches no TLC module, so what TLC evaluates of
    /// them at startup prints nothing.
    Theorems,
    /// A local copy holding something TLC evaluates that the evaluator would ignore.
    Ignored(Ignored),
}

/// Why a local copy of a [`STANDARD`] module is refused.
#[derive(Debug)]
pub struct Ignored {
    module: Rc<str>,
    why: Why,
}

#[derive(Debug)]
enum Why {
    /// A standard module whose text is not the built-in one.
    Modified,
    /// A proof module's top-level ASSUME, ASSUMPTION or AXIOM.
    Assume,
    /// A proof module's INSTANCE, as a unit, a named instance or within a definition.
    Instance,
    /// A module nested in a proof module.
    Nested,
    /// A proof module's CONSTANT or VARIABLE, which TLC's cfg and states must account for.
    Declares(Rc<str>),
    /// A proof module's EXTENDS of a module outside [`STANDARD`], which is skipped with it.
    Extends(Rc<str>),
    /// A proof module's EXTENDS of TLC, whose Print and PrintT TLC calls at startup in every
    /// definition without parameters, which the evaluator skips.
    Prints,
    /// A proof module's definition of an operator the evaluator computes itself, which the
    /// spec's calls would reach in place of the skipped definition.
    Shadows(Rc<str>),
    /// A proof module's definition of an operator symbol, which the evaluator only reads as
    /// a standard operator.
    Symbol(Rc<str>),
}

impl Loaded {
    /// Classifies `file` using `is_native_op` to identify non-standard operators evaluated
    /// natively (e.g. bundled Java overrides).
    pub fn of(file: &SourceFile, is_native_op: impl Fn(&str) -> bool) -> Self {
        let name = &*file.name;
        if !is_standard_module(name) {
            return Self::Lowered;
        }
        let proof = is_proof_module(name);
        let builtin = if proof {
            warpspec_modules::source(name)
        } else {
            warpspec_syntax::standard_source(name)
        };
        if builtin.is_some_and(|b| same_module_text(b, &file.text)) {
            return Self::BuiltIn;
        }
        let why = if proof {
            skipped_proof(file, &is_native_op)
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

/// The first unit of proof module `file` whose meaning TLC evaluates or the evaluator would
/// misread, if any.
fn skipped_proof(file: &SourceFile, is_native_op: &impl Fn(&str) -> bool) -> Option<Why> {
    let module = &file.module;
    if let Some(m) = module.extends.iter().find(|m| !is_standard_module(&m.name)) {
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
        Unit::Def(def) => defines(&def.name.name, is_native_op),
        Unit::Theorem(t) => t.name.as_ref().and_then(|n| defines(&n.name, is_native_op)),
        Unit::Recursive(_) | Unit::UseOrHide(_) | Unit::Separator => None,
    })
}

/// Why a proof module may not define `name`, if it may not.
fn defines(name: &Rc<str>, is_native_op: &impl Fn(&str) -> bool) -> Option<Why> {
    if is_standard_op(name) || is_native_op(name) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use warpspec_syntax::{Library, check_file};

    static SEQ: AtomicUsize = AtomicUsize::new(0);

    fn checked_file(name: &str, text: &str) -> SourceFile {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-sema-shadow-{}-{}-{name}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::create_dir_all(&dir);
        let path = dir.join(format!("{name}.tla"));
        std::fs::write(&path, text).unwrap();
        let lib = Library::default();
        let checked = check_file(&path, &lib);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(checked.accepted(), "{:?}", checked.errors());
        checked.sources().last().expect("root source").clone()
    }

    #[test]
    fn unmodified_standard_module_with_comment_diff_is_builtin() {
        let src = warpspec_syntax::standard_source("Naturals").expect("Naturals built-in");
        let commented = format!("\\* extra comment\n{src}");
        assert!(same_module_text(src, &commented));
        let file = checked_file("Naturals", &commented);
        assert!(matches!(Loaded::of(&file, |_| false), Loaded::BuiltIn));
        assert_eq!(
            modified_standard_copy(&file, warpspec_modules::source),
            None
        );
    }

    #[test]
    fn modified_standard_module_is_refused() {
        let file = checked_file("Naturals", "---- MODULE Naturals ----\nExtra == 1\n====\n");
        assert!(matches!(Loaded::of(&file, |_| false), Loaded::Ignored(_)));
        assert_eq!(
            modified_standard_copy(&file, warpspec_modules::source),
            Some("Naturals")
        );
    }

    #[test]
    fn modified_proof_module_with_assume_or_shadow_is_refused() {
        let ok = checked_file("TLAPS", "---- MODULE TLAPS ----\nHelper == TRUE\n====\n");
        assert!(matches!(Loaded::of(&ok, |_| false), Loaded::Theorems));

        let with_assume = checked_file("TLAPS", "---- MODULE TLAPS ----\nASSUME TRUE\n====\n");
        assert!(matches!(
            Loaded::of(&with_assume, |_| false),
            Loaded::Ignored(_)
        ));

        let shadowing = checked_file("TLAPS", "---- MODULE TLAPS ----\nHead(s) == s\n====\n");
        assert!(matches!(
            Loaded::of(&shadowing, |_| false),
            Loaded::Ignored(_)
        ));
    }
}
