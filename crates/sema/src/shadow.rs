//! Shared module ownership and built-in identity checks.
//!
//! Both the loader (`warpspec-syntax`) and the evaluators (`warpspec-gen`, `warpspec-interp`)
//! must agree on every module: a local copy of a standard or proof module is either the
//! built-in text (per [`warpspec_syntax::same_module_text`], where only comments and layout
//! that moves no token may differ) or refused — never silently replaced by the built-in.

use std::fmt;
use std::path::{Path, PathBuf};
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

/// Non-standard bundled modules for which TLC or CommunityModules registers Java overrides by
/// module and operator name. Pure-TLA+ bundled modules (such as `Relation`, `Folds`, `Quorum`,
/// `HTML`, `DifferentialEquations`, and theorem/proof modules) have no Java overrides, so a
/// local copy on disk is lowered and evaluated from its own TLA+ source, matching TLC.
pub const JAVA_BUNDLED: &[&str] = &[
    "AnySet",
    "Bags",
    "BagsExt",
    "Bitwise",
    "CBOR",
    "CSV",
    "Combinatorics",
    "CommunityModules",
    "DyadicRationals",
    "FiniteSetsExt",
    "Functions",
    "GraphViz",
    "Graphs",
    "IOUtils",
    "Json",
    "Randomization",
    "SVG",
    "SequencesExt",
    "ShiViz",
    "Statistics",
    "Strings",
    "TLCEval",
    "TLCExt",
    "TransitiveClosure",
    "UndirectedGraphs",
    "VectorClocks",
    "_JsonTrace",
    "_Possible",
    "_TLCTrace",
];

/// Operators of non-[`STANDARD`] bundled modules that TLC or CommunityModules overrides with a
/// Java method (`tlc2.module.*`, `TLCBuiltInOverrides`, or `tlc2.overrides.TLCOverrides`).
///
/// When one of these operators is NOT directly overridden in `.cfg`, TLC runs its Java method
/// directly and never evaluates its TLA+ body, so `.cfg` overrides on other operators referenced
/// inside the TLA+ body (such as `CONSTANT BagToSet <- Override` when calling `Bags!BagIn`) do
/// not affect it. Direct overrides (`Op <- Override`, `Op = Val`, `Op <-[M] Override`) still
/// override `Op`, while module-scoped constant values (`Op = [M] Val`) are overwritten by TLC's
/// `processModuleOverrides`.
pub const JAVA_OVERRIDES: &[(&str, &[&str])] = &[
    ("AnySet", &["ANY"]),
    (
        "Bags",
        &[
            "EmptyBag",
            "IsABag",
            "BagCardinality",
            "BagIn",
            "CopiesIn",
            "\\oplus",
            "\\ominus",
            "BagUnion",
            "\\sqsubseteq",
            "BagOfAll",
            "BagToSet",
            "SetToBag",
        ],
    ),
    ("BagsExt", &["FoldBag"]),
    ("Bitwise", &["And", "Or", "Xor", "Not", "shiftR"]),
    (
        "CBOR",
        &["ToCBOR", "FromCBOR", "CBORSerialize", "CBORDeserialize"],
    ),
    (
        "CSV",
        &["CSVWriteRecord", "CSVWrite", "CSVRead", "CSVRecords"],
    ),
    ("Combinatorics", &["factorial", "choose"]),
    ("DyadicRationals", &["Reduce"]),
    ("FiniteSetsExt", &["Quantify", "kSubset", "FoldSet"]),
    (
        "Functions",
        &[
            "IsInjective",
            "AntiFunction",
            "FoldFunction",
            "FoldFunctionOnSet",
        ],
    ),
    ("GraphViz", &["DotDiGraph"]),
    (
        "Graphs",
        &["SimplePath", "AreConnectedIn", "IsStronglyConnected"],
    ),
    (
        "IOUtils",
        &[
            "IODeserialize",
            "IOSerialize",
            "Serialize",
            "Deserialize",
            "atoi",
            "IOEnv",
            "IOExec",
            "IOEnvExec",
            "IOExecTemplate",
            "IOEnvExecTemplate",
        ],
    ),
    (
        "Json",
        &[
            "ToJson",
            "ToJsonArray",
            "ToJsonObject",
            "ndJsonDeserialize",
            "JsonDeserialize",
            "ndJsonSerialize",
            "JsonSerialize",
        ],
    ),
    (
        "Randomization",
        &["RandomSubset", "RandomSetOfSubsets", "RandomSubsetSet"],
    ),
    (
        "SVG",
        &[
            "SVGElemToString",
            "NodeOfRingNetwork",
            "NodesOfDirectedMultiGraph",
            "PointOnLine",
        ],
    ),
    (
        "SequencesExt",
        &[
            "SetToSeq",
            "SetToSeqs",
            "Contains",
            "LongestCommonPrefix",
            "FoldSeq",
            "FoldLeft",
            "FoldRight",
            "FoldLeftDomain",
            "FoldRightDomain",
            "IsPrefix",
            "SelectInSeq",
            "SelectInSubSeq",
            "SelectLastInSeq",
            "SelectLastInSubSeq",
            "RemoveFirst",
            "RemoveFirstMatch",
            "Suffixes",
            "AllSubSeqs",
        ],
    ),
    ("Statistics", &["ChiSquare"]),
    (
        "TLCExt",
        &[
            "AssertError",
            "PickSuccessor",
            "ToTrace",
            "CounterExample",
            "Trace",
            "TLCDefer",
            "TLCNoOp",
            "TLCModelValue",
            "TLCCache",
            "TLCFP",
            "TLCEvalDefinition",
            "TLCGetOrDefault",
            "TLCGetAndSet",
        ],
    ),
    ("TransitiveClosure", &["Warshall"]),
    (
        "UndirectedGraphs",
        &["SimplePath", "AreConnectedIn", "ConnectedComponents"],
    ),
    ("VectorClocks", &["CausalOrder"]),
    ("_JsonTrace", &["_TLCState"]),
    ("_Possible", &["_Counts"]),
    (
        "_TLCTrace",
        &["_TLCTraceSerialize", "_TLCTraceDeserialize", "_TLCState"],
    ),
];

/// Operators of [`JAVA_STANDARD`] modules that TLC overrides with Java methods in `tlc2.module.*`.
const JAVA_STANDARD_OVERRIDES: &[(&str, &[&str])] = &[
    (
        "Naturals",
        &[
            "Nat", "+", "-", "*", "<", "\\leq", ">", "\\geq", "..", "\\div", "%", "^",
        ],
    ),
    (
        "Integers",
        &[
            "Int", "Nat", "+", "-", "*", "<", "\\leq", ">", "\\geq", "..", "-.", "\\div", "%", "^",
        ],
    ),
    (
        "Sequences",
        &[
            "Seq",
            "Len",
            "Head",
            "Tail",
            "Append",
            "\\o",
            "SubSeq",
            "SelectSeq",
        ],
    ),
    ("FiniteSets", &["IsFiniteSet", "Cardinality"]),
    (
        "TLC",
        &[
            "Print",
            "PrintT",
            "ToString",
            "Assert",
            "JavaTime",
            ":>",
            "@@",
            "SortSeq",
            "Permutations",
            "RandomElement",
            "Any",
            "TLCGet",
            "TLCSet",
            "TLCEval",
        ],
    ),
];

/// Whether TLC or CommunityModules overrides operator `op` of module `module` with a Java method.
#[inline]
pub fn is_java_override(module: &str, op: &str) -> bool {
    JAVA_STANDARD_OVERRIDES
        .iter()
        .chain(JAVA_OVERRIDES.iter())
        .any(|(m, ops)| *m == module && ops.contains(&op))
}

/// Whether `path` names a TLC trace-exploration spec file (`*_TTrace*`), matching
/// `tlc2.TraceExplorationSpec.isTESpecFile`, for which TLC skips loading `_TLCTrace.tla`.
pub fn is_te_spec_file(path: &Path) -> bool {
    path.file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|name| name.contains("_TTrace"))
}

/// Built-in modules TLC loads implicitly when trace-exploration spec generation is active:
/// `_TLCTrace` and its transitive `LOCAL INSTANCE` / `EXTENDS` dependencies.
const TLC_TRACE_MODULES: &[&str] = &[
    "_TLCTrace",
    "TLC",
    "TLCExt",
    "Sequences",
    "FiniteSets",
    "Naturals",
    "Integers",
];

/// Checks whether a local file in `search_dirs` shadows `_TLCTrace.tla` (or any built-in module
/// `_TLCTrace` transitively loads that is not already in `loaded`) with text differing from the
/// built-in module per [`same_module_text`]. Returns `Some((module_name, path))` for the first
/// shadowing file found.
pub fn shadowed_tlc_trace(
    loaded: &[SourceFile],
    search_dirs: &[PathBuf],
) -> Option<(&'static str, PathBuf)> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    for dir in search_dirs {
        let candidate = if dir.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            dir.to_path_buf()
        };
        if !dirs.contains(&candidate) {
            dirs.push(candidate);
        }
    }
    for &name in TLC_TRACE_MODULES {
        // Modules already loaded by the spec (other than `_TLCTrace` itself) are checked by
        // `Loaded::of` / `modified_java_bundled_in` with their own diagnostics.
        if name != "_TLCTrace" && loaded.iter().any(|f| &*f.name == name) {
            continue;
        }
        let filename = format!("{name}.tla");
        let Some(candidate) = dirs
            .iter()
            .map(|d| d.join(&filename))
            .find(|p| std::fs::symlink_metadata(p).is_ok())
        else {
            continue;
        };
        let Ok(text) = std::fs::read_to_string(&candidate) else {
            return Some((name, candidate));
        };
        let matches = [
            warpspec_syntax::standard_source(name),
            warpspec_modules::source(name),
        ]
        .into_iter()
        .flatten()
        .any(|b| same_module_text(b, &text));
        if !matches {
            return Some((name, candidate));
        }
    }
    None
}

/// Whether `name` is a non-standard bundled module with Java overrides in TLC/CommunityModules.
#[inline]
pub fn is_java_bundled(name: &str) -> bool {
    JAVA_BUNDLED.contains(&name)
}

/// Checks whether any loaded non-[`STANDARD`] module in [`JAVA_BUNDLED`] (or any non-standard
/// module in its transitive `EXTENDS` / `INSTANCE` dependency closure) differs from its built-in
/// text. Returns `Some((java_module, modified_module))` for the first mismatch found. Pure-TLA+
/// bundled modules not depended on by any loaded `JAVA_BUNDLED` module (such as a local
/// `Relation.tla` imported only by user code) are allowed and lowered from their own source,
/// matching TLC. A standalone module consisting only of native operators needs no TLA+ bodies
pub fn modified_java_bundled_in<'a>(
    files: &'a [SourceFile],
    bundled_source: impl Fn(&str) -> Option<&'static str>,
    native: impl Fn(&str, &str) -> bool,
) -> Option<(&'a str, &'a str)> {
    use std::collections::{HashMap, HashSet};

    let by_name: HashMap<&str, &'a SourceFile> = files.iter().map(|f| (&*f.name, f)).collect();
    for owner in files {
        let owner_name = &*owner.name;
        if is_standard_module(owner_name) || !is_java_bundled(owner_name) {
            continue;
        }
        if owner.module.extends.is_empty()
            && owner.module.instantiated.is_empty()
            && owner
                .module
                .units
                .iter()
                .all(|unit| matches!(unit, Unit::Def(def) if native(owner_name, &def.name.name)))
        {
            continue;
        }
        let mut visited = HashSet::new();
        let mut queue = vec![owner_name];
        while let Some(cur) = queue.pop() {
            if !visited.insert(cur) || is_standard_module(cur) {
                continue;
            }
            let Some(file) = by_name.get(cur).copied() else {
                continue;
            };
            // `Bags` exists in both `warpspec_modules` (with `EXTENDS TLC`) and SANY's stdlib
            let matches_builtin = [bundled_source(cur), warpspec_syntax::standard_source(cur)]
                .into_iter()
                .flatten()
                .any(|b| same_module_text(b, &file.text));
            if !matches_builtin {
                return Some((owner_name, &file.name));
            }
            for ext in &file.module.extends {
                queue.push(&ext.name);
            }
            for inst in &file.module.instantiated {
                queue.push(&inst.name);
            }
        }
    }
    None
}

/// Checks whether any loaded module in `files` has a local Java override class
/// (`<Module>.class`) or `tlc2/overrides/TLCOverrides.class` in `search_dirs` (or beside
/// any loaded module's `.tla` file), which TLC's `TLAClass.loadClass` loads in place of
/// TLA+ operator definitions. Returns `Some((module_or_class, class_path))` for the first
/// local `.class` override found.
pub fn user_module_override(
    files: &[SourceFile],
    search_dirs: &[PathBuf],
) -> Option<(String, PathBuf)> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut push_dir = |dir: &Path| {
        let candidate = if dir.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            dir.to_path_buf()
        };
        if !dirs.contains(&candidate) {
            dirs.push(candidate);
        }
    };
    for dir in search_dirs {
        push_dir(dir);
    }
    for file in files {
        if let Some(parent) = file.path.as_deref().and_then(Path::parent) {
            push_dir(parent);
        }
    }
    for dir in &dirs {
        for rel in [
            Path::new("tlc2")
                .join("overrides")
                .join("TLCOverrides.class"),
            PathBuf::from("tlc2.overrides.TLCOverrides.class"),
        ] {
            let candidate = dir.join(rel);
            if candidate.is_file() {
                return Some(("tlc2.overrides.TLCOverrides".to_string(), candidate));
            }
        }
    }
    for file in files {
        let filename = format!("{}.class", file.name);
        for dir in &dirs {
            let candidate = dir.join(&filename);
            if candidate.is_file() {
                return Some((file.name.to_string(), candidate));
            }
        }
    }
    None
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

    #[test]
    fn modified_java_bundled_in_allows_pure_tla_and_refuses_java_or_dependency() {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-sema-shadow-bundled-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::create_dir_all(&dir);
        let lib = warpspec_modules::all()
            .fold(Library::default(), |lib, (n, src)| lib.with_module(n, src));

        // pure-TLA+ local Relation.tla imported only by user code is allowed
        let rel_dir = dir.join("rel");
        let _ = std::fs::create_dir_all(&rel_dir);
        std::fs::write(
            rel_dir.join("Relation.tla"),
            "---- MODULE Relation ----\nMyRel(x) == x\n====\n",
        )
        .unwrap();
        let user_path = rel_dir.join("User.tla");
        std::fs::write(
            &user_path,
            "---- MODULE User ----\nEXTENDS Relation\nOk == MyRel(1) = 1\n====\n",
        )
        .unwrap();
        let checked = check_file(&user_path, &lib);
        assert!(checked.accepted(), "{:?}", checked.errors());
        assert_eq!(
            modified_java_bundled_in(checked.sources(), warpspec_modules::source, |_, _| false),
            None
        );

        // modified Folds.tla depended on by bundled Functions.tla (JAVA_BUNDLED) is refused
        let fold_dir = dir.join("fold");
        let _ = std::fs::create_dir_all(&fold_dir);
        std::fs::write(
            fold_dir.join("Folds.tla"),
            "---- MODULE Folds ----\nMapThenFoldSet(op(_,_), base, f(_), choose(_), S) == base\n====\n",
        )
        .unwrap();
        let fn_user = fold_dir.join("FnUser.tla");
        std::fs::write(
            &fn_user,
            "---- MODULE FnUser ----\nEXTENDS Integers, Functions\nOk == FoldFunction(+, 0, <<1>>) = 0\n====\n",
        )
        .unwrap();
        let checked = check_file(&fn_user, &lib);
        assert!(checked.accepted(), "{:?}", checked.errors());
        assert_eq!(
            modified_java_bundled_in(checked.sources(), warpspec_modules::source, |_, _| false),
            Some(("Functions", "Folds"))
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn tlc_trace_modules_covers_transitive_closure() {
        use std::collections::HashSet;

        let dir = std::env::temp_dir().join(format!(
            "warpspec-sema-tlctrace-closure-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::create_dir_all(&dir);
        let dummy = dir.join("EmptySpec.tla");
        std::fs::write(
            &dummy,
            "---- MODULE EmptySpec ----\nEXTENDS _TLCTrace\n====\n",
        )
        .unwrap();
        let checked = check_file(&dummy, &Library::default());
        assert!(checked.accepted(), "{:?}", checked.errors());
        let loaded: HashSet<&str> = checked
            .sources()
            .iter()
            .map(|f| f.name.as_ref())
            .filter(|&n| n != "EmptySpec")
            .collect();
        let expected: HashSet<&str> = TLC_TRACE_MODULES.iter().copied().collect();
        assert_eq!(loaded, expected);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
