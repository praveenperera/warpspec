//! The operators of the built-in modules (`warpspec_modules`) that TLC implements in Java with
//! a meaning their TLA+ definitions do not have

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use warpspec_modules::source;
use warpspec_syntax::lower::{Ast, Decl, Def, Module};

use crate::frontend::Uses;

/// The name a refused operator's body is rewritten to call; it is not an identifier, so no
/// module can define or write it
pub const JAVA_OVERRIDE: &str = "!java-override";

/// Integer conversion for the selected multiplicity of `BagIn` and `CopiesIn`
pub const BAG_COUNT: &str = "!bag-count";

/// Validate every input bag before evaluating `BagCardinality` or `(+)`
pub const CHECK_BAGS: &str = "!check-bags";

/// A sequence fold whose Java override requires a tuple before it calls the operator
pub const CHECK_FOLD: &str = "!check-sequence-fold";

/// The name a natively computed operator's body is rewritten to call where a named instance
/// reads it, which the evaluator's native operators do not reach
pub const QUALIFIED_NATIVE: &str = "!qualified-native";

/// The name a `LET`-instantiated operator's body is rewritten to call when a cfg entry
/// overrides its origin declaration, which the generator does not apply inside `LET INSTANCE`
pub const LET_CFG_OVERRIDE: &str = "!let-cfg-override";

/// Prefix for pristine, un-overridden copies of bundled definitions referenced inside the TLA+
/// bodies of Java-overridden operators, so `.cfg` overrides on other operators never bleed into
/// a Java-overridden operator's evaluation
pub const JAVA_BUILTIN_PREFIX: &str = "!jb!";

/// Operators TLC replaces with Java whose TLA+ definitions do not say what the Java does:
/// they are placeholders (`TRUE`, `CHOOSE v : TRUE`) for I/O, randomness, the current trace
/// or TLC's registers, TLCCache reuses a value TLC computed earlier, or they format or order
/// values the way TLC's Java does rather than as the definition says. The definition is never
/// staged: `const_eval::Builtins::java` computes what the Java does where the arguments are
/// constant and the generator can (the file, process, CSV, Json, Randomization, SVG and
/// Statistics operators, TLCModelValue, TLCGetOrDefault, TLCFP, atoi and SetToSeq, which the
/// stager also computes on a runtime set), and [`override_error`] refuses every other call,
/// with the reason. TestRandomSetOfSubsets is not overridden itself, but its five draws of
/// RandomSetOfSubsets are computed natively. TLC binds an override by module and operator
/// name, wherever the module's source comes from, so these are refused for a module of
/// that name read from disk as well
const REFUSED: &[(&str, &[&str])] = &[
    // the sum of the counts each of TLC's workers keeps, which the run's count stands for
    ("_Possible", &["_Counts"]),
    (
        "TLCExt",
        &[
            "AssertError",
            "TLCGetOrDefault",
            "TLCGetAndSet",
            "Trace",
            "CounterExample",
            "ToTrace",
            "TLCModelValue",
            "TLCDefer",
            "TLCCache",
            "PickSuccessor",
            "TLCFP",
            "TLCEvalDefinition",
        ],
    ),
    (
        "Randomization",
        &[
            "RandomSubset",
            "RandomSetOfSubsets",
            "TestRandomSetOfSubsets",
        ],
    ),
    (
        "IOUtils",
        &[
            "IOSerialize",
            "IODeserialize",
            "Serialize",
            "Deserialize",
            "IOExec",
            "IOEnvExec",
            "IOExecTemplate",
            "IOEnvExecTemplate",
            "IOEnv",
            "atoi",
        ],
    ),
    (
        "CSV",
        &["CSVWrite", "CSVWriteRecord", "CSVRead", "CSVRecords"],
    ),
    (
        "Json",
        &[
            "ToJson",
            "ToJsonArray",
            "ToJsonObject",
            "JsonSerialize",
            "JsonDeserialize",
            "ndJsonSerialize",
            "ndJsonDeserialize",
        ],
    ),
    (
        "CBOR",
        &["ToCBOR", "FromCBOR", "CBORSerialize", "CBORDeserialize"],
    ),
    ("Statistics", &["ChiSquare"]),
    (
        "SVG",
        &[
            "NodeOfRingNetwork",
            "NodesOfDirectedMultiGraph",
            "PointOnLine",
            "SVGElemToString",
        ],
    ),
    ("GraphViz", &["DotDiGraph"]),
    ("VectorClocks", &["CausalOrder"]),
    ("ShiViz", &["Host", "Clock"]),
    // TLC's Java orders the sequence by its own set enumeration, not by the definition's
    // CHOOSE over injective functions
    ("SequencesExt", &["SetToSeq"]),
    // TLC's Java returns a lazy KSubsetValue, whose behavior on infinite bases, large sets,
    // ToString thresholds, and argument errors differs from the TLA+ set-builder definition
    ("FiniteSetsExt", &["kSubset"]),
];

/// Operators TLC replaces with Java by module and operator name, wherever the module's
/// source comes from, that the generator evaluates from their TLA+ definitions: the built-in
/// text's definitions mean what the Java computes, a modified copy's need not. TLC binds
/// the Java of tla2tools' class-named modules (Bags, TransitiveClosure, AnySet) whenever the
/// module is loaded, and the CommunityModules' `@TLAPlusOperator`s with their jar on the
/// classpath, which the bundled CommunityModules stand for. The operators `NATIVE` computes
/// whatever the source and those `REFUSED` lists are left out
const JAVA_DEFINED: &[(&str, &[&str])] = &[
    (
        "Bags",
        &[
            "BagToSet",
            "SetToBag",
            "BagIn",
            "EmptyBag",
            "\\oplus",
            "\\ominus",
            "BagUnion",
            "\\sqsubseteq",
            "BagOfAll",
            "BagCardinality",
            "CopiesIn",
        ],
    ),
    ("Bitwise", &["And", "Or", "Xor"]),
    ("Combinatorics", &["choose", "factorial"]),
    ("FiniteSetsExt", &["FoldSet"]),
    (
        "Functions",
        &[
            "AntiFunction",
            "FoldFunction",
            "FoldFunctionOnSet",
            "IsInjective",
        ],
    ),
    ("Graphs", &["IsStronglyConnected", "SimplePath"]),
    ("UndirectedGraphs", &["AreConnectedIn", "SimplePath"]),
    (
        "SequencesExt",
        &[
            "AllSubSeqs",
            "Contains",
            "FoldLeft",
            "FoldLeftDomain",
            "FoldRight",
            "FoldRightDomain",
            "FoldSeq",
            "IsPrefix",
            "RemoveFirst",
            "RemoveFirstMatch",
            "ReplaceAllSubSeqs",
            "ReplaceFirstSubSeq",
            "SelectInSeq",
            "SelectInSubSeq",
            "SelectLastInSeq",
            "SelectLastInSubSeq",
            "SetToSeqs",
            "Suffixes",
        ],
    ),
    ("TLCExt", &["TLCNoOp"]),
    ("TransitiveClosure", &["Warshall"]),
    ("AnySet", &["ANY"]),
];

/// Collects every identifier and applied operator name referenced inside `a`
fn collect_refs<'a>(a: &'a Ast, out: &mut HashSet<&'a str>) {
    match a {
        Ast::Ident(x) | Ast::Apply(x, _) => {
            out.insert(x);
        }
        _ => {}
    }
    for c in warpspec_syntax::lower::children(a) {
        collect_refs(c, out);
    }
}

/// Whether lowered module `local` preserves the built-in module `name`'s imports, declarations,
/// and definitions without shadowing any name the built-in definitions reference; a copy that
/// only reformats or adds unreferenced helper definitions still matches
fn module_matches_builtin(name: &str, local: &Module) -> bool {
    // `Bags` exists in both `warpspec_modules` (with `EXTENDS TLC`) and SANY's standard library
    [source(name), warpspec_syntax::standard_source(name)]
        .into_iter()
        .flatten()
        .any(|b| {
            warpspec_syntax::lower::parse_module(name, b)
                .ok()
                .is_some_and(|builtin| module_matches(&builtin, local))
        })
}

fn module_matches(builtin: &Module, local: &Module) -> bool {
    if local.extends != builtin.extends
        || local.instances != builtin.instances
        || local.constants != builtin.constants
        || local.constant_arity != builtin.constant_arity
        || local.variables != builtin.variables
    {
        return false;
    }
    let builtin_names: HashSet<&str> = builtin.defs.iter().map(|d| d.name.as_str()).collect();
    if !builtin.defs.iter().all(|d| {
        local.defs.iter().filter(|l| l.name == d.name).count()
            == builtin.defs.iter().filter(|b| b.name == d.name).count()
            && local.defs.iter().any(|l| **l == **d)
    }) {
        return false;
    }
    // an extra definition must not shadow any operator the built-in definitions or instances call
    let mut refs = HashSet::new();
    for d in &builtin.defs {
        collect_refs(&d.body, &mut refs);
    }
    for inst in &builtin.instances {
        for (_, sub) in &inst.subs {
            collect_refs(sub, &mut refs);
        }
    }
    if local
        .defs
        .iter()
        .any(|l| !builtin_names.contains(l.name.as_str()) && refs.contains(l.name.as_str()))
    {
        return false;
    }
    // every built-in declaration stays, and any added declaration is only a non-variable symbol
    // for an extra definition (not an extra INSTANCE or shadowing symbol)
    if !builtin.decls.iter().all(|d| local.decls.contains(d)) {
        return false;
    }
    local.decls.iter().all(|d| {
        builtin.decls.contains(d)
            || matches!(
                d,
                Decl::Sym {
                    name,
                    var: false,
                    ..
                } if !builtin_names.contains(name.as_str()) && !refs.contains(name.as_str())
            )
    })
}

/// The operators of `JAVA_DEFINED` that module `name` read from `src` defines with a meaning
/// that may not be the Java's, checking `name` in isolation (see [`java_differs_in`] for full
/// transitive import closure checking)
#[cfg_attr(not(test), allow(dead_code))]
pub fn java_differs(name: &str, src: &str) -> Vec<&'static str> {
    let Some((_, ops)) = JAVA_DEFINED.iter().find(|(m, _)| *m == name) else {
        return Vec::new();
    };
    let Ok(local) = warpspec_syntax::lower::parse_module(name, src) else {
        // the loader reports the copy's own error
        return Vec::new();
    };
    if module_matches_builtin(name, &local) {
        return Vec::new();
    }
    ops.iter()
        .copied()
        .filter(|op| local.defs.iter().any(|d| d.name == *op))
        .collect()
}

/// The operators of `JAVA_DEFINED` that loaded module `name` defines whose TLA+ evaluation
/// may diverge from TLC's Java override because `name` itself or any module in its resolved
/// transitive `EXTENDS` / `INSTANCE` dependency closure differs from the built-in module text
pub fn java_differs_in(
    name: &str,
    modules: &HashMap<String, Result<Module, String>>,
    standard: &HashSet<&str>,
    builtin_text: &HashSet<String>,
) -> Vec<&'static str> {
    let Some((_, ops)) = JAVA_DEFINED.iter().find(|(m, _)| *m == name) else {
        return Vec::new();
    };
    let Some(Ok(local)) = modules.get(name) else {
        return Vec::new();
    };
    let mut visited = HashSet::new();
    let mut queue = vec![name.to_string()];
    let mut closure_ok = true;
    while let Some(cur) = queue.pop() {
        if !visited.insert(cur.clone()) || standard.contains(cur.as_str()) {
            continue;
        }
        let Some(Ok(m)) = modules.get(&cur) else {
            closure_ok = false;
            break;
        };
        if !builtin_text.contains(&cur) && !module_matches_builtin(&cur, m) {
            closure_ok = false;
            break;
        }
        for e in &m.extends {
            queue.push(e.clone());
        }
        for inst in &m.instances {
            queue.push(inst.module.clone());
        }
    }
    if closure_ok {
        return Vec::new();
    }
    ops.iter()
        .copied()
        .filter(|op| local.defs.iter().any(|d| d.name == *op))
        .collect()
}

/// Rewrites the body of each operator of `m` named in `differs` (see [`java_differs`]) to
/// fail staging where it is called: TLC runs its Java in place of the copy's definition,
/// which the generator would stage as written
pub fn refuse_modified_java(m: &mut Module, differs: &[&str]) {
    for d in &mut m.defs {
        if differs.contains(&d.name.as_str()) {
            *d = Rc::new(Def {
                name: d.name.clone(),
                params: d.params.clone(),
                op_arity: d.op_arity.clone(),
                body: Ast::Apply(
                    MODIFIED_JAVA.into(),
                    vec![Ast::Str(format!("{}!{}", m.name, d.name))],
                ),
                in_recursive: d.in_recursive,
                origin: d.origin.clone(),
            });
        }
    }
}

/// The name a copy's operator that TLC replaces with Java is rewritten to call; not an
/// identifier, so no module can define or write it
pub const MODIFIED_JAVA: &str = "!modified-java";

const MODIFIED_ERROR: &str = "is implemented by TLC in Java, which TLC runs in place of the definition in the local copy of its module; that copy is not the built-in text the generator evaluates";

/// The staging error for a call of `op` (`Module!Op`) that [`refuse_modified_java`] refused
pub fn modified_java_error(op: &str) -> String {
    format!(
        "{op} {MODIFIED_ERROR}, so remove the copy, keep it the built-in text, or rename the operator"
    )
}

/// How TLC binds the Java that a native operator reproduces
#[derive(Clone, Copy, PartialEq, Eq)]
enum Binding {
    /// The Java overrides the operator itself, by module and operator name, so it applies
    /// to a module of that name whatever its source
    Operator,
    /// The Java overrides a `LOCAL` helper the operator calls, so the operator means the
    /// Java only when its module is the built-in text
    Helper,
}

/// Operators TLC overrides in Java that the evaluator implements itself as TLC does, by module:
/// Graphs' AreConnectedIn (directed reachability; the definition ranges over the infinite
/// Seq(G.node)), UndirectedGraphs' ConnectedComponents (whose definition ranges over the
/// infinite Seq(S)), Bitwise's `^^`, `&` and `|` (the machine operations
/// of the helpers Xor, And and Or, where the definitions recurse on the bits), Bitwise's
/// shiftR and Not (32-bit logical shift and complement, which differ from the definitions
/// for a negative argument), SequencesExt's LongestCommonPrefix, DyadicRationals'
/// Reduce (a gcd, where the definition's GCD takes Max of an empty set for a zero numerator),
/// Bags' IsABag, BagsExt's FoldBag (each copy of each key folded onto the accumulator, where
/// the definition folds each key's images once and counts the base once per key) and
/// FiniteSetsExt's Quantify (the set listed as `toSetEnum` lists it, which `-maxSetSize`
/// bounds by the set's form, where the definition bounds the filter it counts)
const NATIVE: &[(&str, &str, Binding)] = &[
    ("Graphs", "AreConnectedIn", Binding::Operator),
    ("UndirectedGraphs", "ConnectedComponents", Binding::Operator),
    ("Bitwise", "^^", Binding::Helper),
    ("Bitwise", "&", Binding::Helper),
    ("Bitwise", "|", Binding::Helper),
    ("Bitwise", "shiftR", Binding::Operator),
    ("Bitwise", "Not", Binding::Operator),
    ("SequencesExt", "LongestCommonPrefix", Binding::Operator),
    ("DyadicRationals", "Reduce", Binding::Operator),
    ("Bags", "IsABag", Binding::Operator),
    ("BagsExt", "FoldBag", Binding::Operator),
    ("FiniteSetsExt", "Quantify", Binding::Operator),
];

/// Operators the evaluator computes itself, each with the module whose definition it
/// reproduces: those of the standard modules, which are never lowered, and the CommunityModules
/// folds, whose definitions recurse through CHOOSE, and Range
const BUILTIN: &[(&str, &str)] = &[
    ("Sequences", "Len"),
    ("Sequences", "Head"),
    ("Sequences", "Tail"),
    ("Sequences", "Append"),
    ("Sequences", "Seq"),
    ("Sequences", "SubSeq"),
    ("Sequences", "SelectSeq"),
    ("FiniteSets", "Cardinality"),
    ("FiniteSets", "IsFiniteSet"),
    ("TLC", "Print"),
    ("TLC", "PrintT"),
    ("TLC", "Assert"),
    ("Functions", "Range"),
    ("Functions", "FoldFunctionOnSet"),
    ("FiniteSetsExt", "FoldSet"),
];

fn owner_of<'a>(modules: &'a [Module], op: &str) -> Option<&'a str> {
    let module = modules
        .iter()
        .rev()
        .find(|module| module.defs.iter().any(|def| def.name == op))?;
    Some(
        module
            .origins
            .get(op)
            .map_or(module.name.as_str(), |(origin, _)| origin.as_str()),
    )
}

/// The operators of `BUILTIN` that mean their module's definition where the spec calls them:
/// those no lowered module defines, and those whose last definition, as a later one replaces
/// an earlier one, is their module's own with its built-in text (`builtin_text`), and not
/// directly overridden by a `.cfg` value or scoped override (`substituted`, `scoped_ops`). A
/// spec's own `Range`, a local `Functions.tla` or a nested module `Functions` that changes it,
/// or, without Sequences, a spec's own `Len` is staged as written, as TLC evaluates it
pub fn builtins(
    modules: &[Module],
    builtin_text: &HashSet<String>,
    substituted: &HashSet<&str>,
    scoped_ops: &HashSet<&str>,
) -> HashSet<&'static str> {
    BUILTIN
        .iter()
        .filter(|(owner, op)| {
            if substituted.contains(op) || scoped_ops.contains(op) {
                return false;
            }
            owner_of(modules, op)
                .is_none_or(|origin| origin == *owner && builtin_text.contains(*owner))
        })
        .map(|(_, op)| *op)
        .collect()
}

/// Whether the evaluator computes an operator named `op` itself where it is in scope, rather
/// than staging a definition of it
pub fn evaluated_natively(op: &str) -> bool {
    BUILTIN.iter().any(|(_, o)| *o == op) || NATIVE.iter().any(|(_, o, _)| *o == op)
}

/// Whether `src`, the source of module `name`, is the built-in text. Comments, blank lines
/// and line endings are not compared (`warpspec_syntax::same_module_text`), so a copy checked
/// out with CRLF line endings, as git does on Windows, or with its header comment trimmed
/// still is
pub fn is_builtin_text(name: &str, src: &str) -> bool {
    source(name).is_some_and(|b| warpspec_syntax::same_module_text(b, src))
}

/// The operators of `NATIVE` whose definition in scope is their module's own: the last
/// module defining the name, as a later definition replaces an earlier one. `builtin_text`
/// names the modules whose source is the built-in text; an operator overridden in `substituted`
/// (an unscoped cfg `x <- y` or `x = v`) or in `scoped_ops` (a cfg `x <-[M] y`, or for a helper
/// binding its underlying Java helper) is left to its replacement
pub(crate) fn natives(
    modules: &[Module],
    uses: &Uses,
    substituted: &HashSet<&str>,
    scoped_ops: &HashSet<&str>,
) -> HashSet<&'static str> {
    let helper_of = |m: &str, op: &str| match (m, op) {
        ("Bitwise", "^^") => Some("Xor"),
        ("Bitwise", "&") => Some("And"),
        ("Bitwise", "|") => Some("Or"),
        _ => None,
    };
    NATIVE
        .iter()
        .filter(|(m, op, binding)| {
            let helper_overridden =
                helper_of(m, op).is_some_and(|h| substituted.contains(h) || scoped_ops.contains(h));
            !substituted.contains(op)
                && !scoped_ops.contains(op)
                && !helper_overridden
                && uses.java_modules.contains(*m)
                && (*binding == Binding::Operator || uses.builtin_text.contains(*m))
                && owner_of(modules, op) == Some(*m)
        })
        .map(|(_, op, _)| *op)
        .collect()
}

/// Whether TLC computes operator `op` of module `module` in Java, whose definition its lookup
/// never hands back as one to unfold
pub fn java_computed(module: &str, op: &str) -> bool {
    warpspec_sema::is_java_override(module, op)
        || has_native(module, op)
        || refused(module, op)
        || JAVA_DEFINED
            .iter()
            .any(|(m, ops)| *m == module && ops.contains(&op))
}

/// Whether the generator computes operator `op` of module `module` natively, as TLC's Java
/// override does, when it is in scope
pub fn has_native(module: &str, op: &str) -> bool {
    NATIVE.iter().any(|(m, o, _)| *m == module && *o == op)
}

/// Whether TLC overrides operator `op` of module `module` in a way the generator refuses
pub fn refused(module: &str, op: &str) -> bool {
    REFUSED
        .iter()
        .any(|(m, ops)| *m == module && ops.contains(&op))
}

/// Whether the Java of refused operator `op` (`Module!Op`) catches or defers evaluating its
/// arguments (as `AssertError(msg, e)` catches `e`'s error and `TLCDefer(e)` returns `TRUE`
/// without evaluating `e` inline): an argument's error is then no error of the call, so the
/// call is refused before its arguments are evaluated
pub fn catches_argument_errors(op: &str) -> bool {
    matches!(op, "TLCExt!AssertError" | "TLCExt!TLCDefer")
}

const OVERRIDE_ERROR: &str = "is implemented by TLC in Java";

/// The refused operators taking operator arguments whose Java the evaluator computes, with
/// its own applications of those arguments
pub const OPERATOR_ARGUMENTS: &[&str] = &["VectorClocks!CausalOrder"];

/// The staging error for a call of refused operator `op` (`Module!Op`) the evaluator does not
/// compute on these arguments, for the reason `why`
pub fn override_refusal(op: &str, why: &str) -> String {
    format!("{op} {OVERRIDE_ERROR}, {why}")
}

/// Why the generator does not reproduce the Java of refused operator `op` (`Module!Op`) for
/// a call it cannot compute
fn refusal_reason(op: &str) -> &'static str {
    match op {
        "TLCExt!AssertError" => {
            "and compares the text of the Java exception TLC raises, which the generator's errors do not reproduce"
        }
        "TLCExt!Trace"
        | "TLCExt!CounterExample"
        | "TLCExt!ToTrace"
        | "ShiViz!Host"
        | "ShiViz!Clock" => {
            "and reads the behavior TLC is exploring, which the generated model does not keep"
        }
        "TLCExt!TLCDefer" => {
            "and evaluates its argument once TLC has generated the successor state, which the generated model does not"
        }
        "TLCExt!PickSuccessor" => "and asks TLC's user which successor to explore",
        "_Possible!_Counts" => {
            "and sums the _POSSIBLE counts TLC's workers keep, which the generator knows only in a POSTCONDITION"
        }
        "TLCExt!TLCCache" => {
            "and reuses the value it cached for an equal closure, which may differ from the expression's"
        }
        "TLCExt!TLCFP" => {
            "and the generator fingerprints only a constant value, which a state's does not stand for"
        }
        "GraphViz!DotDiGraph" => {
            "and fingerprints values with a polynomial TLC picks at random for each run"
        }
        "TLCExt!TLCEvalDefinition" => "and evaluates a definition TLC looks up by name",
        "TLCExt!TLCGetAndSet" => "and updates TLC's register for each worker as it explores",
        "VectorClocks!CausalOrder" => {
            "and orders the hosts by a Java hash map, whose order the generator does not reproduce"
        }
        "SVG!NodesOfDirectedMultiGraph" => "and lays the graph out with the JUNG Java library",
        "IOUtils!IOSerialize" | "IOUtils!IODeserialize" => {
            "and reads or writes TLC's own binary value format"
        }
        "CBOR!ToCBOR" | "CBOR!FromCBOR" | "CBOR!CBORSerialize" | "CBOR!CBORDeserialize" => {
            "and the generator computes it only on constant arguments"
        }
        "IOUtils!IOExec"
        | "IOUtils!IOEnvExec"
        | "IOUtils!IOExecTemplate"
        | "IOUtils!IOEnvExecTemplate" => {
            "and runs a process, which the generator does only in an ASSUME, on constant arguments"
        }
        "IOUtils!Serialize" | "IOUtils!Deserialize" => {
            "and the generator computes it only in the TXT format with a string payload, a UTF-8 or ASCII charset and a file that encodes in it, on constant arguments"
        }
        "SequencesExt!SetToSeq" => {
            "and orders the set as TLC normalizes it, which the generator does for constant sets and runtime sets of one packed type"
        }
        "FiniteSetsExt!kSubset" => {
            "and returns TLC's lazy KSubsetValue, whose behavior on infinite bases, ToString, and argument errors differs from its TLA+ definition"
        }
        _ => {
            "and the generator computes it only on constant arguments (I/O, randomness, TLC's registers or its own value order)"
        }
    }
}

/// The staging error for a call of refused operator `op` (`Module!Op`)
pub fn override_error(op: &str) -> String {
    format!("{op} {OVERRIDE_ERROR}, {}", refusal_reason(op))
}

const QUALIFIED_ERROR: &str = "is computed by TLC in Java, which the generator reproduces only for the operator in scope unqualified, not through a named instance";

/// The staging error for a call of natively computed operator `op` (`Module!Op`) through a
/// named instance
pub fn qualified_native_error(op: &str) -> String {
    format!("{op} {QUALIFIED_ERROR}")
}

const LET_CFG_OVERRIDE_ERROR: &str =
    "is overridden in the cfg, which the generator does not apply inside a LET INSTANCE";

/// The staging error for a call of `op` (`Module!Op`) inside a `LET INSTANCE` when a cfg
/// entry overrides its origin declaration
pub fn let_cfg_override_error(op: &str) -> String {
    format!("{op} {LET_CFG_OVERRIDE_ERROR}")
}

/// Whether staging error `e` comes from a refused operator, which no fallback may hide
pub fn is_override_error(e: &str) -> bool {
    e.contains(OVERRIDE_ERROR)
        || e.contains(QUALIFIED_ERROR)
        || e.contains(MODIFIED_ERROR)
        || e.contains(LET_CFG_OVERRIDE_ERROR)
}

fn bag_body(def: &Def) -> Option<Ast> {
    match (def.name.as_str(), def.params.as_slice()) {
        ("BagIn" | "CopiesIn", [element, bag]) => {
            let key = Ast::Ident(element.clone());
            let bag = Ast::Ident(bag.clone());
            let domain = Ast::Prefix("DOMAIN", Box::new(bag.clone()));
            let present = Ast::Bin("\\in", Box::new(key.clone()), Box::new(domain));
            let value = Ast::App(Box::new(bag), vec![key]);
            let count = Ast::Apply(BAG_COUNT.into(), vec![value]);
            let copies = Ast::If(Box::new(present), Box::new(count), Box::new(Ast::Num(0)));
            Some(if def.name == "BagIn" {
                Ast::Bin(">", Box::new(copies), Box::new(Ast::Num(0)))
            } else {
                copies
            })
        }
        ("BagCardinality", [_]) | ("\\oplus", [_, _]) => {
            let mut args: Vec<_> = def.params.iter().cloned().map(Ast::Ident).collect();
            args.push(def.body.clone());
            Some(Ast::Apply(CHECK_BAGS.into(), args))
        }
        _ => None,
    }
}

/// Lowers bag count checks and rewrites each refused operator to call `JAVA_OVERRIDE` with its name
/// and its value parameters, so the generator computes the Java's result on constant
/// arguments where `const_eval` can, and otherwise refuses a model that evaluates it; one
/// that never does still generates
pub fn lower_overrides(m: &mut Module) {
    for d in &mut m.defs {
        let body = if m.name == "Bags"
            && let Some(body) = bag_body(d)
        {
            body
        } else if m.name == "SequencesExt"
            && matches!(
                d.name.as_str(),
                "FoldLeft" | "FoldLeftDomain" | "FoldRight" | "FoldRightDomain"
            )
            && let [_, first, second] = d.params.as_slice()
        {
            // pass both arguments in evaluation order, then identify the sequence
            Ast::Apply(
                CHECK_FOLD.into(),
                vec![
                    Ast::Ident(first.clone()),
                    Ast::Ident(second.clone()),
                    Ast::Bool(matches!(d.name.as_str(), "FoldLeft" | "FoldLeftDomain")),
                    d.body.clone(),
                ],
            )
        } else if refused(&m.name, &d.name) {
            let op = format!("{}!{}", m.name, d.name);
            // an operator parameter is no value, so the call stays refused, but for the
            // operators the evaluator applies its operator arguments for
            let passed =
                d.op_arity.iter().all(|&k| k == 0) || OPERATOR_ARGUMENTS.contains(&op.as_str());
            let mut args = vec![Ast::Str(op)];
            if passed {
                args.extend(d.params.iter().map(|p| Ast::Ident(p.clone())));
            }
            Ast::Apply(JAVA_OVERRIDE.into(), args)
        } else {
            continue;
        };
        *d = Rc::new(Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
            in_recursive: d.in_recursive,
            origin: d.origin.clone(),
        });
    }
}

/// Rewrites, in `m` as a named instance reads it, the body of each operator TLC computes in
/// Java and the evaluator computes natively to fail staging with its name: the evaluator
/// binds its native operators by their unqualified names, and the definitions differ from
/// the Java, as Bitwise's shiftR does for a negative argument. `builtin_text` names the
/// modules whose source is the built-in text, without which a helper's Java does not apply
pub(crate) fn refuse_qualified_natives(m: &mut Module, uses: &Uses) {
    for d in &mut m.defs {
        // a definition a bare INSTANCE brought in is bound by the module that wrote it
        let (om, on) = m
            .origins
            .get(&d.name)
            .cloned()
            .unwrap_or_else(|| (m.name.clone(), d.name.clone()));
        let java = uses.java_modules.contains(&om)
            && NATIVE.iter().any(|(module, op, binding)| {
                *module == om
                    && *op == on
                    && (*binding == Binding::Operator || uses.builtin_text.contains(&om))
            });
        if java {
            *d = Rc::new(Def {
                name: d.name.clone(),
                params: d.params.clone(),
                op_arity: d.op_arity.clone(),
                body: Ast::Apply(
                    QUALIFIED_NATIVE.into(),
                    vec![Ast::Str(format!("{om}!{on}"))],
                ),
                in_recursive: d.in_recursive,
                origin: d.origin.clone(),
            });
        }
    }
}

/// Binds FoldLeft without its module helpers and rewrites any 0-arity
/// `JAVA_OVERRIDE` body in `m` to `QUALIFIED_NATIVE` for a `LET`-scoped
/// `INSTANCE`: TLC's `LetInKind` binds 0-arity `LET` definitions to their pure TLA+ bodies
/// rather than dispatching through Java overrides (e.g. `IOUtils!IOEnv` evaluates its
/// unenumerable `CHOOSE` instead of reading the host environment), so the generator must
/// refuse rather than evaluate the Java override there
pub(crate) fn lower_let_overrides(m: &mut Module, uses: &Uses) {
    for d in &mut m.defs {
        // a LET cannot capture the recursive helpers loaded after a LOCAL INSTANCE.
        // Elsewhere keep the definition, which can also fold runtime-length sequences
        let (module, name) = m
            .origins
            .get(&d.name)
            .map_or((&m.name, &d.name), |(module, name)| (module, name));
        let body = if module == "SequencesExt"
            && name == "FoldLeft"
            && uses.java_modules.contains(module)
            && !matches!(&d.body, Ast::Apply(op, _) if op == MODIFIED_JAVA)
        {
            let mut args = vec![Ast::Str("SequencesExt!FoldLeft".into())];
            args.extend(d.params.iter().cloned().map(Ast::Ident));
            Ast::Apply(JAVA_OVERRIDE.into(), args)
        } else if d.params.is_empty()
            && let Ast::Apply(op, args) = &d.body
            && op == JAVA_OVERRIDE
            && let Some(Ast::Str(name)) = args.first()
        {
            Ast::Apply(QUALIFIED_NATIVE.into(), vec![Ast::Str(name.clone())])
        } else {
            continue;
        };
        *d = Rc::new(Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
            in_recursive: d.in_recursive,
            origin: d.origin.clone(),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builtin_text_ignores_line_endings_and_comments() {
        let lf = source("Folds").expect("Folds is bundled");
        let crlf = lf.replace("\r\n", "\n").replace('\n', "\r\n");
        assert!(is_builtin_text("Folds", lf));
        assert!(is_builtin_text("Folds", &crlf));
        // the header comment names MapThenFoldSet before its definition does
        let comment = lf.replacen("MapThenFoldSet", "MapThenFold", 1);
        assert_ne!(comment, lf);
        assert!(is_builtin_text("Folds", &comment));
        assert!(!is_builtin_text(
            "Folds",
            &lf.replacen("MapThenFoldSet(", "MapThenFold(", 1)
        ));
        assert!(!is_builtin_text("Folds", ""));
    }

    #[test]
    fn every_java_defined_operator_is_defined_in_its_bundled_module() {
        for (m, ops) in JAVA_DEFINED {
            let Some(src) = source(m) else {
                // tla2tools' class-named modules warpspec does not bundle
                assert!(
                    ["TransitiveClosure", "AnySet"].contains(m),
                    "{m} is not bundled"
                );
                continue;
            };
            let module = warpspec_syntax::lower::parse_module(m, src).unwrap();
            for op in *ops {
                assert!(
                    module.defs.iter().any(|d| d.name == *op),
                    "{m}!{op} is not defined in the bundled source"
                );
                assert!(
                    !refused(m, op) && !has_native(m, op),
                    "{m}!{op} is listed twice"
                );
            }
        }
    }

    /// A copy that only reformats the built-in text keeps its operators; one that changes a
    /// definition, even one TLC does not replace, refuses those TLC replaces
    #[test]
    fn a_modified_copy_refuses_what_tlc_replaces() {
        let bags = source("Bags").unwrap();
        assert!(java_differs("Bags", &format!("\n\n{}", bags.replace("==", " == "))).is_empty());
        let changed = bags.replacen("[e \\in S |-> 1]", "[e \\in S |-> 2]", 1);
        assert_ne!(changed, bags);
        let differs = java_differs("Bags", &changed);
        assert!(
            differs.contains(&"SetToBag") && differs.contains(&"\\oplus"),
            "{differs:?}"
        );
        assert!(java_differs("Naturals", "---- MODULE Naturals ----\n====").is_empty());
    }

    #[test]
    fn changed_imports_and_modified_imported_helpers_are_refused() {
        let functions = source("Functions").expect("Functions is bundled");
        let rewired = functions.replacen(
            "EXTENDS Integers, Folds",
            "EXTENDS Integers, ReviewFolds",
            1,
        );
        assert_ne!(rewired, functions);
        let differs = java_differs("Functions", &rewired);
        assert!(differs.contains(&"FoldFunction"), "{differs:?}");

        let folds = warpspec_syntax::lower::parse_module(
            "Folds",
            "---- MODULE Folds ----\nMapThenFoldSet(op(_,_), base, f(_), choose(_), S) == base\n====\n",
        )
        .unwrap();
        let funcs_mod = warpspec_syntax::lower::parse_module("Functions", functions).unwrap();
        let modules = HashMap::from([
            ("Functions".to_string(), Ok(funcs_mod)),
            ("Folds".to_string(), Ok(folds)),
        ]);
        let standard = HashSet::from(["Integers"]);
        let builtin_text = HashSet::from(["Functions".to_string()]);
        let differs = java_differs_in("Functions", &modules, &standard, &builtin_text);
        assert!(differs.contains(&"FoldFunction"), "{differs:?}");

        let seq_mod = "---- MODULE SequencesExt ----\nReplaceFirstSubSeq(r, s, t) == t\nReplaceAllSubSeqs(r, s, t) == t\n====\n";
        let differs = java_differs("SequencesExt", seq_mod);
        assert!(
            differs.contains(&"ReplaceFirstSubSeq") && differs.contains(&"ReplaceAllSubSeqs"),
            "{differs:?}"
        );
    }

    #[test]
    fn every_refused_operator_is_defined_in_its_bundled_module() {
        for (m, ops) in REFUSED {
            // _Possible is a standard module of SANY's, which the syntax crate holds
            let src = source(m)
                .or_else(|| {
                    (*m == "_Possible").then_some(include_str!("../../syntax/stdlib/_Possible.tla"))
                })
                .unwrap_or_else(|| panic!("{m} is not bundled"));
            for op in *ops {
                assert!(
                    src.lines().any(|l| l.trim_start().starts_with(op)
                        || l.trim_start()
                            .strip_prefix("LOCAL ")
                            .is_some_and(|r| r.starts_with(op))),
                    "{m}!{op} is not defined in the bundled source"
                );
            }
        }
    }
}
