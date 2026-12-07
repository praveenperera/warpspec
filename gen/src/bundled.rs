//! The operators of the built-in modules (`warpspec_modules`) that TLC implements in Java with
//! a meaning their TLA+ definitions do not have

use std::collections::HashSet;
use std::rc::Rc;

use warpspec_modules::source;
use warpspec_syntax::lower::{Ast, Def, Module};

/// The name a refused operator's body is rewritten to call; it is not an identifier, so no
/// module can define or write it
pub const JAVA_OVERRIDE: &str = "!java-override";

/// The name a natively computed operator's body is rewritten to call where a named instance
/// reads it, which the evaluator's native operators do not reach
pub const QUALIFIED_NATIVE: &str = "!qualified-native";

/// Operators TLC replaces with Java whose TLA+ definitions do not say what the Java does:
/// they are placeholders (`TRUE`, `CHOOSE v : TRUE`) for I/O, randomness, the current trace
/// or TLC's registers, TLCCache reuses a value TLC computed earlier, or they format or order
/// values the way TLC's Java does rather than as the definition says. The definition is never
/// staged: `const_eval::Builtins::java` computes what the Java does where the arguments are
/// constant and the generator can (the file, process, CSV, Json, Randomization, SVG and
/// Statistics operators, TLCModelValue, TLCGetOrDefault, atoi and SetToSeq, which the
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
];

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
/// for a negative argument), SequencesExt's LongestCommonPrefix, and DyadicRationals'
/// Reduce (a gcd, where the definition's GCD takes Max of an empty set for a zero numerator)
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

/// The operators of `BUILTIN` that mean their module's definition where the spec calls them:
/// those no lowered module defines, and those whose last definition, as a later one replaces
/// an earlier one, is their module's own with its built-in text (`builtin_text`). A spec's
/// own `Range`, a local `Functions.tla` or a nested module `Functions` that changes it, or,
/// without Sequences, a spec's own `Len` is staged as written, as TLC evaluates it
pub fn builtins(modules: &[Module], builtin_text: &HashSet<String>) -> HashSet<&'static str> {
    BUILTIN
        .iter()
        .filter(|(owner, op)| {
            let last = modules
                .iter()
                .rev()
                .find(|m| m.defs.iter().any(|d| d.name == *op));
            last.is_none_or(|m| {
                // a definition a bare INSTANCE brought in is its module of origin's
                let origin = m
                    .origins
                    .get(*op)
                    .map_or(m.name.as_str(), |(om, _)| om.as_str());
                origin == *owner && builtin_text.contains(*owner)
            })
        })
        .map(|(_, op)| *op)
        .collect()
}

/// Whether the evaluator computes an operator named `op` itself where it is in scope, rather
/// than staging a definition of it
pub fn evaluated_natively(op: &str) -> bool {
    BUILTIN.iter().any(|(_, o)| *o == op) || NATIVE.iter().any(|(_, o, _)| *o == op)
}

/// Whether `src`, the source of module `name`, is the built-in text. Line endings are not
/// compared, so a copy checked out with CRLF line endings, as git does on Windows, still is
pub fn is_builtin_text(name: &str, src: &str) -> bool {
    source(name).is_some_and(|b| b.lines().eq(src.lines()))
}

/// The operators of `NATIVE` whose definition in scope is their module's own: the last
/// module defining the name, as a later definition replaces an earlier one. `builtin_text`
/// names the modules whose source is the built-in text; a name in `substituted` (a cfg
/// `x <- y`) and every operator of a module in `scoped` (a cfg `x <- [M] y`) is left to
/// its replacement
pub fn natives(
    modules: &[Module],
    builtin_text: &HashSet<String>,
    substituted: &HashSet<&str>,
    scoped: &HashSet<&str>,
) -> HashSet<&'static str> {
    NATIVE
        .iter()
        .filter(|(m, op, binding)| {
            !substituted.contains(op)
                && !scoped.contains(m)
                && (*binding == Binding::Operator || builtin_text.contains(*m))
                && modules
                    .iter()
                    .rev()
                    .find(|x| x.defs.iter().any(|d| d.name == *op))
                    .is_some_and(|x| x.name == *m)
        })
        .map(|(_, op, _)| *op)
        .collect()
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

/// Whether the Java of refused operator `op` (`Module!Op`) evaluates its arguments itself and
/// catches their errors, as `AssertError(msg, e)` holds exactly when evaluating `e` fails with
/// `msg`: an argument's error is then no error of the call, so the call is refused before its
/// arguments are evaluated
pub fn catches_argument_errors(op: &str) -> bool {
    op == "TLCExt!AssertError"
}

const OVERRIDE_ERROR: &str = "is implemented by TLC in Java";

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
        "TLCExt!TLCFP" | "GraphViz!DotDiGraph" => {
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

/// Whether staging error `e` comes from a refused operator, which no fallback may hide
pub fn is_override_error(e: &str) -> bool {
    e.contains(OVERRIDE_ERROR) || e.contains(QUALIFIED_ERROR)
}

/// Rewrites the body of each refused operator of `m` to call `JAVA_OVERRIDE` with its name
/// and its value parameters, so the generator computes the Java's result on constant
/// arguments where `const_eval` can, and otherwise refuses a model that evaluates it; one
/// that never does still generates
pub fn refuse_overrides(m: &mut Module) {
    for d in &mut m.defs {
        if refused(&m.name, &d.name) {
            let mut args = vec![Ast::Str(format!("{}!{}", m.name, d.name))];
            // an operator parameter is no value, so the call stays refused
            if d.op_arity.iter().all(|&k| k == 0) {
                args.extend(d.params.iter().map(|p| Ast::Ident(p.clone())));
            }
            *d = Rc::new(Def {
                name: d.name.clone(),
                params: d.params.clone(),
                op_arity: d.op_arity.clone(),
                body: Ast::Apply(JAVA_OVERRIDE.into(), args),
            });
        }
    }
}

/// Rewrites, in `m` as a named instance reads it, the body of each operator TLC computes in
/// Java and the evaluator computes natively to fail staging with its name: the evaluator
/// binds its native operators by their unqualified names, and the definitions differ from
/// the Java, as Bitwise's shiftR does for a negative argument. `builtin_text` names the
/// modules whose source is the built-in text, without which a helper's Java does not apply
pub fn refuse_qualified_natives(m: &mut Module, builtin_text: &HashSet<String>) {
    for d in &mut m.defs {
        // a definition a bare INSTANCE brought in is bound by the module that wrote it
        let (om, on) = m
            .origins
            .get(&d.name)
            .cloned()
            .unwrap_or_else(|| (m.name.clone(), d.name.clone()));
        let java = NATIVE.iter().any(|(module, op, binding)| {
            *module == om
                && *op == on
                && (*binding == Binding::Operator || builtin_text.contains(&om))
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
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builtin_text_ignores_line_endings() {
        let lf = source("Folds").expect("Folds is bundled");
        let crlf = lf.replace("\r\n", "\n").replace('\n', "\r\n");
        assert!(is_builtin_text("Folds", lf));
        assert!(is_builtin_text("Folds", &crlf));
        assert!(!is_builtin_text(
            "Folds",
            &lf.replacen("MapThenFoldSet", "MapThenFold", 1)
        ));
        assert!(!is_builtin_text("Folds", ""));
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
