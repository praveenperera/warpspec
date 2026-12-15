//! The operators of the built-in modules (`warpspec_modules`) that TLC implements in Java with
//! a meaning their TLA+ definitions do not have

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use warpspec_modules::source;
use warpspec_sema::overrides::{
    ConfigBinding, JavaOverride as Id, OverrideResolution, resolve_declaration,
};
use warpspec_syntax::lower::{Ast, Decl, Def, Module};

use crate::frontend::Uses;

/// The name a refused operator's body is rewritten to call; it is not an identifier, so no
/// module can define or write it
pub const JAVA_OVERRIDE: &str = "!java-override";

/// Function and count conversions for `BagIn` and `CopiesIn`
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

/// Operators lowered to the constant evaluator or refused at the call site
const EVALUATED: &[Id] = &[
    Id::Counts,
    Id::AssertError,
    Id::TlcGetOrDefault,
    Id::Trace,
    Id::CounterExample,
    Id::ToTrace,
    Id::TlcModelValue,
    Id::TlcDefer,
    Id::TlcCache,
    Id::PickSuccessor,
    Id::TlcFp,
    Id::TlcEvalDefinition,
    Id::RandomSubset,
    Id::RandomSetOfSubsets,
    Id::RandomSubsetSet,
    Id::IoSerialize,
    Id::IoDeserialize,
    Id::Serialize,
    Id::Deserialize,
    Id::IoExec,
    Id::IoEnvExec,
    Id::IoExecTemplate,
    Id::IoEnvExecTemplate,
    Id::IoEnv,
    Id::Atoi,
    Id::CsvWrite,
    Id::CsvWriteRecord,
    Id::CsvRead,
    Id::CsvRecords,
    Id::ToJson,
    Id::ToJsonArray,
    Id::ToJsonObject,
    Id::JsonSerialize,
    Id::JsonDeserialize,
    Id::NdJsonSerialize,
    Id::NdJsonDeserialize,
    Id::ToCbor,
    Id::FromCbor,
    Id::CborSerialize,
    Id::CborDeserialize,
    Id::ChiSquare,
    Id::NodeOfRingNetwork,
    Id::NodesOfDirectedMultiGraph,
    Id::PointOnLine,
    Id::SvgElemToString,
    Id::DotDiGraph,
    Id::CausalOrder,
    Id::Host,
    Id::Clock,
    Id::SetToSeq,
    Id::KSubset,
];

/// Java methods whose bundled TLA+ bodies the generator relies on
fn source_methods(name: &str) -> impl Iterator<Item = Id> + '_ {
    Id::ALL.iter().copied().filter(move |id| {
        id.operator().module == name
            && id.direct()
            && !id.standard()
            && !NATIVE.contains(id)
            && !EVALUATED.contains(id)
    })
}

fn modified_methods(local: &Module) -> Vec<&'static str> {
    source_methods(&local.name)
        .filter_map(|id| {
            let op = id.operator();
            local
                .defs
                .iter()
                .any(|d| {
                    d.name == op.name
                        && warpspec_sema::overrides::installed(op.module, op.name, d.params.len())
                })
                .then_some(op.name)
        })
        .collect()
}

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

/// The operators of `source_methods` that module `name` read from `src` defines with a meaning
/// that may not be the Java's, checking `name` in isolation (see [`java_differs_in`] for full
/// transitive import closure checking)
#[cfg_attr(not(test), allow(dead_code))]
pub fn java_differs(name: &str, src: &str) -> Vec<&'static str> {
    if source_methods(name).next().is_none() {
        return Vec::new();
    };
    let Ok(local) = warpspec_syntax::lower::parse_module(name, src) else {
        // the loader reports the copy's own error
        return Vec::new();
    };
    if module_matches_builtin(name, &local) {
        return Vec::new();
    }
    modified_methods(&local)
}

/// The operators of `source_methods` that loaded module `name` defines whose TLA+ evaluation
/// may diverge from TLC's Java override because `name` itself or any module in its resolved
/// transitive `EXTENDS` / `INSTANCE` dependency closure differs from the built-in module text
pub fn java_differs_in(
    name: &str,
    modules: &HashMap<String, Result<Module, String>>,
    standard: &HashSet<&str>,
    builtin_text: &HashSet<String>,
) -> Vec<&'static str> {
    if source_methods(name).next().is_none() {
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
    modified_methods(local)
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
                instance: d.instance,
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

/// Implementations provided by the stager when the original definition is in scope
const NATIVE: &[Id] = &[
    Id::AreConnectedIn,
    Id::ConnectedComponents,
    Id::BitXor,
    Id::BitAnd,
    Id::BitOr,
    Id::BitShiftR,
    Id::BitNot,
    Id::LongestCommonPrefix,
    Id::DyadicReduce,
    Id::IsABag,
    Id::FoldBag,
    Id::SelectInSubSeq,
    Id::SelectLastInSubSeq,
    Id::Quantify,
];

/// Standard operations and bundled folds implemented by the evaluator
const BUILTIN: &[Id] = &[
    Id::Len,
    Id::Head,
    Id::Tail,
    Id::Append,
    Id::Seq,
    Id::SubSeq,
    Id::SelectSeq,
    Id::Cardinality,
    Id::IsFiniteSet,
    Id::Print,
    Id::PrintT,
    Id::Assert,
    Id::Range,
    Id::FoldFunctionOnSet,
    Id::FoldSet,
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
        .map(|id| id.operator())
        .filter(|row| {
            let (owner, op) = (row.module, row.name);
            if substituted.contains(op) || scoped_ops.contains(op) {
                return false;
            }
            owner_of(modules, op)
                .is_none_or(|origin| origin == owner && builtin_text.contains(owner))
        })
        .map(|row| row.name)
        .collect()
}

/// Whether the evaluator computes an operator named `op` itself where it is in scope, rather
/// than staging a definition of it
pub fn evaluated_natively(op: &str) -> bool {
    BUILTIN
        .iter()
        .chain(NATIVE)
        .any(|id| id.operator().name == op)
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
    NATIVE
        .iter()
        .filter_map(|&id| {
            let row = id.operator();
            let (m, op) = (row.module, row.name);
            let replaced = |name: &str| substituted.contains(name) || scoped_ops.contains(name);
            (!replaced(op)
                && !id
                    .wrapper_helper()
                    .is_some_and(|h| replaced(h.operator().name))
                && uses.java_modules.contains(m)
                && (id.direct() || uses.builtin_text.contains(m))
                && owner_of(modules, op) == Some(m)
                && modules
                    .iter()
                    .rev()
                    .flat_map(|md| &md.defs)
                    .find(|d| d.name == op)
                    .is_some_and(|d| d.params.len() == row.arity))
            .then_some(op)
        })
        .collect()
}

/// Whether the generator has a native implementation for this declaration
pub fn has_native(module: &str, op: &str) -> bool {
    Id::lookup(module, op).is_some_and(|id| NATIVE.contains(&id))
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
            "and runs a process, which requires an ASSUME or a live POSTCONDITION with constant arguments"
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
            let value = Ast::App(Box::new(bag.clone()), vec![key.clone()]);
            let selected = Ast::If(Box::new(present), Box::new(value), Box::new(Ast::Num(0)));
            let copies = Ast::Apply(BAG_COUNT.into(), vec![key, bag, selected]);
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
    warpspec_sema::overrides::lower_callbacks(m);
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
        } else if match resolve_declaration(&m.name, &d.name, d.params.len(), ConfigBinding::None) {
            OverrideResolution::Native(id) => EVALUATED.contains(&id),
            OverrideResolution::Refused(_) => true,
            OverrideResolution::SourceDefinition => {
                matches!(Id::lookup(&m.name, &d.name), Some(Id::Host | Id::Clock))
            }
            OverrideResolution::ReplacedByCfg => false,
        } {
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
            instance: d.instance,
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
            && Id::lookup(&om, &on).is_some_and(|id| {
                NATIVE.contains(&id) && (id.direct() || uses.builtin_text.contains(&om))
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
                instance: d.instance,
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
            instance: d.instance,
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
        for &id in Id::ALL {
            let m = &id.operator().module;
            if !source_methods(m).any(|i| i == id)
                || matches!(
                    id,
                    Id::TraceSerialize | Id::TraceDeserialize | Id::TraceState | Id::JsonState
                )
            {
                continue;
            }
            let op = id.operator().name;
            let Some(src) = source(m) else {
                // tla2tools' class-named modules warpspec does not bundle
                assert!(
                    ["TransitiveClosure", "AnySet"].contains(m),
                    "{m} is not bundled"
                );
                continue;
            };
            let module = warpspec_syntax::lower::parse_module(m, src).unwrap();

            assert!(
                module.defs.iter().any(|d| d.name == op),
                "{m}!{op} is not defined in the bundled source"
            );
            assert!(
                !EVALUATED.contains(&id) && !has_native(m, op),
                "{m}!{op} is listed twice"
            );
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
        for &id in EVALUATED {
            if id == Id::RandomSubsetSet {
                continue;
            }
            let m = &id.operator().module;
            let op = id.operator().name;
            // _Possible is a standard module of SANY's, which the syntax crate holds
            let src = source(m)
                .or_else(|| {
                    (*m == "_Possible").then_some(include_str!("../../syntax/stdlib/_Possible.tla"))
                })
                .unwrap_or_else(|| panic!("{m} is not bundled"));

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
