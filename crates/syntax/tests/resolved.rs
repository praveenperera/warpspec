//! The resolved semantic graph of accepted specs: modules, declarations, definitions with
//! their parameters and levels, instances with their substitutions, and assumptions, on the
//! repo's regression specs and real multi-module corpus specs

use std::fs;
use std::path::{Path, PathBuf};

use warpspec_syntax::resolved::{
    Declared, DefRef, Level, ModuleRef, Param, Spec, SubstRef, SubstTarget,
};
use warpspec_syntax::{Checked, Library, check_file};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("the crate is in the repository")
        .to_path_buf()
}

fn library() -> Library {
    let root = repo();
    Library::new(vec![
        root.join("third_party/CommunityModules/modules"),
        root.join("tools/tlapm-lib"),
    ])
}

fn check(path: &str) -> Checked {
    let checked = check_file(&repo().join(path), &library());
    assert!(checked.accepted(), "{path}: {:?}", checked.errors());
    checked
}

fn spec(checked: &Checked) -> Spec<'_> {
    checked.spec().expect("an accepted spec resolves")
}

fn declared(list: &[Declared]) -> Vec<(&str, usize)> {
    list.iter().map(|d| (d.name.as_str(), d.arity)).collect()
}

fn def<'a>(module: ModuleRef<'a>, name: &str) -> DefRef<'a> {
    module
        .definition(name)
        .unwrap_or_else(|| panic!("{} has no definition {name}", module.name()))
}

fn param(name: &str, arity: usize) -> Param {
    Param {
        name: name.to_owned(),
        arity,
    }
}

/// Each substitution as `(target, kind, level, implicit)`
fn substs<'a>(
    subs: impl Iterator<Item = SubstRef<'a>>,
) -> Vec<(&'a str, SubstTarget, Option<Level>, bool)> {
    subs.map(|s| (s.target(), s.target_kind(), s.level(), s.is_implicit()))
        .collect()
}

/// The definitions of `module` whose text is in a module of the spec that is not standard
/// or from the library, by name with their arity and level
fn own_levels<'a>(module: ModuleRef<'a>, home: &str) -> Vec<(&'a str, usize, Option<Level>)> {
    module
        .definitions()
        .filter(|d| d.defined_in().is_some_and(|m| m.name() == home))
        .filter(|d| d.source().is_none())
        .map(|d| (d.name(), d.arity(), d.level()))
        .collect()
}

#[test]
fn huang_levels_recursion_and_sources() {
    let checked = check("corpus/examples/specifications/Huang/Huang.tla");
    // FiniteSets and Bags come from the library directories, which hold copies of them
    let names: Vec<(&str, bool)> = checked
        .sources()
        .iter()
        .map(|s| (&*s.name, s.standard))
        .collect();
    assert_eq!(
        names,
        [
            ("Naturals", true),
            ("Sequences", true),
            ("FiniteSets", false),
            ("Integers", true),
            ("Folds", false),
            ("Functions", false),
            ("FiniteSetsExt", false),
            ("TLC", true),
            ("DyadicRationals", false),
            ("Bags", false),
            ("SequencesExt", false),
            ("Huang", false),
        ]
    );
    let spec = spec(&checked);
    let root = spec.root();
    assert_eq!(root.name(), "Huang");
    assert_eq!(spec.modules().count(), 12);
    assert_eq!(spec.modules().last().unwrap(), root);
    assert!(!root.is_standard());
    assert!(spec.module("Naturals").unwrap().is_standard());
    assert_eq!(
        root.extends().map(|m| m.name()).collect::<Vec<_>>(),
        [
            "Naturals",
            "DyadicRationals",
            "Sequences",
            "SequencesExt",
            "Functions"
        ]
    );
    assert_eq!(declared(&root.constants()), [("Leader", 0), ("Procs", 0)]);
    assert_eq!(
        declared(&root.variables()),
        [("active", 0), ("weight", 0), ("msgs", 0)]
    );
    use Level::{Action, Constant, State, Temporal};
    assert_eq!(
        own_levels(root, "Huang"),
        [
            ("vars", 0, Some(State)),
            ("Sum", 2, Some(Constant)),
            ("TypeOK", 0, Some(State)),
            ("Init", 0, Some(State)),
            ("SendMsg", 1, Some(Action)),
            ("RcvMsg", 1, Some(Action)),
            ("Idle", 1, Some(Action)),
            ("IdleLdr", 0, Some(Action)),
            ("RcvLdr", 0, Some(Action)),
            ("Next", 0, Some(Action)),
            ("Spec", 0, Some(Temporal)),
            ("TerminationDetected", 0, Some(State)),
            ("Terminated", 0, Some(State)),
            ("Safe", 0, Some(Temporal)),
            ("Live", 0, Some(Temporal)),
            ("StateConstraint", 0, Some(State)),
            ("Alias", 0, Some(State)),
        ]
    );
    let sum = def(root, "Sum");
    assert!(sum.is_recursive());
    assert!(!sum.is_local());
    assert_eq!(sum.params(), [param("fun", 0), param("set", 0)]);
    assert!(!def(root, "Init").is_recursive());
    // extended definitions are in scope, with the module that defines them
    let add = def(root, "Add");
    assert_eq!(add.defined_in().unwrap().name(), "DyadicRationals");
    assert_eq!(add.params(), [param("p", 0), param("q", 0)]);
    // the module's own ASSUME, which SANY requires to be constant
    let assumptions: Vec<_> = root
        .assumptions()
        .map(|a| (a.name(), a.level(), a.module_name()))
        .collect();
    assert_eq!(assumptions, [(None, Some(Constant), Some("Huang"))]);
    assert_eq!(root.instances().count(), 0);
}

#[test]
fn ewd998chan_instance_substitutions() {
    let checked = check("corpus/examples/specifications/ewd998/EWD998Chan.tla");
    let spec = spec(&checked);
    let root = spec.root();
    assert_eq!(declared(&root.constants()), [("N", 0)]);
    assert_eq!(
        declared(&root.variables()),
        [("color", 0), ("inbox", 0), ("active", 0), ("counter", 0)]
    );
    let instances: Vec<_> = root.instances().collect();
    assert_eq!(instances.len(), 1);
    let inst = instances[0];
    assert_eq!(inst.name(), Some("EWD998"));
    assert_eq!(inst.module().name(), "EWD998");
    assert_eq!(inst.module(), spec.module("EWD998").unwrap());
    assert!(inst.params().is_empty());
    assert!(!inst.is_local());
    use Level::{Constant, State};
    use SubstTarget::{Constant as C, Variable as V};
    // SANY's order, from its symbol table, mixes the WITH substitutions with the implicit ones
    assert_eq!(
        substs(inst.substitutions()),
        [
            ("token", V, Some(State), false),
            ("counter", V, Some(State), true),
            ("N", C, Some(Constant), true),
            ("color", V, Some(State), true),
            ("active", V, Some(State), true),
            ("pending", V, Some(State), false),
        ]
    );
    assert_eq!(inst.substitution("N").unwrap().target_arity(), 0);
    assert!(inst.substitution("inbox").is_none());
    // a definition the instance brings in is named through it, made in this module, and
    // instantiated from the definition of the module that writes it
    let init = def(root, "EWD998!Init");
    assert_eq!(init.level(), Some(State));
    assert_eq!(init.defined_in().unwrap().name(), "EWD998Chan");
    let source = init.source().unwrap();
    assert_eq!(source.name(), "Init");
    assert_eq!(source.defined_in().unwrap().name(), "EWD998");
    assert!(source.source().is_none());
    // nested instances: EWD998's own `TD == INSTANCE AsyncTerminationDetection`
    let td_vars = def(root, "EWD998!TD!vars");
    assert_eq!(td_vars.source().unwrap().name(), "vars");
    assert_eq!(
        td_vars.source().unwrap().defined_in().unwrap().name(),
        "AsyncTerminationDetection"
    );
    let recv = def(root, "EWD998!RecvMsg");
    assert_eq!(recv.arity(), 1);
    assert_eq!(recv.params(), [param("i", 0)]);
    assert_eq!(recv.level(), Some(Level::Action));
    let assumptions: Vec<_> = root.assumptions().map(|a| a.name()).collect();
    assert_eq!(assumptions, [Some("NAssumption")]);
}

#[test]
fn mcnano_implicit_substitutions_of_operator_constants() {
    let checked = check("corpus/examples/specifications/NanoBlockchain/MCNano.tla");
    let spec = spec(&checked);
    let root = spec.root();
    assert_eq!(
        declared(&root.constants()),
        [
            ("GenesisBalance", 0),
            ("Hash", 0),
            ("CalculateHash", 3),
            ("PrivateKey", 0),
            ("NoHashVal", 0),
            ("NoBlockVal", 0),
            ("PublicKey", 0),
            ("Node", 0),
        ]
    );
    let inst = root.instances().next().unwrap();
    assert_eq!(inst.name(), Some("N"));
    assert_eq!(inst.module().name(), "Nano");
    use Level::{Constant, State};
    use SubstTarget::{Constant as C, Variable as V};
    // with no WITH, every constant and variable of Nano is the same name here, including
    // Nano's constants KeyPair and Ownership, which MCNano defines
    assert_eq!(
        substs(inst.substitutions()),
        [
            ("Node", C, Some(Constant), true),
            ("PublicKey", C, Some(Constant), true),
            ("Ownership", C, Some(Constant), true),
            ("received", V, Some(State), true),
            ("KeyPair", C, Some(Constant), true),
            ("PrivateKey", C, Some(Constant), true),
            ("CalculateHash", C, Some(Constant), true),
            ("Hash", C, Some(Constant), true),
            ("GenesisBalance", C, Some(Constant), true),
            ("lastHash", V, Some(State), true),
            ("distributedLedger", V, Some(State), true),
        ]
    );
    assert_eq!(
        inst.substitution("CalculateHash").unwrap().target_arity(),
        3
    );
    let nano = spec.module("Nano").unwrap();
    assert_eq!(
        nano.extends().map(|m| m.name()).collect::<Vec<_>>(),
        ["Naturals", "Bags"]
    );
    assert_eq!(
        def(root, "N!CreateGenesisBlock").params(),
        [param("privateKey", 0)]
    );
    assert_eq!(def(root, "N!Spec").level(), Some(Level::Temporal));
    assert_eq!(def(root, "N!Next").level(), Some(Level::Action));
    assert_eq!(def(root, "KeyPair").level(), Some(Constant));
}

#[test]
fn spantreetest_levels() {
    let checked = check("corpus/examples/specifications/SpanningTree/SpanTreeTest.tla");
    let spec = spec(&checked);
    let root = spec.root();
    use Level::{Action, State, Temporal};
    assert_eq!(
        own_levels(root, "SpanTreeTest"),
        [
            ("vars", 0, Some(State)),
            ("Nbrs", 1, Some(State)),
            ("TypeOK", 0, Some(State)),
            ("Init", 0, Some(State)),
            ("Next", 0, Some(Action)),
            ("Spec", 0, Some(Temporal)),
            ("PostCondition", 0, Some(State)),
            ("Safety", 0, Some(Temporal)),
            ("Liveness", 0, Some(Temporal)),
        ]
    );
    assert_eq!(
        declared(&root.variables()),
        [("mom", 0), ("Edges", 0), ("dist", 0)]
    );
    // Randomization is a standard module here, and its definitions are in scope
    let random = def(root, "RandomSubset");
    assert!(random.defined_in().unwrap().is_standard());
    assert_eq!(random.params(), [param("k", 0), param("S", 0)]);
}

#[test]
fn named_instances_with_explicit_and_implicit_substitutions() {
    let checked = check("specs/regress/SubstScope.tla");
    let spec = spec(&checked);
    let root = spec.root();
    use Level::{Constant, State};
    use SubstTarget::{Constant as C, Variable as V};
    let instances: Vec<_> = root
        .instances()
        .map(|i| (i.name(), i.module().name(), substs(i.substitutions())))
        .collect();
    assert_eq!(
        instances,
        [
            (
                Some("C1"),
                "SubstCounter",
                vec![
                    ("ctr", V, Some(State), false),
                    ("Max", C, Some(Constant), false)
                ]
            ),
            (
                Some("C2"),
                "SubstCounter",
                vec![
                    ("ctr", V, Some(State), false),
                    ("Max", C, Some(Constant), false)
                ]
            ),
        ]
    );
    // each instance has its own copies, made from the same definition
    let (c1, c2) = (def(root, "C1!Step"), def(root, "C2!Step"));
    assert_eq!(c1.source().unwrap().name(), "Step");
    assert_eq!(
        c2.source().unwrap().defined_in().unwrap().name(),
        "SubstCounter"
    );
    assert_eq!(def(root, "C1!Next").level(), Some(Level::Action));
    assert_eq!(def(root, "Short").params(), [param("S", 0)]);
}

#[test]
fn parameterized_instances() {
    let checked = check("specs/regress/ParamInst.tla");
    let root = spec(&checked).root();
    let inst = root.instances().next().unwrap();
    assert_eq!(inst.name(), Some("Ops"));
    assert_eq!(inst.params(), [param("k", 0)]);
    use SubstTarget::Constant as C;
    // the parameter k substitutes ParamOps's constant k, and Cap is this module's Cap
    assert_eq!(
        substs(inst.substitutions()),
        [
            ("k", C, Some(Level::Constant), true),
            ("Cap", C, Some(Level::Constant), true)
        ]
    );
    // the instance's parameters come before each definition's own
    let add = def(root, "Ops!Add");
    assert_eq!(add.params(), [param("k", 0), param("y", 0)]);
    assert_eq!(add.arity(), 2);
    let steps = def(root, "Ops!Steps");
    assert!(steps.source().unwrap().is_recursive());
    let checked = check("specs/regress/EnabledScope.tla");
    let root = spec(&checked).root();
    let summary: Vec<_> = root
        .instances()
        .map(|i| {
            (
                i.name(),
                i.module().name(),
                i.params().len(),
                i.substitutions().filter(|s| !s.is_implicit()).count(),
            )
        })
        .collect();
    assert_eq!(
        summary,
        [
            (Some("I"), "EnabledScopeC", 0, 2),
            (Some("M"), "EnabledScopeM", 0, 1),
            (Some("R"), "EnabledScopeC", 0, 2),
            (None, "EnabledScopeW", 0, 2),
            (Some("P"), "EnabledScopeC", 1, 2),
            (Some("E"), "EnabledScopeK", 0, 0),
        ]
    );
}

#[test]
fn local_definitions_inner_modules_and_operator_parameters() {
    let dir = scratch("inner");
    fs::write(
        dir.join("Outer.tla"),
        r"---- MODULE Outer ----
EXTENDS Naturals
CONSTANT Op(_, _)
VARIABLE x
LOCAL Hidden == 1
Apply(F(_), y) == F(y) + Hidden
a \prec b == a < b
---- MODULE Inner ----
VARIABLE v
Get == v'
====
I == INSTANCE Inner WITH v <- x
LOCAL INSTANCE FiniteSets
ASSUME Named == Op(1, 2) = 3
====
",
    )
    .unwrap();
    let checked = check_file(&dir.join("Outer.tla"), &Library::default());
    assert!(checked.accepted(), "{:?}", checked.errors());
    let spec = spec(&checked);
    let root = spec.root();
    assert_eq!(declared(&root.constants()), [("Op", 2)]);
    assert!(def(root, "Hidden").is_local());
    let apply = def(root, "Apply");
    assert_eq!(apply.params(), [param("F", 1), param("y", 0)]);
    assert_eq!(apply.level(), Some(Level::Constant));
    // an operator symbol has SANY's canonical spelling
    assert_eq!(def(root, "\\prec").arity(), 2);
    let inner: Vec<_> = root.inner_modules().map(|m| m.name()).collect();
    assert_eq!(inner, ["Inner"]);
    let inner = spec.module("Inner").unwrap();
    assert_eq!(declared(&inner.variables()), [("v", 0)]);
    assert_eq!(def(inner, "Get").level(), Some(Level::Action));
    assert_eq!(def(root, "I!Get").level(), Some(Level::Action));
    let instances: Vec<_> = root
        .instances()
        .map(|i| (i.name(), i.module().name(), i.is_local()))
        .collect();
    assert_eq!(
        instances,
        [(Some("I"), "Inner", false), (None, "FiniteSets", true)]
    );
    let assumptions: Vec<_> = root.assumptions().map(|a| a.name()).collect();
    assert_eq!(assumptions, [Some("Named")]);
}

#[test]
fn library_modules_in_memory() {
    let dir = scratch("library");
    fs::write(
        dir.join("Root.tla"),
        "---- MODULE Root ----\nEXTENDS Mem, TLC\nX == Twice(2)\n====\n",
    )
    .unwrap();
    let mem = "---- MODULE Mem ----\nEXTENDS Naturals\nTwice(n) == n + n\n====\n";
    let library = Library::default().with_module("Mem", mem);
    assert_eq!(library.modules().collect::<Vec<_>>(), [("Mem", mem)]);
    let checked = check_file(&dir.join("Root.tla"), &library);
    assert!(checked.accepted(), "{:?}", checked.errors());
    let sources: Vec<_> = checked
        .sources()
        .iter()
        .map(|s| (&*s.name, s.standard))
        .collect();
    assert_eq!(
        sources,
        [
            ("Naturals", true),
            ("Mem", false),
            ("Sequences", true),
            ("FiniteSets", true),
            ("TLC", true),
            ("Root", false)
        ]
    );
    // each source keeps its text, and the file it came from when there is one
    let file = |name: &str| {
        let s = checked.sources().iter().find(|s| &*s.name == name).unwrap();
        (s.path.clone(), s.text.clone())
    };
    assert_eq!(file("Mem"), (None, mem.into()));
    assert_eq!(file("TLC").0, None);
    assert!(file("TLC").1.contains("---- MODULE TLC ----"));
    assert_eq!(
        file("Root"),
        (
            Some(dir.join("Root.tla")),
            "---- MODULE Root ----\nEXTENDS Mem, TLC\nX == Twice(2)\n====\n".into()
        )
    );
    let root = spec(&checked).root();
    assert_eq!(def(root, "Twice").defined_in().unwrap().name(), "Mem");
    // a second in-memory library with different text for the same module name parses its own text
    let mem_v2 = "---- MODULE Mem ----\nEXTENDS Naturals\nTwice(n) == n + n + 1\nThrice(n) == n + n + n\n====\n";
    let checked = check_file(
        &dir.join("Root.tla"),
        &Library::default().with_module("Mem", mem_v2),
    );
    assert!(checked.accepted(), "{:?}", checked.errors());
    assert!(spec(&checked).root().symbol("Thrice").is_some());
    let checked = check_file(&dir.join("Root.tla"), &library);
    assert!(checked.accepted(), "{:?}", checked.errors());
    assert!(spec(&checked).root().symbol("Thrice").is_none());
    // an in-memory module comes ahead of the standard module of its name
    let tlc = "---- MODULE TLC ----\nPrint(a, b) == b\n====\n";
    let checked = check_file(
        &dir.join("Root.tla"),
        &library.clone().with_module("TLC", tlc),
    );
    assert!(checked.accepted(), "{:?}", checked.errors());
    let sources: Vec<_> = checked
        .sources()
        .iter()
        .map(|s| (&*s.name, s.standard))
        .collect();
    assert_eq!(
        sources,
        [
            ("Naturals", true),
            ("Mem", false),
            ("TLC", false),
            ("Root", false)
        ]
    );
    // a file in the root's directory comes ahead of an in-memory module
    fs::write(
        dir.join("Mem.tla"),
        "---- MODULE Mem ----\nEXTENDS Naturals\nTwice(n) == 2 * n\nOnDisk == TRUE\n====\n",
    )
    .unwrap();
    let checked = check_file(&dir.join("Root.tla"), &library);
    assert!(checked.accepted(), "{:?}", checked.errors());
    assert!(spec(&checked).root().definition("OnDisk").is_some());
    let mem_file = checked
        .sources()
        .iter()
        .find(|s| &*s.name == "Mem")
        .unwrap();
    assert_eq!(mem_file.path, Some(dir.join("Mem.tla")));
}

#[test]
fn rejected_spec_has_no_resolved_view() {
    let dir = scratch("rejected");
    fs::write(
        dir.join("Bad.tla"),
        "---- MODULE Bad ----\nX == Undefined + 1\n====\n",
    )
    .unwrap();
    let checked = check_file(&dir.join("Bad.tla"), &Library::default());
    assert!(!checked.accepted());
    assert!(checked.spec().is_none());
    // the files still parsed, so their syntax trees are there
    assert_eq!(
        checked
            .sources()
            .iter()
            .map(|s| &*s.name)
            .collect::<Vec<_>>(),
        ["Bad"]
    );
    let missing = check_file(&dir.join("Missing.tla"), &Library::default());
    assert!(missing.sources().is_empty());
    assert!(missing.spec().is_none());
}

/// A fresh directory under the target directory for one test's files
fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("resolved-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}
