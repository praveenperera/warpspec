use super::*;
use crate::shadow::{TLC_TRACE_MODULE, shadowed_tlc_trace};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use warpspec_modules::{Standard, add_to};
use warpspec_syntax::{Checked, Library, ReadPolicy, Snapshot, standard_source};

static SEQ: AtomicUsize = AtomicUsize::new(0);

/// A directory of modules, removed when the test ends
struct Modules(PathBuf);

impl Modules {
    fn new(files: &[(&str, &str)]) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-module-resolution-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let modules = Self(dir);
        for (name, text) in files {
            modules.write(name, text);
        }
        modules
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.path(name), text).unwrap();
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(format!("{name}.tla"))
    }

    fn library() -> Library {
        add_to(Library::default(), Standard::Generator)
    }

    fn check(&self, library: &Library) -> Checked {
        let checked = Snapshot::new(&self.path("Root"), ReadPolicy::RereadableOnly).check(library);
        assert!(checked.accepted(), "{:?}", checked.errors());
        checked
    }

    fn resolve(&self) -> Result<ModuleResolutions, ModuleRefusal> {
        ModuleResolutions::of(self.check(&Self::library()).sources())
    }
}

impl Drop for Modules {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn root(extends: &str) -> String {
    format!("---- MODULE Root ----\nEXTENDS {extends}\n====\n")
}

fn local(name: &str, body: &str) -> String {
    format!("---- MODULE {name} ----\n{body}\n====\n")
}

/// The resolution of a local `name` holding `text`, which the root module extends
fn resolved(name: &str, text: &str) -> Result<ModuleResolution, ModuleRefusal> {
    let modules = Modules::new(&[("Root", &root(name)), (name, text)]);
    let module = modules.resolve()?.get(name).unwrap().clone();
    assert_eq!(module.origin(), &ModuleOrigin::File(modules.path(name)));
    Ok(module)
}

#[test]
fn a_standard_copy_is_native_only_while_it_reads_as_the_built_in_text() {
    let source = standard_source("Naturals").unwrap();
    let same = resolved("Naturals", &format!("\\* mine\n{source}")).unwrap();
    assert_eq!(same.text(), &BuiltInText::Same);
    assert_eq!(same.java(), JavaBinding::Methods);
    assert_eq!(same.evaluation(), Evaluation::Native);

    let definition = source
        .lines()
        .find(|line| line.contains("==") && !line.starts_with(['-', '=', '(', '\\']))
        .unwrap();
    let moved = source.replacen(definition, &format!("  {definition}"), 1);
    let moved = resolved("Naturals", &moved).unwrap();
    assert_eq!(moved.text(), &BuiltInText::Same);
    assert_eq!(moved.evaluation(), Evaluation::Native);

    let changed = source.replacen(definition, &format!("{definition} \\cup {{}}"), 1);
    let changed = resolved("Naturals", &changed);
    assert!(
        matches!(changed, Err(ModuleRefusal::Copy(_))),
        "{changed:?}"
    );
}

#[test]
fn a_changed_proof_module_is_theorems_only_until_it_holds_something_tlc_evaluates() {
    let helper = resolved("TLAPS", &local("TLAPS", "Helper == TRUE")).unwrap();
    assert_eq!(helper.text(), &BuiltInText::Changed);
    assert_eq!(helper.java(), JavaBinding::NoClass);
    assert_eq!(helper.evaluation(), Evaluation::Theorems);
    let assume = resolved("TLAPS", &local("TLAPS", "ASSUME TRUE"));
    assert_eq!(
        assume.unwrap_err().to_string(),
        "the local copy of the standard module TLAPS: local proof module TLAPS contains an ASSUME, which the generator skips"
    );

    let built_in = Modules::new(&[("Root", &root("TLAPS"))]).resolve().unwrap();
    let tlaps = built_in.get("TLAPS").unwrap();
    assert_eq!(tlaps.origin(), &ModuleOrigin::Library);
    assert_eq!(tlaps.evaluation(), Evaluation::Theorems);
}

#[test]
fn a_java_backed_module_is_evaluated_from_a_copy_only_where_it_defines_no_method() {
    let source_only = resolved("Bitwise", &local("Bitwise", "a & b == 42")).unwrap();
    assert_eq!(source_only.text(), &BuiltInText::Changed);
    assert_eq!(source_only.java(), JavaBinding::Unused);
    assert_eq!(source_only.evaluation(), Evaluation::Source);
    assert!(!source_only.is_library());

    // the engines compute every operator this copy defines, so they need no text of it
    let native = resolved("Bitwise", &local("Bitwise", "And(a, b, n, m) == 42")).unwrap();
    assert_eq!(native.java(), JavaBinding::Methods);
    assert_eq!(native.evaluation(), Evaluation::Source);
    assert!(native.is_library());

    let mixed = "And(a, b, n, m) == 42\nMine == And(1, 1, 1, 1)";
    let overridden = resolved("Bitwise", &local("Bitwise", mixed));
    assert_eq!(
        overridden.unwrap_err().to_string(),
        "the local copy of the module Bitwise, which differs from the built-in one whose operators TLC computes in Java"
    );

    let same = resolved("Bitwise", warpspec_modules::source("Bitwise").unwrap()).unwrap();
    assert_eq!(
        (same.text(), same.java()),
        (&BuiltInText::Same, JavaBinding::Methods)
    );
    assert_eq!(same.evaluation(), Evaluation::Source);
    assert!(same.is_library());

    // no Java class reads `Relation`, so TLC takes any local text of it
    let pure = resolved("Relation", &local("Relation", "Mine == 1")).unwrap();
    assert_eq!(pure.java(), JavaBinding::NoClass);
    assert_eq!(pure.evaluation(), Evaluation::Source);
    assert!(!pure.is_library());
}

/// A copy may define its own operators beside the whole built-in text, but nothing that could
/// change what a built-in definition or a Java method means
#[test]
fn a_java_backed_copy_may_add_definitions_beside_the_built_in_text() {
    let bags = standard_source("Bags").unwrap();
    let end = bags.find("\n====").unwrap();
    let with = |added: &str| format!("{}\n{added}{}", &bags[..end], &bags[end..]);
    let own = resolved(
        "Bags",
        &with("RECURSIVE Mine(_)\nLOCAL Mine(n) == IF n = 0 THEN 0 ELSE Mine(n - 1)\nOther == BagIn(1, EmptyBag)"),
    )
    .unwrap();
    assert_eq!(
        own.text(),
        &BuiltInText::Extended(vec!["Mine".into(), "Other".into()])
    );
    assert_eq!(own.java(), JavaBinding::Methods);
    assert_eq!(own.evaluation(), Evaluation::Source);
    assert!(own.is_library());

    let changed = |from: &str, to: &str| {
        assert_eq!(bags.matches(from).count(), 1, "{from}");
        with("Mine == 1").replacen(from, to, 1)
    };
    let (set, each) = ("BagToSet(B) == DOMAIN B", "SetToBag(S) == [e \\in S |-> 1]");
    for refused in [
        // a statement TLC checks
        with("ASSUME 1 = 1"),
        with("THEOREM 1 = 1"),
        // definitions copied from another module
        with("Sub == INSTANCE Naturals"),
        with("INSTANCE Sequences"),
        with("LOCAL INSTANCE Sequences"),
        changed(
            "LOCAL INSTANCE Naturals",
            "EXTENDS Sequences\nLOCAL INSTANCE Naturals",
        ),
        // a declaration
        with("CONSTANT Mine"),
        with("VARIABLE Mine"),
        // a name a built-in definition binds
        with("e == 1"),
        // a built-in definition hidden, or moved past another
        changed(set, &format!("LOCAL {set}")),
        changed(set, "@")
            .replacen(each, set, 1)
            .replacen('@', each, 1),
        // a symbol
        with("a %% b == a"),
        // a built-in definition changed beside an added one
        changed("[e \\in S |-> 1]", "[e \\in S |-> 2]"),
    ] {
        assert!(matches!(
            resolved("Bags", &refused),
            Err(ModuleRefusal::JavaBacked { .. })
        ));
    }

    // TLC puts its own method in the place of a definition of this name, added or not
    let bundled = "---- MODULE Bitwise ----\nEXTENDS Integers\nMask == 7\n====\n";
    let adding = |name: &str| {
        let text = bundled.replace(
            "Mask == 7",
            &format!("Mask == 7\n{name}(a, b, n, m) == Mask"),
        );
        let modules = Modules::new(&[("Root", &root("Bitwise")), ("Bitwise", &text)]);
        let checked = modules.check(&Modules::library());
        let of = |module: &str| (module == "Bitwise").then_some(bundled);
        let java = JavaModules::new(checked.sources(), of, JavaNative::overrides);
        let file = checked.sources().iter().find(|f| &*f.name == "Bitwise");
        java.resolve(file.unwrap()).map(|module| module.text)
    };
    assert_eq!(
        adding("Mine").unwrap(),
        BuiltInText::Extended(vec!["Mine".into()])
    );
    assert!(matches!(
        adding("And"),
        Err(ModuleRefusal::JavaBacked { .. })
    ));
}

#[test]
fn a_changed_dependency_refuses_the_java_backed_module_that_reaches_it() {
    let folds = "MapThenFoldSet(op(_,_), base, f(_), choose(_), S) == base";
    let spec = |extends: &str| {
        Modules::new(&[("Root", &root(extends)), ("Folds", &local("Folds", folds))]).resolve()
    };
    // `Folds` has no Java, so its copy is refused only for the module that depends on it
    let alone = spec("Folds").unwrap();
    let copy = alone.get("Folds").unwrap();
    assert_eq!(copy.text(), &BuiltInText::Changed);
    assert_eq!(copy.evaluation(), Evaluation::Source);
    assert_eq!(
        spec("Functions").unwrap_err().to_string(),
        "the local copy of the module Folds, which Functions depends on and differs from the built-in one whose operators TLC computes in Java"
    );
}

#[test]
fn a_standard_copy_is_refused_before_a_java_backed_module() {
    let bitwise = local("Bitwise", "Mine == 1\nAnd(a, b, n, m) == Mine");
    let modules = Modules::new(&[
        ("Root", &root("Bitwise, TLAPS")),
        ("Bitwise", &bitwise),
        ("TLAPS", &local("TLAPS", "ASSUME TRUE")),
    ]);
    let refusal = modules.resolve().unwrap_err();
    assert!(matches!(refusal, ModuleRefusal::Copy(_)), "{refusal}");
    modules.write("TLAPS", &local("TLAPS", "Helper == TRUE"));
    let refusal = modules.resolve().unwrap_err();
    assert!(
        matches!(refusal, ModuleRefusal::JavaBacked { .. }),
        "{refusal}"
    );
}

/// `_TLCTrace` is judged by the text loaded for the trace, which no module of the spec names
#[test]
fn an_implicit_trace_module_is_resolved_like_a_written_one() {
    let modules = Modules::new(&[
        ("Root", &local("Root", "VARIABLE x")),
        (TLC_TRACE_MODULE, &local(TLC_TRACE_MODULE, "Mine == 1")),
    ]);
    assert!(modules.resolve().unwrap().get(TLC_TRACE_MODULE).is_none());
    let library = Modules::library().beside(TLC_TRACE_MODULE);
    let checked = modules.check(&library);
    let path = modules.path(TLC_TRACE_MODULE);
    assert_eq!(shadowed_tlc_trace(checked.sources()), Some(path.as_path()));
    let resolutions = ModuleResolutions::of(checked.sources()).unwrap();
    let trace = resolutions.get(TLC_TRACE_MODULE).unwrap();
    assert_eq!(
        (trace.text(), trace.java()),
        (&BuiltInText::Changed, JavaBinding::Unused)
    );

    std::fs::remove_file(&path).unwrap();
    let checked = modules.check(&library);
    assert_eq!(shadowed_tlc_trace(checked.sources()), None);
    let resolutions = ModuleResolutions::of(checked.sources()).unwrap();
    let trace = resolutions.get(TLC_TRACE_MODULE).unwrap();
    assert_eq!(trace.origin(), &ModuleOrigin::Standard);
    assert_eq!(trace.text(), &BuiltInText::Same);
}

/// A module that appears earlier on the search path than the one a run read takes its place in
/// the next run, and the run that read the later one names the path to watch
#[test]
fn a_file_that_appears_earlier_on_the_search_path_changes_the_origin() {
    let modules = Modules::new(&[("Root", &root("Dep"))]);
    let later = Modules::new(&[("Dep", &local("Dep", "D == 1"))]);
    let library = add_to(Library::new(vec![later.0.clone()]), Standard::Generator);
    let origin = |snapshot: &Snapshot| {
        let checked = snapshot.check(&library);
        assert!(checked.accepted(), "{:?}", checked.errors());
        let resolutions = ModuleResolutions::of(checked.sources()).unwrap();
        resolutions.get("Dep").unwrap().origin().clone()
    };
    let root: &Path = &modules.path("Root");
    let before = Snapshot::new(root, ReadPolicy::Any);
    assert_eq!(origin(&before), ModuleOrigin::File(later.path("Dep")));
    assert_eq!(before.absent(), [modules.path("Dep")]);

    modules.write("Dep", &local("Dep", "D == 2"));
    assert_eq!(origin(&before), ModuleOrigin::File(later.path("Dep")));
    let after = Snapshot::new(root, ReadPolicy::Any);
    assert_eq!(origin(&after), ModuleOrigin::File(modules.path("Dep")));
}
