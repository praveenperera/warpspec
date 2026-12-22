//! TLC's lookup of a name through the cfg's bindings (`SymbolNodeValueLookupProvider.lookup`):
//! the root declaration's entry, then the first body layer's, then a Java method, across
//! `EXTENDS`, bare and named `INSTANCE`s

use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_sema::binding::{
    BodySource, DeclSource, InitialBindings, LoadedModules, LookupSite, Meaning, PlanError,
    PlanRefusal, PlanValue, Resolution, Source, SpecProcessor,
};
use warpspec_sema::cfg::{Value, from_config};
use warpspec_sema::overrides::JavaOverride;
use warpspec_syntax::{Library, cfg as syntax_cfg, check_file, tlc_loaded_modules};

static SEQ: AtomicUsize = AtomicUsize::new(0);

/// The spec rooted at `root_name` as SANY checks it, with the modules TLC loads for it
fn check_temp(
    root_name: &str,
    root_src: &str,
    extra: &[(&'static str, &'static str)],
) -> (warpspec_syntax::Checked, Vec<String>) {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-sema-lookup-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::create_dir_all(&dir);
    let root_path = dir.join(format!("{root_name}.tla"));
    std::fs::write(&root_path, root_src).unwrap();
    let mut lib = Library::default();
    for &(name, src) in extra {
        lib = lib.with_module(name, src);
    }
    let checked = check_file(&root_path, &lib);
    let loaded = tlc_loaded_modules(&root_path, &lib, false);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(checked.accepted(), "{:?}", checked.errors());
    (checked, loaded.unwrap())
}

/// SANY's tables of the spec rooted at `Root`
fn tables(
    root_src: &str,
    extra: &[(&'static str, &'static str)],
) -> Result<LoadedModules, PlanError> {
    let (checked, loaded) = check_temp("Root", root_src, extra);
    LoadedModules::of(&checked.spec().unwrap(), &loaded)
}

/// The cfg `cfg` bound to the spec rooted at `Root`
fn plan(root_src: &str, extra: &[(&'static str, &'static str)], cfg: &str) -> InitialBindings {
    let sany = tables(root_src, extra).unwrap();
    let cfg = from_config(syntax_cfg::parse("Root.cfg", cfg).unwrap()).unwrap();
    SpecProcessor::plan(sany, &cfg.base, &cfg.scoped_values).unwrap()
}

/// What `name`, written in module `module`, means
fn at(p: &InitialBindings, module: &str, name: &str) -> Resolution {
    p.lookup(LookupSite::Occurrence { module, name })
}

/// The module whose scoped value `r` reads, and the value
fn scoped_value(p: &InitialBindings, r: Resolution) -> (&str, &PlanValue) {
    match r {
        Resolution {
            meaning: Meaning::Value(c),
            source: Source::Body(b),
        } => {
            let body = p.bodies().at(b);
            assert_eq!(body.source(), BodySource::ScopedValue, "{body:?}");
            (body.module(), p.value(c))
        }
        other => panic!("expected a module-scoped value, got {other:?}"),
    }
}

/// The definition whose written body `r` reads in place of the name
fn replaced_by(p: &InitialBindings, r: Resolution) -> &str {
    match r.meaning {
        Meaning::Written(w) => p.written().get(w).name(),
        other => panic!("expected a replacement by a definition, got {other:?}"),
    }
}

fn int(i: i64) -> PlanValue {
    PlanValue::Cfg(Value::Int(i))
}

#[test]
fn unscoped_override_beats_scoped_on_root_decl_but_not_on_wrapped_instance() {
    let base = "---- MODULE Base ----\nCONSTANT C\nF == C\n====\n";
    let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nAlt == 99\n====\n";
    let p = plan(
        root,
        &[("Base", base)],
        "CONSTANTS\n  X = 1\n  F = [Base] 10\n  F <- Alt\nINIT F\n",
    );

    // Root's F is a wrapped copy, so unscoped `F <- Alt` binds Root's declaration, while
    // Base's own F reads the scoped `F = [Base] 10` set on its body
    let root_f = at(&p, "Root", "F");
    assert_eq!(replaced_by(&p, root_f), "Alt");
    let Source::Declaration(d) = root_f.source else {
        panic!("{root_f:?}")
    };
    assert_eq!(p.declarations().at(d).source(), DeclSource::Replacement);
    assert_eq!(scoped_value(&p, at(&p, "Base", "F")), ("Base", &int(10)));
}

#[test]
fn importer_scoped_override_beats_imported_scoped_override() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nEXTENDS A\nG == F\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS B\nH == G\n====\n";
    // B extends A, so SANY finishes A before B and B's scoped value is the last TLC sets
    let p = plan(
        root,
        &[("A", a), ("B", b)],
        "CONSTANTS\n  F = [B] 20\n  F = [A] 10\nINIT H\n",
    );
    assert_eq!(scoped_value(&p, at(&p, "Root", "F")), ("B", &int(20)));
}

#[test]
fn java_standard_operator_reports_java_precedence_unless_overridden() {
    let root = "---- MODULE Root ----\nEXTENDS Sequences\nAlt(s) == s\n====\n";
    let p = plan(root, &[], "CONSTANT Tail <- Alt\nINIT Alt\n");

    // Head reads the Java method TLC installs on the body Sequences wrote
    let head = at(&p, "Root", "Head");
    assert_eq!(head.meaning, Meaning::Native(JavaOverride::Head));
    let Source::Body(b) = head.source else {
        panic!("{head:?}")
    };
    let body = p.bodies().at(b);
    assert_eq!(
        (body.module(), body.name(), body.source()),
        ("Sequences", "Head", BodySource::Java)
    );
    // the root's `Tail <- Alt` is set on the declaration, which TLC reads before the body
    let tail = at(&p, "Root", "Tail");
    assert_eq!(replaced_by(&p, tail), "Alt");
    assert!(matches!(tail.source, Source::Declaration(_)), "{tail:?}");
}

#[test]
fn scoped_substitution_beats_scoped_value_across_extends() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nEXTENDS A\nG == F\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS B\nAlt == 99\nH == G\n====\n";
    // B extends A, but TLC applies scoped substitutions after all scoped values, so
    // `F <-[A] Alt` beats `F = [B] 20`
    let p = plan(
        root,
        &[("A", a), ("B", b)],
        "CONSTANTS\n  F = [B] 20\n  F <-[A] Alt\nINIT H\n",
    );
    let f = at(&p, "Root", "F");
    assert_eq!(replaced_by(&p, f), "Alt");
    let Source::Body(id) = f.source else {
        panic!("{f:?}")
    };
    let body = p.bodies().at(id);
    assert_eq!(
        (body.module(), body.source()),
        ("A", BodySource::ScopedReplacement)
    );
}

#[test]
fn bare_and_named_instances_inherit_inner_written_scoped_override() {
    let base = "---- MODULE Base ----\nCONSTANT C\nF == C\n====\n";
    let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nI == INSTANCE Base WITH C <- X\nG == {F, I!F}\n====\n";
    let p = plan(
        root,
        &[("Base", base)],
        "CONSTANTS\n  X = 1\n  F = [Base] 10\nINIT G\n",
    );

    // the bare substituting INSTANCE wraps F in Root, but with no binding on Root's F it
    // reads Base's body binding
    assert_eq!(scoped_value(&p, at(&p, "Root", "F")), ("Base", &int(10)));
    // the named instance `I!F` steps into Base and reads Base's scoped value too
    assert_eq!(scoped_value(&p, at(&p, "Root", "I!F")), ("Base", &int(10)));
}

#[test]
fn named_instance_ignores_root_unscoped_override_and_inherited_local_instance() {
    let base = "---- MODULE Base ----\nF == 1\n====\n";
    let other = "---- MODULE Other ----\nF == 2\n====\n";
    let mid = "---- MODULE Mid ----\nLOCAL I == INSTANCE Other\nM == I!F\n====\n";
    let root =
        "---- MODULE Root ----\nEXTENDS Base, Mid\nI == INSTANCE Base\nG == {F, I!F}\n====\n";
    // unscoped `F = 99` binds Root's F (from Base), not I!F; the scoped `F = [Other] 7`
    // would only reach I!F if Mid's LOCAL I masked Root's I
    let p = plan(
        root,
        &[("Base", base), ("Other", other), ("Mid", mid)],
        "CONSTANTS\n  F = 99\n  F = [Other] 7\nINIT G\n",
    );

    let f = at(&p, "Root", "F");
    let (Meaning::Value(c), Source::Declaration(_)) = (f.meaning, f.source) else {
        panic!("{f:?}")
    };
    assert_eq!(p.value(c), &int(99));
    let i_f = at(&p, "Root", "I!F");
    assert_eq!(i_f.source, Source::Written);
    assert!(matches!(i_f.meaning, Meaning::Own(_)), "{i_f:?}");
}

#[test]
fn chained_bare_instance_sees_intermediate_wrapper_override() {
    let a = "---- MODULE A ----\nCONSTANT C\nF == C\n====\n";
    let b = "---- MODULE B ----\nCONSTANT D\nINSTANCE A WITH C <- D\n====\n";
    let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE B WITH D <- X\nG == F\n====\n";
    // Root wraps B which wraps A: the binding on B's intermediate wrapper beats A's body
    let p = plan(
        root,
        &[("A", a), ("B", b)],
        "CONSTANTS\n  X = 1\n  F = [A] 10\n  F = [B] 20\nINIT G\n",
    );
    assert_eq!(scoped_value(&p, at(&p, "Root", "F")), ("B", &int(20)));
}

#[test]
fn diamond_override_picks_unique_dominator_regardless_of_entry_order() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nEXTENDS A\n====\n";
    let c = "---- MODULE C ----\nEXTENDS A\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS B, C\nG == F\n====\n";
    // B and C are incomparable, but Root comes after both in SANY's order, so its value wins
    let p = plan(
        root,
        &[("A", a), ("B", b), ("C", c)],
        "CONSTANTS\n  F = [B] 10\n  F = [C] 20\n  F = [Root] 30\nINIT G\n",
    );
    assert_eq!(scoped_value(&p, at(&p, "Root", "F")), ("Root", &int(30)));
}

#[test]
fn bare_instance_imports_named_instance_for_override_resolution() {
    let base = "---- MODULE Base ----\nF == 1\n====\n";
    let mid = "---- MODULE Mid ----\nI == INSTANCE Base\n====\n";
    let root = "---- MODULE Root ----\nINSTANCE Mid\nG == I!F\n====\n";
    let p = plan(
        root,
        &[("Base", base), ("Mid", mid)],
        "CONSTANT F = [Base] 7\nINIT G\n",
    );
    assert_eq!(scoped_value(&p, at(&p, "Root", "I!F")), ("Base", &int(7)));
}

#[test]
fn disjoint_named_instances_with_shared_prefix_resolve_each_member() {
    let base_a = "---- MODULE BaseA ----\nF == 1\n====\n";
    let base_b = "---- MODULE BaseB ----\nG == 2\n====\n";
    let mid_a = "---- MODULE MidA ----\nI == INSTANCE BaseA\n====\n";
    let mid_b = "---- MODULE MidB ----\nI == INSTANCE BaseB\n====\n";
    let root = "---- MODULE Root ----\nINSTANCE MidB\nINSTANCE MidA\nH == {I!F, I!G}\n====\n";
    let p = plan(
        root,
        &[
            ("BaseA", base_a),
            ("BaseB", base_b),
            ("MidA", mid_a),
            ("MidB", mid_b),
        ],
        "CONSTANTS\n  F = [BaseA] 11\n  G = [BaseB] 22\nINIT H\n",
    );
    assert_eq!(scoped_value(&p, at(&p, "Root", "I!F")), ("BaseA", &int(11)));
    assert_eq!(scoped_value(&p, at(&p, "Root", "I!G")), ("BaseB", &int(22)));
}

#[test]
fn let_local_and_constant_declarations_do_not_mask_caller_named_instance() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nF == 2\n====\n";
    let has_const = "---- MODULE HasConst ----\nCONSTANT F\nG == F\n====\n";
    let mid = "---- MODULE Mid ----\nCONSTANT C\nHelper == LET I == INSTANCE A IN I!F\nI == INSTANCE HasConst WITH F <- C\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS Mid\nI == INSTANCE B\nH == {Helper, I!F}\n====\n";
    let p = plan(
        root,
        &[("A", a), ("B", b), ("HasConst", has_const), ("Mid", mid)],
        "CONSTANTS\n  C = 0\n  F = [A] 10\n  F = [B] 20\nINIT H\n",
    );
    // neither Mid's LET-local `I == INSTANCE A` nor Mid's `I == INSTANCE HasConst` (which
    // only declares CONSTANT F) masks Root's `I == INSTANCE B`
    assert_eq!(scoped_value(&p, at(&p, "Root", "I!F")), ("B", &int(20)));
}

#[test]
fn local_collision_in_extended_module_blocks_later_duplicate_export() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nF == 2\n====\n";
    let c = "---- MODULE C ----\nF == 3\n====\n";
    let mid = "---- MODULE Mid ----\nLOCAL I == INSTANCE A\nI == INSTANCE B\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS Mid\nI == INSTANCE C\nH == I!F\n====\n";
    let p = plan(
        root,
        &[("A", a), ("B", b), ("C", c), ("Mid", mid)],
        "CONSTANTS\n  F = [A] 10\n  F = [B] 20\n  F = [C] 30\nINIT H\n",
    );
    // in Mid, `LOCAL I == INSTANCE A` binds `I!F` first (locally), discarding B's `I!F`, so
    // neither leaks into Root; Root's own `I == INSTANCE C` governs `I!F`
    assert_eq!(scoped_value(&p, at(&p, "Root", "I!F")), ("C", &int(30)));
}

/// Two loaded modules that each nest a module `X` give SANY two scopes of one name, which a
/// table of scopes by module name cannot hold apart, so the tables refuse rather than keep
/// whichever came first
#[test]
fn two_nested_modules_of_one_name_are_refused() {
    let a =
        "---- MODULE A ----\n---- MODULE X ----\nK == 1\n====\nI == INSTANCE X\nAK == I!K\n====\n";
    let b =
        "---- MODULE B ----\n---- MODULE X ----\nK == 2\n====\nJ == INSTANCE X\nBK == J!K\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS A, B\nH == <<AK, BK>>\n====\n";
    let refused = tables(root, &[("A", a), ("B", b)]).map(|_| ());
    assert_eq!(
        refused,
        Err(PlanError::Refusal(PlanRefusal::DuplicateModule {
            module: "X".into()
        }))
    );
    assert_eq!(
        refused.unwrap_err().to_string(),
        "two modules named X, whose scopes the cfg's bindings cannot tell apart"
    );
    // one nested module, reached from its file's module, keeps its own scope
    let p = plan(
        "---- MODULE Root ----\nEXTENDS A\nH == AK\n====\n",
        &[("A", a)],
        "INIT H\n",
    );
    assert!(p.has_module("X"));
    assert!(p.symbol("X", "K").is_some());
}
