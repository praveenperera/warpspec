//! TLC's lookup of a name through the cfg's bindings (`SymbolNodeValueLookupProvider.lookup`):
//! the root declaration's entry, then the first body layer's, then a Java method, across
//! `EXTENDS`, bare and named `INSTANCE`s

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_sema::binding::{
    OverrideEntry, OverrideKind, ResolvedOverride, SanyTables, SpecProcessor,
};
use warpspec_sema::cfg::{Value, from_config};
use warpspec_sema::scopes::Scopes;
use warpspec_syntax::{Library, cfg as syntax_cfg, check_file, lower};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn check_temp(
    root_name: &str,
    root_src: &str,
    extra: &[(&'static str, &'static str)],
) -> warpspec_syntax::Checked {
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
    let _ = std::fs::remove_dir_all(&dir);
    checked
}

/// The lowered user modules of the spec rooted at `root_name`, with SANY's tables
fn load(
    root_name: &str,
    root_src: &str,
    extra: &[(&'static str, &'static str)],
) -> (HashMap<String, Result<lower::Module, String>>, SanyTables) {
    let checked = check_temp(root_name, root_src, extra);
    assert!(checked.accepted(), "{:?}", checked.errors());
    let mut out = HashMap::new();
    for f in checked.sources() {
        if !warpspec_sema::shadow::is_standard_module(&f.name) {
            let m = lower::lower(&f.module).map_err(|e| e.to_string());
            out.insert(f.name.to_string(), m);
        }
    }
    (out, SanyTables::of(&checked.spec().unwrap()))
}
#[test]
fn unscoped_override_beats_scoped_on_root_decl_but_not_on_wrapped_instance() {
    let base = "---- MODULE Base ----\nCONSTANT C\nF == C\n====\n";
    let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nAlt == 99\n====\n";
    let (user, sany) = load("Root", root, &[("Base", base)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  X = 1\n  F = [Base] 10\n  F <- Alt\nINIT F\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    // Root's F is a wrapped Copied declaration, so unscoped `F <- Alt` hits Root's F,
    // while Base's own Written F gets the scoped `F = [Base] 10`.
    assert_eq!(
        proc.resolve(&scopes, "Root", "F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: None,
            name: "F".into(),
            kind: OverrideKind::Replace("Alt".into()),
        })
    );
    assert_eq!(
        proc.resolve(&scopes, "Base", "F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("Base".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(10)),
        })
    );
}

#[test]
fn importer_scoped_override_beats_imported_scoped_override() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nEXTENDS A\nG == F\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS B\nH == G\n====\n";
    let (user, sany) = load("Root", root, &[("A", a), ("B", b)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    // B extends A, so SANY finishes A before B -> B's scoped override wins over A's.
    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  F = [B] 20\n  F = [A] 10\nINIT H\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    match proc.resolve(&scopes, "Root", "F") {
        ResolvedOverride::Cfg(e) => {
            assert_eq!(e.module.as_deref(), Some("B"));
            assert_eq!(e.kind, OverrideKind::Value(Value::Int(20)));
        }
        other => panic!("expected B's scoped override to win, got {other:?}"),
    }
}

#[test]
fn java_standard_operator_reports_java_precedence_unless_overridden() {
    let root = "---- MODULE Root ----\nEXTENDS Sequences\nAlt(s) == s\n====\n";
    let (user, sany) = load("Root", root, &[]);
    // Build standard module map with Sequences marked as Java standard.
    let seq_src = warpspec_syntax::standard_source("Sequences").unwrap();
    let checked = check_temp("Sequences", seq_src, &[]);
    let seq_mod = lower::lower(&checked.sources().last().unwrap().module).unwrap();
    let mut std = HashMap::new();
    std.insert("Sequences".to_string(), (seq_mod, true));

    let scopes = Scopes::new(&user, &std, "Root");
    let parsed = syntax_cfg::parse("Root.cfg", "CONSTANT Tail <- Alt\nINIT Alt\n").unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    assert!(matches!(
        proc.resolve(&scopes, "Root", "Head"),
        ResolvedOverride::JavaStandard { ref module, ref name }
            if module == "Sequences" && name == "Head"
    ));
    assert!(matches!(
        proc.resolve(&scopes, "Root", "Tail"),
        ResolvedOverride::Cfg(OverrideEntry {
            kind: OverrideKind::Replace(ref by),
            ..
        }) if by == "Alt"
    ));
}

#[test]
fn scoped_substitution_beats_scoped_value_across_extends() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nEXTENDS A\nG == F\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS B\nAlt == 99\nH == G\n====\n";
    let (user, sany) = load("Root", root, &[("A", a), ("B", b)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    // B extends A, but TLC applies scoped substitutions after all scoped values, so
    // `F <-[A] Alt` must beat `F = [B] 20`.
    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  F = [B] 20\n  F <-[A] Alt\nINIT H\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    match proc.resolve(&scopes, "Root", "F") {
        ResolvedOverride::Cfg(e) => {
            assert_eq!(e.module.as_deref(), Some("A"));
            assert_eq!(e.kind, OverrideKind::Replace("Alt".into()));
        }
        other => panic!("expected scoped substitution to win, got {other:?}"),
    }
}

#[test]
fn bare_and_named_instances_inherit_inner_written_scoped_override() {
    let base = "---- MODULE Base ----\nCONSTANT C\nF == C\n====\n";
    let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nI == INSTANCE Base WITH C <- X\nG == {F, I!F}\n====\n";
    let (user, sany) = load("Root", root, &[("Base", base)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    let parsed =
        syntax_cfg::parse("Root.cfg", "CONSTANTS\n  X = 1\n  F = [Base] 10\nINIT G\n").unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    // Bare substituting INSTANCE wraps F in Root, but with no Root override it falls back
    // to Base's written override.
    assert_eq!(
        proc.resolve(&scopes, "Root", "F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("Base".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(10)),
        })
    );
    // Named instance `I!F` steps into Base and sees Base's scoped override too.
    assert_eq!(
        proc.resolve(&scopes, "Root", "I!F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("Base".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(10)),
        })
    );
}

#[test]
fn named_instance_ignores_root_unscoped_override_and_inherited_local_instance() {
    let base = "---- MODULE Base ----\nF == 1\n====\n";
    let other = "---- MODULE Other ----\nF == 2\n====\n";
    let mid = "---- MODULE Mid ----\nLOCAL I == INSTANCE Other\nM == I!F\n====\n";
    let root =
        "---- MODULE Root ----\nEXTENDS Base, Mid\nI == INSTANCE Base\nG == {F, I!F}\n====\n";
    let (user, sany) = load(
        "Root",
        root,
        &[("Base", base), ("Other", other), ("Mid", mid)],
    );
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    // Unscoped `F = 99` overrides Root's F (from Base), NOT I!F.
    // Scoped `F = [Other] 7` would only hit if Mid's LOCAL I masked Root's I.
    let parsed =
        syntax_cfg::parse("Root.cfg", "CONSTANTS\n  F = 99\n  F = [Other] 7\nINIT G\n").unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    assert!(matches!(
        proc.resolve(&scopes, "Root", "F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: None,
            kind: OverrideKind::Value(Value::Int(99)),
            ..
        })
    ));
    assert_eq!(
        proc.resolve(&scopes, "Root", "I!F"),
        ResolvedOverride::SpecBody
    );
}

#[test]
fn chained_bare_instance_sees_intermediate_wrapper_override() {
    let a = "---- MODULE A ----\nCONSTANT C\nF == C\n====\n";
    let b = "---- MODULE B ----\nCONSTANT D\nINSTANCE A WITH C <- D\n====\n";
    let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE B WITH D <- X\nG == F\n====\n";
    let (user, sany) = load("Root", root, &[("A", a), ("B", b)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    // Root wraps B which wraps A; override on B's intermediate wrapper must beat A's body.
    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  X = 1\n  F = [A] 10\n  F = [B] 20\nINIT G\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    assert_eq!(
        proc.resolve(&scopes, "Root", "F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("B".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(20)),
        })
    );
}

#[test]
fn diamond_override_picks_unique_dominator_regardless_of_entry_order() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nEXTENDS A\n====\n";
    let c = "---- MODULE C ----\nEXTENDS A\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS B, C\nG == F\n====\n";
    let (user, sany) = load("Root", root, &[("A", a), ("B", b), ("C", c)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    // B and C are incomparable, but Root dominates both -> Root's override uniquely wins.
    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  F = [B] 10\n  F = [C] 20\n  F = [Root] 30\nINIT G\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    assert_eq!(
        proc.resolve(&scopes, "Root", "F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("Root".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(30)),
        })
    );
}

#[test]
fn bare_instance_imports_named_instance_for_override_resolution() {
    let base = "---- MODULE Base ----\nF == 1\n====\n";
    let mid = "---- MODULE Mid ----\nI == INSTANCE Base\n====\n";
    let root = "---- MODULE Root ----\nINSTANCE Mid\nG == I!F\n====\n";
    let (user, sany) = load("Root", root, &[("Base", base), ("Mid", mid)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    let parsed = syntax_cfg::parse("Root.cfg", "CONSTANT F = [Base] 7\nINIT G\n").unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    assert_eq!(
        proc.resolve(&scopes, "Root", "I!F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("Base".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(7)),
        })
    );
}

#[test]
fn disjoint_named_instances_with_shared_prefix_resolve_each_member() {
    let base_a = "---- MODULE BaseA ----\nF == 1\n====\n";
    let base_b = "---- MODULE BaseB ----\nG == 2\n====\n";
    let mid_a = "---- MODULE MidA ----\nI == INSTANCE BaseA\n====\n";
    let mid_b = "---- MODULE MidB ----\nI == INSTANCE BaseB\n====\n";
    let root = "---- MODULE Root ----\nINSTANCE MidB\nINSTANCE MidA\nH == {I!F, I!G}\n====\n";
    let (user, sany) = load(
        "Root",
        root,
        &[
            ("BaseA", base_a),
            ("BaseB", base_b),
            ("MidA", mid_a),
            ("MidB", mid_b),
        ],
    );
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  F = [BaseA] 11\n  G = [BaseB] 22\nINIT H\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    assert_eq!(
        proc.resolve(&scopes, "Root", "I!F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("BaseA".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(11)),
        })
    );
    assert_eq!(
        proc.resolve(&scopes, "Root", "I!G"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("BaseB".into()),
            name: "G".into(),
            kind: OverrideKind::Value(Value::Int(22)),
        })
    );
}

#[test]
fn let_local_and_constant_declarations_do_not_mask_caller_named_instance() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nF == 2\n====\n";
    let has_const = "---- MODULE HasConst ----\nCONSTANT F\nG == F\n====\n";
    let mid = "---- MODULE Mid ----\nCONSTANT C\nHelper == LET I == INSTANCE A IN I!F\nI == INSTANCE HasConst WITH F <- C\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS Mid\nI == INSTANCE B\nH == {Helper, I!F}\n====\n";
    let (user, sany) = load(
        "Root",
        root,
        &[("A", a), ("B", b), ("HasConst", has_const), ("Mid", mid)],
    );
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  C = 0\n  F = [A] 10\n  F = [B] 20\nINIT H\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    // Neither Mid's LET-local `I == INSTANCE A` nor Mid's `I == INSTANCE HasConst`
    // (which only declares CONSTANT F) masks Root's `I == INSTANCE B`.
    assert_eq!(
        proc.resolve(&scopes, "Root", "I!F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("B".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(20)),
        })
    );
}

#[test]
fn local_collision_in_extended_module_blocks_later_duplicate_export() {
    let a = "---- MODULE A ----\nF == 1\n====\n";
    let b = "---- MODULE B ----\nF == 2\n====\n";
    let c = "---- MODULE C ----\nF == 3\n====\n";
    let mid = "---- MODULE Mid ----\nLOCAL I == INSTANCE A\nI == INSTANCE B\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS Mid\nI == INSTANCE C\nH == I!F\n====\n";
    let (user, sany) = load("Root", root, &[("A", a), ("B", b), ("C", c), ("Mid", mid)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    let parsed = syntax_cfg::parse(
        "Root.cfg",
        "CONSTANTS\n  F = [A] 10\n  F = [B] 20\n  F = [C] 30\nINIT H\n",
    )
    .unwrap();
    let cfg = from_config(parsed).unwrap();
    let proc = SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values).unwrap();

    // In Mid, `LOCAL I == INSTANCE A` binds `I!F` first (locally), discarding B's `I!F`,
    // so neither leaks into Root; Root's own `I == INSTANCE C` governs `I!F`.
    assert_eq!(
        proc.resolve(&scopes, "Root", "I!F"),
        ResolvedOverride::Cfg(OverrideEntry {
            module: Some("C".into()),
            name: "F".into(),
            kind: OverrideKind::Value(Value::Int(30)),
        })
    );
}
