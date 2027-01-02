use super::*;
use std::sync::atomic::{AtomicUsize, Ordering};
use warpspec_syntax::{Library, check_file, lower};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn check_modules(
    root_name: &str,
    root_src: &str,
    extra: &[(&'static str, &'static str)],
) -> warpspec_syntax::Checked {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-sema-scopes-{}-{}",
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
    assert!(checked.accepted(), "{:?}", checked.errors());
    checked
}

/// The definitions of the modules TLC's startup reaches, in its order
fn startup(root_name: &str, root_src: &str, extra: &[(&'static str, &'static str)]) -> Vec<String> {
    let checked = check_modules(root_name, root_src, extra);
    let spec = checked.spec().expect("SANY accepted the spec");
    let order = StartupOrder::of(spec.modules());
    let mut reached: Vec<_> = spec
        .modules()
        .flat_map(|m| m.definitions())
        .filter_map(|d| {
            let module = d.defined_in().expect("a module defines it").name();
            Some((order.turn(d.key())?, format!("{module}:{}", d.name())))
        })
        .collect();
    reached.sort();
    reached.dedup();
    reached.into_iter().map(|(_, name)| name).collect()
}

fn load_modules(
    root_name: &str,
    root_src: &str,
    extra: &[(&'static str, &'static str)],
) -> HashMap<String, Result<Module, String>> {
    let checked = check_modules(root_name, root_src, extra);
    let mut out = HashMap::new();
    for f in checked.sources() {
        if !crate::shadow::is_standard_module(&f.name) {
            let m = lower::lower(&f.module).map_err(|e| e.to_string());
            out.insert(f.name.to_string(), m);
        }
    }
    out
}

#[test]
fn resolves_local_and_bare_instance_declarations() {
    let base = "---- MODULE Base ----\nCONSTANT C\nF == C\nLOCAL H == 1\n====\n";
    let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nG == F\n====\n";
    let user = load_modules("Root", root, &[("Base", base)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    // Bare INSTANCE of Base with CONSTANT C wraps F into a new Copied declaration in Root.
    let root_f = scopes.node("Root", "F").unwrap();
    let base_f = scopes.node("Base", "F").unwrap();
    assert_eq!(
        root_f.at,
        Node::Copied {
            by: "Root".into(),
            from: "Base".into()
        }
    );
    assert_eq!(base_f.at, Node::Written("Base".into()));

    // LOCAL H is visible in Base but hidden from Root.
    assert!(scopes.resolve_symbol("Base", "H").is_some());
    assert!(scopes.resolve_symbol("Root", "H").is_none());
}

#[test]
fn non_substituting_bare_instance_shares_written_decl_id() {
    let base = "---- MODULE Base ----\nF == 1\n====\n";
    let root = "---- MODULE Root ----\nINSTANCE Base\nG == F\n====\n";
    let user = load_modules("Root", root, &[("Base", base)]);
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    assert_eq!(scopes.node("Root", "F"), scopes.node("Base", "F"));
    assert_eq!(scopes.body("Root", "F"), scopes.body("Base", "F"));
}

#[test]
fn let_instance_cfg_overrides_resolves_inherited_scopes() {
    let origin = "---- MODULE Origin ----\nFoo == 1\n====\n";
    let helper = "---- MODULE Helper ----\nEXTENDS Origin\nCheck == Foo\n====\n";
    let other = "---- MODULE Other ----\nBar == 2\n====\n";
    let root = "---- MODULE Root ----\nBar == 9\nInv == LET H == INSTANCE Helper IN H!Foo\n====\n";
    let user = load_modules(
        "Root",
        root,
        &[("Origin", origin), ("Helper", helper), ("Other", other)],
    );
    let std = HashMap::new();
    let scopes = Scopes::new(&user, &std, "Root");

    let resolved = scopes.let_instance_cfg_overrides([(Some("Helper"), "Foo"), (None, "Bar")]);
    assert!(resolved.contains(&(Some("Origin".into()), "Foo".into())));
    assert!(resolved.contains(&(Some("Helper".into()), "Foo".into())));
    assert!(resolved.contains(&(Some("Root".into()), "Bar".into())));
    assert!(!resolved.contains(&(Some("Other".into()), "Bar".into())));
    assert!(!resolved.contains(&(None, "Bar".into())));
}

#[test]
fn parameters_and_startup_follow_direct_extends() {
    let e = "---- MODULE E ----\nVARIABLE y\nZE == TRUE \\/ TRUE\n====\n";
    let n = "---- MODULE N ----\nEXTENDS E\nZN == TRUE \\/ TRUE\nAN == ZN /\\ y' = y\n====\n";
    let ext = "---- MODULE Ext ----\nVARIABLE x\nI == INSTANCE N WITH y <- x\n====\n";
    let user = load_modules("Ext", ext, &[("E", e), ("N", n)]);
    assert!(parameterized(&user, "E"));
    assert!(parameterized(&user, "N"));
    assert_eq!(
        startup("Ext", ext, &[("E", e), ("N", n)]),
        ["E:ZE", "Ext:I!ZE", "Ext:I!AN", "Ext:I!ZN"]
    );

    let e3 = "---- MODULE E3 ----\nZE == TRUE \\/ TRUE\n====\n";
    let n3 = "---- MODULE N3 ----\nEXTENDS E3\nZN == TRUE \\/ TRUE\n====\n";
    let ext3 = "---- MODULE Ext3 ----\nVARIABLE x\nI == INSTANCE N3\n====\n";
    let user3 = load_modules("Ext3", ext3, &[("E3", e3), ("N3", n3)]);
    assert!(!parameterized(&user3, "E3"));
    assert!(!parameterized(&user3, "N3"));
    assert_eq!(
        startup("Ext3", ext3, &[("E3", e3), ("N3", n3)]),
        ["E3:ZE", "N3:ZN", "Ext3:I!ZE", "Ext3:I!ZN"]
    );
}

#[test]
fn parameters_and_startup_follow_transitive_extends_for_constants_and_variables() {
    let base_c = "---- MODULE BaseC ----\nCONSTANT C\nFC == C\n====\n";
    let mid_c = "---- MODULE MidC ----\nEXTENDS BaseC\nMC == FC\n====\n";
    let leaf_c = "---- MODULE LeafC ----\nEXTENDS MidC\nLC == MC\n====\n";
    let root_c = "---- MODULE RootC ----\nCONSTANT K\nI == INSTANCE LeafC WITH C <- K\n====\n";
    let user_c = load_modules(
        "RootC",
        root_c,
        &[("BaseC", base_c), ("MidC", mid_c), ("LeafC", leaf_c)],
    );
    assert!(parameterized(&user_c, "BaseC"));
    assert!(parameterized(&user_c, "MidC"));
    assert!(parameterized(&user_c, "LeafC"));
    assert_eq!(
        startup(
            "RootC",
            root_c,
            &[("BaseC", base_c), ("MidC", mid_c), ("LeafC", leaf_c)]
        ),
        [
            "BaseC:FC",
            "MidC:MC",
            "RootC:I!MC",
            "RootC:I!FC",
            "RootC:I!LC"
        ]
    );

    let base_v = "---- MODULE BaseV ----\nVARIABLE v\nFV == v\n====\n";
    let mid_v = "---- MODULE MidV ----\nEXTENDS BaseV\nMV == FV\n====\n";
    let leaf_v = "---- MODULE LeafV ----\nEXTENDS MidV\nLV == MV\n====\n";
    let root_v = "---- MODULE RootV ----\nVARIABLE x\nI == INSTANCE LeafV WITH v <- x\n====\n";
    let user_v = load_modules(
        "RootV",
        root_v,
        &[("BaseV", base_v), ("MidV", mid_v), ("LeafV", leaf_v)],
    );
    assert!(parameterized(&user_v, "BaseV"));
    assert!(parameterized(&user_v, "MidV"));
    assert!(parameterized(&user_v, "LeafV"));
    assert_eq!(
        startup(
            "RootV",
            root_v,
            &[("BaseV", base_v), ("MidV", mid_v), ("LeafV", leaf_v)]
        ),
        [
            "BaseV:FV",
            "MidV:MV",
            "RootV:I!MV",
            "RootV:I!FV",
            "RootV:I!LV"
        ]
    );
}

#[test]
fn a_bare_instance_shares_the_definitions_of_a_module_without_parameters_alone() {
    let pure = "---- MODULE Z ----\nLOCAL H == 1\nS == H\n====\n";
    let state = "---- MODULE Z ----\nVARIABLE x\nLOCAL H == 1\nS == H\n====\n";
    let root = "---- MODULE M ----\nVARIABLE x\nA == 1\nINSTANCE Z\nB == S\n====\n";
    assert_eq!(
        startup("M", root, &[("Z", pure)]),
        ["Z:H", "Z:S", "M:A", "M:B"]
    );
    assert_eq!(startup("M", root, &[("Z", state)]), ["M:A", "M:S", "M:B"]);
}
