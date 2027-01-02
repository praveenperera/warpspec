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
}

#[test]
fn modified_standard_module_is_refused() {
    let file = checked_file("Naturals", "---- MODULE Naturals ----\nExtra == 1\n====\n");
    assert!(matches!(Loaded::of(&file, |_| false), Loaded::Ignored(_)));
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
fn proof_module_symbols_and_identifiers_are_refused_apart() {
    let why = |def: &str| {
        let file = checked_file("TLAPS", &format!("---- MODULE TLAPS ----\n{def}\n====\n"));
        match Loaded::of(&file, crate::overrides::JavaOverride::is_catalog_name) {
            Loaded::Ignored(ignored) => ignored.why,
            _ => panic!("{def} is refused"),
        }
    };
    assert!(matches!(why("a + b == 0"), Why::Symbol(_)));
    assert!(matches!(why("Range(s) == s"), Why::Shadows(_)));
}

#[test]
fn modified_java_bundled_in_allows_pure_tla_and_refuses_java_or_dependency() {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-sema-shadow-bundled-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::create_dir_all(&dir);
    let lib =
        warpspec_modules::all().fold(Library::default(), |lib, (n, src)| lib.with_module(n, src));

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

    // a Bitwise defining only an infix TLC has no method for is read as written, and one
    // defining the method `And` is refused
    for (name, body, want) in [
        ("infix", "a & b == 42", None),
        (
            "method",
            "And(a, b, n, m) == 42",
            Some(("Bitwise", "Bitwise")),
        ),
    ] {
        let bit_dir = dir.join(name);
        let _ = std::fs::create_dir_all(&bit_dir);
        std::fs::write(
            bit_dir.join("Bitwise.tla"),
            format!("---- MODULE Bitwise ----\n{body}\n====\n"),
        )
        .unwrap();
        let user = bit_dir.join("BitUser.tla");
        std::fs::write(
            &user,
            "---- MODULE BitUser ----\nEXTENDS Bitwise\nOk == TRUE\n====\n",
        )
        .unwrap();
        let checked = check_file(&user, &lib);
        assert!(checked.accepted(), "{:?}", checked.errors());
        assert_eq!(
            modified_java_bundled_in(checked.sources(), warpspec_modules::source, |_, _| false),
            want,
            "{name}"
        );
    }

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
fn a_local_tlc_trace_is_judged_by_the_text_that_was_loaded() {
    let builtin = warpspec_syntax::standard_source(TLC_TRACE_MODULE).unwrap();
    // `checked_file` removes the file, so only the loaded text can answer
    let same = checked_file(TLC_TRACE_MODULE, &format!("\\* a comment\n{builtin}"));
    assert_eq!(shadowed_tlc_trace(std::slice::from_ref(&same)), None);
    let other = checked_file(
        TLC_TRACE_MODULE,
        "---- MODULE _TLCTrace ----\nExtra == 1\n====\n",
    );
    assert!(!other.path.as_ref().unwrap().exists());
    assert_eq!(
        shadowed_tlc_trace(std::slice::from_ref(&other)),
        other.path.as_deref()
    );
    // the built-in module has no file to shadow it
    let user = checked_file("User", "---- MODULE User ----\nEXTENDS _TLCTrace\n====\n");
    assert_eq!(shadowed_tlc_trace(&[user]), None);
}

#[test]
fn may_be_java_method_distinguishes_overrides_from_pure_ops() {
    // non-bundled modules never have bundled Java overrides
    assert!(!may_be_java_method("UserModule", "Op"));
    // direct Java methods in listed bundled modules return true
    assert!(may_be_java_method("BagsExt", "FoldBag"));
    assert!(may_be_java_method("Bitwise", "And"));
    // pure-TLA+ operators and wrapper-only symbols in listed bundled modules return false
    assert!(!may_be_java_method("Bitwise", "Op"));
    assert!(!may_be_java_method("Bitwise", "&"));
    assert!(!may_be_java_method("SequencesExt", "Last"));
    // unlisted bundled modules conservatively return true for any operator
    assert!(may_be_java_method("CommunityModules", "Anything"));
}
