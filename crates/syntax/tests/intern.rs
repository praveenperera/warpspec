//! The order TLC interns a spec's names in (`tlc_interned_names`), which is the order it sorts
//! strings in, as `PrintT` of a set of strings shows: a probe of every name a spec interns,
//! operator symbols and the standard modules' tokens included, gave this order exactly

use std::path::PathBuf;

use warpspec_syntax::{Library, tlc_interned_names};

/// Writes `files` (module name, body) into a fresh directory and returns the root's path
fn spec(case: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("warpspec-intern-{case}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (name, body) in files {
        std::fs::write(
            dir.join(format!("{name}.tla")),
            format!("---- MODULE {name} ----\n{body}\n====\n"),
        )
        .unwrap();
    }
    dir.join(format!("{}.tla", files[0].0))
}

/// Where `name` is first interned
fn rank(names: &[String], name: &str) -> usize {
    names
        .iter()
        .position(|n| n == name)
        .unwrap_or_else(|| panic!("{name} is never interned: {names:?}"))
}

#[test]
fn tokens_in_parse_order_then_strings_in_analysis_order() {
    let root = spec(
        "order",
        &[
            ("Root", "EXTENDS Parent\nrootName == \"rootString\""),
            ("Parent", "EXTENDS Leaf\nparentName == \"parentString\""),
            ("Leaf", "leafName == \"leafString\"\n(* commentName *)"),
        ],
    );
    let names = tlc_interned_names(&root, &Library::new(Vec::new())).unwrap();
    let at = |n: &str| rank(&names, n);
    // SANY's built-ins come before any spec
    assert_eq!(names[0], "STRING");
    assert!(at("UNCHANGED") < at("Root"));
    // identifiers and keywords as each file is parsed, which SANY does in the order it finds
    // them: the root, then the modules it extends, Parent and then `_TLCTrace`, which TLC adds
    // as the root's last extension, and only then Leaf, which Parent extends
    assert!(at("Root") < at("rootName"));
    assert!(at("rootName") < at("parentName"));
    assert!(at("parentName") < at("_TLCTraceSerialize"));
    assert!(at("_TLCTraceSerialize") < at("leafName"));
    // the semantic pass names LAMBDA before any string value, and creates the string values
    // as it analyzes the files, dependencies first and the root last
    assert!(at("leafName") < at("LAMBDA"));
    assert!(at("LAMBDA") < at("leafString"));
    assert!(at("leafString") < at("parentString"));
    assert!(at("parentString") < at("rootString"));
    // a comment's words are never read
    assert!(!names.iter().any(|n| n == "commentName"));
    // SANY's built-in operators come before its parser's operator symbols, which come in its
    // table's order, "-" before "+", and before any spec
    assert!(at("TRUE") < at("="));
    assert!(at("\\in") < at("["));
    assert!(at("-") < at("+"));
    assert!(at("\\propto") < at("\\cup"));
    // the parser interns `@` as it is built, after its table and before any spec's token
    assert!(at("\\cup") < at("@"));
    assert!(at("@") < at("Root"));
    // every token of a file is read alike: numbers, punctuation and a module's closing line,
    // but the begin line's `MODULE` only as part of its token
    let nums = spec("tokens", &[("Tokens", "a == <<1, 2>>\nb == 0")]);
    let names = tlc_interned_names(&nums, &Library::new(Vec::new())).unwrap();
    let at = |n: &str| rank(&names, n);
    assert!(at("Tokens") < at("a"));
    assert!(at("a") < at("<<"));
    assert!(at("<<") < at("1"));
    assert!(at("1") < at(">>"));
    assert!(at("b") < at("0"));
    assert!(at("0") < at("===="));
    assert!(!names.iter().any(|n| n == "MODULE"));
    // a string value that is also an identifier keeps the identifier's place
    let both = spec("both", &[("Both", "x == \"late\"\nlate == 0")]);
    let names = tlc_interned_names(&both, &Library::new(Vec::new())).unwrap();
    assert!(rank(&names, "late") < rank(&names, "LAMBDA"));
}
