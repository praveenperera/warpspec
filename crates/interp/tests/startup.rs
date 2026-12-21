//! Startup and reference results checked against TLC 2026.11.28

use std::fmt::Write;
use std::fs;
use warpspec_interp::{Limits, Options, Report, Stop, Verdict, check};

fn model(body: &str, z: &str, binding: &str) -> Result<Report, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_startup_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("M.tla");
    let cfg = dir.join("M.cfg");
    fs::write(
        &spec,
        format!("---- MODULE M ----\n{body}\nNext == UNCHANGED x\n====\n"),
    )
    .unwrap();
    fs::write(
        dir.join("Z.tla"),
        format!("---- MODULE Z ----\n{z}\n====\n"),
    )
    .unwrap();
    fs::write(
        &cfg,
        format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {binding}\n"),
    )
    .unwrap();
    let result = check(&spec, &cfg, &Options::default(), Limits::default());
    fs::remove_dir_all(dir).unwrap();
    result
}

fn passed(body: &str, z: &str, binding: &str) -> Report {
    let r = model(body, z, binding).unwrap_or_else(|e| panic!("{binding}: {e:?}"));
    assert_eq!(r.verdict, Verdict::Passed, "{binding}");
    assert_eq!(
        (r.stats.distinct, r.stats.generated, r.stats.depth),
        (1, 2, 1)
    );
    assert!(r.trace.is_none());
    r
}

fn violated(r: Report, x: i64) {
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!((r.stats.distinct, r.stats.generated), (1, 1));
    let trace = r.trace.unwrap();
    let states = trace.json["trace"].as_array().unwrap();
    assert_eq!(states.len(), 1);
    assert_eq!(states[0]["vars"]["x"], x);
}

#[test]
fn a_scoped_symbol_uses_the_final_body_binding() {
    let body =
        "EXTENDS Naturals, Z\nVARIABLE x\nLeft(a,b) == a\nInit == x = Add(1,2)\nInv == x = 1";
    let z = "EXTENDS Naturals\nAdd(a,b) == a + b";
    passed(body, z, "+ <- [Z] Left");
    violated(model(body, z, "+ <- [Z] *").unwrap(), 2);
    // Java installs addition after the scoped value
    violated(model(body, z, "+ = [Z] 1").unwrap(), 3);
    // TLC applies the unary Java method to both arguments and exits 75 with the method
    // handle's error instead of falling back to addition
    let wrong_arity = model(
        "EXTENDS Sequences, Z\nVARIABLE x\nInit == x = Add(1,2)\nInv == x = 3",
        z,
        "+ <- [Z] Len",
    )
    .unwrap();
    let Verdict::InitError { message, .. } = &wrong_arity.verdict else {
        panic!("{:?}", wrong_arity.verdict)
    };
    assert_eq!(
        &**message,
        "Attempted to apply the operator overridden by the Java method\n\
         public static tlc2.value.impl.IntValue tlc2.module.Sequences.Len(tlc2.value.impl.Value),\n\
         but it produced the following error:\narray is not of length 1"
    );
    assert_eq!(
        (wrong_arity.stats.distinct, wrong_arity.stats.generated),
        (0, 0)
    );
    passed(
        "EXTENDS Integers, Z\nVARIABLE x\nIdentity(a) == a\nInit == x = Opp(1)\nInv == x = 1",
        "EXTENDS Integers\nOpp(a) == -a",
        "-. <- [Z] Identity",
    );
    let r = passed(
        "EXTENDS Z, TLC\nVARIABLE x\nInit == x = (PrintT(\"arg\") ++ 2)\nInv == x = 1",
        "a ++ b == b",
        "++ = [Z] 1",
    );
    assert!(r.prints.is_empty());
}

#[test]
fn a_renamed_local_keeps_its_scoped_value_in_copies_and_at_startup() {
    let r = passed(
        "EXTENDS Z\nVARIABLE x\nFoo == 99\nInit == x = Out\nInv == x = 2",
        "EXTENDS TLC\nLOCAL Foo == IF PrintT(\"unused\") THEN 1 ELSE 0\nOut == Foo",
        "Foo = [Z] 2",
    );
    assert!(r.prints.is_empty());
    passed(
        "EXTENDS Z\nVARIABLE x\nFoo == 99\nI == INSTANCE Z\nInit == x = I!Out\nInv == x = 2",
        "LOCAL Foo == 1\nOut == Foo",
        "Foo = [Z] 2",
    );
}

#[test]
fn equal_bodies_have_separate_startup_effects() {
    let r = passed(
        "EXTENDS TLC, Z\nVARIABLE x\nFoo == PrintT(\"from_foo\")\nInit == x = Foo\nInv == x = 2",
        "EXTENDS TLC\nLOCAL Foo == PrintT(\"from_foo\")",
        "Foo = 2",
    );
    assert_eq!(r.prints, [vec!["\"from_foo\""]]);
}

#[test]
fn a_scoped_value_cannot_lower_the_sany_level_of_an_invariant() {
    let result = model(
        "EXTENDS Z\nInit == x = 0\nInv == Helper /\\ x = 0",
        "VARIABLE x\nHelper == x' = x",
        "Helper = [Z] TRUE",
    );
    // TLC exits 76 before checking any state
    assert!(
        matches!(&result, Err(Stop::InvariantLevel {name, ..}) if name == "Inv"),
        "{result:?}"
    );
}

#[test]
fn a_scoped_invariant_checks_its_written_body_only_on_reachable_states() {
    for binding in ["Inv <- [M] TrueDef", "Inv = [M] TRUE"] {
        let body = "VARIABLE x\nTrueDef == TRUE\nInv == FALSE\nInit == x";
        violated(model(&format!("{body} = 0"), "", binding).unwrap(), 0);
        let r = model(&format!("{body} \\in {{}}"), "", binding).unwrap();
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            (0, 0, 0)
        );
        assert!(r.trace.is_none());
    }
}

#[test]
fn conflicting_folds_of_a_written_constant_stop_before_search() {
    for (body, z, binding) in [
        (
            "EXTENDS Naturals, Z\nVARIABLE x\nSmall == 0..1\nAlias == 99\nInit == x = 0\nInv == Alias = 0..9 /\\ Large = 0..1",
            "EXTENDS Naturals\nLarge == 0..9",
            "Large <- [Z] Small",
        ),
        (
            "EXTENDS Z\nVARIABLE x\nAlias == 99\nInit == x = 0\nInv == Alias /\\ ~Large",
            "Large == TRUE",
            "Large = [Z] FALSE",
        ),
    ] {
        // TLC folds Large onto its declaration and exits 151
        let result = model(body, z, &format!("Alias <- Large\nCONSTANT {binding}"));
        assert!(matches!(result, Err(Stop::Unsupported(_))), "{result:?}");
    }
}

#[test]
fn an_operator_table_uses_the_first_row_even_with_binary_search() {
    let mut rows = String::new();
    for i in 0..40 {
        writeln!(rows, "F({i}) = {i}").unwrap();
    }
    rows.push_str("F(16) = 999");
    passed(
        "VARIABLE x\nCONSTANT F(_)\nInit == x = F(16)\nInv == x = 16",
        "",
        &rows,
    );
}
