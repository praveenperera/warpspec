use serde_json::json;

use crate::harness::AUTO_COLD;
use crate::support::{Tlc, assert_report, check, modes, write_module, write_spec};

fn verify(imports: &str, invariant: &str, files: &[(&str, &str)], expected: Tlc) {
    let spec = format!(
        "---- MODULE M ----\n{imports}\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0 /\\ {invariant}\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in files {
        write_module(dir.path(), name, text);
    }
    let (tla, conf) = write_spec(dir.path(), "M", &spec, cfg);
    for backend in ["interp", AUTO_COLD, "rustc"] {
        let (code, report) = check(&tla, &conf, backend, &[]);
        assert_report(&format!("{spec} on {backend}"), code, report, &expected);
    }
    for flags in modes(dir.path(), "M") {
        let (code, report) = check(&tla, &conf, "jit", &flags);
        assert_report(&format!("{spec} on jit {flags:?}"), code, report, &expected);
    }
}

#[test]
fn bag_counts_follow_tlc() {
    let bags = "EXTENDS Integers, Bags";
    verify(
        bags,
        r"BagIn(1, [a \in {1} |-> 0])",
        &[],
        Tlc::Violated("Inv", &[json!({"x": 0})]),
    );
    for invariant in [
        r#"BagIn(1, [a \in {1} |-> "a"])"#,
        r#"CopiesIn(1, [a \in {1} |-> "a"]) = "a""#,
        r#"CopiesIn(x + 2, <<1, "a">>) = "a""#,
        r"BagCardinality([a \in {1} |-> 0]) = 0",
        r"([a \in {1} |-> 0] (+) [a \in {1} |-> 1]) = [a \in {1} |-> 1]",
        r"BagCardinality(<<1, x - 1>>) = 0",
        r"(<<1>> (+) <<x>>) = <<1>>",
        r#"BagCardinality(<<"a">>) = 0"#,
        r#"DOMAIN (<<1>> (+) <<"a">>) = {1}"#,
    ] {
        verify(bags, invariant, &[], Tlc::Evaluation);
    }
    verify(
        bags,
        r#"~BagIn(1, <<-1>>) /\ CopiesIn(1, <<-1>>) = -1
        /\ ~BagIn(2, <<"a">>) /\ CopiesIn(2, <<"a">>) = 0
        /\ BagIn(x + 1, <<1, "a">>) /\ BagCardinality(<<1>> (+) <<2>>) = 3"#,
        &[],
        Tlc::Passed((1, 2, 1)),
    );
}

#[test]
fn nested_modules_keep_their_definitions() {
    for (module, definition, call) in [
        ("Bags", "IsABag(B) == FALSE", "~IsABag([a |-> 1])"),
        (
            "Functions",
            "IsInjective(f) == FALSE",
            "~IsInjective(<<1>>)",
        ),
        (
            "Randomization",
            "RandomSubset(n, S) == {}",
            "RandomSubset(1, {1}) = {}",
        ),
        ("Bags", "BagIn(e, B) == TRUE", "BagIn(1, <<0>>)"),
    ] {
        let nested = format!(
            "EXTENDS Integers\n---- MODULE {module} ----\n{definition}\n====\nINSTANCE {module}"
        );
        verify(&nested, call, &[], Tlc::Passed((1, 2, 1)));
    }
    verify(
        "EXTENDS Integers\n---- MODULE Bags ----\nIsABag(B) == FALSE\n====\nB == INSTANCE Bags",
        "~B!IsABag(<<1>>)",
        &[],
        Tlc::Passed((1, 2, 1)),
    );
}

#[test]
fn bare_instances_keep_their_java_owner() {
    verify(
        "EXTENDS Integers\nINSTANCE Bags",
        "~IsABag([a |-> 1])",
        &[("Bags", "IsABag(B) == FALSE")],
        Tlc::Violated("Inv", &[json!({"x": 0})]),
    );
    verify(
        "EXTENDS Integers\nINSTANCE Bitwise",
        r"shiftR(8, 1) = 4 /\ Not(-1) = 0",
        &[],
        Tlc::Passed((1, 2, 1)),
    );
}

#[test]
fn local_bitwise_infix_is_not_a_java_override() {
    let dir = tempfile::tempdir().unwrap();
    write_module(dir.path(), "Bitwise", "a & b == 42");
    let spec = "---- MODULE M ----\nEXTENDS Integers\nINSTANCE Bitwise\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0 /\\ (1 & 2) = 42\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (tla, conf) = write_spec(dir.path(), "M", spec, cfg);
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let (code, report) = check(&tla, &conf, backend, &[]);
        let expected = if backend == "interp" {
            Tlc::Refused
        } else {
            Tlc::Passed((1, 2, 1))
        };
        assert_report(backend, code, report, &expected);
    }
}

#[test]
fn replay_preserves_bag_module_errors() {
    let dir = tempfile::tempdir().unwrap();
    let spec = r"---- MODULE M ----
EXTENDS Integers, Bags
VARIABLE x
Init == x = 0
Next == x' = 1 \/ (x' = 2 /\ BagCardinality([a \in {1} |-> 0]) = 0)
Inv == x = 0 \/ (<<1>>[2] = 0)
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (tla, conf) = write_spec(dir.path(), "M", spec, cfg);
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let (code, report) = check(&tla, &conf, backend, &[]);
        let trace = [json!({"x": 0}), json!({"x": 1})];
        assert_report(backend, code, report, &Tlc::InvReplay(255, &trace, (2, 0)));
    }
}

#[test]
fn subbags_and_interleaved_bag_counts_match_tlc() {
    verify(
        "EXTENDS Integers, Bags, FiniteSets",
        r#"Cardinality(SubBag([a \in {"S"} |-> 2])) = 3
        /\ ([a \in {1,3} |-> 1] (+) [a \in {2,3} |-> 2]) = <<1,2,3>>"#,
        &[],
        Tlc::Passed((1, 2, 1)),
    );
}

#[test]
fn bag_cup_compares_from_the_right_key() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCONSTANT m1 = m1\nCONSTANT m2 = m2\nCHECK_DEADLOCK FALSE\n";
    let trace = [json!({"x": 0})];
    for (expr, want) in [
        (
            r"IsABag((m1 :> 1) (+) ([n \in Nat |-> n] :> 1))",
            Tlc::Successor(75, "next_evaluation", &trace),
        ),
        (
            r"IsABag(([n \in Nat |-> n] :> 1) (+) (m1 :> 1))",
            Tlc::Passed((2, 3, 2)),
        ),
        (
            r"(([i \in 1..0 |-> i] :> 1) (+) ([a |-> 1] :> 1))[[a |-> 1]] = 1",
            Tlc::Refused,
        ),
        // TLC fails when lookup normalizes these keys. A sorted graph would
        // answer the lookup without ever comparing the function to a model value
        (
            r"(([n \in Nat |-> n] :> 1) (+) ((m1 :> 1) @@ (m2 :> 1)))[m2] = 1",
            Tlc::Refused,
        ),
    ] {
        let spec = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Bags\nCONSTANT m1, m2\nVARIABLE x\nInit == x = 0\nNext == x' = 1 /\\ {expr}\n====\n"
        );
        let (tla, conf) = write_spec(dir.path(), "M", &spec, cfg);
        for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
            let (code, v) = check(&tla, &conf, backend, &[]);
            // compiled checks decline infinite domains and ambiguous empty functions
            let expected = if matches!(backend, "jit" | "rustc") {
                &Tlc::Refused
            } else {
                &want
            };
            assert_report(&format!("{expr} on {backend}"), code, v, expected);
        }
    }
}
