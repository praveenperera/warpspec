use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_declined, forces_compiled};
use crate::harness::{AUTO_COLD, counts, repo};
use crate::support::{
    BACKENDS, Ends, Tlc, assert_report, check, every_run_ends, modes, write_module, write_spec,
};

/// The report of each run of module `M`, which checks `x = 0 /\ invariant`, with the run's
/// name and backend
fn runs(
    imports: &str,
    invariant: &str,
    files: &[(&str, &str)],
) -> Vec<(String, &'static str, Option<i32>, Value)> {
    let spec = format!(
        "---- MODULE M ----\n{imports}\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0 /\\ {invariant}\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in files {
        write_module(dir.path(), name, text);
    }
    let (tla, conf) = write_spec(dir.path(), "M", &spec, cfg);
    let mut runs = Vec::new();
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "rustc"]) {
        let (code, report) = check(&tla, &conf, backend, &[]);
        runs.push((format!("{spec} on {backend}"), backend, code, report));
    }
    for flags in modes(dir.path(), "M") {
        let (code, report) = check(&tla, &conf, "jit", &flags);
        runs.push((format!("{spec} on jit {flags:?}"), "jit", code, report));
    }
    runs
}

fn verify(imports: &str, invariant: &str, files: &[(&str, &str)], expected: Tlc) {
    for (at, _, code, report) in runs(imports, invariant, files) {
        assert_report(&at, code, report, &expected);
    }
}

#[test]
fn discarding_bag_to_set_still_forces_its_function() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCONSTANT m = m\n";
    let trace = [json!({"x": 0})];
    for bound in ["0", "<<1>>", r#""s""#, "m", r"{1}, j \in 0", "Nat"] {
        let spec = format!(
            r"---- MODULE ForceBag ----
EXTENDS Integers, Sequences, Bags
CONSTANT m
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = Head(<<1, BagToSet([i \in {bound} |-> 1])>>)) \/ UNCHANGED x
===="
        );
        let (tla, conf) = write_spec(dir.path(), "ForceBag", &spec, cfg);
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let at = format!("{bound} on {backend}");
            let (code, report) = check(&tla, &conf, backend, &[]);
            if bound == "Nat" && forces_compiled(backend) {
                assert_report(&at, code, report, &Tlc::Unsupported);
            } else {
                let want = Tlc::Successor(75, "next_evaluation", &trace);
                let v = assert_report(&at, code, report, &want);
                assert_eq!(counts(&v), (1, 1, 1), "{at}");
            }
        }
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
fn symmetric_bag_updates_match_tlc() {
    let dir = tempfile::tempdir().unwrap();
    let spec = crate::harness::repo().join("specs/regress/SymMapBag.tla");
    let cfg = spec.with_extension("cfg");
    let expected = Tlc::Passed((9, 38, 6));
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, report) = check(&spec, &cfg, backend, &[]);
        let report = assert_report(backend, code, report, &expected);
        assert_eq!(report["stats"]["init_generated"], 3);
        assert_eq!(report["stats"]["init"], 1);
    }
    for flags in modes(dir.path(), "SymMapBag").into_iter().skip(1) {
        let (code, report) = check(&spec, &cfg, "jit", &flags);
        assert_report(&format!("jit {flags:?}"), code, report, &expected);
    }
}

#[test]
fn bag_addition_preserves_evaluation_order_and_lazy_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let trace = [json!({"x": 0})];
    // a compiled search declines each model with an entry TLC may never build
    let lazy = Decline::Generation(
        r"a function entry that fails, which TLC may never build: The second argument of \div is 0.",
    );
    let division = Tlc::Successor(255, "next_evaluation", &trace);
    for (name, condition, expected, declined) in [
        // TLC evaluates the second argument before checking the first bag's counts
        (
            "BagOrder",
            r#"DOMAIN (<<x>> (+) (IF Assert(x /= 0, "right") THEN <<1>> ELSE EmptyBag)) = {}"#,
            Tlc::Successor(14, "assert", &trace),
            None,
        ),
        (
            "LazyBag",
            r"DOMAIN ([e \in SUBSET {1} |-> 1 \div x] (+) EmptyBag) = {}",
            division,
            Some(lazy),
        ),
        // TLC does not force the key to count copies, but comparing two keys raises exit 255
        (
            "BagKey",
            r"BagCardinality(([i \in SUBSET {1} |-> 1 \div x] :> 1)) = 1",
            Tlc::Passed((1, 2, 1)),
            Some(lazy),
        ),
        (
            "BagForce",
            r"LET K == [i \in SUBSET {1} |-> 1 \div x] IN BagCardinality((K :> 1) (+) (K :> 1)) = 2",
            division,
            Some(lazy),
        ),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Bags, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x /\\ {condition}\n====\n"
        );
        let (tla, conf) = write_spec(dir.path(), name, &spec, cfg);
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let (code, report) = check(&tla, &conf, backend, &["--tlc-ints".into()]);
            let at = format!("{name} on {backend}");
            match declined {
                Some(why) if forces_compiled(backend) => {
                    assert_declined(&at, code, &report, why);
                }
                Some(_) | None => {
                    assert_report(&at, code, report, &expected);
                }
            }
        }
    }
}

#[test]
fn bag_count_overflow_matches_tlc_in_both_integer_modes() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let trace = [json!({"x": 0})];
    let sum = r"[e \in {0} |-> 2147483647 - x] (+) SetToBag({0})";
    let total = "BagCardinality(<<2147483647 - x, 1>>)";
    enum Overflow {
        Addition,
        Cardinality,
        AdditionEntry,
        CardinalityEntry,
    }
    for (name, condition, site) in [
        (
            "BagSum",
            format!("CopiesIn(0, ({sum})) - 1 = 2147483647"),
            Overflow::Addition,
        ),
        (
            "BagTotal",
            format!("{total} - 1 = 2147483647"),
            Overflow::Cardinality,
        ),
        (
            "WrappedSum",
            format!(r"DOMAIN [k \in {{1}} |-> {sum}] = {{1}}"),
            Overflow::AdditionEntry,
        ),
        (
            "WrappedTotal",
            format!(r"DOMAIN [k \in {{1}} |-> {total}] = {{1}}"),
            Overflow::CardinalityEntry,
        ),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Bags\nVARIABLE x\nInit == x = 0\nNext == x' = x /\\ {condition}\n====\n"
        );
        let wide = spec.replace("2147483647", "9223372036854775807");
        for (source, flags, past_i64) in [
            (&spec, vec![], false),
            (&spec, vec!["--tlc-ints".into()], false),
            (&wide, vec![], true),
        ] {
            let (tla, conf) = write_spec(dir.path(), name, source, cfg);
            for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
                let at = format!("{name} on {backend} {flags:?}");
                let (code, report) = check(&tla, &conf, backend, &flags);
                let compiled = matches!(site, Overflow::Cardinality | Overflow::CardinalityEntry)
                    && !flags.is_empty();
                if past_i64 || forces_compiled(backend) && !compiled {
                    assert_eq!(code, Some(1), "{at}: {report}");
                    assert_eq!(report["result"], "stopped", "{at}: {report}");
                    assert_eq!(report["error"]["reason"], "unsupported", "{at}: {report}");
                    assert!(
                        report["stats"].is_null() && report["trace"].is_null(),
                        "{at}: {report}"
                    );
                    continue;
                }
                if flags.is_empty() {
                    assert_report(&at, code, report, &Tlc::Passed((1, 2, 1)));
                    continue;
                }
                let expected = match site {
                    Overflow::AdditionEntry | Overflow::CardinalityEntry => {
                        Tlc::Successor(75, "next_evaluation", &trace)
                    }
                    Overflow::Addition | Overflow::Cardinality => {
                        Tlc::Successor(255, "int_overflow", &trace)
                    }
                };
                let report = assert_report(&at, code, report, &expected);
                let counts = crate::harness::closing(&report);
                assert_eq!(counts["generated"], 1, "{at}: {report}");
                assert_eq!(counts["distinct"], 1, "{at}: {report}");
                assert_eq!(counts["depth"], 1, "{at}: {report}");
                assert_eq!(counts["queue"], 0, "{at}: {report}");
            }
        }
    }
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
    for (at, _, code, report) in runs(
        "EXTENDS Integers\nINSTANCE Bitwise",
        r"shiftR(8, 1) = 4 /\ Not(-1) = 0",
        &[],
    ) {
        assert_answer(&at, code, &report, &Answer::passed((1, 2, 1)));
    }
}

#[test]
fn local_bitwise_infix_is_not_a_java_override() {
    let dir = tempfile::tempdir().unwrap();
    write_module(dir.path(), "Bitwise", "a & b == 42");
    let spec = "---- MODULE M ----\nEXTENDS Integers\nINSTANCE Bitwise\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0 /\\ (1 & 2) = 42\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (tla, conf) = write_spec(dir.path(), "M", spec, cfg);
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, report) = check(&tla, &conf, backend, &[]);
        assert_report(backend, code, report, &Tlc::Passed((1, 2, 1)));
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
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, report) = check(&tla, &conf, backend, &[]);
        let trace = [json!({"x": "0"}), json!({"x": "1"})];
        let want = Answer::invariant_error(255, "Inv", (2, 2, 2), &trace);
        assert_answer(backend, code, &report, &want);
        let trace = [json!({"x": 0}), json!({"x": 1})];
        assert_report(backend, code, report, &Tlc::InvReplay(255, &trace, (2, 0)));
    }
}

#[test]
fn subbags_and_interleaved_bag_counts_match_tlc() {
    let imports = "EXTENDS Integers, Bags, FiniteSets";
    let sum = r"([a \in {1,3} |-> 1] (+) [a \in {2,3} |-> 2]) = <<1,2,3>>";
    verify(imports, sum, &[], Tlc::Passed((1, 2, 1)));

    // SubBag mixes an empty tuple and records when it builds the set of bags, and no proof
    // tells which of the two TLC asks
    let inv = format!(r#"Cardinality(SubBag([a \in {{"S"}} |-> 2])) = 3 /\ {sum}"#);
    for (at, backend, code, v) in runs(imports, &inv, &[]) {
        if forces_compiled(backend) {
            assert_declined(&at, code, &v, Decline::Receiver("check equality of"));
        } else {
            assert_answer(&at, code, &v, &Answer::passed((1, 2, 1)));
        }
    }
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
        // the right record rejects the empty interval function as a non-record
        (
            r"(([i \in 1..0 |-> i] :> 1) (+) ([a |-> 1] :> 1))[[a |-> 1]] = 1",
            Tlc::Successor(75, "next_evaluation", &trace),
        ),
        // TLC fails when lookup normalizes these keys. A sorted graph would
        // answer the lookup without ever comparing the function to a model value
        (
            r"(([n \in Nat |-> n] :> 1) (+) ((m1 :> 1) @@ (m2 :> 1)))[m2] = 1",
            Tlc::Successor(75, "next_evaluation", &trace),
        ),
    ] {
        let spec = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Bags\nCONSTANT m1, m2\nVARIABLE x\nInit == x = 0\nNext == x' = 1 /\\ {expr}\n====\n"
        );
        let (tla, conf) = write_spec(dir.path(), "M", &spec, cfg);
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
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

fn passes(spec: &Path, cfg: &Path, expected: (u64, u64, u64), extra: &[String]) {
    for backend in BACKENDS {
        let (code, report) = check(spec, cfg, backend, extra);
        let v = assert_report(backend, code, report, &Tlc::Passed(expected));
        assert_eq!(v["result"], "ok", "{v}");
        if forces_compiled(backend) {
            assert_eq!(v["cpu_backend"], backend, "{v}");
        }
        assert!(v["trace"].is_null(), "{v}");
    }
}

#[test]
fn function_graphs_match_tlc() {
    let dir = repo().join("specs/regress");
    for (spec, cfg) in [
        ("BagNonFunction", "BagNonFunction"),
        ("BagRuntime", "BagRuntimeRecord"),
        ("BagRuntime", "BagRuntimeRtFun"),
        ("BagRuntime", "BagRuntimeValue"),
        ("BagSparse", "BagSparse"),
        ("BagValue", "BagValue"),
        ("BagVarRecord", "BagVarRecord"),
        ("BagVarRecord", "BagVarRecordValue"),
    ] {
        passes(
            &dir.join(format!("{spec}.tla")),
            &dir.join(format!("{cfg}.cfg")),
            (2, 4, 1),
            &[],
        );
    }
    let base = repo().join("tests/specs/tier0/StandardReplaceBags");
    passes(
        &base.with_extension("tla"),
        &base.with_extension("cfg"),
        (3, 4, 3),
        &[],
    );
}

#[test]
fn only_the_matching_count_matters_in_every_store() {
    let dir = tempfile::tempdir().unwrap();
    let body = r#"
---- MODULE Counts ----
EXTENDS Integers, Bags, TLC
CONSTANT M
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
V == IF x = 0 THEN TRUE ELSE x
B == IF x = 0 THEN [a |-> 2] ELSE <<x, x + 1>>
Inv == /\ IsABag(<<>>) /\ IsABag([i \in {} |-> 0])
       /\ ~IsABag(M) /\ ~IsABag(<<{1}>>) /\ ~IsABag(<<0>>)
       /\ IsABag([a |-> V]) = (x > 0)
       /\ IsABag(B) /\ BagCardinality(B) = (IF x = 0 THEN 2 ELSE 2 * x + 1)
       /\ CopiesIn(IF x = 0 THEN "a" ELSE 1, B) = (IF x = 0 THEN 2 ELSE x)
       /\ BagIn(IF x = 0 THEN "a" ELSE 1, B)
       /\ CopiesIn(1, <<x-1, "bad">>) = x-1
       /\ BagIn(1, <<x-1, "bad">>) = (x > 1)
       /\ CopiesIn(3, <<V>>) = 0 /\ ~BagIn(3, <<V>>)
       /\ CopiesIn(1, (1 :> 2) @@ (2 :> "bad")) = 2
       /\ CopiesIn(3, (2 :> "bad")) = 0
       /\ BagCardinality(<<>>) = 0 /\ CopiesIn("a", <<>>) = 0
====
"#;
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (spec, cfg) = write_spec(dir.path(), "Counts", body, cfg);
    for mode in modes(dir.path(), "Counts") {
        passes(&spec, &cfg, (3, 4, 3), &mode);
    }
}

#[test]
fn next_errors_keep_their_class_and_witness() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\n";
    for (guard, exit, kind) in [
        ("BagIn(x+1, [a |-> 2])", 75, "next_evaluation"),
        ("CopiesIn(x+1, <<FALSE>>) = 0", 255, "next_evaluation"),
        ("BagCardinality(<<x>>) = 0", 255, "next_evaluation"),
        (
            "BagCardinality((3 :> 2147483647) @@ (2 :> 1) @@ (1 :> x)) > 0",
            255,
            "int_overflow",
        ),
        (
            "BagCardinality((1 :> x) @@ (2 :> 1) @@ (3 :> 2147483647)) > 0",
            255,
            "next_evaluation",
        ),
        (
            "BagCardinality(<<2147483647,x+1>>) = 0",
            255,
            "int_overflow",
        ),
        (
            r"BagCardinality([i \in 1..(x+2) |-> 1073741824]) = 0",
            255,
            "int_overflow",
        ),
    ] {
        let spec = format!(
            r"---- MODULE BadCount ----
EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == ({guard}) /\ x' = 1
====
"
        );
        let (tla, conf) = write_spec(dir.path(), "BadCount", &spec, cfg);
        let trace = [json!({"x": 0})];
        let want = Tlc::Successor(exit, kind, &trace);
        for backend in BACKENDS {
            let (code, report) = check(&tla, &conf, backend, &["--tlc-ints".into()]);
            let v = assert_report(backend, code, report, &want);
            assert_eq!(v["result"], "error", "{v}");
            assert_eq!(counts(&v), (1, 1, 1), "{v}");
        }
    }
}

/// TLC's `SetToBag` lists the members of its set as the bag's domain, and its `BagToSet` lists
/// a domain other than an interval, whatever form either argument had
#[test]
fn a_bag_method_lists_the_domain_it_makes() {
    let to_bag = r"DOMAIN SetToBag(SUBSET {n})";
    let to_set = r"BagToSet([w \in SUBSET {n} |-> 1])";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let module = |next: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Bags\nVARIABLES x, n\n\
             Init == x = {{}} /\\ n = 2\nNext == {next} /\\ n' = n\n====\n"
        )
    };
    let raised = Ends::Fails {
        code: 75,
        kind: "next_evaluation",
        counts: (1, 1, 1),
    };
    for listed in [to_set, r"BagToSet([w \in (1..2) \X {n} |-> 1])"] {
        let failing = module(&format!(
            r"x' = Cardinality(DOMAIN [z \in {listed} |-> 1 \div 0])"
        ));
        every_run_ends(listed, (&failing, cfg, &[]), raised, None);
    }
    for set in [to_set, to_bag] {
        let joined = module(&format!(r"x' \in ({set}) \cup ({set})"));
        every_run_ends(set, (&joined, cfg, &[]), Ends::Passes(2, 5, 2), None);
    }
    // an empty listed domain takes a key of any kind, and an empty interval only an integer
    let except = module(r#"[SetToBag(3..n) EXCEPT !["a"] = 1] = <<>> /\ x' = {1}"#);
    every_run_ends("EXCEPT", (&except, cfg, &[]), Ends::Passes(2, 3, 2), None);
}
