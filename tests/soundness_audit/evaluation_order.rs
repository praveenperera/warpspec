//! TLC counts the states it builds before a check and those it visits again on replay

use serde_json::{Value, json};

use crate::support::{BACKENDS, check, check_modes, modes, write_spec};

fn trace(report: &Value) -> Value {
    let steps = report["trace"].as_array().expect("error trace");
    Value::Array(steps.iter().map(|s| s["tla"].clone()).collect())
}

fn breadth_first(tla: &str, cfg: &str, extra: &[&str], assert_run: impl Fn(&Value, Option<i32>)) {
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(dir.path(), "M", tla, cfg);
    let flags: Vec<_> = extra.iter().map(|s| s.to_string()).collect();
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&p, &f, backend, &flags);
        assert_run(&v, code);
    }
}

#[test]
fn only_an_unfolded_disjunction_forks_before_the_last_assignment() {
    for (body, init, copies, writes) in [
        (r"TLCSet(1, 3) \/ TLCSet(1, 4)", r"Write /\ x = 0", 2, true),
        (r"TLCSet(1, 3) \/ TLCSet(1, 4)", r"x = 0 /\ Write", 1, true),
        (r"TRUE \/ TRUE", r"Write /\ x = 0", 1, false),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nWrite == {body}\nInit == {init}\nNext == UNCHANGED x\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let passed = |v: &Value, code| {
            assert_eq!(code, Some(0), "{v}");
            assert_eq!(v["result"], "ok");
            assert_eq!(v["stats"]["init_generated"], copies);
            assert_eq!(v["stats"]["generated"], copies + 1);
            assert_eq!(v["stats"]["distinct"], 1);
            assert_eq!(v["stats"]["depth"], 1);
            assert!(v["trace"].is_null());
        };
        breadth_first(&tla, cfg, &[], passed);
        let dir = tempfile::tempdir().unwrap();
        let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in ["jit", "rustc"] {
            for flags in modes(dir.path(), backend).into_iter().skip(1) {
                let (code, v) = check(&p, &f, backend, &flags);
                if writes {
                    // neither storage mode can order register writes
                    assert_eq!(code, Some(1), "{v}");
                    assert_eq!(v["result"], "stopped");
                    assert_eq!(v["error"]["kind"], "runner");
                    assert!(v["stats"].is_null() && v["trace"].is_null());
                } else {
                    passed(&v, code);
                }
            }
        }
    }
}

#[test]
fn dfid_exits_at_the_error_on_the_selected_path() {
    let dir = tempfile::tempdir().unwrap();
    let empty = json!([{"x":"0","q":"<<>>"}]);
    let one = json!([{"x":"0","q":"<<1>>"},{"x":"1","q":"<<>>"}]);
    for (init, limit, exit, kind, generated, distinct, path) in [
        ("<<>>", 4, 255, "next_evaluation", 1, 1, &empty),
        // only a deeper bound leaves a level for the diagnostic replay
        ("<<1>>", 2, 76, "evaluation", 3, 2, &one),
        ("<<1>>", 4, 76, "evaluation", 6, 3, &one),
    ] {
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLES x, q
Init == x = 0 /\ q = {init}
A1 == q' = SubSeq(q, 1, 1) /\ UNCHANGED x
A2 == Len(q) > 0 /\ q' = Tail(q) /\ x' = (x + 1) % 3
A3 == q' = SubSeq(q, 3, Len(q)) /\ UNCHANGED x
Next == A1 \/ A2 \/ A3
Inv == Len(SubSeq(q, Len(q) + 1, x)) <= 1
====
"
        );
        let (p, f) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            let (code, v) = check(&p, &f, backend, &["--dfid".into(), limit.to_string()]);
            assert_eq!(code, Some(exit), "{backend}: {v}");
            assert_eq!(v["error"]["kind"], kind);
            assert_eq!(v["runner"]["generated_all"], generated);
            assert_eq!(v["runner"]["distinct"], distinct);
            assert_eq!(&trace(&v), path);
        }
    }
}

#[test]
fn action_counterexample_preserves_assumed_registers() {
    let tla = r#"---- MODULE M ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
vars == <<x>>
Init == x = 0
Next == x' = (x + 1) % 3 \/ x' = x
Inv == x < 4
Prop == [][x' = x]_vars /\ <>(x = 3)
Draw == RandomElement(1..1000)
Other == RandomElement(1001..2000)
Choice == RandomElement(SUBSET {1, 2})
ASSUME TLCSet(1, <<Draw, Other, Choice>>)
After == TLCGet(1) = <<Draw, Other, Choice>>
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
====
"#;
    let cfg = "SPECIFICATION Spec
INVARIANT Inv
PROPERTY Prop
CHECK_DEADLOCK FALSE
POSTCONDITION After
";
    breadth_first(tla, cfg, &[], |v, code| {
        assert_eq!(code, Some(13), "{v}");
        assert_eq!(v["violation"]["kind"], "action");
        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true");
        assert_eq!(v["stats"]["generated"], 2);
        assert_eq!(v["stats"]["distinct"], 2);
        assert_eq!(v["stats"]["depth"], 2);
        assert_eq!(trace(v), json!([{"x":"0"},{"x":"1"}]));
    });
}

#[test]
fn continued_replay_keeps_the_core_error_exit() {
    let tla = r#"---- MODULE M ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
A1 == x < 3 /\ x' = <<x, [t \in 0..1 |-> IF t = 0 THEN x + 1 ELSE (1 :> 1)[2]]>>[2][0]
A2 == x < 3 /\ x' = [a |-> x + 1, b |-> [t \in BOOLEAN |-> (1 :> 1)[2]]]["a"]
A3 == x < 3 /\ x' = [a |-> x + 1, b |-> [t \in BOOLEAN |-> (1 :> 1)[2]]].a
Next == A1 \/ A2 \/ A3
Inv == IF x = 1 THEN [t \in BOOLEAN |-> (1 :> 1)[2]][TRUE] ELSE x + 1 <= 3 + 1
====
"#;
    let cfg = "INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
    breadth_first(tla, cfg, &["--continue", "--no-deadlock"], |v, code| {
        assert_eq!(code, Some(75), "{v}");
        assert_eq!(v["error"]["invariant"], "Inv");
        assert_eq!(v["invariants_before_stop"], json!([]));
        assert_eq!(interrupted(v), [2, 2, 2, 0]);
        assert_eq!(trace(v), json!([{"x":"0"},{"x":"1"}]));
    });
}

fn interrupted(v: &Value) -> [u64; 4] {
    let totals = if v["compiled_bfs"].is_object() {
        &v["compiled_bfs"]
    } else {
        &v["stopped_bfs"]
    };
    ["generated", "distinct", "depth", "queue"].map(|key| totals[key].as_u64().unwrap())
}

#[test]
fn continued_replay_visits_swapped_function_values() {
    let tla = include_str!("../../crates/ptx/fixtures/SwapKeys.tla")
        .replace("MODULE SwapKeys", "MODULE M");
    let cfg = "INIT Init
NEXT Next
INVARIANT TypeOK
INVARIANT BagCheck
INVARIANT Inv1
INVARIANT Inv2
INVARIANT Inv3
CHECK_DEADLOCK FALSE
";
    breadth_first(&tla, cfg, &["--continue", "--no-deadlock"], |v, code| {
        assert_eq!(code, Some(14), "{v}");
        assert_eq!(v["error"]["invariant"], "BagCheck");
        assert_eq!(v["invariants_before_stop"], json!(["Inv3"]));
        assert_eq!(interrupted(v), [4, 4, 3, 1]);
        assert_eq!(
            trace(v),
            json!([
                {"f":"[a |-> 0]","n":"0"},
                {"f":"[a |-> 0, c |-> 2]","n":"1"},
                {"f":"[a |-> 0, c |-> 2]","n":"2"}
            ])
        );
    });
    // compact and spill run a full search without the failing invariants
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(
        dir.path(),
        "M",
        &tla,
        include_str!("../../crates/ptx/fixtures/SwapKeys.cfg"),
    );
    for backend in ["jit", "rustc"] {
        for extra in modes(dir.path(), backend) {
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(0), "{backend} {extra:?}: {v}");
            assert_eq!(v["stats"]["distinct"], 7);
            assert_eq!(v["stats"]["generated"], 33);
            assert_eq!(v["stats"]["depth"], 5);
            assert!(v["trace"].is_null());
        }
    }
}

#[test]
fn membership_normalizes_only_the_nested_sets_it_compares() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let pair = "{{1}, {x, TRUE}}";
    let singleton = "{{x, TRUE}}";
    for (initial, needle, members, exit) in [
        (0, "{1}", pair, 0),
        (1, "{0}", pair, 12),
        (0, "{0}", pair, 75),
        (0, "{0}", singleton, 75),
        (0, "{1, 2}", singleton, 75),
    ] {
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = {initial}
Next == x' = 1 - x
Inv == {needle} \in (IF x = 0 THEN {members} ELSE {{{{1}}}})
====
"
        );
        let dir = tempfile::tempdir().unwrap();
        let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let compiled = matches!(backend, "jit" | "rustc");
            for mut flags in
                modes(dir.path(), backend)
                    .into_iter()
                    .take(if compiled { 3 } else { 1 })
            {
                flags.push("--no-auto-widen".into());
                let (code, v) = check(&p, &f, backend, &flags);
                if compiled && initial == 0 && members == pair {
                    // the compiled membership test does not know which pair TLC compared
                    assert_eq!(code, Some(1), "{backend} {flags:?}: {v}");
                    assert_eq!(v["result"], "stopped");
                    assert_eq!(v["error"]["kind"], "encoding_overflow");
                    assert!(v["stats"].is_null() && v["violation"].is_null());
                    assert_eq!(interrupted(&v), [1, 1, 1, 1]);
                    assert_eq!(trace(&v), json!([{"x":"0"}]));
                    continue;
                }
                assert_eq!(code, Some(exit), "{backend} {flags:?}: {v}");
                match exit {
                    0 => {
                        assert_eq!(v["result"], "ok");
                        assert_eq!(v["stats"]["generated"], 3);
                        assert_eq!(v["stats"]["distinct"], 2);
                        assert!(v["trace"].is_null());
                    }
                    12 => {
                        assert_eq!(v["result"], "violation");
                        assert_eq!(v["violation"]["property"], "Inv");
                        assert_eq!(trace(&v), json!([{"x":"1"}]));
                    }
                    75 => {
                        assert_eq!(v["error"]["kind"], "evaluation");
                        assert_eq!(interrupted(&v), [1, 1, 1, 1]);
                        assert_eq!(trace(&v), json!([{"x":"0"}]));
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
}

fn later_successor(case: (&str, i32)) {
    module_failure(case, case.0 == "Cardinality(Nat)");
}

fn union_failure(case: (&str, i32)) {
    module_failure(case, true);
}

fn module_failure((expr, exit): (&str, i32), direct: bool) {
    let tla = format!(
        r"---- MODULE M ----
EXTENDS TLC, Integers, Sequences, FiniteSets, Bags, TLCExt, Randomization
VARIABLE x
Identity(t) == t
Init == x = 0
Next == x' = 1 \/ x' = {expr}
Inv == IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let verify = |v: &Value, code| {
        assert_eq!(code, Some(exit), "{expr}: {v}");
        assert_eq!(v["result"], "error");
        assert_eq!(v["error"]["kind"], "evaluation");
        assert_eq!(v["error"]["invariant"], "Inv");
        assert_eq!(interrupted(v), [2, 2, 2, 0]);
        assert_eq!(trace(v), json!([{"x":"0"},{"x":"1"}]));
    };
    breadth_first(&tla, cfg, &["--tlc-ints"], verify);
    if direct {
        // without the invariant error the second action fails during the original search
        breadth_first(
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            &[],
            |v, code| {
                assert_eq!(code, Some(exit), "{expr}: {v}");
                assert_eq!(v["result"], "error");
                assert_eq!(v["error"]["kind"], "next_evaluation");
                assert_eq!(interrupted(v), [2, 2, 2, 1]);
                assert_eq!(trace(v), json!([{"x":"0"}]));
            },
        );
    }
    if matches!(expr, "Cardinality(Nat)" | "Cardinality(UNION {Nat})") {
        let dir = tempfile::tempdir().unwrap();
        let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in ["jit", "rustc"] {
            for flags in modes(dir.path(), backend).into_iter().skip(1) {
                let (code, v) = check(&p, &f, backend, &flags);
                verify(&v, code);
            }
        }
    }
}

fn normalized_members((expr, exit): (&str, i32)) {
    bag_case(expr, "", exit, "next_evaluation", &[]);
}

fn bag_order_case((expr, exit): (&str, i32)) {
    bag_case(expr, "", exit, "next_evaluation", &["--tlc-ints"]);
}

fn bag_case(expr: &str, replacement: &str, exit: i32, error_kind: &str, extra: &[&str]) {
    let tla = format!(
        r"---- MODULE M ----
EXTENDS TLC, Integers, FiniteSets, Bags, Sequences
VARIABLE x
Id(a) == a
Zero(a) == a % 1
Neg(a) == -a
K(a) == a % 1
Konst(a) == 0
F(k) == IF k = 2 THEN (IF x = 0 THEN 1 \div 0 ELSE 0) ELSE (IF x = 0 THEN <<1>>[2] ELSE 1)
Show(k) == Print(k, k)
Init == x = 0
Next == x' = {expr}
====
"
    );
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{replacement}\n");
    let cfg = cfg.as_str();
    let verify = |v: &Value, code| {
        assert_eq!(code, Some(exit), "{expr}: {v}");
        if exit == 0 {
            // the second state is reached only if the operation returns the expected value
            assert_eq!(v["result"], "ok");
            assert_eq!(v["stats"]["generated"], 3);
            assert_eq!(v["stats"]["distinct"], 2);
            assert_eq!(v["stats"]["depth"], 2);
            assert!(v["trace"].is_null());
        } else if exit == 1 {
            assert_eq!(v["result"], "stopped");
            assert_eq!(v["error"]["kind"], "generation");
            assert!(v["stats"].is_null() && v["compiled_bfs"].is_null());
            assert!(v["violation"].is_null() && v["trace"].is_null());
            assert_eq!(v["prints"], json!([]));
        } else {
            assert_eq!(v["result"], "error");
            assert_eq!(v["error"]["kind"], error_kind);
            assert_eq!(interrupted(v), [1, 1, 1, 0]);
            assert_eq!(trace(v), json!([{"x":"0"}]));
        }
    };
    breadth_first(&tla, cfg, extra, verify);
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
    for backend in ["jit", "rustc"] {
        for mut flags in modes(dir.path(), backend).into_iter().skip(1) {
            flags.extend(extra.iter().map(|s| s.to_string()));
            let (code, v) = check(&p, &f, backend, &flags);
            verify(&v, code);
        }
    }
}

#[test]
fn cfg_replacement_preserves_the_operator_argument() {
    for cfg in ["CONSTANT K <- Konst", "CONSTANT K <- Zero"] {
        bag_case("BagOfAll(K, <<FALSE, 1>>)", cfg, 75, "next_evaluation", &[]);
    }
}

#[test]
fn bag_tuple_overflow_precedes_the_invalid_count() {
    for expr in [
        "BagOfAll(Zero, <<2147483647, 1, FALSE>>)",
        "BagCardinality(<<2147483647, 1, UNION {Nat}>>)",
        "BagCardinality(<<2147483647, 1, {1, TRUE}>>)",
        "BagCardinality(IF x = 0 THEN <<2147483647, 1, UNION {Nat}>> ELSE <<1>>)",
        "BagCardinality(IF x = 0 THEN <<2147483647, x + 1, UNION {Nat}>> ELSE <<1>>)",
    ] {
        bag_case(expr, "", 255, "int_overflow", &["--tlc-ints"]);
    }
}

// A backend that cannot keep a lazy set until the diagnostic must stop
// before it reports a different exit or a partial successor count
fn deferred_argument((expr, unsupported): (&str, &[&str])) {
    checked_argument((expr, 75, unsupported));
}

fn checked_argument(case: (&str, i32, &[&str])) {
    checked_argument_with(case, &[]);
}

fn bag_diagnostic(case: (&str, i32, &[&str])) {
    checked_argument_with(case, &["--tlc-ints"]);
}

fn checked_argument_with((expr, exit, unsupported): (&str, i32, &[&str]), flags: &[&str]) {
    let tla = format!(
        "---- MODULE M ----
EXTENDS TLC, Integers, Sequences, FiniteSets, Bags, TLCExt, Randomization
VARIABLE x
Init == x = 0
Next == x' = {expr}
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in
            crate::support::check_modes_with_args(&tla, cfg, &[], backend, flags)
        {
            if unsupported.contains(&backend) {
                assert_eq!(code, Some(1), "{mode}: {v}");
                assert_eq!(v["result"], "stopped");
                assert_eq!(v["error"]["kind"], "generation");
                assert!(v["stats"].is_null() && v["compiled_bfs"].is_null());
                assert!(v["violation"].is_null() && v["trace"].is_null());
            } else {
                assert_eq!(code, Some(exit), "{mode}: {v}");
                assert_eq!(v["error"]["kind"], "next_evaluation");
                assert_eq!(interrupted(&v), [1, 1, 1, 0]);
                assert_eq!(trace(&v), json!([{"x":"0"}]));
            }
        }
    }
}

crate::support::case_tests! {
    lazy_diagnostics, union_failure;
    power_set => (r"Len((SUBSET {1}) \cup {TRUE})", 255),
    product => (r"Len(({1} \X {1}) \cup {TRUE})", 255),
    records => (r"Len(([a : {1}]) \cup {TRUE})", 255),
    functions => (r"Len(([1..1 -> {1}]) \cup {TRUE})", 255),
    bag => (r"BagToSet((SUBSET {1}) \cup {TRUE})", 255),
    union => (r"Len(UNION ((SUBSET {1}) \cup {{TRUE}}))", 75),
    selected_union => (r"Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 0})", 75),
    clean_union => (r"Len(UNION ((SUBSET {1}) \cup {{2}}))", 255),
    bad_operand => (r"Len((SUBSET {1, TRUE}) \cup {TRUE})", 75),
    merge_left => ("(UNION {Nat}) @@ (1 :> 1)", 75),
    merge_unsorted => ("({1, TRUE}) @@ (1 :> 1)", 75),
    merge_right => ("(1 :> 1) @@ (UNION {Nat})", 75),
    merge_first_only => ("2 @@ (UNION {Nat})", 255),
}

crate::support::case_tests! {
    nested_operations, checked_argument;
    slice => (r"SubSeq(<<(SUBSET {1}) \cup {TRUE}>>, 2, 2)", 255, &["interp"]),
    count => (r"BagCardinality(1 :> ((SUBSET {1}) \cup {TRUE}))", 255, &["interp"]),
    cardinality => (r"Cardinality(<<((SUBSET {1}) \cup {TRUE})>>)", 255, &["interp"]),
    intersection => (r"Len((SUBSET {1}) \cap (SUBSET {TRUE}))", 255, &["interp"]),
    difference => (r"Len((SUBSET {1}) \ (SUBSET {TRUE}))", 255, &["interp"]),
}

crate::support::case_tests! {
    opaque_diagnostics, normalized_members;
    nested_function => (r"SubSeq(<<[y \in {1, TRUE} |-> y]>>, 2, 2)", 75),
    filter => (r"Len({y \in UNION {Nat} : y = 1})", 1),
    nested_filter => (r"SubSeq(<<{y \in {1, TRUE} : y = 1}>>, 2, 2)", 75),
}

fn community_argument((module, expr, exit): (&str, &str, i32)) {
    let tla = format!(
        "---- MODULE M ----
EXTENDS Integers, TLC, {module}
VARIABLE x
Init == x = 0
Next == x' = {expr}
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(&tla, cfg, &[], backend) {
            assert_eq!(code, Some(exit), "{mode}: {v}");
            if exit == 0 {
                assert_eq!(v["result"], "ok");
                assert_eq!(v["stats"]["generated"], 3);
                assert_eq!(v["stats"]["distinct"], 2);
                assert!(v["trace"].is_null());
            } else {
                assert_eq!(v["error"]["kind"], "next_evaluation");
                assert_eq!(interrupted(&v), [1, 1, 1, 0]);
                assert_eq!(trace(&v), json!([{"x":"0"}]));
            }
        }
    }
}

crate::support::case_tests! {
    community_diagnostics, community_argument;
    select => ("SequencesExt", "SelectInSubSeq(<<UNION {Nat}>>, 2, 2, LAMBDA a: TRUE)", 75),
    select_last => ("SequencesExt", "SelectLastInSubSeq(<<UNION {Nat}>>, 2, 2, LAMBDA a: TRUE)", 75),
    range => ("SequencesExt", "SelectInSubSeq(<<1>>, 2, 2, LAMBDA a: TRUE)", 255),
    first => ("SequencesExt", "IF SelectInSubSeq(<<2,1,2>>,1,3,LAMBDA k: k=2) = 1 THEN 1 ELSE 0", 0),
    last => ("SequencesExt", "IF SelectLastInSubSeq(<<2,1,2>>,1,3,LAMBDA k: k=2) = 3 THEN 1 ELSE 0", 0),
    empty => ("SequencesExt", "IF SelectInSubSeq(<<>>,2,1,LAMBDA k: k=2) = 0 THEN 1 ELSE 0", 0),
    count => ("BagsExt", "FoldBag(+, 0, 1 :> UNION {Nat})", 75),
    key => ("BagsExt", "FoldBag(+, 0, (UNION {Nat}) :> FALSE)", 75),
}

crate::support::case_tests! {
    deferred_diagnostics, deferred_argument;
    function => (r"Len([y \in UNION {Nat} |-> y])", &["jit", "rustc"]),
    subset => ("SubSeq(<<SUBSET {1, TRUE}>>, 2, 2)", &["interp"]),
    product => (r"SubSeq(<<{1, TRUE} \X {1}>>, 2, 2)", &["interp"]),
    cup => (r"SubSeq(<<Nat \cup {1, TRUE}>>, 2, 2)", &[]),
    functions => ("SubSeq(<<[{1, TRUE} -> {1}]>>, 2, 2)", &["interp"]),
    records => ("SubSeq(<<[a : {1, TRUE}]>>, 2, 2)", &["interp"]),
    permutations => ("IF x = 0 THEN IsFiniteSet(Permutations(SUBSET {1, TRUE})) ELSE FALSE", &["interp"]),
    failed_filter => (r"SubSeq(<<{y \in {1} : <<1>>[2] = 1}>>, 2, 2)", &[]),
    register => ("TLCSet({1, TRUE}, 1)", &["jit", "rustc"]),
    model_value => ("TLCModelValue({1, TRUE})", &["jit", "rustc"]),
    random_size => ("RandomSubset({1, TRUE}, {1})", &["jit", "rustc"]),
}

crate::support::case_tests! {
    printed_sets, normalized_members;
    runtime => ("Len({x, TRUE})", 75),
    nested => ("Len({{x}, {TRUE}})", 75),
    guarded => ("Len(IF x = 0 THEN {x, TRUE} ELSE 1..x)", 75),
    inactive => ("Len(IF x = 0 THEN {1, 2} ELSE {x, TRUE})", 255),
    separate => ("Len(IF x = 0 THEN {x} ELSE {TRUE})", 255),
    bag => ("BagToSet({x, TRUE})", 75),
    slice => ("SubSeq({1, TRUE}, 1, 1)", 75),
    bound => ("SubSeq(<<1>>, {1, TRUE}, 1)", 75),
    range => ("SubSeq(<<{1, TRUE}>>, 2, 2)", 75),
    record => ("SubSeq(<<[a |-> {1, TRUE}]>>, 2, 2)", 75),
    sequences => ("SubSeq(<<Seq({1, TRUE})>>, 2, 2)", 75),
    string_concat => (r#""a" \o {1, TRUE}"#, 75),
    concat => (r"<<1>> \o {1, TRUE}", 75),
    copies => ("CopiesIn(1, <<FALSE, {1, TRUE}>>)", 75),
    sum => ("(1 :> FALSE @@ 2 :> {1, TRUE}) (+) EmptyBag", 75),
    difference => (r"{1, TRUE} \ominus EmptyBag", 75),
    subset => (r"({1, TRUE} \sqsubseteq EmptyBag)", 75),
    cardinality => ("Cardinality(<<{1, TRUE}>>)", 75),
    permutations => ("Permutations(<<{1, TRUE}>>)", 75),
    first_count => ("BagCardinality(<<{1, TRUE}, 2147483647, 1>>)", 75),
    copied_function => ("BagOfAll(LAMBDA k : k, (1 :> {1, TRUE}))", 1),
    copied_tuple => ("BagOfAll(LAMBDA k : k, <<{1, TRUE}>>)", 1),
    subset_size => ("Cardinality(SUBSET {1, TRUE})", 75),
    product_size => (r"Cardinality({1, TRUE} \X {1})", 75),
    singleton_range => ("Cardinality([{1, TRUE} -> {1}])", 0),
    filtered_union => (r"Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 1})", 255),
}

#[test]
fn a_selected_function_needs_a_known_count_order() {
    let tla = r"---- MODULE M ----
EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = BagCardinality(IF x = 0 THEN
    [i \in 1..3 |-> IF i = 1 THEN 2147483647 ELSE IF i = 2 THEN x + 1 ELSE UNION {Nat}]
    ELSE (1 :> 1))
====
";
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(
        dir.path(),
        "M",
        tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let compiled = matches!(backend, "jit" | "rustc");
        for mut flags in modes(dir.path(), backend)
            .into_iter()
            .take(if compiled { 3 } else { 1 })
        {
            flags.push("--tlc-ints".into());
            let (code, v) = check(&p, &f, backend, &flags);
            if compiled {
                assert_eq!(code, Some(1), "{v}");
                assert_eq!(v["result"], "stopped");
                assert_eq!(v["error"]["kind"], "generation");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert!(v["stats"].is_null() && v["trace"].is_null() && v["violation"].is_null());
            } else {
                assert_eq!(code, Some(255), "{v}");
                assert_eq!(v["error"]["kind"], "next_evaluation");
                assert_eq!(interrupted(&v), [1, 1, 1, 0]);
                assert_eq!(trace(&v), json!([{"x":"0"}]));
            }
        }
    }
}

/// `RandomSubset(0, S)` still builds `S`'s enumerator, which fails where `S` does not
/// normalize. The size of `SUBSET (1..50)` overflows only TLC's 32-bit integers, so the default
/// 64-bit ones draw the empty sample
#[test]
fn empty_sample_still_constructs_the_set_enumerator() {
    for (set, math) in [
        ("SUBSET {1, TRUE}", 10),
        ("SUBSET (1..50)", 0),
        (r"{1, TRUE} \X {1}", 10),
        ("[a : {1, TRUE}]", 10),
        ("[{1, TRUE} -> {1}]", 10),
    ] {
        let tla = format!(
            "---- MODULE M ----
EXTENDS Integers, Randomization
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME RandomSubset(0, {set}) = {{}}
====
"
        );
        for (flags, want) in [(&["--tlc-ints"][..], 10), (&[][..], math)] {
            breadth_first(&tla, "INIT Init\nNEXT Next\n", flags, |v, code| {
                assert_eq!(code, Some(want), "{set} {flags:?}: {v}");
                if want == 0 {
                    assert_eq!(v["result"], "ok");
                    assert_eq!(v["stats"]["distinct"], 1);
                    return;
                }
                assert_eq!(v["result"], "error");
                assert_eq!(v["error"]["kind"], "assumption");
                assert!(v["stats"].is_null() && v["trace"].is_null());
            });
        }
    }
}

#[test]
fn permutations_normalize_the_domain_during_startup() {
    let tla = "---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME IsFiniteSet(Permutations({1, TRUE}))
====
";
    breadth_first(tla, "INIT Init\nNEXT Next\n", &[], |v, code| {
        assert_eq!(code, Some(10), "{v}");
        assert_eq!(v["result"], "error");
        assert_eq!(v["error"]["kind"], "assumption");
        assert!(v["stats"].is_null() && v["trace"].is_null());
    });
}

crate::support::case_tests! {
    sequence_arguments, normalized_members;
    length => ("Len(0 :> UNION {Nat})", 75),
    head => ("Head(0 :> UNION {Nat})", 75),
    tail => ("Tail(0 :> UNION {Nat})", 75),
    append => ("Append(0 :> UNION {Nat}, 1)", 75),
    slice => ("SubSeq(0 :> UNION {Nat}, 1, 1)", 75),
    slice_range => ("SubSeq(<<UNION {Nat}>>, 2, 2)", 75),
    start => ("SubSeq(<<1>>, UNION {Nat}, 1)", 75),
    end => ("SubSeq(<<1>>, 1, UNION {Nat})", 75),
    sequence_first => ("SubSeq(UNION {Nat}, TRUE, 1)", 75),
    unlisted => ("Len(UNION {Nat})", 75),
    sort => ("SortSeq(UNION {Nat}, <)", 75),
    select => ("SelectSeq(0 :> UNION {Nat}, LAMBDA a: TRUE)", 75),
    concat_left => (r"(0 :> UNION {Nat}) \o <<1>>", 75),
    concat_right => (r"<<1>> \o (0 :> UNION {Nat})", 75),
    only_bad_argument => (r"Len(<<UNION {Nat}>> \o FALSE)", 255),
    valid_element => ("Len(Append(<<>>, UNION {Nat}))", 0),
}

// TLC visits the combined function in creation order. The interpreter keeps
// that order, so an earlier overflow can precede a failure printing a count
crate::support::case_tests! {
    bag_diagnostics, bag_diagnostic;
    selected_unordered => ("BagCardinality(IF x = 0 THEN ((1 :> 2147483647) @@ (2 :> 1) @@ (3 :> UNION {Nat})) ELSE (1 :> 1))", 255, &["jit", "rustc"]),
    unordered_first => ("BagCardinality((3 :> {1, TRUE}) @@ (1 :> 2147483647) @@ (2 :> 1))", 75, &["jit", "rustc"]),
    unordered_last => ("BagCardinality((1 :> 2147483647) @@ (2 :> 1) @@ (3 :> {1, TRUE}))", 255, &["jit", "rustc"]),
    unordered_total => ("BagCardinality((3 :> UNION {Nat}) @@ (1 :> 2147483647) @@ (2 :> 1))", 75, &["jit", "rustc"]),
}

crate::support::case_tests! {
    bag_order, bag_order_case;
    selected_invalid_first => ("BagCardinality(IF x = 0 THEN <<UNION {Nat}, 1, 2147483647>> ELSE <<1>>)", 75),
    // TLC calls F(2) first (255). Sorting would call F(1) first (75)
    combined => ("BagOfAll(F, (2 :> 1) @@ (1 :> 1))", 1),
    sum => ("BagOfAll(F, (2 :> 1) (+) (1 :> 1))", 1),
    union => ("BagOfAll(F, BagUnion({(2 :> 1) @@ (1 :> 1)}))", 1),
    prints => ("BagOfAll(Show, (2 :> 1) @@ (1 :> 1))", 1),
    // Neg reverses the sorted order, but TLC still visits keys -1, -2, -3
    overflow_before_cast => ("BagOfAll(Zero, BagOfAll(Neg, <<2147483647, 1, FALSE>>))", 1),
    cast_before_overflow => ("BagOfAll(Zero, BagOfAll(Neg, <<FALSE, 1, 2147483647>>))", 1),
    tuple_cast => ("BagOfAll(Zero, <<FALSE, 1, 2147483647>>)", 75),
    missing_zero => (r"IF ((1 :> 0) \sqsubseteq EmptyBag) THEN 1 ELSE 0", 0),
    missing_negative => (r"IF ((1 :> -1) \sqsubseteq EmptyBag) THEN 1 ELSE 0", 0),
    missing_runtime => (r"IF ((1 :> (x-1)) \sqsubseteq EmptyBag) THEN 1 ELSE 0", 0),
    runtime_wrap => (r"IF ((1 :> (-2147483647 - 1 + x)) \sqsubseteq (1 :> 1)) THEN x ELSE 1", 0),
    unmatched_count => (r"IF ((1 :> 0) \sqsubseteq (2 :> FALSE)) THEN 1 ELSE 0", 0),
    subset_wrap => (r"IF ((1 :> (-2147483647 - 1)) \sqsubseteq (1 :> 1)) THEN 0 ELSE 1", 0),
    subset_wrap_negative => (r"IF ((1 :> 2147483647) \sqsubseteq (1 :> -1)) THEN 1 ELSE 0", 0),
    difference_wrap => (r"IF ((1 :> (-2147483647 - 1)) \ominus (1 :> 1)) = (1 :> 2147483647) THEN 1 ELSE 0", 0),
    difference_wrap_negative => (r"IF ((1 :> 2147483647) \ominus (1 :> -1)) = EmptyBag THEN 1 ELSE 0", 0),
    invalid_count_diagnostic => ("BagCardinality(<<x, UNION {Nat}>>)", 75),
    diagnostic_before_overflow => ("BagCardinality(<<UNION {Nat}, 2147483647, 1>>)", 75),
    symbolic_result => ("BagOfAll(Id, <<UNION {Nat}>>)", 1),
}

crate::support::case_tests! {
    normalized_sets, normalized_members;
    permutations => ("IsFiniteSet(Permutations({1, TRUE}))", 75),
    permutations_nested => ("IsFiniteSet(Permutations({{1, TRUE}, {2}}))", 75),
    permutations_runtime => ("IsFiniteSet(Permutations({x, TRUE}))", 75),
    nested_same_size => ("Cardinality(IF x = 0 THEN {{x}, {TRUE}} ELSE {{1}})", 75),
    nested_bad_member => ("Cardinality(IF x = 0 THEN {{x, TRUE}, {0}} ELSE {{1}})", 75),
    nested_three => ("Cardinality(IF x = 0 THEN {{x, TRUE}, {0}, {1}} ELSE {{1}})", 75),
    nested_different_sizes => ("IF Cardinality(IF x = 0 THEN {{x}, {TRUE, FALSE}} ELSE {{1}}) >= 1 THEN 1 ELSE 0", 0),
    nested_lone_member => ("Cardinality(IF x = 0 THEN {{x, TRUE}} ELSE {{1}})", 0),
    nested_separate => ("Cardinality(IF x = 0 THEN {{x}} ELSE {{TRUE}})", 0),
    union_empty => ("IF BagUnion({EmptyBag, (1 :> FALSE)}) = <<FALSE>> THEN 1 ELSE 0", 0),
    union_disjoint => ("IF BagUnion({(1 :> FALSE), (2 :> 1)}) = <<FALSE, 1>> THEN 1 ELSE 0", 0),
    image_copy => ("IF BagOfAll(Id, (1 :> FALSE)) = <<FALSE>> THEN 1 ELSE 0", 0),
    image_sum => ("IF BagOfAll(Zero, <<1, 2>>) = (0 :> 3) THEN 1 ELSE 0", 0),
    image_signed => ("IF BagOfAll(Zero, <<-1, 0>>) = (0 :> -1) THEN 1 ELSE 0", 0),
    union_sort => ("BagUnion({(1 :> FALSE), (1 :> 1)})", 75),
    union_cast => ("BagUnion({(1 :> FALSE), (1 :> TRUE)})", 75),
    image_cast => ("BagOfAll(Zero, <<FALSE, 1>>)", 75),
    literal_image => ("BagOfAll(LAMBDA k: 0, <<FALSE, 1>>)", 255),
    cardinality_tagged => ("Cardinality(IF x = 0 THEN {0, TRUE} ELSE SUBSET {1})", 75),
    cardinality_range => ("Cardinality(IF x = 0 THEN {x, TRUE} ELSE 1..x)", 75),
    cardinality_separate => ("Cardinality(IF x = 0 THEN {x} ELSE {TRUE})", 0),
    set_to_bag_tagged => ("IF IsABag(SetToBag(IF x = 0 THEN {0, TRUE} ELSE SUBSET {1})) THEN 1 ELSE 0", 75),
    set_to_bag_range => ("IF IsABag(SetToBag(IF x = 0 THEN {x, TRUE} ELSE 1..x)) THEN 1 ELSE 0", 75),
}

crate::support::case_tests! {
    union_module_errors, union_failure;
    conditional_argument => ("BagCardinality(IF x = 0 THEN UNION {Nat} ELSE (1 :> 1))", 75),
    conditional_count => ("BagIn(1, <<IF x = 0 THEN UNION {Nat} ELSE 1>>)", 75),
    bad_selected_count => ("CopiesIn(1, 1 :> UNION {Nat})", 75),
    bad_sibling_count => ("BagIn(1, <<FALSE, UNION {Nat}>>)", 75),
    bad_left_count => ("(1 :> UNION {Nat}) (+) EmptyBag", 75),
    bad_right_count => ("EmptyBag (+) (1 :> UNION {Nat})", 75),
    bad_left_first => ("(1 :> FALSE) (+) (2 :> UNION {Nat})", 255),
    cardinality_tuple => ("Cardinality(<<x, UNION {Nat}>>)", 75),
    permutations_tuple => ("Permutations(<<x, UNION {Nat}>>)", 75),
    set_to_bag_tuple => ("SetToBag(<<x, UNION {Nat}>>)", 75),
    bag_union_tuple => ("BagUnion(<<x, UNION {Nat}>>)", 75),
    sample_size => ("RandomSubset(UNION {Nat}, {1})", 75),
    sample_count => ("RandomSetOfSubsets(UNION {Nat}, 1, {1})", 75),
    sample_mean => ("RandomSetOfSubsets(1, UNION {Nat}, {1})", 75),
    sample_negative_count => ("RandomSetOfSubsets(-1, UNION {Nat}, {1})", 255),
    bag_to_set => ("BagToSet(UNION {Nat})", 75),
    total => ("BagCardinality(UNION {Nat})", 75),
    total_count => ("BagCardinality(1 :> UNION {Nat})", 75),
    difference => (r"(UNION {Nat}) \ominus EmptyBag", 75),
    difference_right => (r"EmptyBag \ominus (UNION {Nat})", 75),
    subset => (r"((UNION {Nat}) \sqsubseteq EmptyBag)", 75),
    subset_right => (r"(EmptyBag \sqsubseteq (UNION {Nat}))", 75),
    image => ("BagOfAll(Identity, UNION {Nat})", 75),
    register => ("TLCSet(UNION {Nat}, TRUE)", 75),
    model_value => ("TLCModelValue(UNION {Nat})", 75),
    to_trace => ("ToTrace(UNION {Nat})", 75),
    sum_without_formatting => ("(UNION {Nat}) (+) EmptyBag", 255),
    bag_in_without_formatting => ("BagIn(1, UNION {Nat})", 255),
    copies_without_formatting => ("CopiesIn(1, UNION {Nat})", 255),
    naturals => ("Cardinality(UNION {Nat})", 75),
    integers => ("Cardinality(UNION {Int})", 75),
    sequences => ("Cardinality(UNION {Seq({1})})", 75),
    named => ("Cardinality(LET S == UNION {Nat} IN S)", 75),
    permutations => ("Permutations(UNION {Nat})", 75),
    set_to_bag => ("SetToBag(UNION {Nat})", 75),
    bag_union => ("BagUnion(UNION {Nat})", 75),
    sample => ("RandomSubset(1, UNION {Nat})", 75),
    sample_subsets => ("RandomSetOfSubsets(1, 1, UNION {Nat})", 75),
    finite_non_enumerable => ("Cardinality(UNION {Seq({})})", 75),
    repeated_operand => (r"Cardinality(Nat \cup Nat)", 75),
    empty_operand => (r"Cardinality({} \cup Nat)", 255),
    empty_interval => (r"Cardinality((2..1) \cup Nat)", 255),
    sample_binary => (r"RandomSubset(1, Nat \cup Nat)", 255),
    sample_nested => (r"RandomSubset(1, (UNION {Nat}) \cup {1})", 75),
}

crate::support::case_tests! {
    replay_module_errors, later_successor;
    unsorted_argument => ("Len({x, TRUE})", 75),
    filtered_union => (r"Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 1})", 255),
    selected_overflow => ("BagCardinality(IF x = 0 THEN <<2147483647, 1, UNION {Nat}>> ELSE <<1>>)", 255),
    subseq_argument => ("SubSeq(<<UNION {Nat}>>, 2, 2)", 75),
    cardinality_nat => ("Cardinality(Nat)", 255),
    cardinality_sequence_set => ("Cardinality(Seq({}))", 255),
    cardinality_nested => ("Cardinality(SUBSET Nat)", 75),
    cardinality_sort => ("Cardinality({x, TRUE})", 75),
    permutations => ("Permutations(Nat)", 255),
    bag_union => ("BagUnion({1, 2})", 255),
    bag_to_set => ("BagToSet(1)", 255),
    set_to_bag => ("SetToBag(Nat)", 255),
    bag_difference => (r"EmptyBag \ominus 1", 255),
    bag_subset => (r"(1 \sqsubseteq EmptyBag)", 255),
    bag_cast => (r"((1 :> FALSE) \sqsubseteq (1 :> 1))", 75),
    bag_of_all => ("BagOfAll(Identity, 1)", 255),
    model_value => ("TLCModelValue(1)", 255),
    to_trace => ("ToTrace(1)", 255),
    register_key => ("TLCSet(TRUE, 0)", 255),
    sample_set => ("RandomSubset(1, Nat)", 255),
    sample_size => ("RandomSubset(-1, {})", 75),
    sample_subsets => ("RandomSetOfSubsets(1, 0, 0)", 255),
}

#[test]
fn all_sub_seqs_rejects_a_record_in_the_initial_invariant() {
    let tla = "---- MODULE M ----\nEXTENDS SequencesExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == AllSubSeqs([a |-> 1]) /= {}\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(tla, cfg, &[], backend) {
            assert_eq!(code, Some(75), "{mode}: {v}");
            assert_eq!(v["result"], "error", "{mode}: {v}");
            if v["cpu_backend"] == "interp" {
                assert_eq!(v["error"]["invariant"], "Inv");
                assert_eq!(interrupted(&v), [1, 1, 1, 1]);
                assert_eq!(trace(&v), json!([{"x":"0"}]));
            } else {
                assert_eq!(v["error"]["kind"], "init_evaluation", "{mode}: {v}");
                assert!(v["trace"].is_null() && v["stats"].is_null());
            }
        }
    }
}
