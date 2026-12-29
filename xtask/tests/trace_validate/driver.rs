use super::*;

fn model(body: &str, cfg: &str) -> Counter {
    Counter::with_spec(
        "Probe",
        &format!("---- MODULE Probe ----\nEXTENDS Integers\nVARIABLE x\n{body}\n====\n"),
        cfg,
    )
}

fn path<'a>(action: &'a str, xs: &[&str]) -> Vec<(&'a str, Value)> {
    xs.iter()
        .enumerate()
        .map(|(i, x)| {
            (
                if i == 0 { "Initial predicate" } else { action },
                json!({"x":x}),
            )
        })
        .collect()
}

fn inv(xs: &[&str]) -> Value {
    invariant("Inv", &path("Next", xs))
}

const CFG: &str = "INIT Init NEXT Next INVARIANT Inv";
const LINE: &str = r"Init == x = 0
Next == x' = x + 1
Inv == x < 2";

#[test]
#[ignore = "requires pinned TLC"]
fn rejects_false_constants_conflicting_behaviors_and_undefined_names() {
    for (cfg, states) in [
        ("INIT Init NEXT Next INVARIANT Bad", &["0"][..]),
        (
            "INIT Init NEXT Next CONSTRAINT Bad INVARIANT Inv",
            &["0", "1", "2"],
        ),
        (
            "INIT Init NEXT Next SPECIFICATION Spec INVARIANT Inv",
            &["0", "1", "2"],
        ),
        (
            "INIT Init NEXT Next INVARIANT Inv Missing",
            &["0", "1", "2"],
        ),
        (
            "INIT Init NEXT Next INVARIANT Inv PROPERTY BadLive",
            &["0", "1", "2"],
        ),
    ] {
        let c = model(
            &format!("{LINE}\nBad == FALSE\nSpec == Init /\\ [][Next]_x\nBadLive == ~[][Next]_x"),
            cfg,
        );
        let property = if states.len() == 1 { "Bad" } else { "Inv" };
        let row = c.check(&invariant(property, &path("Next", states)));
        assert_eq!(row.verdict, RowVerdict::Fail, "{cfg}: {}", row.detail);
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn point_values_and_scoped_constraints_use_the_original_modules() {
    for (imports, definition, binding) in [
        ("", "F(i) == i", "F(0) = 2"),
        (", Base", "", "F(0) = [Base] 2"),
    ] {
        let c = Counter::with_spec(
            "Probe",
            &format!(
                "---- MODULE Probe ----\nEXTENDS Integers{imports}\nVARIABLE x\n{definition}\nInit == x = F(0)\nNext == x' = x + 1\nInv == x < 2\n====\n"
            ),
            &format!("CONSTANT {binding}\n{CFG}"),
        );
        std::fs::write(
            c.dir.path().join("Base.tla"),
            "---- MODULE Base ----\nF(i) == i\n====\n",
        )
        .unwrap();
        assert_pass(&c.check(&inv(&["2"])));
        assert_eq!(c.check(&inv(&["0", "1", "2"])).verdict, RowVerdict::Fail);
    }
    let c = Counter::with_spec(
        "Probe",
        &format!("---- MODULE Probe ----\nEXTENDS Base\n{LINE}\n====\n"),
        "CONSTANT Limit = [Base] 3 INIT Init NEXT Next CONSTRAINT Bound INVARIANT Inv",
    );
    std::fs::write(
        c.dir.path().join("Base.tla"),
        "---- MODULE Base ----\nEXTENDS Integers\nVARIABLE x\nLimit == 1\nBound == x < Limit\n====\n",
    ).unwrap();
    assert_pass(&c.check(&inv(&["0", "1", "2"])));
}

#[test]
#[ignore = "requires pinned TLC"]
fn java_overrides_and_substituted_temporal_levels_do_not_prove_bad_paths() {
    let c = model(
        "I == INSTANCE Sequences\nLen == x # 2\nInit == x = 2\nNext == x' = x",
        "INIT Init NEXT Next INVARIANT Len",
    );
    assert_eq!(
        c.check(&invariant("Len", &path("Next", &["2"]))).verdict,
        RowVerdict::Fail
    );
    for binding in ["Trace = [TLCExt] TRUE", "Trace = TRUE MyOp <- Trace"] {
        let c = Counter::with_spec(
            "Probe",
            r"---- MODULE Probe ----
EXTENDS TLCExt, Integers
VARIABLE x
MyOp == Trace
Init == x = 0
Next == x' = x
Inv == x = 0 /\ MyOp # TRUE
====
",
            &format!("CONSTANT {binding}\n{CFG}"),
        );
        assert_ne!(c.check(&inv(&["0"])).verdict, RowVerdict::Pass, "{binding}");
    }
    let c = model(
        "I == INSTANCE Inner WITH C <- x < 1\nCheck == I!P\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2",
        "INIT Init NEXT Next PROPERTY Check INVARIANT Inv",
    );
    std::fs::write(
        c.dir.path().join("Inner.tla"),
        "---- MODULE Inner ----\nVARIABLE C\nP == []C\n====\n",
    )
    .unwrap();
    assert_pass(&c.check(&invariant("C", &path("Next", &["0", "1"]))));
    assert_eq!(c.check(&inv(&["0", "1", "2"])).verdict, RowVerdict::Fail);
}

#[test]
#[ignore = "requires pinned TLC"]
fn reduced_search_and_view_errors_cannot_prove_hidden_failures() {
    let trace = inv(&["0", "1", "2"]);
    let c = model(&format!("{LINE}\nView == 0"), &format!("{CFG} VIEW View"));
    assert_eq!(c.check(&trace).verdict, RowVerdict::Fail);
    let c = model(
        &format!("{LINE}\nView == 1 \\div (1-x)"),
        &format!("{CFG} VIEW View"),
    );
    assert_ne!(c.check(&trace).verdict, RowVerdict::Pass);
    let c = Counter::with_spec(
        "Probe",
        r"---- MODULE Probe ----
EXTENDS TLC
CONSTANTS a,b
VARIABLE x
Init == x = a
Next == x' = b
Perms == Permutations({a,b})
Inv == x = a
====
",
        "CONSTANTS a=a b=b INIT Init NEXT Next SYMMETRY Perms INVARIANT Inv",
    );
    assert_eq!(c.check(&inv(&["a", "b"])).verdict, RowVerdict::Fail);
}

#[test]
#[ignore = "requires pinned TLC"]
fn printed_values_long_traces_and_alternative_steps() {
    let c = model(
        r#"VARIABLE y
Init == x = 0 /\ y = 0
Next == x' = "end" /\ y' = 1
Inv == y = 0"#,
        CFG,
    );
    assert_pass(&c.check(&invariant(
        "Inv",
        &[
            ("Initial predicate", json!({"x":"0","y":"0"})),
            ("Next", json!({"x":r#""end""#,"y":"1"})),
        ],
    )));
    let c = model(
        "Init == x = -2147483647 - 1\nNext == x' = x\nInv == x > -2147483647",
        CFG,
    );
    assert_pass(&c.check(&inv(&["-2147483648"])));
    let c = model(&LINE.replace("x < 2", "x < 3001"), CFG);
    let long: Vec<_> = (0..=3001).map(|n| n.to_string()).collect();
    assert_pass(&c.check(&inv(&long.iter().map(String::as_str).collect::<Vec<_>>())));
    let c = model("Init == x = 0\nNext == x' \\in {1,2}\nInv == x < 2", CFG);
    assert_pass(&c.check(&inv(&["0", "1", "2"])));
    let c = model(
        "Init == x = 0\nA == x' = 2\nB == x' = 2\nNext == A \\/ B\nInv == x < 2",
        CFG,
    );
    for label in ["A", "B"] {
        assert_pass(&c.check(&invariant("Inv", &path(label, &["0", "2"]))));
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn let_instance_and_conjunction_names() {
    let c = model(
        "Init == x = 0\nNext == LET Move == x' = 1 IN Move\nInv == x = 0",
        CFG,
    );
    assert_pass(&c.check(&invariant("Inv", &path("Move", &["0", "1"]))));
    let c = model(
        "I == INSTANCE Inner WITH y <- x\nInit == x = 0\nNext == I!Next\nInv == x = 0",
        CFG,
    );
    std::fs::write(
        c.dir.path().join("Inner.tla"),
        "---- MODULE Inner ----\nVARIABLE y\nNext == y' = 1\n====\n",
    )
    .unwrap();
    assert_pass(&c.check(&invariant("Inv", &path("I!Next", &["0", "1"]))));
    let c = model(
        "Init == x = 0\nNext == x' = x + 1\nP == [](x < 3) /\\ [](x < 2)",
        "INIT Init NEXT Next PROPERTY P",
    );
    assert_pass(&c.check(&invariant(
        "line 6, col 19 to line 6, col 27 of module Probe",
        &path("Next", &["0", "1", "2"]),
    )));
}

#[test]
#[ignore = "requires pinned TLC"]
fn refinement_lassos_and_mutations() {
    for fairness in ["", r" /\ WF_x(Next)"] {
        let c = model(
            &format!(
                r"Init == x = 0
Next == x' = 1-x
Spec == Init /\ [][Next]_x{fairness}
Live == <>[][x'=x]_x"
            ),
            "SPECIFICATION Spec PROPERTY Live",
        );
        let cycle = path("Next", &["0", "1"]);
        assert_pass(&c.check(&lasso("Live", &[], &cycle, "Next")));
    }
    let c = Counter::new("SPECIFICATION Fair PROPERTY StaysLow");
    let full = counts(&[0, 1, 2, 3, 4, 5]);
    assert_pass(&c.check(&lasso("StaysLow", &[], &full, "Reset")));
    for invalid in [
        lasso("StaysLow", &[], &counts(&[0, 1, 3, 4, 5]), "Reset"),
        lasso("StaysLow", &[], &full[..5], "Reset"),
        lasso("Other", &[], &full, "Reset"),
        lasso("StaysLow", &full[..1], &full[1..], "Reset"),
        lasso("StaysLow", &full[..1], &full[1..2], "Stuttering"),
    ] {
        assert_eq!(c.check(&invalid).verdict, RowVerdict::Fail, "{invalid}");
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn postconditions_distinguish_random_inputs_from_search_history() {
    let probe = |post: &str| {
        Counter::with_spec(
            "Probe",
            &format!(
                r#"---- MODULE Probe ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x < 2
Post == {post}
====
"#
            ),
            "INIT Init NEXT Next INVARIANT Inv POSTCONDITION Post",
        )
    };
    let report = inv(&["0", "1"]);
    let random = probe(r#"TLCGet("distinct") = 2 /\ (RandomElement(1..2) = 1 \/ TRUE)"#);
    let row = random.check(&report);
    assert_eq!(row.verdict, RowVerdict::Unavailable, "{}", row.detail);
    assert!(
        row.detail.contains("random choices or external inputs"),
        "{}",
        row.detail
    );
    assert!(!random.dir.path().join("oracle-cache").exists());

    let history = probe(r#"TLCGet("distinct") = 2"#);
    assert_fail(
        &history.check(&report),
        "TLC completed the search without a violation",
    );
    let row = timeout(&history, &report);
    assert_eq!(row.verdict, RowVerdict::Unavailable, "{}", row.detail);
    assert!(
        row.detail.contains("original search history"),
        "{}",
        row.detail
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn only_repeatable_searches_can_refute_a_trace_without_a_witness() {
    let probe = |declarations: &str, predicate: &str| {
        Counter::with_spec(
            "Probe",
            &format!(
                "---- MODULE Probe ----
EXTENDS Integers, TLC
VARIABLE x
R == RandomElement(1..1000)
{declarations}
Init == x = 0
Next == x' = 1
Inv == {predicate}
====\n"
            ),
            CFG,
        )
    };
    let report = inv(&["0", "1"]);
    for (declarations, predicate) in [
        ("", "x = 1 => R > 0"),
        ("ASSUME R = 0", "x = 0"),
        ("", r#"TLCGet("level") < 4 /\ (x = 1 => R > 0)"#),
        ("", r#"x = 1 => TLCGet("duration") >= 0"#),
        ("Env == INSTANCE IOUtils", "x = 1 => Env!IOEnv = Env!IOEnv"),
    ] {
        let c = probe(declarations, predicate);
        let row = c.check(&report);
        assert_eq!(row.verdict, RowVerdict::Unavailable, "{}", row.detail);
        assert!(
            row.detail.contains("random choices or external inputs"),
            "{}",
            row.detail
        );
        assert!(!c.dir.path().join("oracle-cache").exists());
    }
    let exact = probe("", "x = 1 => R = 0");
    assert_pass(&exact.check(&report));
    assert!(!exact.dir.path().join("oracle-cache").exists());
    assert_fail(
        &probe("", r#"TLCGet("level") < 4"#).check(&report),
        "TLC completed the search without a violation",
    );
    assert_fail(
        &probe("ASSUME FALSE", "x = 0").check(&report),
        "TLC rejected the model",
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn only_exact_search_witnesses_can_depend_on_history() {
    for (modules, init, next, inv_body) in [
        ("TLC", "x = 0", "x' = x+1", r#"TLCGet("level") < 3"#),
        (
            "TLC",
            r"x = 0 /\ TLCSet(1,0)",
            r"TLCSet(1,TLCGet(1)+1) /\ x' = x+1",
            "TLCGet(1) < 2",
        ),
        ("TLCExt, Sequences", "x = 0", "x' = x+1", "Len(Trace) < 3"),
    ] {
        let c = Counter::with_spec(
            "Probe",
            &format!(
                "---- MODULE Probe ----\nEXTENDS Integers, {modules}\nVARIABLE x\nInit == {init}\nNext == {next}\nInv == {inv_body}\n====\n"
            ),
            CFG,
        );
        assert_pass(&c.check(&inv(&["0", "1", "2"])));
        let changed = c.check(&inv(&["0", "2"]));
        assert_eq!(
            changed.verdict,
            RowVerdict::Unavailable,
            "{modules}: {}",
            changed.detail
        );
        assert_eq!(
            timeout(&c, &inv(&["0", "1", "2"])).verdict,
            RowVerdict::Unavailable
        );
    }
}

fn timeout_oracle() -> Oracle {
    let tools = tools_dir(&root(), None).unwrap();
    Oracle::with_cache(
        &tools,
        Duration::ZERO,
        TlcCache::new(CacheSettings::LiveOnly),
    )
    .unwrap()
}

fn timeout(c: &Counter, report: &Value) -> Row {
    let dir = c.dir.path();
    validate_report(
        &timeout_oracle(),
        &dir.join("Probe.tla"),
        &dir.join("Probe.cfg"),
        report,
        Expect::Any,
        &dir.join("timeout"),
    )
}

#[test]
#[ignore = "requires pinned TLC"]
fn timeout_and_sibling_failure() {
    let trace = inv(&["0", "1", "2"]);
    assert_pass(&timeout(&model(LINE, CFG), &trace));
    let view = model(&format!("{LINE}\nView == x"), &format!("{CFG} VIEW View"));
    assert_eq!(timeout(&view, &trace).verdict, RowVerdict::Unavailable);
    let sym = Counter::with_spec(
        "Probe",
        &format!(
            "---- MODULE Probe ----\nEXTENDS Integers,TLC\nCONSTANTS a,b\nVARIABLE x\n{LINE}\nPerms == Permutations({{a,b}})\n====\n"
        ),
        &format!("{CFG} CONSTANTS a=a b=b SYMMETRY Perms"),
    );
    assert_eq!(timeout(&sym, &trace).verdict, RowVerdict::Unavailable);
    let c = model(
        "Init == x=0\nNext == x' \\in {1,2}\nBad == x # 1\nInv == x # 2",
        "INIT Init NEXT Next INVARIANT Bad Inv",
    );
    assert_eq!(c.check(&inv(&["0", "2"])).verdict, RowVerdict::Unavailable);
    let c = model(
        r"Init == x=0
Next == x' \in {1,2}
Bad == 1 \div (x-1) # 3
Inv == x # 2",
        "INIT Init NEXT Next INVARIANT Bad Inv",
    );
    assert_eq!(c.check(&inv(&["0", "2"])).verdict, RowVerdict::Unavailable);
}

#[test]
#[ignore = "requires pinned TLC"]
fn changed_jar_bytes_are_not_a_cached_confirmation() {
    use std::io::Write;
    let c = model(LINE, CFG);
    let d = c.dir.path();
    let tools = tools_dir(&root(), None).unwrap();
    let jar = d.join("tla2tools.jar");
    for name in ["tla2tools.jar", "CommunityModules-deps.jar"] {
        std::fs::copy(tools.join(name), d.join(name)).unwrap();
    }
    let oracle = Oracle::with_cache(
        d,
        Duration::from_secs(30),
        TlcCache::new(CacheSettings::Store {
            dir: d.join("store"),
            reads: xtask::tlc_cache::Reads::Use,
        }),
    )
    .unwrap();
    let check = || {
        validate_report(
            &oracle,
            &d.join("Probe.tla"),
            &d.join("Probe.cfg"),
            &inv(&["0", "1", "2"]),
            Expect::Any,
            &d.join("work"),
        )
    };
    assert_pass(&check());
    std::fs::OpenOptions::new()
        .append(true)
        .open(jar)
        .unwrap()
        .write_all(b"not the pinned jar")
        .unwrap();
    assert_eq!(check().verdict, RowVerdict::Unavailable);
}

#[test]
#[ignore = "requires pinned TLC"]
fn history_dependent_lassos_use_the_search_witness() {
    for key in ["level", "distinct"] {
        let c = Counter::with_spec(
            "Probe",
            &format!(
                r#"---- MODULE Probe ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Live == <>(x = 1 /\ TLCGet("{key}") = 0)
====
"#
            ),
            "SPECIFICATION Spec PROPERTY Live",
        );
        let report = lasso("Live", &[], &path("Next", &["0"]), "Stuttering");
        assert_pass(&c.check(&report));
        assert_eq!(timeout(&c, &report).verdict, RowVerdict::Unavailable);
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn structural_values_match_in_search_and_on_an_alternative_walk() {
    for (value, same, different) in [
        (
            "[z |-> 0, a |-> 1]",
            "[a |-> 1, z |-> 0]",
            "[a |-> 0, z |-> 1]",
        ),
        ("0..3", "{3, 1, 2, 0}", "{0, 1, 3}"),
        ("{0, 2, 4}", "{4, 0, 2}", "{0, 2}"),
        ("<<42, 1>>", "(2 :> 1 @@ 1 :> 42)", "(2 :> 42 @@ 1 :> 1)"),
        (
            "[z |-> 0, a |-> 1]",
            r#"("a" :> 1 @@ "z" :> 0)"#,
            r#"("z" :> 1 @@ "a" :> 0)"#,
        ),
        (
            "<<{2, 4}, [z |-> 1..3, a |-> 0]>>",
            "(2 :> [a |-> 0, z |-> {2,3,1}] @@ 1 :> {4,2})",
            "(2 :> [a |-> 0, z |-> {2,3,1}] @@ 1 :> {2})",
        ),
    ] {
        let c = model(
            &format!("Init == x = {value}\nNext == x' = x\nInv == x # x"),
            CFG,
        );
        let report = inv(&[same]);
        assert_pass(&c.check(&report));
        assert_pass(&timeout(&c, &report));
        assert_fail(&c.check(&inv(&[different])), "not an initial state");
    }
    let c = Counter::with_spec(
        "Probe",
        r#"---- MODULE Probe ----
EXTENDS TLC, Integers
VARIABLE x
Init == x = 0
Next == x' = [z |-> 0, a |-> 0..3]
Inv == TLCGet("level") < 2
====
"#,
        CFG,
    );
    assert_pass(&c.check(&inv(&["0", "[a |-> {0,1,2,3}, z |-> 0]"])));
}

#[test]
#[ignore = "requires pinned TLC"]
fn stuttering_is_not_a_finite_step_unless_the_model_defines_it() {
    let flip = model(
        "Init == x = 0\nNext == x' = 1 - x\nLive == <>(x = 2)",
        "INIT Init NEXT Next PROPERTY Live",
    );
    let fake = path("Stuttering", &["0", "0"]);
    assert_fail(
        &flip.check(&lasso("Live", &fake[..1], &fake[1..], "Stuttering")),
        "step 1 -> 2 (Stuttering) is not a step of the model (Transition)",
    );
    let named = model(
        "Init == x = 0\nStuttering == x' = 1 - x\nLive == <>(x = 2)",
        "INIT Init NEXT Stuttering PROPERTY Live",
    );
    let cycle = path("Stuttering", &["0", "1"]);
    let row = named.check(&lasso("Live", &[], &cycle, "Stuttering"));
    assert_pass(&row);
    assert!(
        row.detail.contains("2/2 action names checked"),
        "{}",
        row.detail
    );
    assert_pass(&named.check(&lasso("Live", &cycle[..1], &cycle[1..], "Stuttering")));
}

fn prefix(c: &Counter, property: &str, xs: &[&str]) -> Result<String, Failure> {
    let d = c.dir.path();
    validate_prefix_report(
        &oracle(d),
        &d.join("Probe.tla"),
        &d.join("Probe.cfg"),
        &json!({
            "result":"violation",
            "violation":{"kind":"safety_temporal","property":property},
            "trace":steps(&path("Next", xs)),
        }),
        &d.join("work"),
    )
}

#[test]
#[ignore = "requires pinned TLC"]
fn finite_prefix_can_end_before_or_on_the_accepting_sink() {
    let c = model(
        "Init == x = 99\nNext == IF x = 99 THEN x' = 0 ELSE x' = 1 - x\nProp == []((x = 0) => [](x = 0))",
        "INIT Init NEXT Next PROPERTY Prop",
    );
    let xs = ["99", "0", "1", "0", "1"];
    for n in [3, 4] {
        assert_eq!(
            prefix(&c, "Prop", &xs[..n]).unwrap(),
            format!("TLC confirms that the prefix of {n} states violates Prop")
        );
    }
    assert_eq!(
        prefix(&c, "Prop", &xs),
        Err(Failure::Refuted(
            "state 4 already violates a temporal property (EarlierFailure)".into()
        ))
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn finite_prefix_checks_other_properties_for_an_earlier_sink() {
    let c = model(
        r"Init == x = 0
Next == x < 5 /\ x' = x + 1
Early == []((x = 0) => [](x < 1))
Late == []((x = 0) => [](x < 4))",
        "INIT Init NEXT Next PROPERTY Early Late CHECK_DEADLOCK FALSE",
    );
    assert_eq!(
        prefix(&c, "Late", &["0", "1", "2", "3", "4"]),
        Err(Failure::Refuted(
            "state 3 already violates a temporal property (EarlierFailure)".into()
        ))
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn finite_prefix_checks_the_concrete_final_state_before_view_reduction() {
    let c = model(
        "Init == x = 0\nNext == x' = x + 1\nKey == IF x = 2 THEN 0 ELSE x
Prop == []((x = 0) => [](x < 2))
Other == []((x = 0) => [](x # 2))",
        "INIT Init NEXT Next VIEW Key PROPERTY Prop Other",
    );
    assert_eq!(
        prefix(&c, "Prop", &["0", "1", "2"]).unwrap(),
        "TLC confirms that the prefix of 3 states violates Prop"
    );
    assert_eq!(
        prefix(&c, "Prop", &["0", "1", "2", "3"]),
        Err(Failure::Refuted(
            "the prefix changes the state for a repeated VIEW (Repeated)".into()
        ))
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn finite_prefix_needs_the_full_temporal_assumptions() {
    let c = model(
        r"Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ []<>(x = 99)
Prop == []((x = 0) => [](x = 0))",
        "SPECIFICATION Spec PROPERTY Prop",
    );
    let d = c.dir.path();
    let report = json!({
        "result":"violation",
        "violation":{"kind":"safety_temporal","property":"Prop"},
        "trace":steps(&path("Next", &["0","1"])),
    });
    for oracle in [oracle(d), timeout_oracle()] {
        let outcome = validate_prefix_report(
            &oracle,
            &d.join("Probe.tla"),
            &d.join("Probe.cfg"),
            &report,
            &d.join("work"),
        );
        assert!(matches!(outcome, Err(Failure::Refuted(_))), "{outcome:?}");
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn invariants_require_an_unseen_fingerprint() {
    let c = model(
        r"Init == x = 0
Next == x' \in IF x = 0 THEN {1} ELSE {2, 3}
View == IF x = 3 THEN 0 ELSE x
Inv == x # 3 /\ x # 2",
        &format!("{CFG} VIEW View"),
    );
    assert_pass(&c.check(&inv(&["0", "1", "2"])));
    assert_fail(&c.check(&inv(&["0", "1", "3"])), "state 3 repeats state 1");
    let c = model(
        r"Init == x = 0
Next == x' \in {0,1,2}
Inv == x # 2",
        CFG,
    );
    assert_fail(
        &c.check(&inv(&["0", "0", "1", "0", "2"])),
        "state 2 repeats state 1",
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn a_fair_lasso_can_revisit_a_view_before_the_full_state_repeats() {
    let cycle = [
        ("Initial predicate", json!({"x":"0", "n":"0"})),
        ("Next", json!({"x":"1", "n":"1"})),
        ("Next", json!({"x":"0", "n":"2"})),
        ("Next", json!({"x":"1", "n":"3"})),
    ];
    let check = |len| {
        check_fixture(
            "ViewLive.tla",
            "ViewLiveFail.cfg",
            &lasso("Settles", &[], &cycle[..len], "Next"),
        )
    };
    assert_pass(&check(4));
    assert_fail(&check(3), "the closing step");
}

#[test]
#[ignore = "requires pinned TLC"]
fn continued_completion_does_not_hide_a_fabricated_initial_state() {
    let c = model(
        "Init == x = 0\nNext == x' = 1 - x\nInvA == x = 0\nInvB == x = x",
        "INIT Init NEXT Next INVARIANT InvA InvB",
    );
    let mut report = invariant("InvB", &path("Next", &["999"]));
    report["violations"] = json!([{"kind":"invariant","name":"InvB","states":1,
        "depth":1,"trace":report["trace"]}]);
    assert_fail(
        &c.check(&report),
        "state 1 is not an initial state (Initial)",
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn continued_violation_and_evaluation_error_on_the_same_invariant_are_distinct() {
    let c = model(
        r"Init == x = 0
Next == x' = 1 - x
Inv == IF x = 0 THEN FALSE ELSE IF x = 1 THEN (1 \div 0 = 0) ELSE TRUE",
        CFG,
    );
    let mut report = inv(&["0"]);
    report["violations"] = json!([
        {"kind":"invariant","name":"Inv","states":1,"depth":1,"trace":report["trace"]},
        {"kind":"evaluation","name":"Inv","states":1,"depth":2,"trace":steps(&path("Next", &["0","1"]))}
    ]);
    let row = c.check(&report);
    assert_pass(&row);
    assert_eq!(row.counterexample, "invariant Inv; evaluation error in Inv");
}

#[test]
#[ignore = "requires pinned TLC"]
fn initial_errors_need_the_same_candidate_and_a_failing_check() {
    let report = |x: &str| {
        json!({
            "result":"error", "error":{"kind":"evaluation","invariant":"Inv"},
            "trace":steps(&path("Next", &[x]))
        })
    };
    assert_pass(&check_fixture(
        "InitInvariantError.tla",
        "InitInvariantError.cfg",
        &report("0"),
    ));
    let spec = r"Init == \/ x = 0 \/ x = 1
Next == x' = x
Inv == 1 \div (1 - x) > 0";
    assert_pass(&model(spec, CFG).check(&report("1")));
    let c = model(
        &format!("{spec}\nView == 1 \\div x"),
        &format!("{CFG} VIEW View"),
    );
    let row = c.check(&report("1"));
    assert_eq!(row.verdict, RowVerdict::Unavailable, "{}", row.detail);
    assert!(
        row.detail.contains("TLC stopped during initialization"),
        "{}",
        row.detail
    );
    for init in [r"1 \div 0", r"[i \in 1..2 |-> 1 \div (i-1)]"] {
        let c = model(
            &format!("Init == x = {init}\nNext == x' = x\nInv == x = x"),
            CFG,
        );
        let row = c.check(&report("0"));
        assert_eq!(row.verdict, RowVerdict::Unavailable, "{}", row.detail);
        assert!(row.detail.contains("no TLC verdict"), "{}", row.detail);
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn implied_property_errors_stop_a_trace_before_the_invariant() {
    for (property, state) in [(r"1 \div x > 0", 1), (r"[][1 \div x > 0]_x", 2)] {
        let c = model(
            &format!("{LINE}\nEarly == {property}"),
            &format!("{CFG} PROPERTY Early"),
        );
        assert_fail(
            &c.check(&inv(&["0", "1", "2"])),
            &format!("state {state} violates Early before the end of the trace (EarlierFailure)"),
        );
        let wrong_kind = json!({
            "result":"error","error":{"kind":"evaluation","invariant":"Early"},
            "trace":steps(&path("Next", &["0", "1"][..state]))
        });
        assert_fail(
            &c.check(&wrong_kind),
            "Early is not an invariant (DifferentFailure)",
        );
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn lasso_closing_action_constraint_must_evaluate() {
    let c = model(
        r"Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Gate == 1 \div (1 - x) > 0
Live == <>(x = 2)",
        "SPECIFICATION Spec PROPERTY Live ACTION_CONSTRAINT Gate",
    );
    let report = lasso("Live", &[], &path("Next", &["0", "1"]), "Next");
    assert_fail(
        &timeout(&c, &report),
        "closing step ACTION_CONSTRAINT evaluation failed (Constraint)",
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn symbolic_set_size_overflow_does_not_hide_a_matching_sibling() {
    for large in [
        "SUBSET (1..33)",
        "[1..10 -> 1..10]",
        r"(1..100000) \X (1..100000)",
        "[p: 1..100000, q: 1..100000]",
    ] {
        let c = model(
            &format!(
                r"Init == \/ x = [a |-> {{1, 3}}, b |-> {large}]
        \/ x = [a |-> {{1, 3}}, b |-> SUBSET (1..32)]
Next == x' = x
Inv == x.a = {{0}}"
            ),
            &format!("{CFG} CONSTRAINT Inv"),
        );
        let report = |n| inv(&[&format!("[a |-> {{1, 3}}, b |-> SUBSET (1..{n})]")]);
        assert_pass(&c.check(&report(32)));
        assert_fail(
            &c.check(&report(31)),
            "state 1 is not an initial state (Initial)",
        );
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn continued_search_stops_at_the_first_failure_of_the_claimed_invariant() {
    let c = model(
        r"Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == x < 2
Slow == [][x' = 0]_x",
        &format!("{CFG} PROPERTY Slow CHECK_DEADLOCK FALSE"),
    );
    let report = |xs: &[&str]| {
        let mut report = inv(xs);
        report["violations"] = json!([{"kind":"invariant","name":"Inv","states":3,
            "depth":xs.len(),"trace":report["trace"]}]);
        report
    };
    assert_pass(&c.check(&report(&["0", "1", "2"])));
    assert_fail(
        &c.check(&report(&["0", "1", "2", "3"])),
        "state 3 violates Inv before the end",
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn encoding_overflow_checks_the_path_not_a_tlc_error() {
    let spec = r"Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == x < 3";
    let report = |xs: &[&str], invariant: Option<&str>| {
        json!({
            "result":"stopped",
            "error":{"kind":"encoding_overflow", "invariant":invariant, "action":"Next"},
            "trace":steps(&path("Next",xs))
        })
    };
    for cfg in ["INIT Init NEXT Next CHECK_DEADLOCK FALSE", CFG] {
        let c = model(spec, cfg);
        assert_pass(&c.check(&report(&["0", "1", "2"], None)));
        assert_fail(&c.check(&report(&["0", "2"], None)), "not a step");
    }
    let c = model(spec, CFG);
    assert_pass(&c.check(&report(&["0", "1", "2"], Some("Inv"))));
    let end = ["0", "1", "2", "3"];
    assert_fail(&c.check(&report(&end, None)), "state 4 has Invariant Inv");
    assert_fail(
        &c.check(&report(&["0"], Some("Missing"))),
        "Missing is not an invariant",
    );
    assert_fail(
        &c.check(&report(&["0", "1", "2", "3", "4"], None)),
        "state 4 violates Inv",
    );
    let ordered = model(
        &format!("{spec}\nLater == x < 4"),
        "INIT Init NEXT Next INVARIANT Inv Later",
    );
    let mut later = report(&end, Some("Later"));
    assert_fail(&ordered.check(&later), "state 4 has Invariant Inv");
    later["invariants_before_stop"] = json!([]);
    assert_fail(&ordered.check(&later), "state 4 has Invariant Inv");

    let initial = model(
        &format!("{spec}\nFirst == x # 0"),
        "INIT Init NEXT Next INVARIANT First Inv",
    );
    let mut at_init = report(&["0"], Some("Inv"));
    assert_fail(&initial.check(&at_init), "state 1 has Invariant First");
    at_init["invariants_before_stop"] = json!([]);
    assert_pass(&initial.check(&at_init));

    let error = model(
        &format!("{spec}\nBad == 1 \\div (2 - x) >= 0"),
        "INIT Init NEXT Next INVARIANT Bad Inv",
    );
    assert_fail(
        &error.check(&report(&end[..3], Some("Inv"))),
        "state 3 has Evaluation Bad",
    );

    let pruned = model(
        &format!("{spec}\nBound == x < 2"),
        "INIT Init NEXT Next INVARIANT Inv CONSTRAINT Bound",
    );
    assert_pass(&pruned.check(&report(&end[..3], Some("Inv"))));
    assert_fail(
        &pruned.check(&report(&end[..3], None)),
        "state 3 violates CONSTRAINT",
    );
}

#[test]
#[ignore = "requires pinned TLC"]
fn bitwise_override_does_not_need_search_history() {
    let c = Counter::with_spec(
        "Probe",
        r"---- MODULE Probe ----
EXTENDS Integers, Bitwise
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == shiftR(x, 1) = 0
====
",
        CFG,
    );
    assert_pass(&timeout(&c, &inv(&["0", "1", "2"])));
    assert_fail(&timeout(&c, &inv(&["0", "2"])), "not a step");
}

#[test]
#[ignore = "requires pinned TLC"]
fn symbolic_powersets_match_invariant_deadlock_and_lasso_witnesses() {
    let big = "SUBSET {1, 3, 5, 7, 9, 11, 13}";
    let reordered = "SUBSET{13,11,9,7,5,3,1}";
    let spec = format!("Init == x = {big}\nNext == x' = SUBSET (1..9)\nInv == x = {big}");
    let c = model(&spec, CFG);
    let report = inv(&[reordered, "SUBSET (1 .. 9)"]);
    assert_pass(&c.check(&report));
    assert_pass(&timeout(&c, &report));
    assert_fail(&c.check(&inv(&[reordered, "SUBSET (1..8)"])), "not a step");

    let c = model(
        &format!("Init == x = {big}\nNext == FALSE /\\ x' = x"),
        "INIT Init NEXT Next",
    );
    let report = json!({"result":"deadlock","trace":steps(&path("Next", &[reordered]))});
    assert_pass(&c.check(&report));
    assert_pass(&timeout(&c, &report));

    let c = model(
        r"Init == x = SUBSET (1..9)
Next == x' = x
Spec == Init /\ [][Next]_x
Live == <>(x = {})",
        "SPECIFICATION Spec PROPERTY Live",
    );
    let report = lasso(
        "Live",
        &[],
        &path("Next", &["SUBSET {1,2,3,4,5,6,7,8,9}"]),
        "Stuttering",
    );
    assert_pass(&c.check(&report));
    assert_pass(&timeout(&c, &report));
}

#[test]
#[ignore = "requires pinned TLC"]
fn symbolic_sets_nest_inside_records_functions_and_products() {
    for (value, printed) in [
        (
            r#"[tag |-> [i \in 1..2 |-> SUBSET (1..7)]]"#,
            "[tag |-> (2 :> SUBSET (1 .. 7) @@ 1 :> SUBSET(1..7))]",
        ),
        (r"(1..150) \X (2..151)", r"1..150 \X 2..151"),
        ("[1..15 -> {0,1}]", "[1..15->{1, 0}]"),
        ("[a: 1..150, b: 2..151]", "[b : 2..151, a: 1..150]"),
        ("SUBSET {1,2}", "{{2},{},{1,2},{1}}"),
    ] {
        let c = model(
            &format!("Init == x = {value}\nNext == x' = x\nInv == x # x"),
            CFG,
        );
        let report = inv(&[printed]);
        assert_pass(&c.check(&report));
        assert_pass(&timeout(&c, &report));
    }
}

#[test]
#[ignore = "requires pinned TLC"]
fn exact_symbolic_search_witness_needs_no_walk() {
    let c = Counter::with_spec(
        "Probe",
        r#"---- MODULE Probe ----
EXTENDS TLC, Integers
VARIABLE x
Init == x = SUBSET (1..9)
Next == x' = [tag |-> SUBSET {1,3,5,7,9,11,13}]
Inv == TLCGet("level") < 2
====
"#,
        CFG,
    );
    let report = inv(&["SUBSET (1..9)", "[tag |-> SUBSET {13,11,9,7,5,3,1}]"]);
    assert_pass(&c.check(&report));
    assert_eq!(timeout(&c, &report).verdict, RowVerdict::Unavailable);
}

#[test]
fn unreadable_values_are_unavailable_before_comparison() {
    let c = model(LINE, CFG);
    for unreadable in [
        "SUBSET (1..",
        "SUBSET 3",
        "[1..4 -> ]",
        r"1..2 \X 3",
        "[tag |-> <opaque>]",
        "1 + 2",
        "{1,2} \\cup {3}",
        "(1 :> 2 @@ 1 :> 3)",
    ] {
        let row = c.check(&inv(&["0", unreadable, "2"]));
        assert_eq!(
            row.verdict,
            RowVerdict::Unavailable,
            "{unreadable}: {}",
            row.detail
        );
    }
}
