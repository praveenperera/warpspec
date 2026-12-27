//! Startup and reference results checked against TLC 2026.11.28

use std::fmt::Write;
use std::fs;
use std::path::Path;
use warpspec_interp::{
    CompileRequest, CompileTarget, ConfigError, ConfigFault, EffectGrant, InitStep, Limits,
    Options, PossibleRegisters, Postconditions, Recorded, Report, RunConfig, StartupOutcome, Stop,
    Verdict, check, startup,
};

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
    assert_eq!(r.prints.values(), [vec!["\"from_foo\""]]);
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

/// `ConstTrue` folds to TRUE at startup, though evaluating it again would give FALSE
const FOLDED: &str = "---- MODULE M ----
EXTENDS TLC, TLCExt, Naturals
VARIABLE x
ConstTrue == TLCGetOrDefault(1, TRUE)
ASSUME TLCSet(1, FALSE)
Below == x < 150
Step == x' # 149
Init == x \\in 0..99
Next == x' = x + 100 \\/ x' = (x + 1) % 200
Safe == x # 160
====
";

/// A module whose always-TRUE constraints sit above the level their field allows
const LEVELS: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Prime == TRUE \\/ x' = 0
Temp == TRUE \\/ []TRUE
Init == x = 0
Next == x' = 1 - x
Safe == x = 0
====
";

fn in_dir<T>(spec: &str, cfg: &str, run: impl FnOnce(&Path, &Path) -> T) -> T {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_startup_constraints_{}_{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    fs::create_dir_all(&dir).unwrap();
    let (tla, config) = (dir.join("M.tla"), dir.join("M.cfg"));
    fs::write(&tla, spec).unwrap();
    fs::write(&config, cfg).unwrap();
    let out = run(&tla, &config);
    fs::remove_dir_all(dir).unwrap();
    out
}

fn on_workers(spec: &str, cfg: &str, workers: u32) -> Result<Report, Stop> {
    let options = Options {
        workers,
        ..Options::default()
    };
    in_dir(spec, cfg, |tla, config| {
        check(tla, config, &options, Limits::default())
    })
}

/// The state constraints and then the action constraints a compiler asks, by cfg name
fn compiled_names(spec: &str, cfg: &str) -> [Vec<Option<String>>; 2] {
    in_dir(spec, cfg, |tla, config| {
        let run = RunConfig::recorded(Options::default(), Limits::default());
        startup::<Recorded, _>(tla, config, run, |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("startup settled the check")
            };
            let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));
            let input = (ready.snapshot().unwrap().compiler_input(request)).unwrap();
            let owned = |names: Vec<Option<&str>>| {
                names.into_iter().map(|n| n.map(str::to_owned)).collect()
            };
            let (state, action) = input.constraint_names();
            Ok([owned(state), owned(action)])
        })
        .unwrap()
    })
}

/// TLC never asks a constraint its startup replaced with TRUE, and asks the ones after it. The
/// levels are wide enough for the workers, whose machines take the coordinator's set
#[test]
fn a_folded_constraint_is_dropped_on_every_worker_and_the_next_one_kept() {
    let kept =
        "INIT Init\nNEXT Next\nCONSTRAINTS ConstTrue Below\nACTION_CONSTRAINTS ConstTrue Step\n";
    let violated =
        "INIT Init\nNEXT Next\nCONSTRAINT ConstTrue\nACTION_CONSTRAINT ConstTrue\nINVARIANT Safe\n";
    for workers in [1, 4] {
        // TLC with one worker: exit 0, 398 generated, 149 distinct, depth 2
        let r = on_workers(FOLDED, kept, workers).unwrap();
        assert_eq!(r.verdict, Verdict::Passed, "{workers} workers");
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (398, 149, 2),
            "{workers} workers"
        );
        // TLC with one worker: exit 12, 221 generated, 161 distinct, 60 -> 160
        let r = on_workers(FOLDED, violated, workers).unwrap();
        assert_eq!(
            r.verdict,
            Verdict::Violated {
                invariant: "Safe".into()
            },
            "{workers} workers"
        );
        assert_eq!(
            (r.stats.generated, r.stats.distinct),
            (221, 161),
            "{workers} workers"
        );
        let trace = r.trace.unwrap();
        let xs: Vec<_> = (trace.json["trace"].as_array().unwrap().iter())
            .map(|s| s["vars"]["x"].as_i64().unwrap())
            .collect();
        assert_eq!(xs, [60, 160], "{workers} workers");
    }
}

/// A compiler is given the constraints the search asks, each with its own name, whichever of
/// the cfg's startup dropped before it
#[test]
fn a_compiler_reads_the_kept_constraints_under_their_own_names() {
    let some = |n: &str| Some(n.to_owned());
    let names = |fields: &str| compiled_names(FOLDED, &format!("INIT Init\nNEXT Next\n{fields}"));
    assert_eq!(
        names("CONSTRAINTS ConstTrue Below\nACTION_CONSTRAINTS ConstTrue Step\n"),
        [vec![some("Below")], vec![some("Step")]]
    );
    assert_eq!(
        names("CONSTRAINT ConstTrue\nACTION_CONSTRAINT ConstTrue\n"),
        [vec![], vec![]]
    );
    // the tracking predicates follow the kept constraints and have no name of their own
    assert_eq!(
        names(
            "CONSTRAINTS ConstTrue Below\nACTION_CONSTRAINT ConstTrue\n_POSSIBLE Safe\n_POSSIBLE Step\n"
        ),
        [vec![some("Below"), None], vec![None]]
    );
}

/// `_POSSIBLE` counts what the kept constraints let through, beside one startup dropped
#[test]
fn possible_predicates_are_tracked_beside_a_folded_constraint() {
    let spec = "---- MODULE M ----
EXTENDS TLC, TLCExt, Naturals
VARIABLE x
ConstTrue == TLCGetOrDefault(1, TRUE)
ASSUME TLCSet(1, FALSE)
RealConstraint == x < 2
Init == x = 0
Next == x' = x + 1
AtOne == x = 1
Moved == x' = 1
====
";
    // TLC: exit 0, 3 generated, 2 distinct, depth 2
    let r = on_workers(
        spec,
        "INIT Init\nNEXT Next\nCONSTRAINTS ConstTrue RealConstraint\nACTION_CONSTRAINT ConstTrue\n\
         _POSSIBLE AtOne\n_POSSIBLE Moved\nCHECK_DEADLOCK FALSE\n",
        1,
    )
    .unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (3, 2, 2)
    );
    let Some(PossibleRegisters::Counts { explorer, .. }) = r.possible else {
        panic!("expected _POSSIBLE counts, got {:?}", r.possible)
    };
    assert_eq!(
        explorer,
        Some([("AtOne".to_owned(), 1), ("Moved".to_owned(), 1)].into())
    );
}

/// Startup folds no body above constant level, even one that is always TRUE: TLC prints
/// `PrintT("p") /\ (TRUE \/ x' = 0)` once per state. So such a constraint is never dropped, and
/// one above its field's level stays refused
#[test]
fn a_constraint_above_its_fields_level_is_not_taken_for_a_folded_one() {
    for (field, name) in [
        ("CONSTRAINT", "Prime"),
        ("CONSTRAINT", "Temp"),
        ("ACTION_CONSTRAINT", "Temp"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\n{field} {name}\nINVARIANT Safe\n");
        let refused = format!("the {field} {name} exceeds");
        let r = on_workers(LEVELS, &cfg, 1);
        assert!(
            matches!(&r, Err(Stop::Unsupported(why)) if why.starts_with(&refused)),
            "{field} {name}: {r:?}"
        );
    }
}

/// Processing a constraint discards a module-scoped binding on its body even where the written
/// body is TRUE: TLC exits 12 with either constraint below and 0 without it. The binding stays
/// refused there, and the same cfg without the constraint is answered
#[test]
fn a_constant_true_constraint_over_a_scoped_binding_is_refused() {
    let spec = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
F == FALSE
C == TRUE
Init == x = 0
Next == x' = 1 - x
Inv == C => x = 0
====
";
    let base = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT C <- [M] F\n";
    for field in ["CONSTRAINT", "ACTION_CONSTRAINT"] {
        let r = on_workers(spec, &format!("{base}{field} C\n"), 1);
        let refused = format!("the {field} C, whose body a module-scoped cfg binding binds");
        assert!(
            matches!(&r, Err(Stop::Unsupported(why)) if why.starts_with(&refused)),
            "{field}: {r:?}"
        );
    }
    let r = on_workers(spec, base, 1).unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.generated, r.stats.distinct), (3, 2));
}

/// TLC evaluates an initial predicate startup left in place even where the spec has no
/// variables: over the one empty state, which Next then expands. It finds no state only where
/// every conjunct of the SPECIFICATION was a constant startup computed. Every answer is TLC
/// 2026.11.28's
#[test]
fn an_initial_predicate_over_no_variables_is_evaluated() {
    let answer = |body: &str, cfg: &str| {
        let spec = format!("---- MODULE M ----\nEXTENDS Naturals, TLC\n{body}\n====\n");
        let r = on_workers(&spec, cfg, 1).unwrap_or_else(|e| panic!("{body}: {e:?}"));
        let counts = (r.stats.generated, r.stats.distinct, r.stats.depth);
        (r, counts)
    };
    let spec = "SPECIFICATION Spec\n";

    // exit 75 with no state counted, whether the failing conjunct is written in place, beside a
    // Next or named by INIT
    let bad = "Assert(FALSE, \"bad\")";
    for (body, cfg) in [
        (format!("Spec == {bad}"), spec),
        (format!("Spec == {bad} /\\ [][FALSE]_<<>>"), spec),
        (format!("Init == {bad}"), "INIT Init\n"),
        (
            format!("Spec == {bad}\nInv == TRUE"),
            "SPECIFICATION Spec\nINVARIANT Inv\n",
        ),
        (
            format!("Spec == {bad}\nP == TRUE"),
            "SPECIFICATION Spec\nPROPERTY P\n",
        ),
        ("Spec == 1 \\div 0".to_owned(), spec),
        ("Spec == (1 + 1) /\\ [][TRUE]_<<>>".to_owned(), spec),
    ] {
        let (r, counts) = answer(&body, cfg);
        assert!(
            matches!(
                r.verdict,
                Verdict::InitError {
                    at: InitStep::Predicate,
                    ..
                }
            ),
            "{body}: {:?}",
            r.verdict
        );
        assert_eq!(counts, (0, 0, 0), "{body}");
        assert!(r.trace.is_none(), "{body}");
    }

    // TLC exits 75 here too, but which conjuncts are initial predicates then depends on what
    // startup failed to compute, so a named one stays refused
    let r = on_workers(
        &format!("---- MODULE M ----\nEXTENDS TLC\nA == {bad}\nSpec == A\n====\n"),
        spec,
        1,
    );
    assert!(
        matches!(&r, Err(Stop::Unsupported(why)) if why.starts_with("the SPECIFICATION's conjunct A")),
        "{r:?}"
    );

    // a predicate that holds gives the empty state
    for (body, want) in [
        ("Spec == 1 = 1 /\\ [][TRUE]_<<>>", (2, 1, 1)),
        ("Next == 1 = 1\nSpec == 1 = 1 /\\ [][Next]_<<>>", (2, 1, 1)),
        ("Spec == 1 = 2 /\\ [][TRUE]_<<>>", (0, 0, 0)),
        ("Init == 1 = 1\nSpec == Init /\\ [][FALSE]_<<>>", (0, 0, 0)),
        ("Spec == [][FALSE]_<<>>", (0, 0, 0)),
        ("Spec == (1 = 1 \\/ 2 = 2) /\\ [][TRUE]_<<>>", (3, 1, 1)),
        (
            "Spec == 1 = 1 /\\ [][\\E i \\in 1..2 : TRUE]_<<>>",
            (3, 1, 1),
        ),
        // Next is never evaluated without an initial state
        ("Spec == [][Assert(FALSE, \"n\")]_<<>>", (0, 0, 0)),
        ("Spec == [][1 + 1]_<<>>", (0, 0, 0)),
        (
            "Spec == [][\\E i \\in 1..(1 \\div 0) : TRUE]_<<>>",
            (0, 0, 0),
        ),
    ] {
        let (r, counts) = answer(body, spec);
        assert_eq!(r.verdict, Verdict::Passed, "{body}");
        assert_eq!(counts, want, "{body}");
    }
    let (r, counts) = answer("Spec == 1 = 1 /\\ [][FALSE]_<<>>", spec);
    assert_eq!(r.verdict, Verdict::Deadlock);
    assert_eq!(counts, (1, 1, 1));
    let (r, counts) = answer("Spec == 1 = 1 /\\ [][Assert(FALSE, \"n\")]_<<>>", spec);
    assert!(
        matches!(r.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.verdict
    );
    assert_eq!(counts, (1, 1, 1));
    let (r, _) = answer("ASSUME TLCSet(1, 0)\nSpec == TLCSet(1, 5)", spec);
    assert_eq!(r.verdict, Verdict::NoNextAction);

    let (r, counts) = answer(
        "Spec == 1 = 1 /\\ [][TRUE]_<<>>\nC == TLCGet(\"level\") > 5",
        "SPECIFICATION Spec\nCONSTRAINT C\n",
    );
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts, (1, 0, 1));

    // the level tells the empty state from its successors
    let levels = "Init == TLCGet(\"level\") = 0\nNext == TLCGet(\"level\") < 3\n\
                  Inv == TLCGet(\"level\") < 1";
    let (r, counts) = answer(levels, "INIT Init\nNEXT Next\n");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts, (2, 1, 1));
    let (r, _) = answer(levels, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_eq!(
        r.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );

    // Init prints once, and startup once before it where it computes the SPECIFICATION as a
    // constant definition. The pass in which TLC places an error is not shown
    let (r, counts) = answer("Spec == PrintT(\"s\") /\\ [][TRUE]_<<>>", spec);
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(counts, (2, 1, 1));
    assert_eq!(r.prints.values(), [["\"s\""]]);
    let (r, counts) = answer("Spec == PrintT(\"s\") /\\ 1 \\div 0 = 1", spec);
    assert!(
        matches!(r.verdict, Verdict::InitError { .. }),
        "{:?}",
        r.verdict
    );
    assert_eq!(counts, (0, 0, 0));
    assert_eq!(r.prints.values(), [["\"s\""]; 2]);
}

/// A definition that reads the LOCAL one of an instantiated module computes it once at startup,
/// and Init reads the value it kept (TLC 2026.11.28 prints each line once)
#[test]
fn an_instantiated_local_definition_prints_once() {
    for (body, z, prints) in [
        (
            "INSTANCE Z\nCONSTANT K\nVARIABLE x\nInit == x = 1 /\\ Bar\nInv == x = 1",
            "EXTENDS TLC\nLOCAL Foo == PrintT(\"foo\")\nBar == Foo",
            vec!["\"foo\""],
        ),
        (
            "EXTENDS TLC\nINSTANCE Z\nCONSTANT K\nVARIABLE x\nFoo == PrintT(\"rootfoo\")\n\
             Init == x = 1 /\\ Bar /\\ Foo\nInv == x = 1",
            "EXTENDS TLC\nLOCAL Foo == PrintT(\"zfoo\")\nBar == Foo",
            vec!["\"zfoo\"", "\"rootfoo\""],
        ),
    ] {
        let r = passed(body, z, "K = 0");
        assert_eq!(r.prints.into_values().concat(), prints, "{body}");
    }
}

#[test]
fn no_actions_leave_configured_postconditions_unchecked() {
    let spec = r#"---- MODULE M ----
EXTENDS Integers, TLC
EmptyInit == TLCGet("level") < 0
Bad == TLCGet("distinct") = 0 /\ Print("post", FALSE)
====
"#;
    for (cfg, expected) in [
        ("INIT EmptyInit", Postconditions::None),
        ("INIT EmptyInit\nPOSTCONDITION Bad", Postconditions::NotRun),
    ] {
        let r = on_workers(spec, cfg, 1).unwrap();
        assert_eq!(r.verdict, Verdict::Passed);
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (0, 0, 0)
        );
        assert!(r.trace.is_none() && r.prints.values().is_empty());
        assert_eq!(r.finalized.unwrap().postconditions, expected);
    }
}

/// With no variables and no initial predicate, TLC requires one for an INVARIANT or PROPERTY
/// startup did not drop as TRUE, and finds no state where it dropped them all. Every answer is
/// TLC 2026.11.28's
#[test]
fn checks_over_no_variables_need_an_initial_predicate() {
    let spec = |conjunct: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nA == TRUE\nSpec == {conjunct}[][FALSE]_<<>>\n\
             Yes == TRUE\nNo == FALSE\nT == <>(1 = 1)\nS == TLCGet(\"level\") < 9\n\
             Post == PrintT(\"post\")\n====\n"
        )
    };
    let run = |conjunct: &str, fields: &str| {
        on_workers(&spec(conjunct), &format!("SPECIFICATION Spec\n{fields}"), 1)
    };
    for (conjunct, fields) in [
        ("", "INVARIANT Yes\n"),
        ("A /\\ ", "INVARIANT Yes\n"),
        ("", "PROPERTY Yes\nCONSTRAINT S\n"),
    ] {
        let r = run(conjunct, fields).unwrap();
        assert_eq!(r.verdict, Verdict::Passed, "{fields}");
        assert_eq!(
            (r.stats.generated, r.stats.distinct, r.stats.depth),
            (0, 0, 0),
            "{fields}"
        );
        assert_eq!(r.prints.values(), [["\"post\""]], "{fields}");
    }
    // the stop itself, apart from what startup printed before it
    let stopped = |conjunct: &str, fields: &str| match run(conjunct, fields).unwrap_err() {
        Stop::Startup { stop, .. } => *stop,
        stop => stop,
    };
    let missing = "The configuration file did not specify the initial state predicate.";
    for (conjunct, fields) in [
        ("A /\\ ", "INVARIANT S\n"),
        ("", "PROPERTY T\n"),
        ("", "PROPERTIES Yes T\n"),
        ("", "INVARIANT S\nPOSTCONDITION Post\n"),
        ("", "PROPERTY T\n_POSSIBLE S\n"),
    ] {
        assert_eq!(
            stopped(conjunct, fields),
            Stop::Config(ConfigError::new(ConfigFault::MissingInit, missing)),
            "{fields}"
        );
    }
    let r = stopped("", "INVARIANT No\n");
    assert!(matches!(r, Stop::ConstantCheck { .. }), "{r:?}");
    // TLC resolves the constant postcondition only after the empty search
    let r = run("", "PROPERTY Yes\nPOSTCONDITION Post\n").unwrap();
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!(
        (r.stats.generated, r.stats.distinct, r.stats.depth),
        (0, 0, 0)
    );
    assert_eq!(r.prints.values(), [["\"post\""]]);
    assert!(matches!(
        r.finalized.unwrap().postconditions,
        Postconditions::Unresolved { name, .. } if name == "Post"
    ));
}
