//! Startup and reference results checked against TLC 2026.11.28

use std::fmt::Write;
use std::fs;
use std::path::Path;
use warpspec_interp::{
    CompileRequest, CompileTarget, EffectGrant, Limits, Options, PossibleRegisters, Recorded,
    Report, RunConfig, StartupOutcome, Stop, Verdict, check, startup,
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
