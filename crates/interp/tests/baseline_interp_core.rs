use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_interp::{
    CheckError, InitDiagnostic, InitialContext, IntegerPolicy, InvariantErrorAt, Limits, NextCause,
    Options, Report, Verdict, check,
};
use warpspec_sema::JvmProperties;
use warpspec_value::TlcError;

fn run(body: &str, cfg: &str, options: &Options, modules: &[(&str, &str)]) -> Report {
    static CASE: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_{}_{}",
        std::process::id(),
        CASE.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    let spec = dir.join("M.tla");
    let config = dir.join("M.cfg");
    fs::write(&spec, format!("---- MODULE M ----\n{body}\n====\n")).unwrap();
    fs::write(
        &config,
        format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}"),
    )
    .unwrap();
    for (file, text) in modules {
        fs::write(dir.join(file), text).unwrap();
    }
    let checked = check(&spec, &config, options, Limits::default());
    fs::remove_dir_all(dir).unwrap();
    checked.unwrap()
}

fn counts(report: &Report) -> (u64, u64, u64) {
    let stats = &report.stats;
    (stats.generated, stats.distinct, stats.depth)
}

#[test]
fn a_modified_pure_module_uses_its_local_definitions() {
    let report = run(
        "EXTENDS Relation\nVARIABLE x\nInit == x = Local(0)\nNext == UNCHANGED x\nInv == x = 1",
        "INVARIANT Inv\n",
        &Options::default(),
        &[(
            "Relation.tla",
            "---- MODULE Relation ----\nLocal(a) == IF a = 0 THEN 1 ELSE 0\n====\n",
        )],
    );
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(counts(&report), (2, 1, 1));
}

#[test]
fn view_does_not_reduce_a_stored_function_guard_to_a_boolean() {
    let report = run(
        r"EXTENDS Integers
VARIABLES x, f
Init == x = 0 /\ f = <<[i \in 1..2 |-> TRUE \/ TRUE]>>[1]
Next == f[1] /\ x < 2 /\ x' = x + 1 /\ UNCHANGED f
View == x
Inv == x <= 2",
        "VIEW View\nINVARIANT Inv\n",
        &Options::default(),
        &[],
    );
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(counts(&report), (5, 3, 3));
}

#[test]
fn a_filtered_powerset_is_bounded_when_listed() {
    let body = r"EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
S == {E \in SUBSET (1..20) : \A e \in E : e > x}";
    let opts = Options {
        max_set_size: 10,
        ..Options::default()
    };
    let cfg = "INVARIANT Inv\n";
    let report = run(
        &format!("{body}\nInv == Cardinality(S) = 1048576"),
        cfg,
        &opts,
        &[],
    );
    assert!(matches!(
        report.verdict,
        Verdict::InvariantError {
            at: InvariantErrorAt::Initial(_),
            ..
        }
    ));
    assert_eq!(counts(&report), (1, 1, 1));
    assert_eq!(report.trace.unwrap().json["trace"][0]["vars"]["x"], 0);
    let report = run(&format!("{body}\nInv == {{1}} \\in S"), cfg, &opts, &[]);
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(counts(&report), (2, 1, 1));
}

/// TLC lists `UNION` and `\cup` into one vector that keeps every repeat a walk meets, and
/// -maxSetSize bounds the vector rather than the set
#[test]
fn a_flattened_union_is_bounded_by_the_entries_it_walks() {
    let body = r"EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = 1..2
Next == s' = s
C == (SUBSET s) \cup (SUBSET s)
T == {{5},{6},{7}}";
    for workers in [1, 2] {
        let opts = Options {
            max_set_size: 10,
            workers,
            ..Options::default()
        };
        for inv in [
            r"Cardinality(UNION {((SUBSET s) \cup (SUBSET s)), {{5},{6},{7}}}) = 7",
            r"Cardinality(UNION {C, T}) = 7",
            r"LET t == <<C>> IN Cardinality(t[1] \cup T) = 7",
            r"Cardinality(C) = 4 /\ Cardinality(C \cup T) = 7",
            r"LET r == [a |-> C, b |-> T] IN Cardinality(r.a \cup r.b) = 7",
            r"LET t == <<{y \in C : TRUE}>> IN Cardinality(UNION {t[1], T}) = 7",
        ] {
            let report = run(
                &format!("{body}\nInv == {inv}"),
                "INVARIANT Inv\n",
                &opts,
                &[],
            );
            assert!(
                matches!(
                    report.verdict,
                    Verdict::InvariantError {
                        message: CheckError::Raised(TlcError::Method(ref why)),
                        at: InvariantErrorAt::Initial(_),
                        ..
                    } if why == "Attempted to construct a set with too many elements (>10)."
                ),
                "{inv}: {:?}",
                report.verdict
            );
            assert_eq!(counts(&report), (1, 1, 1), "{inv}");
            let trace = report.trace.unwrap().json;
            assert_eq!(trace["trace"][0]["vars"]["s"], serde_json::json!([1, 2]));
        }
        for inv in [
            r"Cardinality(UNION {T, C}) = 7",
            r"LET c == C IN Cardinality(c) = 4 /\ Cardinality(c \cup T) = 7",
            r"LET t == <<C \cup (SUBSET s)>> IN {1} \in UNION {t[1]}",
            r#"[(({1} \X ((SUBSET s) \cup {"a"})) \ {}) -> {}] = {}"#,
        ] {
            let report = run(
                &format!("{body}\nInv == {inv}"),
                "INVARIANT Inv\n",
                &opts,
                &[],
            );
            assert_eq!(report.verdict, Verdict::Passed, "{inv}");
            assert_eq!(counts(&report), (2, 1, 1), "{inv}");
        }
    }
}

#[test]
fn a_recursive_function_checks_each_tuple_component_in_order() {
    let report = run(
        r"EXTENDS Integers, TLC
VARIABLE x
F[i \in 1..2, j \in 1..2] == IF i = 1 THEN TRUE ELSE F[1 :> 1]
Init == x = 0
Next == UNCHANGED x
Inv == F[x+2, 1]",
        "INVARIANT Inv\n",
        &Options::default(),
        &[],
    );
    assert!(
        matches!(
            report.verdict,
            Verdict::InvariantError {
                message: CheckError::Raised(TlcError::Eval(ref why)),
                at: InvariantErrorAt::Initial(_),
                ..
            } if why == "Index 1 out of bounds for length 1"
        ),
        "{:?}",
        report.verdict
    );
    assert_eq!(counts(&report), (1, 1, 1));
    assert_eq!(report.trace.unwrap().json["trace"][0]["vars"]["x"], 0);
}

#[test]
fn a_function_set_opens_product_factors_in_order() {
    let opts = Options {
        integers: IntegerPolicy::Tlc32,
        ..Options::default()
    };
    let check = |domain| {
        run(
            &format!(
                r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == <<x>> \notin [{domain} -> Nat]"
            ),
            "INVARIANT Inv\n",
            &opts,
            &[],
        )
    };
    let report = check(r"((-2147483647)..2147483647) \X (2..1)");
    assert!(matches!(report.verdict, Verdict::InvariantError { .. }));
    assert_eq!(counts(&report), (1, 1, 1));
    assert_eq!(report.trace.unwrap().json["trace"][0]["vars"]["x"], 0);
    let report = check(r"(2..1) \X ((-2147483647)..2147483647)");
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(counts(&report), (2, 1, 1));
}

#[test]
fn a_reached_disabled_composition_raises_in_next() {
    let opts = Options {
        jvm: JvmProperties::java(),
        ..Options::default()
    };
    let report = run(
        r"VARIABLE x
Init == x = 0
A == x' = 1
B == x' = 1
Next == IF x = 0 THEN A \cdot B ELSE UNCHANGED x",
        "",
        &opts,
        &[],
    );
    assert!(
        matches!(
            report.verdict,
            Verdict::NextError {
                cause: NextCause::Eval,
                ..
            }
        ),
        "{:?}",
        report.verdict
    );
    assert_eq!(counts(&report), (1, 1, 1));
    assert_eq!(report.trace.unwrap().json["trace"][0]["vars"]["x"], 0);
}

#[test]
fn an_error_forcing_a_shared_function_attaches_no_initial_state() {
    let report = run(
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET f == [i \in 1..2 |-> 1 \div (2-i)] IN f[1] = 1 /\ f = f /\ x <= 1",
        "INVARIANT Inv\n",
        &Options::default(),
        &[],
    );
    assert!(
        matches!(
            report.verdict,
            Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                ..
            }
        ),
        "{:?}",
        report.verdict
    );
    assert!(matches!(
        report.init_diagnostic,
        Some(InitDiagnostic::Evaluation { ref context, .. })
            if **context == InitialContext::Predicate
    ));
    assert_eq!(counts(&report), (1, 1, 1));
}

#[test]
fn a_filter_in_a_discarded_successor_does_not_print() {
    let report = run(
        r"EXTENDS Naturals, TLC
VARIABLES seen, t, n
Init == seen = {<<0, 0>>} \cup ({1} \X {2}) /\ t = {} /\ n = 0
Next == /\ PrintT(99)
        /\ t' = SUBSET {x \in seen : PrintT(x)}
        /\ n > 5
        /\ UNCHANGED <<seen, n>>",
        "",
        &Options::default(),
        &[],
    );
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(counts(&report), (1, 1, 1));
    assert_eq!(
        report.prints.in_phase(warpspec_interp::PrintPhase::Search),
        &[vec!["99".to_owned()]]
    );
}

#[test]
fn incomparable_cbor_keys_raise_on_the_first_initial_state() {
    let report = run(
        r"EXTENDS Naturals, CBOR, Sequences
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
R(i) == <<217,128,232,130,130,129,1,i,130,162,97,97,1,97,98,2,0>>
Inv == x # 0 \/ FromCBOR(<<217,1,2,130>> \o R(0) \o R(1)) = {}",
        "INVARIANT Inv\n",
        &Options::default(),
        &[],
    );
    assert!(
        matches!(
            report.verdict,
            Verdict::InvariantError {
                message: CheckError::Raised(TlcError::Module(_)),
                at: InvariantErrorAt::Initial(_),
                ..
            }
        ),
        "{:?}",
        report.verdict
    );
    assert_eq!(counts(&report), (1, 1, 1));
}
