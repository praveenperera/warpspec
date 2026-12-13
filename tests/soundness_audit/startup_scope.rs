//! What TLC computes before the first state, and which module's definition each name reads.
//! A LOCAL definition of an imported module, or one a LOCAL INSTANCE brings it, stays that
//! module's beside a root definition of the same name, Java operators included. TLC computes
//! every constant-level operator definition at startup, but never a THEOREM's statement and
//! never a temporal one, even one that reads an INSTANCE the interpreter does not expand; it
//! computes a parameterized INSTANCE's operators where an ASSUME applies them, and draws a
//! `RandomElement` of a constant definition once there. Every verdict, count and print here
//! was confirmed with TLC 2026.11.28

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, Verdict, arg, assert_verdict, assert_verdict_past, write_spec};

const INV_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

const NO_INV_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// A module defined beside the root that a LOCAL INSTANCE of `Helper` reads
const LIB: &str = "---- MODULE Lib ----\nEXTENDS Naturals\nTwice(n) == 2 * n\n====\n";

/// `Sum` LOCAL, and `Twice` and the Java `SetToSeqs` brought by LOCAL INSTANCEs, all of which
/// the root defines otherwise
const HELPER: &str = "---- MODULE Helper ----\nEXTENDS Naturals\nLOCAL INSTANCE Lib\nLOCAL INSTANCE SequencesExt\nLOCAL Sum(f) == f[1] + f[2]\nTotal(f) == Sum(f)\nQuad(n) == Twice(Twice(n))\nPerms(s) == SetToSeqs(s)\n====\n";

/// TLC: Helper's operators read its own `Sum`, `Twice` and `SetToSeqs` and the root reads its
/// own, so `Inv` holds (exit 0, 3 distinct, 3 generated). The compiled pipeline reads the
/// names as one and refuses; tier 0 keeps them apart
#[test]
fn a_local_or_locally_instantiated_definition_stays_in_its_module() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, Helper\nVARIABLE x\nSum(a, b) == a * b\nTwice(n) == n + 1\nSetToSeqs(s, F(_)) == {F(s)}\nInit == x = 1\nNext == x < 3 /\\ x' = x + 1\nInv == /\\ Total(<<x, 2>>) = x + 2\n       /\\ Sum(x, 3) = 3 * x\n       /\\ Quad(x) = 4 * x\n       /\\ Twice(x) = x + 1\n       /\\ Cardinality(Perms(1..x)) = IF x = 3 THEN 6 ELSE x\n       /\\ SetToSeqs(x, LAMBDA n : n + 1) = {x + 1}\n====\n";
    assert_verdict_past(
        "local_scope",
        tla,
        INV_CFG,
        &[("Lib", LIB), ("Helper", HELPER)],
        Verdict::Refused,
        Verdict::Ok(3, 3),
    );
}

/// TLC computes only operator definitions at startup: `Plain` prints there and a named
/// `ASSUME` prints once as TLC checks it, while a theorem's statement never runs (exit 0, 1
/// distinct, 2 generated)
#[test]
fn a_theorem_is_never_computed_at_startup() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nTHEOREM Shown == PrintT(\"theorem\") /\\ \\A S : S = S\nTHEOREM PlainTheorem == PrintT(\"theorem2\")\nASSUME NamedAssume == PrintT(\"assume\")\nPlain == PrintT(\"plain\")\nInit == x = 0\nNext == x' = x\n====\n";
    for b in BACKENDS {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, NO_INV_CFG);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
        assert_eq!(
            v["prints"],
            serde_json::json!(["\"plain\"", "\"assume\""]),
            "{b}: {v}"
        );
    }
}

/// TLC fails evaluating an ASSUME of an unbounded `\A` (exit 10, TLC 2026.11.28): the compiled
/// checks cannot evaluate it, so they refuse rather than pass, and the default check with
/// tier 0 on fails the assumption as TLC does
#[test]
fn an_unbounded_assumption_still_stops_the_check() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nASSUME \\A S : S = S\nInit == x = 0\nNext == x' = x\n====\n";
    assert_verdict_past(
        "unbounded_assume",
        tla,
        NO_INV_CFG,
        &[],
        Verdict::Refused,
        Verdict::Error(10),
    );
}

/// The parameterized instance `P(c)` that an ASSUME applies at startup: TLC finds `Test`
/// true (exit 0, 1 distinct, 2 generated), and `\E c \in 1..3 : P(c)!Bad` false (exit 10)
#[test]
fn an_assumption_applies_a_parameterized_instance() {
    let inner = "---- MODULE Inner ----\nEXTENDS Naturals\nCONSTANT N\nProp == N + N = 2 * N\nBad == N + 1 = N\n====\n";
    let spec = |assume: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nP(c) == INSTANCE Inner WITH N <- c\nTest == \\A c \\in 1..3 : P(c)!Prop\nASSUME {assume}\nInit == x = 0\nNext == x' = x\n====\n"
        )
    };
    assert_verdict(
        "param_instance_true",
        &spec("Test"),
        NO_INV_CFG,
        &[("Inner", inner)],
        Verdict::Ok(1, 2),
    );
    assert_verdict(
        "param_instance_false",
        &spec("\\E c \\in 1..3 : P(c)!Bad"),
        NO_INV_CFG,
        &[("Inner", inner)],
        Verdict::Error(10),
    );
}

/// `Refinement` is temporal, so TLC never computes it at startup, though it reads an
/// INSTANCE whose fairness the interpreter does not expand (exit 0, 4 distinct, 4 generated)
#[test]
fn a_temporal_definition_is_not_computed_at_startup() {
    let inner = "---- MODULE Inner ----\nEXTENDS Naturals\nVARIABLES a, d\nvars == <<a, d>>\nInit == a = 0 /\\ d = FALSE\nNext == a' = a + 1 /\\ d' = (a' > 2)\nSpec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nI == INSTANCE Inner WITH a <- x, d <- (x > 2)\nRefinement == I!Spec\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n====\n";
    assert_verdict(
        "temporal_instance",
        tla,
        NO_INV_CFG,
        &[("Inner", inner)],
        Verdict::Ok(4, 4),
    );
}

/// TLC draws the constant `C` once at startup and the search reads that draw, so whichever
/// it is, `Inv` holds (exit 0, 2 distinct, 3 generated)
#[test]
fn a_startup_draw_is_kept_for_the_search() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nC == RandomElement({1, 2})\nInit == x = C\nNext == x' = IF x = C THEN C + 2 ELSE C\nInv == x \\in {C, C + 2}\n====\n";
    assert_verdict("startup_draw", tla, INV_CFG, &[], Verdict::Ok(2, 3));
}

/// Without `-seed`, substituting a `RandomElement` operator for a constant declared in an
/// extended module (as `MCReachabilityTestRandomGraphs` does) is unobservable when computed
/// once vs per extending module, so tier 0 checks it with TLC's counts (0 distinct, 0
/// generated, exit 0) while the compiled pipeline still refuses it; a print in the same
/// substitution stays refused everywhere
#[test]
fn an_extended_constant_substituted_by_unseeded_random_draw_checks_on_tier0() {
    let base = "---- MODULE Base ----\nEXTENDS Naturals, TLC\nCONSTANT S\nTest == \\A n \\in S : n \\in 1..4\n====\n";
    let main =
        "---- MODULE M ----\nEXTENDS Base\nDraw == {RandomElement(1..4)}\nASSUME Test\n====\n";
    let cfg = "CONSTANT S <- Draw\n";
    assert_verdict_past(
        "extended_random_sub",
        main,
        cfg,
        &[("Base", base)],
        Verdict::Refused,
        Verdict::Ok(0, 0),
    );
}

/// Closed subexpressions inside parameterized operators that call `TLCSet` or `PrintT` must
/// not be memoized across calls in `ASSUME`, `Init` or `Next` (confirmed with TLC: `Inc`
/// exits 0 with 1 distinct, 2 generated; `Say` exits 0 with 2 distinct, 2 generated and
/// prints `"hi"` four times)
#[test]
fn closed_node_memoization_preserves_assume_tlcset_and_print() {
    let inc = "---- MODULE M ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\nInc(k) == (\\A i \\in {1} : TLCSet(1, TLCGetOrDefault(1, 0) + 1)) /\\ k = k\nASSUME Inc(1) /\\ Inc(2) /\\ TLCGet(1) = 2\nInit == x = 0\nNext == x' = x\n====\n";
    assert_verdict("closed_tlcset", inc, NO_INV_CFG, &[], Verdict::Ok(1, 2));

    let say = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nSay(k) == (\\A i \\in {1} : PrintT(\"hi\")) /\\ k = k\nASSUME Say(1) /\\ Say(2)\nInit == Say(3) /\\ x = 0\nNext == x = 0 /\\ Say(4) /\\ x' = 1\n====\n";
    for b in BACKENDS {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", say, NO_INV_CFG);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (2, 2, 2), "{b}: {v}");
        assert_eq!(
            v["prints"],
            serde_json::json!(["\"hi\"", "\"hi\"", "\"hi\"", "\"hi\""]),
            "{b}: {v}"
        );
    }
}

/// Large-interval set difference at TLC's `i32::MIN` and `i32::MAX` endpoints evaluates
/// to the empty set (confirmed with TLC: exit 0, 1 distinct, 2 generated)
#[test]
fn interval_difference_at_endpoints_matches_exact_set() {
    let tla = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nLo == -2147483647 - 1\nHi == 2147483647\nASSUME (Lo..(Lo + 1000005)) \\ (Lo..(Lo + 1000005)) = {}\nASSUME ((Hi - 1000005)..Hi) \\ ((Hi - 1000005)..Hi) = {}\nASSUME (Lo..Hi) \\ ((Lo + 1)..(Hi - 1)) = {Lo, Hi}\nInit == x = 0\nNext == x' = x\n====\n";
    assert_verdict(
        "interval_diff_endpoints",
        tla,
        NO_INV_CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// A cold check whose `ASSUME` depends on an unseeded `RandomElement` must never report a
/// cross-backend dispute when tier 0 and the compiled pipeline draw differently: both exit 0
/// and exit 10 are valid TLC outcomes
#[test]
fn unseeded_random_draw_in_assume_never_disputes_on_cold_check() {
    for target in [0, 1] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nC == RandomElement({{0, 1}})\nASSUME C = {target}\nInit == x = 0\nNext == x' = x\n====\n"
        );
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, NO_INV_CFG);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            "auto",
            "--no-cache",
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        assert!(
            code == Some(0) || code == Some(10),
            "target {target}: expected valid TLC exit 0 or 10 (no dispute), got {code:?}: {v}"
        );
        assert!(
            !v.to_string().contains("the two disagree"),
            "target {target}: unexpected dispute: {v}"
        );
    }
}

/// Subexpression selections (`T!1`, `A!1`, `Def!1`) are not operator definitions TLC computes
/// at startup, and a theorem in an instantiated module does not hide an operator of the same
/// name in the root module (confirmed with TLC: `d1`, `d2`, `a1`, `a2`; and `foo`)
#[test]
fn selections_are_not_computed_at_startup_and_theorems_stay_module_scoped() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nTHEOREM T == PrintT(\"t1\") /\\ PrintT(\"t2\")\nASSUME A == PrintT(\"a1\") /\\ PrintT(\"a2\")\nDef == PrintT(\"d1\") /\\ PrintT(\"d2\")\nInit == x = 0 /\\ (IF x = 1 THEN T!1 /\\ A!1 /\\ Def!1 ELSE TRUE)\nNext == x' = x\n====\n";
    for b in BACKENDS {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, NO_INV_CFG);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
        assert_eq!(
            v["prints"],
            serde_json::json!(["\"d1\"", "\"d2\"", "\"a1\"", "\"a2\""]),
            "{b}: {v}"
        );
    }

    let base =
        "---- MODULE Base ----\nEXTENDS Naturals, TLC\nTHEOREM Foo == PrintT(\"foo\")\n====\n";
    let main = "---- MODULE M ----\nEXTENDS Naturals, TLC\nB == INSTANCE Base\nVARIABLE x\nFoo == PrintT(\"foo\")\nInit == x = 0\nNext == x' = x\n====\n";
    for b in BACKENDS {
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::write(dir.path().join("Base.tla"), base).expect("write Base");
        let (spec, conf) = write_spec(dir.path(), "M", main, NO_INV_CFG);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["\"foo\""]), "{b}: {v}");
    }
}

/// With seed 1 TLC processes Lib before M, including its LOCAL draw. A named
/// instance draws again at its declaration, while a bare one reuses Lib's value
#[test]
fn parameter_free_instance_draws_require_module_order() {
    use crate::support::{tlc, write_module};
    for (local, instance, value) in [
        ("LOCAL H == RandomElement(1..1000)", "INSTANCE Lib", "L"),
        ("", "I == INSTANCE Lib", "I!L"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        write_module(
            dir.path(),
            "Lib",
            &format!("EXTENDS Naturals, TLC\n{local}\nL == RandomElement(1..1000)"),
        );
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nB == RandomElement(1..1000)\n{instance}\nC == RandomElement(1..1000)\nInit == x = <<B, {value}, C>>\nNext == x' = x\nInv == x = <<0>>\n====\n"
        );
        write_spec(
            dir.path(),
            "M",
            &module,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, text) = tlc(dir.path(), backend, &["-seed", "1", "M"]);
            assert_eq!(code, Some(1), "{backend}: {text}");
            assert!(
                text.contains("parameter-free INSTANCE"),
                "{backend}: {text}"
            );
        }
    }
}

#[test]
fn non_boolean_init_keeps_prints_in_check_reports() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "M",
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == PrintT(\"hello\") /\\ x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_x /\\ (1 + 1)\n====\n",
        "SPECIFICATION Spec\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for as_json in [true, false] {
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
            ];
            if as_json {
                args.push("--json");
            }
            let out = run(&args);
            let text = String::from_utf8_lossy(&out.stdout);
            assert_eq!(out.status.code(), Some(75), "{backend}: {text}");
            if as_json {
                assert_eq!(
                    json(&out)["prints"],
                    serde_json::json!(["\"hello\"", "\"hello\""]),
                    "{text}"
                );
            } else {
                assert_eq!(text.matches("\"hello\"").count(), 2, "{text}");
            }
        }
    }
}
