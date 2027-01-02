//! What TLC computes before the first state, and which module's definition each name reads.
//! A LOCAL definition of an imported module, or one a LOCAL INSTANCE brings it, stays that
//! module's beside a root definition of the same name, Java operators included. TLC computes
//! every constant-level operator definition at startup, but never a THEOREM's statement and
//! never a temporal one, even one that reads an INSTANCE the interpreter does not expand; it
//! computes a parameterized INSTANCE's operators where an ASSUME applies them, and draws a
//! `RandomElement` of a constant definition once there. Every verdict, count and print here
//! was confirmed with TLC 2026.11.28

use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced, transcript};
use crate::harness::{AUTO_COLD, counts, json, run};
use crate::startup_checks::assert_unsupported;
use crate::support::{
    BACKENDS, Run, Tlc, Verdict, arg, assert_report, assert_verdict, assert_verdict_past,
    check_every_run, tlc, write_spec,
};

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

/// A LOCAL operator sign, a LOCAL named as a standard operator and the LOCALs of a module a
/// named INSTANCE extends each stay with the module that wrote them, and reach no module it
/// instantiates
#[test]
fn local_signs_and_standard_names_stay_in_their_module() {
    type Module<'a> = (&'a str, &'a str);
    let cases: [(&str, &str, &[Module<'_>]); 4] = [
        (
            "signs",
            "EXTENDS Integers, Lib\na ++ b == a + b\nASSUME Val = 103 /\\ 1 ++ 2 = 3 /\\ -2 = 0 - 2",
            &[(
                "Lib",
                "EXTENDS Naturals\nLOCAL a ++ b == a + b + 10\nLOCAL -. a == 100 - a\nVal == (1 ++ 2) + -10",
            )],
        ),
        (
            "standard name",
            "EXTENDS Sequences, Lib\nASSUME Val = 5 /\\ Len(<<1, 2>>) = 2",
            &[("Lib", "LOCAL Len(s) == 5\nVal == Len(<<1, 2>>)")],
        ),
        (
            "extended by an instance",
            "EXTENDS Naturals\nI == INSTANCE Child\nASSUME I!Value = 2 /\\ I!Scale(0) = 2 /\\ I!Both = 5",
            &[
                (
                    "Parent",
                    "EXTENDS Naturals\nLOCAL Scale(v) == v + 1\nLOCAL a ** b == a + b\nValue == Scale(1)",
                ),
                (
                    "Child",
                    "EXTENDS Parent, Naturals\nScale(v) == v + 2\na ** b == a * b\nBoth == Value + (1 ** 3)",
                ),
            ],
        ),
        (
            "around an instance",
            "EXTENDS Wrap\na + b == 8\nASSUME Read = 4 /\\ 1 + 1 = 8",
            &[
                (
                    "Wrap",
                    "LOCAL a + b == 7\nLOCAL Len(s) == 9\nI == INSTANCE Lib\nRead == I!Read",
                ),
                (
                    "Lib",
                    "EXTENDS Naturals, Sequences\nRead == 1 + 2 + Len(<<1>>)",
                ),
            ],
        ),
    ];
    for (what, root, others) in cases {
        let module = |name: &str, body: &str| format!("---- MODULE {name} ----\n{body}\n====\n");
        let root = format!("{root}\nVARIABLE x\nInit == x = 0\nNext == x' = x");
        let others: Vec<_> = (others.iter())
            .map(|(name, body)| (*name, module(name, body)))
            .collect();
        let others: Vec<_> = others.iter().map(|(n, t)| (*n, t.as_str())).collect();
        assert_verdict(
            what,
            &module("M", &root),
            NO_INV_CFG,
            &others,
            Verdict::Ok(1, 2),
        );
    }
}

/// Startup computes the definitions in the module's order: one that reads a file before the
/// next writes it holds the old content, and one a cfg substitution needed early is computed
/// again in its own place, after the write
#[test]
fn startup_reads_and_writes_a_file_in_definition_order() {
    let cases = [
        (
            "Old == JsonDeserialize(File)\nNew == JsonSerialize(File, <<2>>)\nASSUME Old = <<1>>",
            "",
        ),
        (
            "CONSTANT C\nUpdate == JsonSerialize(File, <<2>>)\nGet == JsonDeserialize(File)\nRep == IF Get = <<1>> THEN 0 ELSE 1\nASSUME Get = <<2>>",
            "CONSTANT C <- Rep\n",
        ),
    ];
    for (body, substitution) in cases {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().expect("temp dir");
            let file = dir.path().join("kept.json");
            std::fs::write(&file, "[1]").expect("write the old file");
            let tla = format!(
                "---- MODULE M ----\nEXTENDS Naturals, Json\nVARIABLE x\nFile == {:?}\n{body}\nInit == x = 0\nNext == x' = x\n====\n",
                arg(&file)
            );
            let cfg = format!("{NO_INV_CFG}{substitution}");
            let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {body}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{backend}: {body}: {v}");
            let after = std::fs::read_to_string(&file).expect("read the file");
            assert_eq!(after, "[2]", "{backend}: {body}");
        }
    }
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
    assert_verdict("unbounded_assume", tla, NO_INV_CFG, &[], Verdict::Error(10));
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

fn register_spec(body: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{body}\n====\n"
    )
}

fn register_case(backend: &str, body: &str, cfg: &str, exit: i32) -> serde_json::Value {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", &register_spec(body), cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{backend}: {body}: {v}");
    v
}

/// TLC keeps TRUE for a named write before a checker exists. The register stays unset
/// even when the key comes through a parameter
#[test]
fn a_folded_named_write_has_no_checker() {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for def in [
            r#"Dropped == TLCSet("s:d", 3)"#,
            "Set(k) == TLCSet(k, 3)\nDropped == Set(\"s:d\")",
        ] {
            let body = format!("{def}\nASSUME Dropped /\\ TLCGet(\"s:d\") = 3");
            let v = register_case(backend, &body, NO_INV_CFG, 10);
            assert_eq!(v["error"]["kind"], "assumption", "{v}");
            let message = v["error"]["message"].as_str().unwrap();
            let (at, why) = message
                .strip_prefix("ASSUME at ")
                .and_then(|m| m.split_once(": "))
                .unwrap_or_else(|| panic!("{v}"));
            assert_eq!(why, "TLCGet(s:d) was undefined.", "{v}");
            assert!(v["trace"].is_null(), "{v}");
            let dir = tempfile::tempdir().unwrap();
            write_spec(dir.path(), "M", &register_spec(&body), NO_INV_CFG);
            let (exit, text) = tlc(dir.path(), backend, &["-tool", "M"]);
            assert_eq!(exit, Some(10), "{text}");
            assert!(text.contains("@!@!@STARTMSG 2105:"), "{text}");
            assert!(
                text.contains(&format!("\nEvaluating assumption {at} failed.\n{why}\n")),
                "{text}"
            );
        }

        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", &register_spec("ASSUME FALSE"), NO_INV_CFG);
        let (exit, text) = tlc(dir.path(), backend, &["-tool", "M"]);
        assert_eq!(exit, Some(10), "{text}");
        assert!(text.contains("@!@!@STARTMSG 2104:"), "{text}");
        assert!(
            text.lines()
                .any(|line| line.starts_with("Assumption ") && line.ends_with(" is false.")),
            "{text}"
        );

        let inv = r#"Dropped == TLCSet("s:d", 3)
Inv == Dropped /\ TLCGetOrDefault("s:d", 0) = 0"#;
        let v = register_case(backend, inv, INV_CFG, 0);
        assert_eq!(counts(&v), (1, 2, 1), "{v}");

        let inv = &inv.replace("Inv == ", "Inv == x = 0 /\\ ");
        if matches!(backend, AUTO_COLD | "interp") {
            let v = register_case(backend, inv, INV_CFG, 0);
            assert_eq!(v["cpu_backend"], "interp", "{v}");
            assert_eq!(counts(&v), (1, 2, 1), "{v}");
        } else {
            let v = register_case(backend, inv, INV_CFG, 1);
            assert_eq!(v["error"]["kind"], "generation", "{v}");
        }
    }
}

/// An inline write runs after the checker starts. A numeric write fails to fold, so
/// TLC retries its whole definition at each use, including preceding named writes. A compiled
/// search declines an invariant that makes one
#[test]
fn a_register_write_at_use_reaches_the_checker() {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for body in [
            r#"ASSUME TLCSet("s:d", 3) /\ TLCGet("s:d") = 3"#,
            r#"Write == TLCSet(1, 3)
ASSUME Write /\ TLCGet(1) = 3 /\ TLCSet(1, 8) /\ Write /\ TLCGet(1) = 3"#,
            r#"Write == TLCSet("s:d", 3) /\ TLCSet(1, 5)
ASSUME Write /\ TLCGet("s:d") = 3"#,
        ] {
            let v = register_case(backend, body, NO_INV_CFG, 0);
            assert_eq!(counts(&v), (1, 2, 1), "{v}");
        }
        let body = r"Write == TLCSet(1, 3)
Inv == Write
ASSUME TLCGetOrDefault(1, 0) = 0";
        let violating = r"Write == TLCSet(1, 3)
Inv == Write /\ FALSE";
        if forced(backend) {
            for body in [body, violating] {
                let v = register_case(backend, body, INV_CFG, 1);
                Decline::RegisterOutsideWalk.assert(&format!("{backend}: {body}"), Some(1), &v);
            }
            continue;
        }
        let v = register_case(backend, body, INV_CFG, 0);
        Answer::new(0, (1, 2, 1)).assert(backend, Some(0), &v);

        let v = register_case(backend, violating, INV_CFG, 12);
        Answer::initial(12, &["x = 0"]).assert(backend, Some(12), &v);
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
    }
}

/// A failed definition remains a disjunction in Init. Both branches produce x = 0
/// and each sets the register. A named write folded to TRUE leaves one branch and no value
#[test]
fn only_a_folded_write_merges_initial_branches() {
    for (key, generated, prints) in [
        ("1", 3, serde_json::json!(["3", "4"])),
        (r#""s:d""#, 2, serde_json::json!(["0"])),
    ] {
        let body = format!(
            r"Write == TLCSet({key}, 3) \/ TLCSet({key}, 4)
Start == Write /\ x = 0 /\ PrintT(TLCGetOrDefault({key}, 0))"
        );
        let cfg = "INIT Start\nNEXT Next\n";
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            if matches!(backend, AUTO_COLD | "interp") {
                let v = register_case(backend, &body, cfg, 0);
                assert_eq!(counts(&v), (1, generated, 1), "{v}");
                assert_eq!(v["prints"], prints, "{v}");
            } else {
                let v = register_case(backend, &body, cfg, 1);
                assert_eq!(v["error"]["kind"], "generation", "{v}");
                assert_eq!(v["prints"], serde_json::json!([]), "{v}");
            }
        }
    }
}

/// TLC passes both specifications (exit 0, 1 distinct, 2 generated). A check can discharge a
/// constant SPECIFICATION conjunct only when it has its startup value, and a numeric write that
/// failed then cannot be retried while reading the cfg, so every backend refuses it
#[test]
fn a_specification_requires_a_folded_conjunct() {
    for (key, refused) in [("1", true), (r#""s:d""#, false)] {
        let body = format!(
            r"Write == TLCSet({key}, 3)
Spec == Write /\ Init /\ [][Next]_x"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let v = register_case(backend, &body, "SPECIFICATION Spec\n", i32::from(refused));
            if refused {
                let v = assert_report(backend, Some(1), v, &Tlc::Unsupported);
                assert_eq!(v["error"]["kind"], "generation", "{v}");
                assert!(
                    v["error"]["message"]
                        .as_str()
                        .unwrap()
                        .contains("conjunct Write"),
                    "{v}"
                );
            } else {
                assert_eq!(counts(&v), (1, 2, 1), "{v}");
            }
        }
    }
}

/// The original definition can keep its default, but a substituted reference reads
/// the register after the assumption writes it
#[test]
fn substitutions_read_the_current_register() {
    for (decl, subst, read, exit) in [
        ("CONSTANT C", "C <- D", "C = 5", 0),
        ("CONSTANT C", "C <- D", "C = 0", 10),
        ("F == 0", "F <- D", "F = 5", 0),
    ] {
        let body = format!(
            "{decl}\nD == TLCGetOrDefault(\"s:k\", 0)\nASSUME TLCSet(\"s:k\", 5)\nASSUME {read}"
        );
        let cfg = format!("CONSTANT {subst}\n{NO_INV_CFG}");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let v = register_case(backend, &body, &cfg, exit);
            if exit == 0 {
                assert_eq!(counts(&v), (1, 2, 1), "{v}");
            } else {
                assert_eq!(v["error"]["kind"], "assumption", "{v}");
                assert!(v["trace"].is_null(), "{v}");
            }
        }
    }
    let body = r#"CONSTANT C
D == TLCGetOrDefault("s:k", 0)
ASSUME TLCSet("s:k", 5)
Inv == x = 0 /\ C = 5"#;
    let cfg = format!("CONSTANT C <- D\n{INV_CFG}");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        if matches!(backend, AUTO_COLD | "interp") {
            let v = register_case(backend, body, &cfg, 0);
            assert_eq!(counts(&v), (1, 2, 1), "{v}");
        } else {
            let v = register_case(backend, body, &cfg, 1);
            assert_eq!(v["error"]["kind"], "generation", "{v}");
            assert!(v["trace"].is_null(), "{v}");
        }
    }
}

/// The invariant is a startup value even when a substitution inside it is not
#[test]
fn constant_invariants_keep_their_startup_register_reads() {
    for (decl, name) in [("CONSTANT C", "C"), ("F == 0", "F")] {
        let cfg = format!("CONSTANT {name} <- D\n{INV_CFG}");
        for (expected, exit) in [(0, 0), (5, 151)] {
            let body = format!(
                "{decl}\nD == TLCGetOrDefault(\"s:k\", 0)\nASSUME TLCSet(\"s:k\", 5)\nInv == {name} = {expected}"
            );
            for backend in BACKENDS.into_iter().chain(["interp"]) {
                let v = register_case(backend, &body, &cfg, exit);
                if exit == 0 {
                    assert_eq!(counts(&v), (1, 2, 1), "{v}");
                } else {
                    assert_eq!(v["error"]["kind"], "config", "{v}");
                    assert!(v["trace"].is_null() && v["stats"].is_null(), "{v}");
                }
            }
        }
    }
}

/// A replacement runs its body even if its own slot has already stored a draw
#[test]
fn the_last_replacement_draw_is_kept() {
    let draw = "G == RandomElement(1..1000000)";
    for (defs, expected) in [
        (format!("{draw}\nF == 1"), "749170"),
        (format!("F == 1\n{draw}"), "730700"),
        (
            "A == RandomElement(1..1000000)\nG == A\nF == 1".into(),
            "730700",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let tla = register_spec(&format!("{defs}\nASSUME PrintT(G)"));
        write_spec(
            dir.path(),
            "M",
            &tla,
            &format!("CONSTANT F <- G\n{NO_INV_CFG}"),
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, text) = tlc(dir.path(), backend, &["-seed", "7", "M"]);
            assert_eq!(code, Some(0), "{backend}: {text}");
            assert!(
                text.lines().any(|line| line == expected),
                "{backend}: {text}"
            );
            assert!(
                text.contains(
                    "2 states generated, 1 distinct states found, 0 states left on queue."
                ),
                "{text}"
            );
        }
    }
}

/// TLC stores the target at a substitution, but not a dependency whose slot is later
#[test]
fn startup_keeps_only_the_selected_definition() {
    use crate::support::write_module;
    for (defs, subst, expected) in [
        (
            "EXTENDS Ext, Naturals\nCONSTANT C\nVARIABLE x\nASSUME PrintT(G)",
            "C <- G",
            "749170",
        ),
        (
            "EXTENDS TLC, Naturals\nVARIABLE x\nF == 1\nA == RandomElement(1..1000000)\nG == A\nASSUME PrintT(<<A, G>>)",
            "F <- G",
            "<<749170, 730700>>",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        write_module(
            dir.path(),
            "Ext",
            "EXTENDS TLC, Naturals\nG == RandomElement(1..1000000)",
        );
        let tla = format!("---- MODULE M ----\n{defs}\nInit == x = 0\nNext == UNCHANGED x\n====\n");
        write_spec(
            dir.path(),
            "M",
            &tla,
            &format!("CONSTANT {subst}\n{NO_INV_CFG}"),
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, text) = tlc(dir.path(), backend, &["-seed", "7", "M"]);
            assert_eq!(code, Some(0), "{backend}: {text}");
            assert!(
                text.lines().any(|line| line == expected),
                "{backend}: {text}"
            );
            assert!(
                text.contains(
                    "2 states generated, 1 distinct states found, 0 states left on queue."
                ),
                "{text}"
            );
        }
    }
}

#[test]
fn a_substituted_draw_in_a_constant_invariant_runs_before_init() {
    let dir = tempfile::tempdir().unwrap();
    let tla = register_spec("CONSTANT C\nD == RandomElement(1..1000000)\nInv == C = 730700");
    write_spec(
        dir.path(),
        "M",
        &tla,
        &format!("CONSTANT C <- D\n{INV_CFG}"),
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, text) = tlc(dir.path(), backend, &["-seed", "7", "M"]);
        assert_eq!(code, Some(151), "{backend}: {text}");
        assert!(
            text.contains("The invariant of Inv is equal to FALSE"),
            "{text}"
        );
    }
    // TLC: D enters the root table with A, and B's later substitution leaves it there, so D is
    // rejected (exit 151). In one module the substitution runs first and the empty Init passes
    // (exit 0, 0 distinct, 0 generated)
    let cfg = "CONSTANT C <- D\nINIT Init\nNEXT Next\nINVARIANT D\n";
    let body = "VARIABLE x\nInit == x \\in {}\nNext == UNCHANGED x\n====\n";
    let split = format!("---- MODULE M ----\nEXTENDS A, B\n{body}");
    let modules = [("A", "D == FALSE"), ("B", "CONSTANT C")];
    for (run, code, v) in check_every_run(&split, cfg, &modules, &[]) {
        let want = Tlc::Config("The invariant of D is equal to FALSE");
        let v = assert_report(&format!("{run:?}"), code, v, &want);
        assert_eq!(v["result"], "stopped", "{run:?}: {v}");
        for answer in ["stats", "violation", "trace"] {
            assert!(v[answer].is_null(), "{answer} on {run:?}: {v}");
        }
    }
    let single = format!("---- MODULE M ----\nCONSTANT C\nD == FALSE\n{body}");
    for (run, code, v) in check_every_run(&single, cfg, &[], &[]) {
        assert_report(&format!("{run:?}"), code, v, &Tlc::Passed((0, 0, 0)));
    }
}

/// TLC draws the constant `C` once at startup and the search reads that draw, so whichever
/// it is, `Inv` holds (exit 0, 2 distinct, 3 generated)
#[test]
fn a_startup_draw_is_kept_for_the_search() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nC == RandomElement({1, 2})\nInit == x = C\nNext == x' = IF x = C THEN C + 2 ELSE C\nInv == x \\in {C, C + 2}\n====\n";
    assert_verdict("startup_draw", tla, INV_CFG, &[], Verdict::Ok(2, 3));
}

/// TLC keeps Pick through the search and the postcondition, so the equality always
/// holds and its negation always fails, independently of the value drawn
#[test]
fn a_postcondition_cannot_redraw_a_startup_value() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (pick, op, exit) in [
        ("RandomElement(1..1000)", "=", 0),
        ("RandomElement(1..1000)", "#", 10),
        ("7", "=", 0),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Pick == {pick}
ASSUME PrintT(Pick)
Init == x = 0
Next == x < Pick /\ x' = x + 1
Post == PrintT(<<TLCGet("distinct"), Pick>>) /\ TLCGet("distinct") {op} Pick + 1
===="#
        );
        let cfg = format!("{NO_INV_CFG}POSTCONDITION Post\n");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--int-bits",
                "12",
                "--json",
            ]);
            let v = json(&out);
            let prints = v["prints"].as_array().expect("startup prints");
            let n = prints[0].as_str().unwrap().parse::<u64>().unwrap();
            assert!((1..=1000).contains(&n), "{backend}: {v}");
            if pick == "7" {
                assert_eq!(n, 7, "{backend}: {v}");
            }
            assert_eq!(out.status.code(), Some(exit), "{backend}: {v}");
            assert_eq!(counts(&v), (n + 1, n + 1, n + 1), "{backend}: {v}");
            // the report lists the postcondition's print with the run's others too
            let post = format!("<<{}, {n}>>", n + 1);
            assert_eq!(
                v["prints"],
                serde_json::json!([n.to_string(), post]),
                "{backend}: {v}"
            );
            assert_eq!(
                v["postcondition"]["printed"],
                serde_json::json!([post]),
                "{backend}: {v}"
            );
            if exit == 10 {
                assert_eq!(v["violation"]["kind"], "postcondition", "{backend}: {v}");
            }
        }
    }
}

/// An ALIAS needs the startup values only when there is a trace to render
#[test]
fn a_trace_cannot_redraw_a_startup_value() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Pick == RandomElement(1..1000)
Init == x = Pick
Next == UNCHANGED x
Inv == x # Pick
Show == [same |-> x = Pick]
===="#;
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = format!("{INV_CFG}ALIAS Show\n");
    let (spec, conf) = write_spec(dir.path(), "M", tla, &cfg);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let args = [
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--int-bits",
            "12",
            "--json",
        ];
        let out = run(&args);
        let v = json(&out);
        if backend == "interp" {
            let hidden = run(&[&args[..], &["--no-trace"]].concat());
            let v = json(&hidden);
            assert_eq!(hidden.status.code(), Some(12), "{v}");
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            assert!(v["trace"].is_null(), "{v}");
        }
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(v["trace"][0]["vars"]["same"], true, "{backend}: {v}");
    }
}

/// Without `-seed`, substituting a `RandomElement` operator for a constant declared in an
/// extended module (as `MCReachabilityTestRandomGraphs` does) is unobservable when computed
/// once vs per extending module. Startup finishes without a search on every backend
/// (0 distinct, 0 generated, exit 0)
#[test]
fn an_extended_constant_substituted_by_unseeded_random_draw_checks_on_tier0() {
    let base = "---- MODULE Base ----\nEXTENDS Naturals, TLC\nCONSTANT S\nTest == \\A n \\in S : n \\in 1..4\n====\n";
    let main =
        "---- MODULE M ----\nEXTENDS Base\nDraw == {RandomElement(1..4)}\nASSUME Test\n====\n";
    let cfg = "CONSTANT S <- Draw\n";
    crate::startup_checks::assert_tlc_or_stop(
        "extended_random_sub",
        main,
        cfg,
        &[("Base", base)],
        crate::startup_checks::Answer::Ok(0, 0),
    );
}

/// Closed subexpressions inside parameterized operators that call `TLCSet` or `PrintT` must
/// not be memoized across calls in `ASSUME`, `Init` or `Next` (confirmed with TLC: `Inc`
/// exits 0 with 1 distinct, 2 generated; `Say` exits 0 with 2 distinct, 2 generated and
/// prints `"hi"` four times). The compiled searches may print nothing, so they decline `Say`
/// once the ASSUME has printed twice
#[test]
fn closed_node_memoization_preserves_assume_tlcset_and_print() {
    let inc = "---- MODULE M ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\nInc(k) == (\\A i \\in {1} : TLCSet(1, TLCGetOrDefault(1, 0) + 1)) /\\ k = k\nASSUME Inc(1) /\\ Inc(2) /\\ TLCGet(1) = 2\nInit == x = 0\nNext == x' = x\n====\n";
    assert_verdict("closed_tlcset", inc, NO_INV_CFG, &[], Verdict::Ok(1, 2));

    let say = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nSay(k) == (\\A i \\in {1} : PrintT(\"hi\")) /\\ k = k\nASSUME Say(1) /\\ Say(2)\nInit == Say(3) /\\ x = 0\nNext == x = 0 /\\ Say(4) /\\ x' = 1\n====\n";
    for b in EVERY_BACKEND {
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
        if forced(b) {
            Decline::Effects.assert_after(b, code, &v, &["\"hi\"", "\"hi\""]);
            continue;
        }
        let answer = Answer::new(0, (2, 2, 2)).prints(&["\"hi\""; 4]);
        answer.assert(b, code, &v);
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

/// A model whose `Next` writes the register `key` through `call`, which `decl` defines, on
/// even steps and writes `x + 10` on odd ones, then reads the register into `y`. A step from
/// `x = 3` with `y = 11` exists only when the second call of `call` writes nothing
fn statement_write_spec(decl: &str, call: &str, key: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\n{decl}\nInit == x = 0 /\\ y = 0\nNext == \\/ /\\ x < 4\n           /\\ IF x % 2 = 0 THEN {call} ELSE TLCSet({key}, x + 10)\n           /\\ x' = x + 1\n           /\\ y' = TLCGet({key})\n        \\/ x = 3 /\\ y = 11 /\\ x' = 9 /\\ y' = 0\n        \\/ UNCHANGED <<x, y>>\n====\n"
    )
}

/// TLC never computes a named theorem's or assumption's statement, or a subexpression of
/// a definition, at startup, so each use writes the register again (exit 0, 5 distinct, 10
/// generated, TLC 2026.11.28). A numeric write in an operator definition fails to fold and
/// writes at each use too. The compiled checks refuse every register written during the search
#[test]
fn a_statement_writes_its_register_at_each_use() {
    for (decl, call, key) in [
        ("THEOREM T == TLCSet(1, 1)", "T", "1"),
        ("ASSUME A == TLCSet(1, 1)", "A", "1"),
        ("Op == TLCSet(1, 1) /\\ TRUE", "Op!1", "1"),
        ("D == TLCSet(1, 1)", "D", "1"),
        ("THEOREM T == TLCSet(\"s:d\", 1)", "T", "\"s:d\""),
        ("ASSUME A == TLCSet(\"s:d\", 1)", "A", "\"s:d\""),
        ("Op == TLCSet(\"s:d\", 1) /\\ TRUE", "Op!1", "\"s:d\""),
    ] {
        for (run, code, v) in check_every_run(
            &statement_write_spec(decl, call, key),
            NO_INV_CFG,
            &[],
            &["--threads", "1"],
        ) {
            let at = format!("{decl} on {run:?}: {v}");
            match run {
                Run::Interp | Run::AutoCold | Run::AutoWarm => {}
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                    assert_report(&at, code, v, &Tlc::Unsupported);
                    continue;
                }
            }
            assert_eq!(code, Some(0), "{at}");
            let (d, g, _) = counts(&v);
            assert_eq!((d, g), (5, 10), "{at}");
        }
    }
}

/// TLC folds a named write in an operator definition to TRUE at startup, before a checker
/// exists, so the register stays unset and the first read in `Next` fails (exit 75, TLC
/// 2026.11.28): the definition never writes at a later use. Tier 0 reports it, the default
/// backend handing it the model the generator refuses, and the compiled runs refuse it
#[test]
fn a_folded_named_definition_never_writes_at_use() {
    let tla = statement_write_spec("D == TLCSet(\"s:d\", 1)", "D", "\"s:d\"");
    for (run, code, v) in check_every_run(&tla, NO_INV_CFG, &[], &["--threads", "1"]) {
        let at = format!("{run:?}: {v}");
        if matches!(run, Run::Interp | Run::AutoCold | Run::AutoWarm) {
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}");
        } else {
            assert_eq!(code, Some(1), "{at}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
        }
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
        let compiled = matches!(backend, "jit" | "rustc");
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
            if compiled {
                if as_json {
                    assert_unsupported(
                        out.status.code(),
                        &json(&out),
                        "unsupported effect: the compilation is granted no effects",
                        &[],
                    );
                } else {
                    assert_eq!(out.status.code(), Some(1), "{backend}: {text}");
                    assert!(!text.contains("\"hello\""), "{backend}: {text}");
                }
                continue;
            }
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

/// TLC with seed 42 draws 3 then 10 and keeps both through the deadlock and postcondition
#[test]
fn disjoint_startup_draws_survive_alias_view_and_postcondition() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Low == RandomElement(1..3)
High == RandomElement(8..10)
ASSUME PrintT(<<Low, High>>)
Init == x = 0
Next == x = 0 /\ x' = 1
A == [pair |-> <<Low, High>>, state |-> x]
V == <<Low, High, x>>
Post == PrintT(<<Low, High, TLCGet("generated")>>)
====
"#;
    for (projection, args) in [
        ("ALIAS A", &["-seed", "42", "M"][..]),
        ("VIEW V", &["-seed", "42", "-view", "M"][..]),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let cfg = format!("INIT Init\nNEXT Next\n{projection}\nPOSTCONDITION Post\n");
        write_spec(dir.path(), "M", tla, &cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            // the VIEW reads the drawn definitions on every state the search meets
            let (code, text) = if projection == "VIEW V" {
                let Some(ran) = transcript(dir.path(), backend, args) else {
                    continue;
                };
                ran
            } else {
                tlc(dir.path(), backend, args)
            };
            assert_eq!(code, Some(11), "{backend}: {text}");
            assert!(
                text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
                "{backend}: {text}"
            );
            let draws = text
                .lines()
                .filter(|line| line.starts_with("<<"))
                .collect::<Vec<_>>();
            if projection == "ALIAS A" {
                assert_eq!(draws, ["<<3, 10>>", "<<3, 10, 2>>"], "{backend}: {text}");
                for state in [0, 1] {
                    assert!(
                        text.contains(&format!("/\\ pair = <<3, 10>>\n/\\ state = {state}")),
                        "{backend}: {text}"
                    );
                }
            } else {
                assert_eq!(
                    draws,
                    ["<<3, 10>>", "<<3, 10, 0>>", "<<3, 10, 1>>", "<<3, 10, 2>>"],
                    "{backend}: {text}"
                );
            }
        }
    }
}

/// TLC can select Nat without listing it and keeps both power set draws through the trace
#[test]
fn symbolic_startup_draws_survive_replay() {
    let tla = r#"---- MODULE LazyDraw ----
EXTENDS Naturals, TLC
VARIABLE x
D == RandomElement({Nat})
ASSUME 1 \in D
P == RandomElement(SUBSET {1,2})
Q == RandomElement({1,2} \X SUBSET {1})
ASSUME PrintT(<<P, Q>>)
Init == x = 0
Next == x = 0 /\ x' = 1
A == [pick |-> <<P, Q>>, state |-> x]
Post == PrintT(<<P, Q, TLCGet("generated")>>)
====
"#;
    let dir = tempfile::tempdir().unwrap();
    write_spec(
        dir.path(),
        "LazyDraw",
        tla,
        "INIT Init\nNEXT Next\nALIAS A\nPOSTCONDITION Post\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, text) = tlc(dir.path(), backend, &["LazyDraw"]);
        assert_eq!(code, Some(11), "{backend}: {text}");
        assert!(
            text.contains("2 states generated, 2 distinct states found, 0 states left on queue."),
            "{backend}: {text}"
        );
        let pair = text.lines().find(|s| s.starts_with("<<")).unwrap();
        for state in [0, 1] {
            assert!(
                text.contains(&format!("/\\ pick = {pair}\n/\\ state = {state}")),
                "{backend}: {text}"
            );
        }
        let prefix = pair.strip_suffix(">>").unwrap();
        assert!(
            text.lines().any(|s| s == format!("{prefix}, 2>>")),
            "{backend}: {text}"
        );
    }
}

/// Init interns z1 and Next interns a1. Neither rank was known at startup.
/// TLC prints z1 first, with diameter 2 after a complete search and 0 after a single simulated
/// trace. A compiler does not know the order of the two names and declines
#[test]
fn search_strings_do_not_acquire_startup_ranks_in_replay() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, conf) = write_spec(
        dir.path(),
        "Order",
        r#"---- MODULE Order ----
EXTENDS Naturals, Sequences, SequencesExt, TLC
VARIABLE x
Init == x = "z" \o "1"
Next == x' = "a" \o "1"
Post == PrintT(<<TLCGet("diameter"), SetToSeq({"a" \o "1", "z" \o "1"})>>)
====
"#,
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    );
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for simulate in [false, true] {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--threads",
                "1",
                "--json",
            ];
            if simulate {
                args.extend([
                    "--simulate",
                    "--num-traces",
                    "1",
                    "--depth",
                    "3",
                    "--seed",
                    "1",
                ]);
            }
            let out = run(&args);
            let v = json(&out);
            let at = format!("{b} simulate={simulate}");
            if matches!(b, "interp" | AUTO_COLD) {
                assert_eq!(out.status.code(), Some(0), "{at}: {v}");
                assert_eq!(v["result"], "ok", "{at}: {v}");
                let diameter = if simulate {
                    assert_eq!(v["simulation"]["traces"], 1, "{at}: {v}");
                    0
                } else {
                    assert_eq!(counts(&v), (2, 3, 2), "{at}: {v}");
                    2
                };
                assert_eq!(
                    v["postcondition"]["printed"],
                    serde_json::json!([format!("<<{diameter}, <<\"z1\", \"a1\">>>>")]),
                    "{at}: {v}"
                );
            } else {
                assert_eq!(out.status.code(), Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert!(v["cpu_backend"].is_null(), "{at}: {v}");
                assert!(v["postcondition"].is_null(), "{at}: {v}");
                for field in ["stats", "trace", "violation", "simulation"] {
                    assert!(v[field].is_null(), "{field} on {at}: {v}");
                }
            }
        }
    }
}

/// TLC bounds the level of `f` as constant, since it reads an operator argument that reads `x`
/// as a constant, and keeps the function from startup, unbuilt and on no state. Its domain and
/// an entry that needs no state pass (exit 0, 2 distinct, 3 generated, depth 2), and an entry
/// reading `x` fails at every use (exit 75, 1 distinct, 1 generated), where evaluating the
/// body in the state of the use once passed. The interpreter gives TLC's answers, which a
/// default check falls back to, and the compiled backends decline with no answer. TLC keeps
/// nothing where the body reads `x` itself or never applies `f`, which every backend checks,
/// and a kept function nothing uses stops no check (exit 0, 1 distinct, 2 generated)
#[test]
fn a_recursive_function_kept_from_startup_never_reads_a_later_state() {
    let passed = "App(LAMBDA n : x)";
    let deep = format!("IF i = 0 THEN {passed} ELSE f[i - 1]");
    let mixed = format!("IF i = 0 THEN {passed} ELSE IF i = 1 THEN 42 ELSE f[i - 1]");
    let plain = format!("IF i = 0 THEN {passed} ELSE 42");
    let direct = "IF i = 0 THEN x ELSE f[i - 1]".to_owned();
    let flip = "x' = 1 - x";
    let bit = r"x \in 0..1";
    let pass = (0, (2, 3, 2));
    let undefined = (75, (1, 1, 1));
    for (name, body, inv, (exit, totals)) in [
        (
            "DomainOnly",
            &mixed,
            format!(r"DOMAIN f = {{0, 1}} /\ {bit}"),
            pass,
        ),
        (
            "ConstantEntry",
            &mixed,
            format!(r"f[1] = 42 /\ {bit}"),
            pass,
        ),
        (
            "ExceptOther",
            &mixed,
            format!(r"[f EXCEPT ![1] = 99][1] = 99 /\ {bit}"),
            pass,
        ),
        ("RecursiveFold", &deep, "Used = x".into(), undefined),
        ("RecursiveDirect", &deep, "f[1] = x".into(), undefined),
        (
            "WholeCompare",
            &mixed,
            r"f = [i \in {0, 1} |-> 42]".into(),
            undefined,
        ),
        (
            "Except",
            &mixed,
            "[f EXCEPT ![0] = 99][1] = 42".into(),
            undefined,
        ),
        ("DirectStateRead", &direct, "Used = x".into(), pass),
        (
            "PlainDomainOnly",
            &plain,
            format!(r"DOMAIN f = {{0, 1}} /\ {bit}"),
            pass,
        ),
        (
            "PlainConstantEntry",
            &plain,
            format!(r"f[1] = 42 /\ {bit}"),
            pass,
        ),
        ("PlainRead", &plain, "f[0] = x".into(), pass),
    ] {
        let tla = kept_function(body, flip, &inv);
        for b in [AUTO_COLD, "interp"] {
            let (code, v) = check_kept(b, &tla);
            assert_eq!(
                (code, counts(&v)),
                (Some(exit), totals),
                "{name} on {b}: {v}"
            );
            assert!(v["violation"].is_null(), "{name} on {b}: {v}");
            if exit == 0 {
                assert_eq!(v["result"], "ok", "{name} on {b}: {v}");
                continue;
            }
            assert_eq!(v["result"], "error", "{name} on {b}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{name} on {b}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{name} on {b}: {v}");
            let message = v["error"]["message"].as_str().expect("an error message");
            assert!(
                message.contains("the identifier x is either undefined"),
                "{name} on {b}: {v}"
            );
        }
        for b in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = check_kept(b, &tla);
            if [
                "DirectStateRead",
                "PlainDomainOnly",
                "PlainConstantEntry",
                "PlainRead",
            ]
            .contains(&name)
            {
                assert_report(&format!("{name} on {b}"), code, v, &Tlc::Passed(totals));
                continue;
            }
            assert_eq!(code, Some(1), "{name} on {b}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {b}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{name} on {b}: {v}");
            for field in ["stats", "trace", "violation", "simulation"] {
                assert!(v[field].is_null(), "{field} of {name} on {b}: {v}");
            }
        }
    }
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check_kept(b, &kept_function(&deep, "UNCHANGED x", "x = 0"));
        assert_eq!(
            (code, counts(&v)),
            (Some(0), (1, 2, 1)),
            "unused on {b}: {v}"
        );
    }
}

/// A spec whose `f` on `{0, 1}` has the entry `body`, which `Used` applies at 1
fn kept_function(body: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nApp(op(_)) == op(0)\nf[i \\in {{0, 1}}] == {body}\nUsed == App(LAMBDA n : f[1])\nInit == x = 0\nNext == {next}\nInv == {inv}\n====\n"
    )
}

/// The exit code and report of checking `tla` on the CPU backend `backend`
fn check_kept(backend: &str, tla: &str) -> (Option<i32>, serde_json::Value) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", tla, INV_CFG);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

#[test]
fn local_scoping_with_binders_bags_and_scoped_cfg_values_match_tlc() {
    type MultiCase<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, Option<&'a str>);
    let beh = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let body = "\nVARIABLE x\nInit == x = 0\nNext == x' = x";
    let lib = (
        "Lib",
        "EXTENDS Naturals\nLOCAL Step(n) == n + 2\nLOCAL Cap == 6\nBump(n) == IF Step(n) > Cap THEN 0 ELSE Step(n)",
    );
    let cases: &[MultiCase] = &[
        (
            "extends",
            &[
                (
                    "Main",
                    "EXTENDS Naturals, Lib\nStep(n) == n + 1\nCap == 3\nASSUME Bump(5) = 0 /\\ Bump(3) = 5 /\\ Step(3) = 4 /\\ Cap = 3",
                ),
                lib,
            ],
            "",
            None,
        ),
        (
            "instance",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\nINSTANCE Lib\nStep(n) == n + 1\nCap == 3\nASSUME Bump(5) = 0 /\\ Bump(3) = 5 /\\ Step(3) = 4 /\\ Cap = 3",
                ),
                lib,
            ],
            "",
            None,
        ),
        (
            "localinstance",
            &[
                (
                    "Main",
                    "EXTENDS Naturals, Mid\nCap == 3\nASSUME Wrap(4) = 5 /\\ Wrap(5) = 0 /\\ Cap = 3",
                ),
                (
                    "Mid",
                    "EXTENDS Naturals\nLOCAL INSTANCE Caps\nWrap(n) == IF n + 1 > Cap THEN 0 ELSE n + 1",
                ),
                ("Caps", "Cap == 5"),
            ],
            "",
            None,
        ),
        (
            "with",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\nStep == 5\nINSTANCE Sub WITH c <- Step\nASSUME Val = 6 /\\ Step = 5",
                ),
                (
                    "Sub",
                    "EXTENDS Naturals\nCONSTANT c\nLOCAL Step == 1\nVal == c + Step",
                ),
            ],
            "",
            None,
        ),
        (
            "assume",
            &[
                (
                    "Main",
                    "EXTENDS Outer\nINSTANCE Inner\nASSUME Pick = 9 /\\ Read = 1",
                ),
                ("Outer", "Pick == 9"),
                ("Inner", "LOCAL Pick == 1\nRead == Pick"),
            ],
            "",
            None,
        ),
        (
            "localinfix",
            &[
                (
                    "Main",
                    "EXTENDS Integers, Lib\na ++ b == a + b\nASSUME Val = 103 /\\ 1 ++ 2 = 3 /\\ -2 = 0 - 2",
                ),
                (
                    "Lib",
                    "EXTENDS Naturals\nLOCAL a ++ b == a + b + 10\nLOCAL -. a == 100 - a\nVal == (1 ++ 2) + -10",
                ),
            ],
            "",
            None,
        ),
        (
            "localstandard",
            &[
                (
                    "Main",
                    "EXTENDS Sequences, Lib\nASSUME Val = 5 /\\ Len(<<1, 2>>) = 2",
                ),
                ("Lib", "LOCAL Len(s) == 5\nVal == Len(<<1, 2>>)"),
            ],
            "",
            None,
        ),
        (
            "group",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\nI == INSTANCE Child\nASSUME I!Value = 2 /\\ I!Scale(0) = 2 /\\ I!Both = 5",
                ),
                (
                    "Parent",
                    "EXTENDS Naturals\nLOCAL Scale(v) == v + 1\nLOCAL a ** b == a + b\nValue == Scale(1)",
                ),
                (
                    "Child",
                    "EXTENDS Parent, Naturals\nScale(v) == v + 2\na ** b == a * b\nBoth == Value + (1 ** 3)",
                ),
            ],
            "",
            None,
        ),
        (
            "binder",
            &[
                (
                    "Main",
                    "EXTENDS Naturals, Mid\nStep(n) == n + 1\nASSUME Bump(1) = 3 /\\ Step(1) = 2",
                ),
                (
                    "Mid",
                    "EXTENDS Naturals\nLOCAL Step(n) == n + 2\nINSTANCE Lib\nBump(n) == Step(n)",
                ),
                ("Lib", "Any == \\E Step \\in {1} : Step = 1"),
            ],
            "",
            None,
        ),
        (
            "copied",
            &[
                (
                    "Main",
                    "EXTENDS Wrap\na + b == 8\nASSUME Read = 4 /\\ 1 + 1 = 8",
                ),
                (
                    "Wrap",
                    "LOCAL a + b == 7\nLOCAL Len(s) == 9\nI == INSTANCE Lib\nRead == I!Read",
                ),
                (
                    "Lib",
                    "EXTENDS Naturals, Sequences\nRead == 1 + 2 + Len(<<1>>)",
                ),
            ],
            "",
            None,
        ),
        (
            "bags_sum",
            &[(
                "Main",
                "EXTENDS Naturals, Bags\nSum(a, b) == a + b\nASSUME Sum(1, 2) = 3 /\\ BagCardinality(SetToBag({1, 2, 3})) = 3",
            )],
            "",
            None,
        ),
        (
            "scopedcfg",
            &[
                ("Main", "EXTENDS Naturals, Lib\nCap == 4\nASSUME Use = 4"),
                (
                    "Lib",
                    "EXTENDS Naturals\nLOCAL Cap == 6\nLimit == 3\nUse == Limit + 0 * Cap",
                ),
            ],
            "CONSTANT Limit <- [Lib] Cap\n",
            None,
        ),
        (
            "scopedvalue",
            &[
                (
                    "Main",
                    "EXTENDS Other\nINSTANCE Lib\nPick == 9\nASSUME Read = 2 /\\ Pick = 9 /\\ OtherPick = 3",
                ),
                ("Lib", "LOCAL Pick == 1\nRead == Pick"),
                ("Other", "LOCAL Pick == 3\nOtherPick == Pick"),
            ],
            "CONSTANT Pick = [Lib]2\n",
            None,
        ),
        (
            "scopedtwo",
            &[
                (
                    "Main",
                    "EXTENDS Global\nINSTANCE A\nINSTANCE B\nASSUME ReadA = 1 /\\ ReadB = 3 /\\ Other = 9",
                ),
                ("Global", "Pick == 9\nOther == 7"),
                ("A", "LOCAL Pick == 1\nReadA == Pick"),
                ("B", "LOCAL Pick == 2\nReadB == Pick"),
            ],
            "CONSTANT Pick = [B]3\nCONSTANT Other <- [Global] Pick\n",
            None,
        ),
        (
            "withconstant",
            &[
                ("Main", "INSTANCE Mid WITH Pick <- 5\nASSUME Read = 1"),
                ("Mid", "CONSTANT Pick\nINSTANCE Inner\nMidRead == Pick"),
                ("Inner", "LOCAL Pick == 1\nRead == Pick"),
            ],
            "",
            None,
        ),
        (
            "scopedalike",
            &[
                (
                    "Main",
                    "INSTANCE A\nINSTANCE B\nASSUME ReadA = 1 /\\ ReadB = 3",
                ),
                ("A", "LOCAL Pick == 1\nReadA == Pick"),
                ("B", "LOCAL Pick == 1\nReadB == Pick"),
            ],
            "CONSTANT Pick = [B]3\n",
            None,
        ),
        (
            "twice",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\nINSTANCE Lib\nStep(n) == n + 1\nASSUME Step(1) = 2",
                ),
                ("Lib", "EXTENDS Naturals\nStep(n) == n + 2"),
            ],
            "",
            Some("Operator Step already defined or declared"),
        ),
    ];

    for &(name, files, extra_cfg, spec_err) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        for &(module, src) in files {
            let full = if module == "Main" {
                format!("---- MODULE {module} ----\n{src}{body}\n====\n")
            } else {
                format!("---- MODULE {module} ----\n{src}\n====\n")
            };
            std::fs::write(dir.path().join(format!("{module}.tla")), full).unwrap();
        }
        let cfg = format!("{extra_cfg}{beh}");
        let spec = dir.path().join("Main.tla");
        let conf = dir.path().join("Main.cfg");
        std::fs::write(&conf, cfg).unwrap();

        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            match spec_err {
                None => {
                    assert_eq!(code, Some(0), "{name} on {backend}: {v}");
                    assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
                    assert_eq!(counts(&v), (1, 2, 1), "{name} on {backend}: {v}");
                }
                Some(want) => {
                    assert_eq!(code, Some(150), "{name} on {backend}: {v}");
                    assert_eq!(v["error"]["kind"], "spec", "{name} on {backend}: {v}");
                    let msg = v["error"]["message"].as_str().expect("error message");
                    assert!(msg.contains(want), "{name} on {backend}: {msg}");
                }
            }
        }
    }
}

#[test]
fn hidden_local_definitions_and_non_set_function_domains_match_tlc() {
    type ErrorCase<'a> = (&'a str, &'a [(&'a str, &'a str)], i32, &'a str, &'a str);
    let cases: &[ErrorCase] = &[
        (
            "localreduce",
            &[(
                "Main",
                "EXTENDS Naturals, DyadicRationals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nReduce(r) == [num |-> 0, den |-> 1]\nInv == Half(One) = Zero",
            )],
            151,
            "config",
            "The invariant of Inv is equal to FALSE",
        ),
        (
            "identity",
            &[
                (
                    "Main",
                    "EXTENDS Naturals, Lib\nVARIABLE x\nInit == x = 0\nNext == x' = x\nF(z) == 10\nInv == Value = 10",
                ),
                (
                    "Lib",
                    "LOCAL F(z) == 7\nLOCAL I == INSTANCE Base WITH F <- F\nValue == I!FromBase(0)",
                ),
                ("Base", "CONSTANT F(_)\nFromBase(n) == F(n)"),
            ],
            151,
            "config",
            "The invariant of Inv is equal to FALSE",
        ),
        (
            "domain",
            &[(
                "Main",
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == ~([i \\in {1} |-> 1] \\in [x -> {1}])",
            )],
            75,
            "evaluation",
            "Attempted to check equality of integer 0 with set {1}",
        ),
    ];

    for &(name, files, exit, kind, want) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        for &(module, src) in files {
            std::fs::write(
                dir.path().join(format!("{module}.tla")),
                format!("---- MODULE {module} ----\n{src}\n====\n"),
            )
            .unwrap();
        }
        let spec = dir.path().join("Main.tla");
        let conf = dir.path().join("Main.cfg");
        std::fs::write(&conf, INV_CFG).unwrap();

        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(exit), "{name} on {backend}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{name} on {backend}: {v}");
            let msg = v["error"]["message"].as_str().expect("error message");
            assert!(msg.contains(want), "{name} on {backend}: {msg}");
        }
    }
}

#[test]
fn parameterized_instance_false_assumes_match_tlc() {
    type AssumeCase<'a> = (
        &'a str,
        &'a [(&'a str, &'a str)],
        &'a str,
        bool,
        i32,
        &'a str,
        &'a str,
    );
    let body = "\nVARIABLE x\nInit == x = 0\nNext == x' = x";
    let m = ("M", "EXTENDS Naturals\nCONSTANT k\nGet == k");
    let cases: &[AssumeCase] = &[
        (
            "arity",
            &[("Main", "P(k) == INSTANCE M\nASSUME P(1, 2)!Get = 1"), m],
            "",
            false,
            150,
            "spec",
            "The operator P requires 1 arguments",
        ),
        (
            "opsubst",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\nF(v) == v + 1\nInc(v) == v + 2\nP(k) == INSTANCE N WITH F <- Inc\nASSUME P(1)!Get = 2",
                ),
                ("N", "CONSTANTS k, F(_)\nGet == F(k)"),
            ],
            NO_INV_CFG,
            true,
            10,
            "assumption",
            "Assumption line 6, col 8 to line 6, col 19 of module Main is false",
        ),
        (
            "local",
            &[
                ("Main", "P(k) == INSTANCE Child\nASSUME P(0)!Value = 2"),
                (
                    "Parent",
                    "EXTENDS Naturals\nCONSTANT k\nLOCAL Scale(v) == v + 1\nValue == Scale(k)",
                ),
                ("Child", "EXTENDS Parent, Naturals\nScale(v) == v + 2"),
            ],
            NO_INV_CFG,
            true,
            10,
            "assumption",
            "Assumption line 3, col 8 to line 3, col 21 of module Main is false",
        ),
        (
            "infix",
            &[
                (
                    "Main",
                    "EXTENDS Naturals\na \\oplus b == a + b\nP(k) == INSTANCE N\nASSUME P(1)!Get = 3",
                ),
                (
                    "N",
                    "EXTENDS Naturals\nCONSTANT k\na \\oplus b == a * b\nGet == k \\oplus 2",
                ),
            ],
            NO_INV_CFG,
            true,
            10,
            "assumption",
            "Assumption line 5, col 8 to line 5, col 19 of module Main is false",
        ),
        (
            "behavior",
            &[
                (
                    "Main",
                    "VARIABLE x\nP(k) == INSTANCE M\nASSUME FALSE\nInit == x = P(1)!Get\nNext == UNCHANGED x",
                ),
                m,
            ],
            "INIT Init\nNEXT Next\n",
            false,
            10,
            "assumption",
            "of module Main is false",
        ),
        (
            "unassigned",
            &[("Main", "CONSTANT Unused\nASSUME TRUE")],
            "",
            false,
            151,
            "config",
            "constant parameter Unused",
        ),
        (
            "implicit",
            &[
                ("Main", "P(k) == INSTANCE N\nASSUME TRUE"),
                ("N", "CONSTANTS k, C\nGet == C"),
            ],
            "",
            false,
            150,
            "spec",
            "Substitution missing for symbol C",
        ),
    ];

    for &(name, files, cfg, add_beh, exit, kind, want) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        for &(module, src) in files {
            let full = if module == "Main" && add_beh {
                format!("---- MODULE {module} ----\n{src}{body}\n====\n")
            } else {
                format!("---- MODULE {module} ----\n{src}\n====\n")
            };
            std::fs::write(dir.path().join(format!("{module}.tla")), full).unwrap();
        }
        let spec = dir.path().join("Main.tla");
        let conf = dir.path().join("Main.cfg");
        std::fs::write(&conf, cfg).unwrap();

        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(exit), "{name} on {backend}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{name} on {backend}: {v}");
            let msg = v["error"]["message"].as_str().expect("error message");
            assert!(msg.contains(want), "{name} on {backend}: {msg}");
        }
    }
}

#[test]
fn draws_registers_and_paths_match_tlc() {
    let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let hops = "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nQ == RandomElement(1 .. 128)\nP == Q\nR == P\nASSUME C = C /\\ C = P /\\ C = Q";
    let draw_fails: &[(&str, String, &str)] = &[
        (
            "drawtwice",
            "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nR == RandomElement(1 .. 128)\nASSUME C = C\nInit == x = 0\nNext == x' = x\nInv == TRUE".to_string(),
            "Assumption line 6, col 8 to line 6, col 12 of module Main is false",
        ),
        (
            "drawvia",
            "EXTENDS Naturals, TLC\nCONSTANT C\nVARIABLE x\nQ == RandomElement(1 .. 128)\nR == Q\nASSUME C = C /\\ C = Q\nASSUME C = R\nInit == x = 0\nNext == x' = x\nInv == TRUE".to_string(),
            "Assumption line 8, col 8 to line 8, col 12 of module Main is false",
        ),
        (
            "drawhops",
            format!("{hops}\nASSUME C = R\nInit == x = 0\nNext == x' = x\nInv == TRUE"),
            "Assumption line 9, col 8 to line 9, col 12 of module Main is false",
        ),
    ];

    for (name, body, want) in draw_fails {
        let dir = tempfile::tempdir().expect("temp dir");
        write_spec(
            dir.path(),
            "Main",
            &format!("---- MODULE Main ----\n{body}\n====\n"),
            &format!("CONSTANT C <- R\n{behavior}"),
        );
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, text) = tlc(dir.path(), backend, &["-seed", "1", "Main"]);
            assert_eq!(code, Some(10), "{name} on {backend}: {text}");
            assert!(text.contains(want), "{name} on {backend}: {text}");
        }
    }

    let drawstate_body = format!("{hops}\nInit == x = C\nNext == x' = C\nInv == x = Q");
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(
        dir.path(),
        "Main",
        &format!("---- MODULE Main ----\n{drawstate_body}\n====\n"),
        &format!("CONSTANT C <- R\n{behavior}"),
    );
    let (code, text) = tlc(dir.path(), "jit", &["-seed", "1", "Main"]);
    assert_eq!(code, Some(1), "drawstate on jit: {text}");
    assert!(
        text.contains("random draws requires the interpreter"),
        "drawstate on jit: {text}"
    );
    for backend in ["interp", AUTO_COLD] {
        let (code, text) = tlc(dir.path(), backend, &["-seed", "1", "Main"]);
        assert_eq!(code, Some(0), "drawstate on {backend}: {text}");
        assert!(
            text.contains("2 states generated, 1 distinct states found"),
            "drawstate on {backend}: {text}"
        );
    }

    for backend in ["interp", AUTO_COLD, "jit"] {
        let dir = tempfile::tempdir().expect("temp dir");
        let old_path = dir.path().join("old.json");
        std::fs::write(&old_path, "[1]").unwrap();
        let file = old_path.display().to_string();
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, Json\nVARIABLE x\nOld == JsonDeserialize({file:?})\nNew == JsonSerialize({file:?}, <<2>>)\nASSUME Old = <<1>>\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, behavior);
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "readfirst on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "readfirst on {backend}: {v}");
        assert_eq!(
            std::fs::read_to_string(&old_path).unwrap(),
            "[2]",
            "readfirst write on {backend}"
        );

        let dir = tempfile::tempdir().expect("temp dir");
        let sub_path = dir.path().join("substituted.json");
        std::fs::write(&sub_path, "[1]").unwrap();
        let file = sub_path.display().to_string();
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, Json\nCONSTANT C\nVARIABLE x\nUpdate == JsonSerialize({file:?}, <<2>>)\nGet == JsonDeserialize({file:?})\nRep == IF Get = <<1>> THEN 0 ELSE 1\nASSUME Get = <<2>>\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n"
        );
        let (spec, conf) = write_spec(
            dir.path(),
            "Main",
            &tla,
            &format!("{behavior}CONSTANT C <- Rep\n"),
        );
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "subafter on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "subafter on {backend}: {v}");
        assert_eq!(
            std::fs::read_to_string(&sub_path).unwrap(),
            "[2]",
            "subafter write on {backend}"
        );
    }

    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "Main",
        "---- MODULE Main ----\nEXTENDS Naturals, TLC\nVARIABLE x\nCmp(a, b) == IF TLCGet(1) = 0 THEN a < b ELSE a > b\nASSUME TLCSet(1, 0) /\\ SortSeq(<<2, 1>>, Cmp) = <<1, 2>> /\\ TLCSet(1, 1) /\\ SortSeq(<<2, 1>>, Cmp) = <<2, 1>>\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n",
        behavior,
    );
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "sortreg on {backend}: {v}");
        assert_eq!(v["result"], "ok", "sortreg on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "sortreg on {backend}: {v}");
    }

    #[cfg(unix)]
    for backend in ["interp", AUTO_COLD, "jit"] {
        let dir = tempfile::tempdir().expect("temp dir");
        let root = dir.path().canonicalize().unwrap();
        std::fs::create_dir_all(root.join("real/sub")).unwrap();
        std::fs::write(root.join("real/data.json"), "[3]").unwrap();
        std::os::unix::fs::symlink(root.join("real/sub"), root.join("link")).unwrap();
        let linked = root.join("link/../data.json").display().to_string();
        let made = root.join("new/a.json").display().to_string();
        let back = root.join("new/../c.csv").display().to_string();
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, Json, CSV\nVARIABLE x\nASSUME JsonDeserialize({linked:?}) = <<3>>\nASSUME JsonSerialize({made:?}, <<1>>) /\\ CSVWrite(\"%s\", <<1>>, {back:?})\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n"
        );
        let (spec, conf) = write_spec(&root, "Main", &tla, INV_CFG);
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "links on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "links on {backend}: {v}");
        assert!(root.join("new/a.json").is_file(), "a.json on {backend}");
        assert!(root.join("c.csv").is_file(), "c.csv on {backend}");
    }

    for backend in ["interp", AUTO_COLD, "jit"] {
        let dir = tempfile::tempdir().expect("temp dir");
        let bin = dir.path().join("bin.json");
        std::fs::write(&bin, [0xffu8, 0xfe]).unwrap();
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonSerialize({:?}, <<1>>)\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n",
            bin.display().to_string()
        );
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, INV_CFG);
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "binary overwrite on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "binary overwrite on {backend}: {v}");
        assert_eq!(
            std::fs::read_to_string(&bin).unwrap(),
            "[1]",
            "binary overwrite content on {backend}"
        );
    }
}

#[test]
fn random_subset_false_assume_matches_tlc() {
    let tla = "---- MODULE Main ----\nEXTENDS FiniteSets, Randomization\nVARIABLE x\nASSUME Cardinality(RandomSubset(1, {1, 2})) = 0\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Main", tla, INV_CFG);
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(10), "random_subset assume on {backend}: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("Assumption line 4, col 8 to line 4, col 47 of module Main is false"),
            "{backend}: {msg}"
        );
    }
}

#[test]
fn java_overrides_match_tlc_or_decline_compiled() {
    let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let cases = [
        (
            "trace",
            "EXTENDS Naturals, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == Trace # <<>>",
            Some((2u64, 3u64, 2u64)),
            "TLCExt!Trace",
        ),
        (
            "random",
            "EXTENDS Naturals, Randomization\nVARIABLE x\nInit == x \\in RandomSubset(1, {1, 2})\nNext == x' = x\nInv == TRUE",
            Some((1, 2, 1)),
            "identity-sensitive",
        ),
        (
            "io",
            "EXTENDS Naturals, IOUtils\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == IOExec(<<\"true\">>).exitValue = 0",
            None,
            "IOUtils!IOExec",
        ),
    ];
    for (name, body, interp_ok, jit_reason) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(
            dir.path(),
            "Main",
            &format!("---- MODULE Main ----\n{body}\n====\n"),
            behavior,
        );
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            if backend == "jit" {
                assert_eq!(code, Some(1), "{name} on {backend}: {v}");
                assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
                let msg = v["error"]["message"].as_str().expect("error message");
                assert!(msg.contains(jit_reason), "{name} on {backend}: {msg}");
                continue;
            }
            match interp_ok {
                Some(want) => {
                    assert_eq!(code, Some(0), "{name} on {backend}: {v}");
                    assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
                    assert_eq!(counts(&v), want, "{name} on {backend}: {v}");
                }
                None => {
                    assert_eq!(code, Some(1), "{name} on {backend}: {v}");
                    assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
                    let msg = v["error"]["message"].as_str().expect("error message");
                    assert!(msg.contains(jit_reason), "{name} on {backend}: {msg}");
                }
            }
        }
    }
}

/// `TLCCache(e, c)` is `e`, so `Inv` holds. TLC's own run ends in a Java cast of the integer 1 to
/// its cache's map, which says nothing about the model
#[test]
fn tlccache_in_invariant_is_its_first_operand() {
    let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let body = "EXTENDS Naturals, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == TLCCache(1, {}) # TLCCache(2, {})";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "Main",
        &format!("---- MODULE Main ----\n{body}\n====\n"),
        behavior,
    );
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        if backend == "jit" {
            assert_eq!(code, Some(1), "cache on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "cache on {backend}: {v}");
            let msg = v["error"]["message"].as_str().expect("error message");
            assert!(msg.contains("TLCExt!TLCCache"), "cache on {backend}: {msg}");
        } else {
            assert_eq!(code, Some(0), "cache on {backend}: {v}");
            assert_eq!(v["result"], "ok", "cache on {backend}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "cache on {backend}: {v}");
        }
    }
}

#[test]
fn failed_startup_assumptions_and_preceding_writes_match_tlc() {
    let cases = [
        (
            "atoi",
            "EXTENDS Naturals, IOUtils\nVARIABLE x\nASSUME atoi(\"bad\") = 0",
        ),
        (
            "missing_json",
            "EXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonDeserialize(\"/nonexistent/m.json\") = 1",
        ),
        (
            "sortrec",
            "EXTENDS Naturals, TLC\nVARIABLE x\nASSUME SortSeq([a |-> 1], <) = <<>>",
        ),
        (
            "sortint",
            "EXTENDS Naturals, TLC\nVARIABLE x\nASSUME SortSeq(<<2, 1>>, LAMBDA a, b: 1) = <<>>",
        ),
        (
            "csvdir",
            "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%s\", <<1>>, \"/nonexistent/c.csv\")",
        ),
        (
            "csvconv",
            "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%d\", <<1>>, \"c.csv\")",
        ),
        (
            "csvwidth",
            "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%99999999999999999999s\", <<1>>, \"c.csv\")",
        ),
        (
            "csvdot",
            "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%.s\", <<1>>, \"c.csv\")",
        ),
    ];

    for (name, body) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let tla = format!(
            "---- MODULE Main ----\n{body}\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, INV_CFG);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(10), "{name} on {backend}: {v}");
            assert_eq!(v["error"]["kind"], "assumption", "{name} on {backend}: {v}");
            let msg = v["error"]["message"].as_str().expect("error message");
            assert!(
                msg.starts_with("ASSUME at line 4, col 8 to line 4, col "),
                "{name} on {backend}: {msg}"
            );
        }
    }

    let dir = tempfile::tempdir().expect("temp dir");
    let csvpad_body =
        "EXTENDS Naturals, CSV\nVARIABLE x\nASSUME CSVWrite(\"%2000000000s\", <<1>>, \"c.csv\")";
    let (spec, conf) = write_spec(
        dir.path(),
        "Main",
        &format!(
            "---- MODULE Main ----\n{csvpad_body}\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n"
        ),
        INV_CFG,
    );
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(1), "csvpad on {backend}: {v}");
        assert_eq!(v["result"], "stopped", "csvpad on {backend}: {v}");
        assert_eq!(
            v["error"]["reason"], "unsupported",
            "csvpad on {backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("past the 1048576"),
            "csvpad on {backend}: {msg}"
        );
    }

    for backend in ["interp", AUTO_COLD, "jit"] {
        let dir = tempfile::tempdir().expect("temp dir");
        let kept_path = dir.path().join("kept.json");
        let kept = kept_path.display().to_string();
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, Json\nVARIABLE x\nASSUME JsonSerialize({kept:?}, <<1>>)\nASSUME FALSE\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, INV_CFG);
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(10), "falseafter on {backend}: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("Assumption line 5, col 8 to line 5, col 12 of module Main is false"),
            "falseafter on {backend}: {msg}"
        );
        assert_eq!(
            std::fs::read_to_string(&kept_path).unwrap(),
            "[1]",
            "preceding write persisted on {backend}"
        );
    }
}

#[test]
fn startup_registers_and_print_write_match_tlc() {
    let behavior = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for backend in ["interp", AUTO_COLD, "jit"] {
        let dir = tempfile::tempdir().expect("temp dir");
        let out = dir.path().join("export.json").display().to_string();
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, TLC, Json\nVARIABLE x\nExport == JsonSerialize({out:?}, <<1>>)\nP == PrintT(\"def P\")\nR == TLCGet(1)\nS == TLCSet(1, 7)\nASSUME PrintT(\"assume 1\")\nASSUME JsonDeserialize({out:?}) = <<1>>\nASSUME TLCSet(1, 1) /\\ R = 1 /\\ TLCSet(1, 2) /\\ R = 2\nASSUME S /\\ R = 7\nASSUME TLCSet(1, 3)\nASSUME S /\\ R = 7\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ TLCSet(\"exit\", FALSE)\nInv == PrintT(x) /\\ x < 9\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, behavior);
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        if backend == "jit" {
            assert_eq!(code, Some(1), "startup on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "startup on {backend}: {v}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"def P\"", "\"assume 1\""]),
                "startup prints on {backend}: {v}"
            );
        } else {
            assert_eq!(code, Some(11), "startup on {backend}: {v}");
            assert_eq!(v["result"], "deadlock", "startup on {backend}: {v}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"def P\"", "\"assume 1\"", "0", "1", "2", "3"]),
                "startup prints on {backend}: {v}"
            );
            assert_eq!(
                std::fs::read_to_string(dir.path().join("export.json")).unwrap(),
                "[1]",
                "startup export.json on {backend}"
            );
        }

        let pw_dir = tempfile::tempdir().expect("temp dir");
        let pw_body = "EXTENDS Naturals, TLC, Json\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nInv == PrintT(x < 3 \\/ JsonSerialize(\"p.json\", <<x>>))";
        let (spec, conf) = write_spec(
            pw_dir.path(),
            "Main",
            &format!("---- MODULE Main ----\n{pw_body}\n====\n"),
            behavior,
        );
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args([
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--threads",
            "1",
            "--no-cache",
            "--json",
        ])
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
        .current_dir(pw_dir.path());
        if backend == AUTO_COLD {
            cmd.args(["--cpu-backend", "auto"]);
        } else {
            cmd.args(["--cpu-backend", backend]);
        }
        let out = cmd.output().expect("run printwrite");
        let v = json(&out);
        if backend == "jit" {
            assert_eq!(out.status.code(), Some(1), "printwrite on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "printwrite on {backend}: {v}");
            assert!(!pw_dir.path().join("p.json").exists(), "printwrite jit");
        } else {
            assert_eq!(out.status.code(), Some(0), "printwrite on {backend}: {v}");
            assert_eq!(counts(&v), (4, 5, 4), "printwrite on {backend}: {v}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["TRUE", "TRUE", "TRUE", "TRUE"]),
                "printwrite prints on {backend}: {v}"
            );
            assert_eq!(
                std::fs::read_to_string(pw_dir.path().join("p.json")).unwrap(),
                "[3]",
                "printwrite p.json on {backend}"
            );
        }
    }
}

#[test]
fn tlcfp_eval_errors_and_unreproducible_values_match_tlc() {
    let eval_cases = [
        ("mixed", r#"TLCFP({1, "zeta"}) = 0"#),
        ("nat", "TLCFP(Nat) = 0"),
        ("seq", "TLCFP(Seq({1})) = 0"),
    ];
    for (name, expr) in eval_cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, Sequences, TLCExt\nVARIABLE x\nASSUME {expr}\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, INV_CFG);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(10), "tlcfp {name} on {backend}: {v}");
            assert_eq!(v["error"]["kind"], "assumption", "{name} on {backend}: {v}");
        }
    }

    let dir = tempfile::tempdir().expect("temp dir");
    let model_tla = "---- MODULE Main ----\nEXTENDS Naturals, TLCExt\nCONSTANT m\nVARIABLE x\nASSUME TLCFP({m}) = 0\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n";
    let (spec, conf) = write_spec(
        dir.path(),
        "Main",
        model_tla,
        &format!("CONSTANT m = m\n{INV_CFG}"),
    );
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(1), "tlcfp model on {backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("fingerprinting model value m"),
            "{backend}: {msg}"
        );
    }

    let dir = tempfile::tempdir().expect("temp dir");
    let big_tla = "---- MODULE Main ----\nEXTENDS Integers, TLCExt\nVARIABLE x\nASSUME TLCFP(2147483647 + 1) = 0\nInit == x = 0\nNext == x' = x\n====\n";
    let (spec, conf) = write_spec(dir.path(), "Main", big_tla, NO_INV_CFG);
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(1), "tlcfp i32 overflow on {backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("outside TLC's 32-bit range"),
            "{backend}: {msg}"
        );
    }

    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let dir = tempfile::tempdir().expect("temp dir");
        let unranked_tla = "---- MODULE Main ----\nEXTENDS Naturals, IOUtils, TLCExt\nVARIABLE x\nASSUME TLCFP({\"zeta\", IOEnv.A, IOEnv.B}) = 0\nInit == x = 0\nNext == x' = x\n====\n";
        let (spec, conf) = write_spec(dir.path(), "Main", unranked_tla, NO_INV_CFG);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"));
            cmd.args([
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--threads",
                "1",
                "--no-cache",
                "--json",
            ])
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
            .env("A", "unranked1")
            .env("B", "unranked2")
            .env("UNRANKED", std::ffi::OsStr::from_bytes(b"\xff"));
            if backend == AUTO_COLD {
                cmd.args(["--cpu-backend", "auto"]);
            } else {
                cmd.args(["--cpu-backend", backend]);
            }
            let out = cmd.output().expect("run unranked tlcfp");
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(1),
                "tlcfp unranked on {backend}: {v}"
            );
            assert_eq!(v["result"], "stopped", "tlcfp unranked on {backend}: {v}");
            assert_eq!(
                v["error"]["reason"], "unsupported",
                "tlcfp unranked on {backend}: {v}"
            );
        }
    }
}

#[test]
fn unbounded_recursion_is_refused_without_overflow() {
    let cases = [
        (
            "inv_call",
            "RECURSIVE R(_)\nR(n) == R(n + 1)\nInit == x = 0\nNext == UNCHANGED x\nInv == R(0)",
        ),
        (
            "inv_zero",
            "RECURSIVE R\nR == R\nInit == x = 0\nNext == UNCHANGED x\nInv == R",
        ),
        (
            "next_call",
            "RECURSIVE R(_)\nR(n) == x' = x /\\ R(n)\nInit == x = 0\nNext == R(0)\nInv == TRUE",
        ),
        (
            "expr_zero",
            "RECURSIVE R\nR == IF x = 0 THEN R ELSE TRUE\nInit == x = 0\nNext == UNCHANGED x\nInv == R",
        ),
    ];

    for (name, body) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let tla = format!("---- MODULE Main ----\nEXTENDS Integers\nVARIABLE x\n{body}\n====\n");
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, INV_CFG);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(1), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["reason"], "unsupported",
                "{name} on {backend}: {v}"
            );
            let msg = v["error"]["message"].as_str().expect("error message");
            assert!(
                msg.contains("recursed") || msg.contains("recursion"),
                "{name} on {backend}: {msg}"
            );
            assert!(
                v["stats"].is_null() && v["trace"].is_null() && v["violation"].is_null(),
                "{name} on {backend}: {v}"
            );
        }
    }
}
