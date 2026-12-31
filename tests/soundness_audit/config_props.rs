//! What TLC refuses as it reads the cfg's PROPERTYs and substitutions and builds the tableau:
//! a node of the tableau below temporal level is one atom, `ENABLED` and `TLCGet` read the
//! state, an infix `\/` nests to the left while a bulleted list is one node, a conjunct
//! held as FALSE makes the spec trivially false at any depth, and a constant's `<-` to a
//! definition that reads the state fails where computing it fails

use crate::harness::counts;
use crate::support::{
    BACKENDS, Tlc, Verdict, assert_report, assert_verdict, assert_verdicts, check_every_run,
    check_modes,
};

/// The module `M` with `defs` and the PROPERTY `P`
fn spec(defs: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\nCONSTANT C\nInit == x = 0\nNext == x' = x\n{defs}\n====\n"
    )
}

const PROP: &str = "INIT Init\nNEXT Next\nPROPERTY P\nCONSTANT C = 0\n";

/// TLC keeps each of these disjunctions as a formula, not the constant TRUE, so checks the
/// property (exit 0, 1 distinct, 2 generated); `--compact` skips liveness and agrees
#[test]
fn a_state_part_of_a_tableau_node_is_no_tautology() {
    for p in [
        "(TRUE \\/ ENABLED Next) \\/ <>(x = 1)",
        "TRUE \\/ ENABLED Next \\/ <>(x = 1)",
        "(FALSE /\\ ENABLED Next) => <>(x = 1)",
        "(TRUE \\/ (\\E i \\in {0} : ENABLED Next)) \\/ <>(x = 1)",
        "(TRUE \\/ TLCGet(\"diameter\") = x) \\/ <>(x = 1)",
        "(TRUE \\/ TLCGet(\"diameter\") = 0) \\/ <>(x = 1)",
    ] {
        assert_verdict(p, &spec(&format!("P == {p}")), PROP, &[], Verdict::Ok(1, 2));
    }
}

/// TLC: a bulleted list is one node, whose constant TRUE folds it to a tautology (exit 77),
/// as does the right-nested infix form
#[test]
fn a_bulleted_disjunction_folds_to_a_tautology() {
    for p in [
        "\\/ TRUE\n     \\/ ENABLED Next\n     \\/ <>(x = 1)",
        "TRUE \\/ (ENABLED Next \\/ <>(x = 1))",
    ] {
        assert_verdicts(
            p,
            &spec(&format!("P == {p}")),
            PROP,
            &[],
            Verdict::Error(77),
            Verdict::Ok(1, 2),
        );
    }
}

/// TLC splits a PROPERTY's conjunctions at any level, through definitions, LETs and
/// operator arguments, and stops on a conjunct it holds as FALSE ("The spec is trivially
/// false", exit 151) or as no Boolean (exit 151), before any state
#[test]
fn a_conjunct_held_as_false_makes_the_spec_trivially_false() {
    for defs in [
        "P == (FALSE /\\ x = 0) /\\ (TRUE \\/ <>(x = 1))",
        "P == x = 0 /\\ <>(x = 1) /\\ FALSE",
        "D == FALSE\nP == D /\\ <>(x = 1)",
        "D == C = 1\nP == x = 0 /\\ D",
        "Op(a) == a /\\ x = 0\nP == Op(FALSE) /\\ <>(x = 1)",
        "P == LET L == FALSE IN L /\\ <>(x = 1)",
        "D == 3\nP == D /\\ <>(x = 1)",
    ] {
        assert_verdict(defs, &spec(defs), PROP, &[], Verdict::Error(151));
    }
}

/// TLC: FALSE under `\/` is no conjunct, so the property is checked and fails on the
/// first state (exit 13) where liveness is checked
#[test]
fn false_under_a_disjunction_is_checked() {
    let defs = "P == (x = 0 /\\ FALSE) \\/ <>(x = 1)";
    assert_verdicts(
        defs,
        &spec(defs),
        PROP,
        &[],
        Verdict::Violated(13, "P"),
        Verdict::Ok(1, 2),
    );
}

/// SANY levels a LET as its body, so TLC builds `LET A == x = 0 IN TRUE` as the constant
/// TRUE, whatever the unused `A` reads, and refuses the disjunction as a tautology (exit 77),
/// also under a bounded `\A` or `\E` over a nonempty domain; a LET whose body calls `A` is
/// a state predicate, which holds on the one state (exit 0, 1 distinct, 2 generated)
#[test]
fn a_let_is_levelled_by_its_body_building_the_tableau() {
    for p in [
        "(LET A == x = 0 IN TRUE) \\/ <>(x = 2)",
        "\\A a \\in {0} : (LET A == x = 0 IN TRUE) \\/ <>(x = 2)",
        "\\E a \\in {0} : (LET A == x = 0 IN TRUE) \\/ <>(x = 2)",
        "(LET A == <>(x = 2) IN TRUE) \\/ <>(x = 2)",
    ] {
        assert_verdicts(
            p,
            &spec(&format!("P == {p}")),
            PROP,
            &[],
            Verdict::Error(77),
            Verdict::Ok(1, 2),
        );
    }
    for p in [
        "(LET A == x = 0 IN A) \\/ <>(x = 2)",
        "\\A a \\in {0} : (LET A == x = 0 IN A) \\/ <>(x = 2)",
        "\\E a \\in {0} : (LET A == x = 0 IN A) \\/ <>(x = 2)",
    ] {
        assert_verdict(p, &spec(&format!("P == {p}")), PROP, &[], Verdict::Ok(1, 2));
    }
}

/// Constant leaves inside a temporal PROPERTY that invoke `PrintT` (`P` and `P Q`) are
/// refused without running their side effects during tableau setup (exit 1, no prints),
/// whereas a bounded quantifier domain (`R == \A a \in Print("RUN-ONCE", {1}) : <>(x = a)`)
/// evaluates and prints once before checking the property (exit 13)
#[test]
fn a_tableau_print_stands_once_whatever_the_verdict() {
    let tla = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nP == (PrintT(\"RUN-ONCE\")) \\/ <>(x = 3)\nQ == <>(x \\in {0, 1})\nR == \\A a \\in Print(\"RUN-ONCE\", {1}) : <>(x = a)\n====\n";
    let base = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for (props, code, prints) in [
        ("P", 1, vec![]),
        ("P Q", 1, vec![]),
        ("R", 13, vec!["\"RUN-ONCE\"  {1}"]),
    ] {
        let cfg = format!("{base}PROPERTY {props}\n");
        for b in BACKENDS {
            let (at, (got, v)) = check_modes(tla, &cfg, &[], b)
                .into_iter()
                .find(|(at, _)| at.ends_with("exact"))
                .expect("the exact search");
            let at = format!("PROPERTY {props} on {at}");
            assert_eq!(got, Some(code), "{at}: {v}");
            assert_eq!(v["prints"], serde_json::json!(prints), "{at}: {v}");
            if code == 1 {
                assert_eq!(v["result"], "stopped", "{at}: {v}");
            } else if code == 0 {
                assert_eq!(counts(&v).0, 2, "{at}: {v}");
            }
        }
    }
}

/// TLC computes `R` for `C <- R` at startup: an `Assert` failing in the branch `IF TRUE`
/// takes, with R reading `x` in the other, is a non-constant substitution (exit 151),
/// while one that computes stands (exit 0, 1 distinct, 2 generated)
#[test]
fn a_constant_substitution_fails_where_computing_it_fails() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT C <- R\n";
    let tla = |r: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nCONSTANT C\nR == {r}\nInv == {inv}\n====\n"
        )
    };
    assert_verdict(
        "Assert(FALSE)",
        &tla(
            "IF TRUE THEN Assert(FALSE, \"bad\") ELSE x = 0",
            "IF x = 0 THEN TRUE ELSE C",
        ),
        cfg,
        &[],
        Verdict::Error(151),
    );
    assert_verdict(
        "Assert(TRUE)",
        &tla("IF TRUE THEN Assert(TRUE, \"ok\") ELSE x = 0", "C"),
        cfg,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// TLC computes `W` for `C <- W` while it reads the spec, before its checker exists, so
/// `TLCGet("config")` is undefined there and so is each of its fields, read on its own or
/// through the record: "TLCGet(config) was undefined." and a non-constant substitution
/// (exit 151). Checked against TLC 2026.11.28
#[test]
fn a_config_field_is_undefined_in_a_constant_substitution() {
    let cfg = "CONSTANT C <- W\nINIT Init\nNEXT Next\n";
    for w in [
        "TLCGet(\"config\").worker",
        "TLCGet(\"config\").deadlock",
        "TLCGet(\"config\").mode",
        "TLCGet(\"config\")[\"worker\"]",
        "TLCGet(\"config\")",
        "LET G == TLCGet(\"config\") IN G.worker",
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC\nCONSTANT C\nVARIABLE x\nW == {w}\nInit == x = C\nNext == UNCHANGED x\n====\n"
        );
        assert_verdict(w, &tla, cfg, &[], Verdict::Error(151));
    }
}

/// TLC keeps a Java method in its cfg `defns` table for standard nullary operators such as
/// `Nat`, `Int`, and `Any`: giving one a cfg value (`CONSTANT Nat = TRUE`) overrides
/// expression evaluation (`Inv == Nat`), not the top-level cfg entry, so `INVARIANT Nat`,
/// `PROPERTY Nat`, and `CONSTRAINT Nat` (and `Foo <- Nat`) still fail with exit 151, while
/// expression-level uses and explicit `Nat <- Inv` / `Nat <- TRUE` keep working
#[test]
fn standard_operator_cfg_value_remains_java_method_for_cfg_checks() {
    let base = |ext: &str, extra: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS {ext}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{extra}\n====\n"
        )
    };
    for (label, ext, extra, cfg) in [
        (
            "INVARIANT Nat with Nat = TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nINVARIANT Nat\n",
        ),
        (
            "PROPERTY Nat with Nat = TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nPROPERTY Nat\n",
        ),
        (
            "CONSTRAINT Nat with Nat = TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nCONSTRAINT Nat\n",
        ),
        (
            "INVARIANT Int with Int = TRUE",
            "Integers",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Int = TRUE\nINVARIANT Int\n",
        ),
        (
            "PROPERTY Int with Int = TRUE",
            "Integers",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Int = TRUE\nPROPERTY Int\n",
        ),
        (
            "INVARIANT Any with Any = TRUE",
            "TLC",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Any = TRUE\nINVARIANT Any\n",
        ),
        (
            "PROPERTY Any with Any = TRUE",
            "TLC",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Any = TRUE\nPROPERTY Any\n",
        ),
        (
            "INVARIANT Foo with Foo <- Nat",
            "Naturals",
            "CONSTANT Foo",
            "INIT Init\nNEXT Next\nCONSTANT Foo <- Nat\nINVARIANT Foo\n",
        ),
        (
            "PROPERTY Foo with Foo <- Nat",
            "Naturals",
            "CONSTANT Foo",
            "INIT Init\nNEXT Next\nCONSTANT Foo <- Nat\nPROPERTY Foo\n",
        ),
    ] {
        assert_verdict(label, &base(ext, extra), cfg, &[], Verdict::Error(151));
    }
    for (label, ext, extra, cfg) in [
        (
            "Inv == Nat with Nat = TRUE",
            "Naturals",
            "Inv == Nat",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nINVARIANT Inv\n",
        ),
        (
            "P == []Nat with Nat = TRUE",
            "Naturals",
            "P == []Nat",
            "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nPROPERTY P\n",
        ),
        (
            "INVARIANT Nat with Nat <- Inv",
            "Naturals",
            "Inv == x = 0",
            "INIT Init\nNEXT Next\nCONSTANT Nat <- Inv\nINVARIANT Nat\n",
        ),
        (
            "CONSTRAINT Nat with Nat <- TRUE",
            "Naturals",
            "",
            "INIT Init\nNEXT Next\nCONSTANT Nat <- TRUE\nCONSTRAINT Nat\n",
        ),
    ] {
        assert_verdict(label, &base(ext, extra), cfg, &[], Verdict::Ok(1, 2));
    }
}

/// TLC puts the root's definitions, constants and their cfg values into its cfg table first,
/// then replaces with its Java method every definition of a loaded standard module that has
/// one, a module loaded only by a named INSTANCE included, and only then applies `x <- y`. So
/// a spec's own `Nat` beside `I == INSTANCE Naturals` is the Java method to the cfg's
/// INVARIANT, CONSTRAINT and `<-` (exit 151), while `Inv == Nat` still means the spec's (exit
/// 0). Every run refuses a definition of such a name, and reports TLC's error for a declared
/// constant
#[test]
fn a_named_instance_java_method_wins_the_cfg_table() {
    let base = |defs: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLES x\nInit == x = 0\nNext == x' = x\n{defs}\n====\n"
        )
    };
    for (defs, cfg) in [
        ("I == INSTANCE Naturals\nNat == x = 0", "INVARIANT Nat\n"),
        ("I == INSTANCE Sequences\nLen == x = 0", "INVARIANT Len\n"),
        (
            "I == INSTANCE Naturals\nNat == x = 0\nC == FALSE",
            "CONSTANT C <- Nat\nINVARIANT C\n",
        ),
        ("I == INSTANCE Naturals\nNat == x # 0", "CONSTRAINT Nat\n"),
        ("I == INSTANCE Naturals\nNat == Next", "INVARIANT Nat\n"),
        (
            "I == INSTANCE Naturals\nNat == x = 0\nC == FALSE\nInv == C",
            "CONSTANT C <- Nat\nINVARIANT Inv\n",
        ),
        (
            "I == INSTANCE Naturals\nNat == x = 0\nInv == Nat",
            "INVARIANT Inv\n",
        ),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\n{cfg}");
        for (run, code, v) in check_every_run(&base(defs), &cfg, &[], &[]) {
            let at = format!("{defs} on {run:?}");
            let v = assert_report(&at, code, v, &Tlc::Unsupported);
            assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
        }
    }
    let defs = "I == INSTANCE Naturals\nCONSTANT Nat\nInv == Nat";
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Nat = TRUE\nINVARIANT Nat\n";
    assert_verdict(defs, &base(defs), cfg, &[], Verdict::Error(151));
}

/// Proof modules (`TLAPS`, etc.) and `Reals` have no Java module overrides in TLC, so their
/// definitions behave as ordinary TLA+ definitions: a local `SMT == x = 1` beside
/// `P == INSTANCE TLAPS` is evaluated as an invariant (exit 12, not 151), arity mismatches on
/// `CONSTANT H <- SMTT` are rejected (exit 151), and direct cfg uses of skipped proof-module
/// definitions are conservatively refused (exit 1) rather than misreported as Java methods.
/// Checked against TLC 2.19
#[test]
fn non_java_standard_modules_do_not_shadow_cfg_table() {
    let tlaps = include_str!("../../crates/modules/tlapm/TLAPS.tla");
    let pure_shadow = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == INSTANCE TLAPS\nSMT == x = 1\n====\n";
    assert_verdict(
        "proof_pure_shadow",
        pure_shadow,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT SMT\n",
        &[("TLAPS", tlaps)],
        Verdict::Violated(12, "SMT"),
    );

    let reals_shadow = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == INSTANCE Reals\nReal == x = 1\n====\n";
    assert_verdict(
        "reals_pure_shadow",
        reals_shadow,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Real\n",
        &[],
        Verdict::Violated(12, "Real"),
    );

    let ext_tlaps =
        "---- MODULE M ----\nEXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
    for (label, cfg) in [
        ("proof_inv", "INVARIANT SMT\n"),
        ("proof_prop", "PROPERTY SMT\n"),
        ("proof_constraint", "CONSTRAINT SMT\n"),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}");
        assert_verdict(
            label,
            ext_tlaps,
            &cfg,
            &[("TLAPS", tlaps)],
            Verdict::Refused,
        );
    }

    let wrong_arity = "---- MODULE M ----\nEXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == x' = x\nH == FALSE\nInv == x = 0 /\\ H\n====\n";
    assert_verdict(
        "proof_wrong_arity",
        wrong_arity,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nCONSTANT H <- SMTT\n",
        &[("TLAPS", tlaps)],
        Verdict::Error(151),
    );
}

/// TLC evaluates a cfg-substituted state-predicate `PROPERTY` (`CONSTANT P <- Bad`) on the
/// initial states rather than at startup, stopping with exit 75 when it raises an evaluation
/// error such as `0 \div 0`. Checked against TLC 2.19
#[test]
fn cfg_substituted_property_eval_error_stops_at_runtime() {
    use crate::harness::{json, run};
    use crate::support::{BACKENDS, arg, assert_verdicts, write_spec};

    let tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == TRUE\nBad == 0 \\div 0 = 0\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTY P\nCONSTANT P <- Bad\n";
    assert_verdicts(
        "review_cfg_property",
        tla,
        cfg,
        &[],
        Verdict::Error(75),
        Verdict::Ok(1, 2),
    );
    // Spilled liveness graph (without --compact) and --no-trace also report exit 75 on both CPU backends
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    let spill = dir.path().join("spill");
    for backend in BACKENDS {
        for (mode, extra) in [
            ("spill", &["--spill", arg(&spill), "--spill-ram", "0"][..]),
            ("no-trace", &["--no-trace"][..]),
        ] {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(75), "{backend} {mode}: {v}");
        }
    }
}

/// Module-scoped overrides (`CONSTANT Z = [M]TRUE`) do not replace the written body TLC checks
/// when the cfg names `Z` as an `INVARIANT`, `PROPERTY` or `CONSTRAINT`: `Z == x = x` passes
/// (exit 0, 2 distinct, 3 generated) and `Z == x = 1` violates invariant `Z` (exit 12)
#[test]
fn scoped_overrides_keep_written_bodies_for_checks() {
    let tla_ok = "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nZ == x = x\n====\n";
    for (what, kind) in [
        ("inv_scoped_same", "INVARIANT Z"),
        ("prop_scoped_same", "PROPERTY Z"),
        ("constraint_scoped_same", "CONSTRAINT Z"),
    ] {
        let cfg =
            format!("INIT Init\nNEXT Next\n{kind}\nCONSTANT Z = [M]TRUE\nCHECK_DEADLOCK FALSE\n");
        use crate::startup_checks::{Answer, assert_tlc_or_stop};
        assert_tlc_or_stop(what, tla_ok, &cfg, &[], Answer::Ok(2, 3));
    }
    let tla_bad = "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nZ == x = 1\n====\n";
    let cfg_bad = "INIT Init\nNEXT Next\nINVARIANT Z\nCONSTANT Z = [M]TRUE\nCHECK_DEADLOCK FALSE\n";
    crate::support::assert_startup_verdict(
        "inv_scoped_false_written",
        tla_bad,
        cfg_bad,
        &[],
        Verdict::Violated(12, "Z"),
    );
}

/// TLC checks each cfg `PROPERTY` in cfg order before checking cfg `CONSTRAINT` names or later
/// properties: a tautological `\A i \in {}` property exits 77 before an undefined `CONSTRAINT`
/// or a later parameterized `PROPERTY` exits 151, while an earlier parameterized `PROPERTY`
/// still exits 151 first
#[test]
fn property_tautology_precedes_missing_constraint_and_later_param_property() {
    let tla = "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nP == \\A i \\in {} : x = i\nQ(a) == x = a\n====\n";
    assert_verdict(
        "order_empty_property_missing_constraint",
        tla,
        "INIT Init\nNEXT Next\nPROPERTY P\nCONSTRAINT Missing\nCHECK_DEADLOCK FALSE\n",
        &[],
        Verdict::Error(77),
    );
    assert_verdict(
        "order_empty_property_before_param_property",
        tla,
        "INIT Init\nNEXT Next\nPROPERTY P\nPROPERTY Q\nCHECK_DEADLOCK FALSE\n",
        &[],
        Verdict::Error(77),
    );
    assert_verdict(
        "order_param_property_before_empty_property",
        tla,
        "INIT Init\nNEXT Next\nPROPERTY Q\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
        &[],
        Verdict::Error(151),
    );
}
