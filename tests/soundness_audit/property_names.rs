//! The name a violated PROPERTY conjunct reports: TLC checks each boxed state predicate as an
//! invariant, each `[][A]_v` on every step and each state predicate on the initial states,
//! named by the definition or operator it was unfolded from, where its innermost conjunct or
//! `\A` body is written, or the PROPERTY itself, whichever TLC met last

use serde_json::json;

use crate::harness::{json, run};
use crate::support::{BACKENDS, Expect, Tlc, arg, assert_every_run, write_spec};

/// `Inner` and `Mid` define boxed state predicates the PROPERTY reaches, x = 0 fails at the
/// second state
const DEFS: &str = r"Inner == [](x = 0)
Mid == (x < 5) /\ Inner";

/// Each PROPERTY body and the name TLC 2.19 reports for it (exit 12, 2 generated, 2
/// distinct, trace x = 0 -> 1)
const CASES: [(&str, &str); 5] = [
    (r"(x = 0) /\ Inner", "Inner"),
    ("Inner", "Inner"),
    (r"[](x < 5) /\ Inner", "Inner"),
    (r"(x = 0) /\ Mid", "Inner"),
    (r"LET L == [](x = 0) IN (x < 5) /\ L", "L"),
];

#[test]
fn a_nested_boxed_state_predicate_is_named_as_tlc_names_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (i, (prop, want)) in CASES.iter().enumerate() {
        let name = format!("PropName{i}");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1\n{DEFS}\nProp == {prop}\n====\n"
        );
        let (p, f) = write_spec(
            dir.path(),
            &name,
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        );
        for b in BACKENDS {
            let out = run(&[
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("Prop == {prop} on {b}: {v}");
            assert_eq!(out.status.code(), Some(12), "{at}");
            assert_eq!(v["violation"]["property"], *want, "{at}");
            let s = crate::support::stop_totals(&v);
            assert_eq!(s["generated"], 2, "{at}");
            assert_eq!(s["distinct"], 2, "{at}");
            let xs: Vec<_> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {at}"))
                .iter()
                .map(|s| s["vars"]["x"].clone())
                .collect();
            assert_eq!(xs, [0, 1], "{at}");
        }
    }
}

/// The engines that check a case
enum Engines {
    All,
    Interpreter,
}

/// TLC names each check it pulls out of a PROPERTY by the name `processConfigProps` threads
/// down: where each conjunct or bounded `\A` body it enters is written, SANY's
/// `line a, col b to line c, col d of module M`, and the operator each definition or call it
/// unfolds applies, an operator parameter included. Each fixture's `Prop` sits on line 7,
/// x = y = TRUE at first and x flips each step (TLC 2026.11.28)
#[test]
fn a_property_conjunct_is_named_as_tlc_threads_its_name() {
    use Engines::{All, Interpreter};
    let init = [json!({"x": true, "y": true})];
    let step = [
        json!({"x": true, "y": true}),
        json!({"x": false, "y": true}),
    ];
    let at = |cols: &str, module: &str| format!("line 7, {cols} of module {module}");
    let inv = at("col 23 to line 7, col 34", "PropNameInv");
    let init_conj = at("col 10 to line 7, col 18", "PropNameInit");
    let action = at("col 23 to line 7, col 37", "PropNameAction");
    let forall = at("col 27 to line 7, col 38", "PropNameForall");
    let forall_init = at("col 54 to line 7, col 64", "PropNameForallInit");
    let bag = at("col 10 to line 7, col 60", "PropNameBag");
    // each with which engines check it. The compiled engines still decline a check whose name
    // comes from a call that captured its argument unevaluated. The JIT of 0.4.0 answered
    // `PropNameRelation` and `PropNameBagParam` as TLC does
    let cases = [
        // (x = TRUE) /\ [](x = TRUE)
        ("PropNameInv", All, Tlc::Violated(&inv, &step)),
        // (x = FALSE) /\ [](x = TRUE)
        ("PropNameInit", All, Tlc::InitViolated(&init_conj, &init)),
        // (x = TRUE) /\ [][x' = x]_vars
        ("PropNameAction", All, Tlc::ActionViolated(&action, &step)),
        // \A i \in {1, 2} : [](x = TRUE)
        ("PropNameForall", All, Tlc::Violated(&forall, &step)),
        // (x = TRUE) /\ \A i \in {1, 2} : (y = TRUE /\ x # (i = 1))
        (
            "PropNameForallInit",
            All,
            Tlc::InitViolated(&forall_init, &init),
        ),
        // (y = TRUE) /\ G(FALSE) with G(p) == x = p
        ("PropNameApply", Interpreter, Tlc::InitViolated("G", &init)),
        // LET x1(x2(_)) == x2([][x']_x0) IN x1(x3), with x3(a) == a
        (
            "PropNameParam",
            Interpreter,
            Tlc::ActionViolated("x2", &step),
        ),
        // x1(LAMBDA x3 : [][x']_x0) with x1(x2(_)) == x2(FALSE)
        (
            "PropNameLambda",
            Interpreter,
            Tlc::ActionViolated("x2", &step),
        ),
        // x1(x2) with x1(def_arg(_)) == def_arg([][x']_x0) and x2(def_arg) == def_arg
        (
            "PropNameDefArg",
            Interpreter,
            Tlc::ActionViolated("def_arg", &step),
        ),
        // (B1 \sqsubseteq B2) /\ [](x = TRUE), whose Bags operator TLC computes in Java
        // rather than unfold
        ("PropNameBag", All, Tlc::InitViolated(&bag, &init)),
        // [](BagIn(TRUE, [e \in {x} |-> 1]))
        ("PropNameBagInv", All, Tlc::Violated("Prop", &step)),
        // G(BagIn, FALSE) /\ [](x = TRUE) with G(F(_, _), a) == F(a, [e \in {x} |-> 1])
        (
            "PropNameBagParam",
            Interpreter,
            Tlc::InitViolated("G", &init),
        ),
        // EmptyBag /\ [](x = TRUE), a method TLC finds no value in
        (
            "PropNameBagEmpty",
            All,
            Tlc::Config(
                "The operator EmptyBag, which TLC computes in Java,\ncannot be used as a property",
            ),
        ),
        // IsPartiallyOrdered(R, {1, 2}) /\ [](x = TRUE), whose definition TLC unfolds as no Java
        // computes it
        (
            "PropNameRelation",
            Interpreter,
            Tlc::InitViolated(
                "line 37, col 35 to line 37, col 40 of module Relation",
                &init,
            ),
        ),
    ];
    for (spec, engines, want) in cases {
        let (tier0, compiled) = match engines {
            All => (want, want),
            Interpreter => (want, Tlc::Unsupported),
        };
        let expect = Expect {
            tier0,
            compiled,
            compact: compiled,
        };
        assert_every_run(spec, &[], &expect);
    }
    // `--skip-liveness` checks only the `[]P`s, as invariants by the same names, the
    // conjunction's beside the initial conjunct it leaves unchecked too
    for (spec, name) in [("PropNameInv", &inv), ("PropNameForall", &forall)] {
        let want = Tlc::Violated(name, &step);
        assert_every_run(spec, &["--skip-liveness"], &Expect::everywhere(want));
    }
}
