//! A LET's register writes as TLC caches them: read as an expression (an invariant, a
//! CONSTRAINT, an ASSUME, a LET inside `x' = ..`) TLC evaluates each definition without
//! parameters once per LET, effects included; walked as an action in Init or Next it evaluates
//! the definition at each use, even where the use sits inside an expression. Tier 0 follows
//! both; the compiled model, which evaluates such a definition once everywhere, refuses a LET
//! definition that writes a register (TLC 2026.11.28)

use serde_json::{Value, json};

use crate::gen_error_class::{Answer, Decline, assert_every_run_declined};
use crate::harness::{AUTO_COLD, assert_probe_outrun};
use crate::support::{Tlc, assert_promoted, assert_report, assert_tlc, check_fixture};

/// x = 0, then x = `then`
fn steps(then: i64) -> [Value; 2] {
    [json!({ "x": 0 }), json!({ "x": then })]
}

#[test]
fn tier0_caches_a_let_only_where_tlc_reads_it_as_an_expression() {
    let (one, two, init) = (steps(1), steps(2), [json!({ "x": 2 })]);
    let cases: &[(&str, Tlc)] = &[
        // `A /\ A` counts 1 in an invariant, so x = 1 fails its count of 2
        ("LetTrace", Tlc::Violated("Inv", &one)),
        ("LetGlobal", Tlc::Violated("Inv", &one)),
        // and 2 in Next or Init, which reach x = 2
        ("LetAct", Tlc::Violated("Inv", &two)),
        ("LetActExpr", Tlc::Violated("Inv", &two)),
        ("LetInit", Tlc::Violated("Inv", &init)),
        // a LET inside `x' = ..` counts 1, as does a CONSTRAINT's and an ASSUME's
        ("LetActIn", Tlc::Passed((2, 2, 2))),
        ("LetConstraint", Tlc::Passed((4, 4, 4))),
        ("LetAssume", Tlc::Passed((1, 2, 1))),
        // an action-level LET's `x' = x'` tests the x' already assigned
        ("LetPrimed", Tlc::Passed((2, 2, 2))),
    ];
    for (module, want) in cases {
        for backend in [AUTO_COLD, "interp", "auto"] {
            let v = assert_tlc(module, backend, want);
            assert_eq!(v["prints"], json!([]), "{module}: {v}");
            match want {
                Tlc::Violated(_, _) if *module == "LetInit" => {
                    assert!(v["stopped_bfs"].is_null(), "{module}: {v}");
                }
                Tlc::Violated(_, _) => {
                    assert_eq!(crate::harness::counts(&v), (2, 2, 2), "{module}: {v}");
                }
                _ => assert!(v["trace"].is_null(), "{module}: {v}"),
            }
            if backend == "interp" {
                assert_eq!(v["tier0"]["outcome"], "checked", "{module}: {v}");
            } else if *module == "LetAssume" {
                assert_eq!(v["cpu_backend"], "jit", "{module}: {v}");
                if backend == AUTO_COLD {
                    // the probe stops at the register write, unless the JIT is ready first
                    if v["tier0"]["outcome"] == "declined" {
                        assert!(v["speculative"].is_null(), "{module}: {v}");
                        assert_eq!(
                            v["tier0"]["reason"],
                            "the check needs what a probe may not do: Denied(RegisterWrite)",
                            "{module}: {v}"
                        );
                    } else {
                        assert_probe_outrun(&v, module);
                    }
                }
            } else {
                assert_eq!(v["cpu_backend"], "interp", "{module}: {v}");
                assert_eq!(v["tier0"]["outcome"], "fallback", "{module}: {v}");
            }
        }
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = check_fixture(module, backend);
            match *module {
                "LetAssume" => {
                    assert_report(module, code, v, want);
                }
                "LetTrace" | "LetGlobal" => crate::evaluation_order::assert_declined(
                    module,
                    code,
                    &v,
                    crate::evaluation_order::Decline::Generation(
                        "TLCSet in an invariant, a PROPERTY or the VIEW",
                    ),
                ),
                _ => Decline::Effects.assert(module, code, &v),
            }
        }
    }
}

#[test]
fn an_invariants_let_prints_once_per_evaluation() {
    // TLC prints "once" for the one distinct state's invariant, not once per use of A
    for backend in ["auto", "interp", "jit"] {
        let v = assert_tlc("LetPrint", backend, &Tlc::Passed((1, 2, 1)));
        assert_eq!(v["prints"], json!(["\"once\""]), "{backend}: {v}");
    }
}

#[test]
fn action_let_rereads_tlcget_across_tlcset_while_expression_let_caches() {
    let one = steps(1);
    let violated = Tlc::Violated("Inv", &one);
    assert_every_run_declined(
        "LetGetAfterSet",
        &[],
        Decline::Effects,
        violated,
        &Answer::new(12, (2, 2, 2)).trace(&["x = 0", "x = 1"]),
    );
    assert_promoted("LetGetAfterSet", &violated);
    let passed = Tlc::Passed((1, 2, 1));
    assert_every_run_declined(
        "LetExprGetCached",
        &[],
        Decline::Effects,
        passed,
        &Answer::new(0, (1, 2, 1)),
    );
    assert_promoted("LetExprGetCached", &passed);
}
