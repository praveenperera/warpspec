//! A LET's register writes as TLC caches them: read as an expression (an invariant, a
//! CONSTRAINT, an ASSUME, a LET inside `x' = ..`) TLC evaluates each definition without
//! parameters once per LET, effects included; walked as an action in Init or Next it evaluates
//! the definition at each use, even where the use sits inside an expression. Tier 0 follows
//! both; the compiled model, which evaluates such a definition once everywhere, refuses a LET
//! definition that writes a register (TLC 2026.11.28)

use serde_json::{Value, json};

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted, assert_tlc};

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
        for backend in ["auto", "interp"] {
            let v = assert_tlc(module, backend, want);
            assert_eq!(
                v["tier0"]["outcome"], "checked",
                "{module} under {backend}: {v}"
            );
        }
        let v = assert_tlc(module, "jit", &Tlc::Refused);
        let m = v["error"]["message"].as_str().unwrap_or_default();
        assert!(m.contains("writes a TLC register"), "{module}: {m}");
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
    assert_every_run(
        "LetGetAfterSet",
        &[],
        &Expect {
            tier0: violated,
            compiled: violated,
            // compact/spill refuse specs that write TLC registers
            compact: Tlc::Stopped("generation"),
        },
    );
    assert_promoted("LetGetAfterSet", &violated);
    let passed = Tlc::Passed((1, 2, 1));
    assert_every_run(
        "LetExprGetCached",
        &[],
        &Expect {
            tier0: passed,
            compiled: passed,
            compact: Tlc::Stopped("generation"),
        },
    );
    assert_promoted("LetExprGetCached", &passed);
}
