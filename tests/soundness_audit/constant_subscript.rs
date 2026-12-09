//! A step, `ENABLED` or fairness formula over a constant subscript folds to the value it
//! gives wherever it computes: FALSE for `<<A>>_c` and `ENABLED <<A>>_c`, TRUE for `[A]_c`.
//! TLC computes it on every state and step all the same, so where the subscript or the
//! action fails (`<<A>>_(1 \div 0)`, `[Bad]_0` with `Bad == 1 \div 0 = 0`), TLC stops on the
//! error (exit 255). Tier 0 folded the atom without computing either, and so reported a
//! liveness violation (exit 13) or a pass (exit 0) there

use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

/// Each backend's exit on a PROPERTY: interp, a cold check, jit and rustc
type Exits = [(&'static str, i32); 4];

/// Every engine either gives TLC's verdict or refuses (exit 1)
const fn exits(interp: i32, auto: i32, jit: i32, rustc: i32) -> Exits {
    [
        ("interp", interp),
        (AUTO_COLD, auto),
        ("jit", jit),
        ("rustc", rustc),
    ]
}

/// PROPERTYs on which TLC stops with a division by zero (exit 255): where the compiled
/// model raises it as TLC does, a cold check gives TLC's 255, and an engine that cannot
/// word it as TLC does refuses
const FAILING: &[(&str, &str, Exits)] = &[
    (
        "angle over a failing subscript",
        "[]<><<Next>>_(1 \\div 0)",
        exits(1, 1, 1, 1),
    ),
    (
        "ENABLED over a failing subscript",
        "[]<>(ENABLED <<Next>>_(1 \\div 0))",
        exits(1, 255, 255, 255),
    ),
    (
        "WF over a failing subscript",
        "WF_(1 \\div 0)(Next) => []<>(x = 1)",
        exits(1, 1, 1, 1),
    ),
    (
        "SF over a failing subscript",
        "SF_(1 \\div 0)(Next) => []<>(x = 7)",
        exits(1, 1, 1, 1),
    ),
    (
        "square over a failing action",
        "<>[][Bad]_(0) /\\ <>(x = 0)",
        exits(1, 1, 1, 1),
    ),
    (
        "ENABLED over a failing action",
        "[]<>(ENABLED <<Bad>>_(0))",
        exits(1, 255, 255, 255),
    ),
    (
        "WF over a failing action",
        "WF_(0)(Bad) => []<>(x = 1)",
        exits(1, 1, 1, 1),
    ),
    (
        "SF over a failing action",
        "SF_(0)(Bad) => []<>(x = 1)",
        exits(1, 1, 1, 1),
    ),
];

/// PROPERTYs TLC decides, 2 distinct states each: a constant subscript over an action that
/// computes, `<<Bad>>_0`, whose subscript TLC compares first and so never computes Bad, and
/// `[Next]_(1 \div 0)`, whose action TLC evaluates first and finds TRUE on every step
const DECIDED: &[(&str, &str, Exits)] = &[
    (
        "square over a constant subscript",
        "<>[][Next]_(0) /\\ <>(x = 0)",
        exits(0, 0, 0, 0),
    ),
    (
        "angle over a constant subscript",
        "[]<><<Next>>_(0)",
        exits(13, 13, 13, 13),
    ),
    (
        "WF over a constant subscript",
        "WF_(0)(Next) => []<>(x = 1)",
        exits(13, 13, 13, 13),
    ),
    (
        "angle over a failing action it never reaches",
        "[]<><<Bad>>_(0)",
        exits(13, 13, 1, 1),
    ),
    (
        "square over a failing subscript it never reaches",
        "[][Next]_(1 \\div 0)",
        exits(0, 0, 1, 1),
    ),
];

fn spec(prop: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nBad == 1 \\div 0 = 0\nP == {prop}\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nPROPERTY P\n";

fn run(cases: &[(&str, &str, Exits)]) {
    for &(name, prop, backends) in cases {
        for (backend, want) in backends {
            let dir = tempfile::tempdir().expect("temp dir");
            let (p, c) = write_spec(dir.path(), "M", &spec(prop), CFG);
            let (code, v) = check(&p, &c, backend, &["--no-cache".to_string()]);
            let at = format!("{name} on {backend}");
            assert_eq!(code, Some(want), "{at}: {v}");
            match want {
                0 => assert_eq!(v["stats"]["distinct"], 2, "{at}: {v}"),
                13 => {
                    assert_eq!(v["result"], "violation", "{at}: {v}");
                    assert_eq!(v["stats"]["distinct"], 2, "{at}: {v}");
                }
                255 => assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}: {v}"),
                _ => {
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
                }
            }
        }
    }
}

#[test]
fn a_failing_constant_subscript_or_action_is_never_folded_into_a_verdict() {
    run(FAILING);
}

#[test]
fn a_constant_subscript_that_computes_keeps_tlc_s_verdict() {
    run(DECIDED);
}
