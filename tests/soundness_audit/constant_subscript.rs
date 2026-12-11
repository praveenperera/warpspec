//! A step, `ENABLED` or fairness formula over a constant subscript is an atom TLC keeps
//! (`LNAction`, `LNStateAST`) and computes on every state and step it reads it on, its action
//! and its subscript, though its value never changes: FALSE for `<<A>>_c` and
//! `ENABLED <<A>>_c`, TRUE for `[A]_c`. So where the subscript or the action fails
//! (`<<A>>_(1 \div 0)`, `[Bad]_0` with `Bad == 1 \div 0 = 0`), TLC stops on the error (exit
//! 255) on the first step it reads it on, and where it never fails TLC decides the PROPERTY.
//! Folding such an atom to its value once gave a liveness violation (exit 13) or a pass (exit
//! 0) there, or a refusal where TLC decides. TLC's answers are from TLC 2026.11.28

use serde_json::Value;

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

/// PROPERTYs on which TLC stops with a division by zero (exit 255) on the first step it reads
/// the atom on, after 2 states generated, 2 distinct and 1 left on the queue, its trace the
/// initial state: every engine raises it there as TLC does
const FAILING: &[(&str, &str, Exits)] = &[
    (
        "angle over a failing subscript",
        "[]<><<Next>>_(1 \\div 0)",
        exits(255, 255, 255, 255),
    ),
    (
        "ENABLED over a failing subscript",
        "[]<>(ENABLED <<Next>>_(1 \\div 0))",
        exits(255, 255, 255, 255),
    ),
    (
        "WF over a failing subscript",
        "WF_(1 \\div 0)(Next) => []<>(x = 1)",
        exits(255, 255, 255, 255),
    ),
    (
        "SF over a failing subscript",
        "SF_(1 \\div 0)(Next) => []<>(x = 7)",
        exits(255, 255, 255, 255),
    ),
    (
        "square over a failing action",
        "<>[][Bad]_(0) /\\ <>(x = 0)",
        exits(255, 255, 255, 255),
    ),
    (
        "ENABLED over a failing action",
        "[]<>(ENABLED <<Bad>>_(0))",
        exits(255, 255, 255, 255),
    ),
    (
        "WF over a failing action",
        "WF_(0)(Bad) => []<>(x = 1)",
        exits(255, 255, 255, 255),
    ),
    (
        "SF over a failing action",
        "SF_(0)(Bad) => []<>(x = 1)",
        exits(255, 255, 255, 255),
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
        exits(13, 13, 13, 13),
    ),
    (
        "square over a failing subscript it never reaches",
        "[][Next]_(1 \\div 0)",
        exits(0, 0, 0, 0),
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
                255 => {
                    assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}: {v}");
                    // tier 0's totals where it stopped, the compiled search's otherwise
                    let bfs = match &v["stopped_bfs"] {
                        Value::Null => &v["compiled_bfs"],
                        at => at,
                    };
                    assert_eq!(
                        (&bfs["generated"], &bfs["distinct"], &bfs["queue"]),
                        (&2.into(), &2.into(), &1.into()),
                        "{at}: {v}"
                    );
                    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}: {v}");
                    assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}: {v}");
                }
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
