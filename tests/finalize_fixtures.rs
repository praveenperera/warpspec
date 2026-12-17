//! TLC's finalization fixtures (`tests/fixtures/finalize`, each with TLC's single-worker output
//! and exit code) through `warpspec tlc` on the interpreter backend: the ALIAS on the printed
//! trace, the worker's counterexample and the POSTCONDITIONs. Each run exits as TLC does and
//! prints TLC's prints in TLC's order, its states, errors and counts, or refuses where the
//! interpreter cannot match TLC

#[path = "../crates/interp/tests/support/tlc_out.rs"]
mod tlc_out;

use std::path::Path;
use std::process::Output;

/// The fixture `name` checked by `warpspec tlc` with one worker on the interpreter, in a copy
/// of its directory
fn run(name: &str) -> Output {
    let dir = std::env::temp_dir().join(format!("warpspec-finalize-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");
    for file in ["R.tla", "R.cfg"] {
        std::fs::copy(tlc_out::fixture(name).join(file), dir.join(file)).expect("copy fixture");
    }
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-workers", "1", "-config", "R.cfg", "R.tla"])
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .current_dir(&dir)
        .output()
        .expect("run warpspec tlc");
    let _ = std::fs::remove_dir_all(Path::new(&dir));
    out
}

const MATCHED: &[&str] = &[
    "boom",
    "default",
    "dp",
    "emptyCx",
    "empty",
    "err",
    "exit",
    "fail",
    "failprint",
    "first",
    "init",
    "lateconstant",
    "live",
    "long2",
    "never",
    "ok",
    "once",
    "order2",
    "order3",
    "ordering",
    "pair",
    "pick",
    "picked",
    "recover",
    "repeated",
    "storedorder",
    "storedview",
    "totals",
    "twopost",
];

#[test]
fn each_fixture_exits_and_prints_as_tlc_does() {
    let mut wrong = Vec::new();
    for name in MATCHED {
        let (tlc, exit) = tlc_out::tlc(name);
        let out = run(name);
        let text = String::from_utf8_lossy(&out.stdout);
        let ours = tlc_out::read(&text);
        for (what, same) in [
            ("exit", out.status.code() == Some(exit)),
            ("prints", ours.prints == tlc.prints),
            ("states", ours.states == tlc.states),
            // TLC names a raised Next error by its own message and call stack, where the
            // TLC-format report names the action that raised it
            ("errors", ours.errors == tlc.errors || *name == "boom"),
            ("counts", ours.counts == tlc.counts),
        ] {
            if !same {
                wrong.push(format!("{name} {what}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Where the finalizers read what the interpreter does not keep (CounterExample's action
/// records, a Trace TLC cannot look up on a rebuilt state, an interactive PickSuccessor), the
/// check stops instead of answering unlike TLC
#[test]
fn what_the_interpreter_cannot_finalize_as_tlc_stops_the_check() {
    for name in [
        "cycle",
        "stem",
        "stemstut",
        "live3",
        "viol",
        "noninitdead",
        "solo",
        "long",
        "triple",
        "prune",
    ] {
        let out = run(name);
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(1), "{name}: {text}");
        assert!(
            text.contains("unsupported by the interpreter"),
            "{name}: {text}"
        );
    }
}
