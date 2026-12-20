//! The cfg's checks TLC makes once, at startup, before it computes any state: a constant
//! CONSTRAINT or ACTION_CONSTRAINT that is FALSE is refused (exit 151), as a constant invariant
//! or property is, even for a SPECIFICATION with no Next, where pruning every initial state
//! would otherwise leave nothing to report

use serde_json::json as value;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, Run, Tlc, arg, assert_report, check_every_run, write_spec};

const SPEC: &str = r"---- MODULE Startup ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Spec == Init
Keep == FALSE
KeepState == x > 5
====
";

/// TLC refuses each constant FALSE constraint ("The constraint of Keep is equal to FALSE",
/// exit 151), and with a state constraint that prunes both initial states passes with 2
/// states generated and none distinct
#[test]
fn a_constant_false_constraint_is_refused_at_startup() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "SPECIFICATION Spec\nCONSTRAINT Keep\n",
            Some("The constraint of Keep is equal to FALSE"),
        ),
        (
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
            Some("The constraint of Keep is equal to FALSE"),
        ),
        (
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Keep\n",
            Some("The action constraint of Keep is equal to FALSE"),
        ),
        ("SPECIFICATION Spec\nCONSTRAINT KeepState\n", None),
    ];
    for b in BACKENDS {
        for (cfg, refused) in cases {
            for extra in [&[][..], &["--compact", "64"]] {
                let (spec, conf) = write_spec(dir.path(), "Startup", SPEC, cfg);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{cfg:?} {b} {extra:?}: {v}");
                match refused {
                    Some(m) => {
                        assert_eq!(out.status.code(), Some(151), "{at}");
                        assert_eq!(v["error"]["message"], m, "{at}");
                    }
                    None => {
                        assert_eq!(out.status.code(), Some(0), "{at}");
                        assert_eq!((counts(&v).0, counts(&v).1), (0, 2), "{at}");
                    }
                }
            }
        }
    }
}

/// A constant the cfg gives a value is that value, not text of the spec. TLC computes
/// `Inv == C` under `C = 1` at startup and refuses the invariant (exit 151, TLC 2026.11.28),
/// as it does `Inv == 1`
#[test]
fn an_invariant_naming_a_cfg_constant_is_computed_at_startup() {
    let tla = "---- MODULE M ----\nCONSTANT C\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == C\n====\n";
    let cfg = "CONSTANT C = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        assert_report(
            &format!("{run:?}"),
            code,
            v,
            &Tlc::Config("The invariant of Inv is equal to 1"),
        );
    }
}

/// `TLCExt!AssertError(err, e)` requires `err` to be a string literal where it is written,
/// so a constant the cfg gives a string fails the ASSUME (exit 10, TLC 2026.11.28: "a
/// non-string expression ... was used as the err of an AssertError(err, exp)"); the
/// generator refuses AssertError, and the default backend gives tier 0's answer
#[test]
fn assert_error_refuses_a_cfg_string_as_its_message() {
    let tla = "---- MODULE M ----\nEXTENDS TLCExt, Integers\nCONSTANT C\nVARIABLE x\n\
               Init == x = 0\nNext == x' = x\nASSUME AssertError(C, 1 \\div 0)\n====\n";
    let cfg = "CONSTANT C = \"boom\"\nINIT Init\nNEXT Next\n";
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        let at = format!("{run:?}: {v}");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => {
                assert_eq!(code, Some(10), "{at}");
                assert_eq!(v["error"]["kind"], "assumption", "{at}");
            }
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                assert_report(&format!("{run:?}"), code, v, &Tlc::Refused);
            }
        }
    }
}

/// A spec whose cfg substitutes `Bad`, a definition whose computation fails, for the
/// constant `N`, with `Init` written by the caller
fn failing_substitution(bad: &str, init: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nCONSTANT N\nVARIABLE x\n\
         Bad == PrintT(\"bad\") /\\ {bad} \\div 0 = 1\nInit == {init}\n\
         Next == x' = (x + 1) % 2\n====\n"
    )
}

const FAILING_SUBSTITUTION_CFG: &str = "CONSTANT N <- Bad\nINIT Init\nNEXT Next\n";

/// TLC computes a cfg substitution's definition as it reads the cfg and, for a body of
/// constant level, drops an error there and keeps no value, so an unused `N <- Bad` passes
/// (2 distinct, 3 generated, depth 2, with `"bad"` printed for the substitution and again for
/// `Bad`'s own definition), and a use raises the error in Init (exit 75, with `"bad"` printed
/// four times, TLC 2026.11.28). The generator does not print what a definition prints at
/// startup and says so in its notes, so its runs, and a warm default run reusing its model,
/// check the counts alone
#[test]
fn a_failing_constant_level_substitution_fails_only_where_it_is_used() {
    let unused = failing_substitution("1", "x = 0");
    for (run, code, v) in check_every_run(&unused, FAILING_SUBSTITUTION_CFG, &[], &[]) {
        let at = format!("{run:?}");
        let v = assert_report(&at, code, v, &Tlc::Passed((2, 3, 2)));
        match run {
            Run::Interp | Run::AutoCold => {
                assert_eq!(v["prints"], value!(["\"bad\"", "\"bad\""]), "{at}: {v}");
            }
            Run::AutoWarm | Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {}
        }
    }
    let used = failing_substitution("1", "x = 0 /\\ N");
    for (run, code, v) in check_every_run(&used, FAILING_SUBSTITUTION_CFG, &[], &[]) {
        let at = format!("{run:?}");
        let v = assert_report(&at, code, v, &Tlc::InitEvaluation);
        assert_eq!(
            v["prints"],
            value!(["\"bad\"", "\"bad\"", "\"bad\"", "\"bad\""]),
            "{at}: {v}"
        );
    }
}

/// For a body above constant level TLC stops as it reads the cfg instead ("The configuration
/// file substitutes constant N with non-constant Bad", exit 151, TLC 2026.11.28): the
/// generator stops there too, and the interpreter refuses a substitution reading the state
#[test]
fn a_failing_state_level_substitution_stops_the_check() {
    let tla = failing_substitution("x", "x = 0");
    for (run, code, v) in check_every_run(&tla, FAILING_SUBSTITUTION_CFG, &[], &[]) {
        let at = format!("{run:?}: {v}");
        match run {
            Run::Interp => assert_report(&at, code, v, &Tlc::Refused),
            Run::AutoCold
            | Run::AutoWarm
            | Run::Jit
            | Run::JitCompact
            | Run::JitSpill
            | Run::Rustc => {
                assert_eq!(code, Some(151), "{at}");
                assert_eq!(v["error"]["kind"], "config", "{at}");
                v
            }
        };
    }
}

/// Without Next, TLC drops a constant-level TRUE invariant before checking whether Next is
/// required (TLC 2026.11.28): `SPECIFICATION Init` + `INVARIANT T` exits 75 with
/// `no_next_action`, `INIT Init` + `INVARIANT T` + `PROPERTY F` exits 13 on `F`, and a
/// state-level `INVARIANT Good` still stops at startup with exit 151
#[test]
fn missing_next_drops_constant_true_invariants_as_tlc_does() {
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nT == TRUE\nGood == x = 0\nF == x = 1\n====\n";

    for (run, code, v) in check_every_run(tla, "SPECIFICATION Init\nINVARIANT Good\n", &[], &[]) {
        let at = format!("Good {run:?}: {v}");
        match run {
            Run::JitCompact | Run::JitSpill if code == Some(1) => {
                assert_eq!(v["result"], "stopped", "{at}");
            }
            _ => {
                assert_eq!(code, Some(151), "{at}");
                assert_eq!(v["error"]["kind"], "config", "{at}");
            }
        }
    }

    for (run, code, v) in check_every_run(tla, "SPECIFICATION Init\nINVARIANT T\n", &[], &[]) {
        let at = format!("T {run:?}: {v}");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => {
                assert_eq!(code, Some(75), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(v["error"]["kind"], "no_next_action", "{at}");
            }
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                if code == Some(1) {
                    assert_eq!(v["result"], "stopped", "{at}");
                } else {
                    assert_eq!(code, Some(75), "{at}");
                    assert_eq!(v["error"]["kind"], "no_next_action", "{at}");
                }
            }
        }
    }

    for (run, code, v) in check_every_run(tla, "INIT Init\nINVARIANT T\nPROPERTY F\n", &[], &[]) {
        let at = format!("F {run:?}: {v}");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => {
                assert_eq!(code, Some(13), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "F", "{at}");
            }
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                if code == Some(1) {
                    assert_eq!(v["result"], "stopped", "{at}");
                } else {
                    assert_eq!(code, Some(13), "{at}");
                    assert_eq!(v["violation"]["property"], "F", "{at}");
                }
            }
        }
    }
}
