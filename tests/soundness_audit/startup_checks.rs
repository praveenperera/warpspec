//! The cfg's checks TLC makes once, at startup, before it computes any state: a constant
//! CONSTRAINT or ACTION_CONSTRAINT that is FALSE is refused (exit 151), as a constant invariant
//! or property is, even for a SPECIFICATION with no Next, where pruning every initial state
//! would otherwise leave nothing to report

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
