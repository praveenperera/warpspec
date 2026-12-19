//! The cfg's checks TLC makes once, at startup, before it computes any state: a constant
//! CONSTRAINT or ACTION_CONSTRAINT that is FALSE is refused (exit 151), as a constant invariant
//! or property is, even for a SPECIFICATION with no Next, where pruning every initial state
//! would otherwise leave nothing to report

use serde_json::{Value, json as value};

use crate::harness::{AUTO_COLD, counts, json, run};
use crate::support::{
    BACKENDS, Run, Tlc, arg, assert_report, check_every_run, check_modes, write_spec,
};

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

/// TLC's answer to a check of a model whose one variable is `x` and that prints nothing, as
/// [`assert_tlc_or_stop`] compares a run with it
#[derive(Clone, Copy, Debug)]
pub(crate) enum Answer {
    /// No error, with these distinct and generated counts
    Ok(u64, u64),
    /// The invariant or property `property` violated, exit 12 or 13, by the behavior whose
    /// states give `x` these values, as TLC prints them
    Violated {
        exit: i32,
        property: &'static str,
        trace: &'static [&'static str],
    },
    /// An error with this exit code, reported with the behavior up to the state it stopped on,
    /// each state by the value TLC prints for `x`, none for an error found at startup
    Error {
        exit: i32,
        trace: &'static [&'static str],
    },
}

/// The values a report's trace gives `x`, as TLC prints them, or `None` with no trace
fn trace_of(at: &str, v: &Value) -> Option<Vec<String>> {
    let states = v["trace"].as_array()?;
    let values = states.iter().map(|s| match s["tla"]["x"].as_str() {
        Some(x) => x.to_string(),
        None => panic!("{at}: a state without x: {v}"),
    });
    Some(values.collect())
}

/// Asserts the trace of report `v` gives `x` the values `want`, or that it has none when
/// `want` is empty
fn assert_trace(at: &str, v: &Value, want: &[&str]) {
    let got = trace_of(at, v).unwrap_or_default();
    assert_eq!(got, want, "{at}: {v}");
    assert_eq!(v["lasso_trace"], Value::Null, "{at}: {v}");
}

/// Asserts checking module `M` with `tla` and `cfg` beside `others` gives TLC's `want` on the
/// default cold check, and on each compiled backend and storage mode either `want` or a stop
/// (exit 1, `"stopped"`) that carries no part of an answer: no counts, violation, trace,
/// simulation or print
pub(crate) fn assert_tlc_or_stop(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    want: Answer,
) {
    for backend in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, others, backend) {
            let at = format!("{what} on {at}");
            assert_eq!(v["prints"], value!([]), "{at}: {v}");
            assert_eq!(v["simulation"], Value::Null, "{at}: {v}");
            if backend != AUTO_COLD && code == Some(1) {
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["stats"], Value::Null, "{at}: {v}");
                assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                assert_eq!(v["trace"], Value::Null, "{at}: {v}");
                assert_eq!(v["lasso_trace"], Value::Null, "{at}: {v}");
                continue;
            }
            match want {
                Answer::Ok(distinct, generated) => {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                    let (d, g, _) = counts(&v);
                    assert_eq!((d, g), (distinct, generated), "{at}: {v}");
                    assert_trace(&at, &v, &[]);
                }
                Answer::Violated {
                    exit,
                    property,
                    trace,
                } => {
                    assert_eq!(code, Some(exit), "{at}: {v}");
                    assert_eq!(v["result"], "violation", "{at}: {v}");
                    assert_eq!(v["violation"]["property"], property, "{at}: {v}");
                    assert_trace(&at, &v, trace);
                }
                Answer::Error { exit, trace } => {
                    assert_eq!(code, Some(exit), "{at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                    assert_trace(&at, &v, trace);
                }
            }
        }
    }
}

/// TLC checks a constant invariant or property once, before Init: a FALSE one stops the check
/// (exit 151) even when Init would fail, including a property FALSE only once its operators
/// are expanded, while one whose evaluation fails is left for the states, so an empty Init
/// passes with none (exit 0) and one initial state stops on it (exit 75)
#[test]
fn constant_checks_run_before_init_as_tlc_schedules_them() {
    let spec = |init: &str, defs: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == {init}\n\
             Next == x' = x\n{defs}====\n"
        )
    };
    let inv = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let prop = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let false_set = "Inv == {[i \\in {1} |-> 1]} = {}\n";
    let failing = "Inv == CHOOSE n \\in {} : TRUE\n";
    let cases = [
        (
            "false function set",
            "x = 0",
            false_set,
            inv,
            Answer::Error {
                exit: 151,
                trace: &[],
            },
        ),
        (
            "false before a failing Init",
            "x = 1 \\div 0",
            false_set,
            inv,
            Answer::Error {
                exit: 151,
                trace: &[],
            },
        ),
        (
            "true function set",
            "x = 0",
            "Inv == {[i \\in {1} |-> 1]} # {}\n",
            inv,
            Answer::Ok(1, 2),
        ),
        (
            "expanded property",
            "x = 0",
            "Never(v) == FALSE\nProp == Never(x)\n",
            prop,
            Answer::Error {
                exit: 151,
                trace: &[],
            },
        ),
        (
            "state property",
            "x = 0",
            "Never(v) == FALSE\nProp == x = 0\n",
            prop,
            Answer::Ok(1, 2),
        ),
        (
            "failing, no state",
            "x \\in {}",
            failing,
            inv,
            Answer::Ok(0, 0),
        ),
        (
            "failing, one state",
            "x = 0",
            failing,
            inv,
            Answer::Error {
                exit: 75,
                trace: &["0"],
            },
        ),
    ];
    for (what, init, defs, cfg, want) in cases {
        assert_tlc_or_stop(what, &spec(init, defs), cfg, &[], want);
    }
}
