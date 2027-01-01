//! The cfg's checks TLC makes once, at startup, before it computes any state: a constant
//! CONSTRAINT or ACTION_CONSTRAINT that is FALSE is refused (exit 151), as a constant invariant
//! or property is, even for a SPECIFICATION with no Next, where pruning every initial state
//! would otherwise leave nothing to report

use serde_json::{Value, json as value};

use crate::harness::{counts, json, run};
use crate::support::{
    BACKENDS, Run, Tlc, Verdict, arg, assert_report, assert_verdict, check, check_every_run,
    check_modes, write_spec,
};

pub(crate) fn assert_unsupported(code: Option<i32>, v: &Value, message: &str, prints: &[&str]) {
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], crate::harness::refusal_kind(v), "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    let actual = v["error"]["message"].as_str().expect("a stop has a reason");
    // expression ids are not part of the refusal reason
    let reason = actual
        .strip_prefix("unsupported feature: the analysis does not follow expression ExprId(")
        .and_then(|s| s.split_once("): "))
        .map(|(_, why)| why)
        .unwrap_or(actual);
    assert_eq!(reason, message, "{v}");
    for field in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
        assert_eq!(v[field], Value::Null, "{field}: {v}");
    }
    assert_eq!(v["prints"], value!(prints), "{v}");
}

fn startup_runs(tla: &str, cfg: &str) -> impl Iterator<Item = (Run, Option<i32>, Value)> {
    check_every_run(tla, cfg, &[], &[]).into_iter()
}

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
                    None if matches!(b, "jit" | "rustc") => {
                        assert_unsupported(out.status.code(), &v, NO_ACTIONS, &[]);
                    }
                    None if !extra.is_empty() => {
                        assert_unsupported(
                            out.status.code(),
                            &v,
                            &format!(
                                "compact tables, spill budgets and fixed frontiers require a \
                                 compiled CPU search. Compilation stopped because {NO_ACTIONS}"
                            ),
                            &[],
                        );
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
    for (run, code, v) in startup_runs(tla, cfg) {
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
/// non-string expression ... was used as the err of an AssertError(err, exp)"); all
/// exact backends check the assumption before search
#[test]
fn assert_error_refuses_a_cfg_string_as_its_message() {
    let tla = "---- MODULE M ----\nEXTENDS TLCExt, Integers\nCONSTANT C\nVARIABLE x\n\
               Init == x = 0\nNext == x' = x\nASSUME AssertError(C, 1 \\div 0)\n====\n";
    let cfg = "CONSTANT C = \"boom\"\nINIT Init\nNEXT Next\n";
    for (run, code, v) in startup_runs(tla, cfg) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(10), "{at}");
        assert_eq!(v["error"]["kind"], "assumption", "{at}");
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
/// three times before TLC repeats Init for diagnostics and once more on replay). A forced compiler that cannot
/// perform the print during Init must keep the two startup prints on its stop
#[test]
fn a_failing_constant_level_substitution_fails_only_where_it_is_used() {
    let unused = failing_substitution("1", "x = 0");
    for (run, code, v) in startup_runs(&unused, FAILING_SUBSTITUTION_CFG) {
        let at = format!("{run:?}");
        let v = assert_report(&at, code, v, &Tlc::Passed((2, 3, 2)));
        assert_eq!(v["prints"], value!(["\"bad\"", "\"bad\""]), "{at}: {v}");
    }
    let used = failing_substitution("1", "x = 0 /\\ N");
    for (run, code, v) in startup_runs(&used, FAILING_SUBSTITUTION_CFG) {
        let at = format!("{run:?}");
        if matches!(run, Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc) {
            assert_unsupported(
                code,
                &v,
                "unsupported effect: the compilation is granted no effects",
                &["\"bad\"", "\"bad\""],
            );
            continue;
        }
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
/// diagnostic follows the substitution's first print
#[test]
fn a_failing_state_level_substitution_stops_the_check() {
    let tla = failing_substitution("x", "x = 0");
    for (run, code, v) in startup_runs(&tla, FAILING_SUBSTITUTION_CFG) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(151), "{at}");
        assert_eq!(v["error"]["kind"], "config", "{at}");
        assert_eq!(v["prints"], value!(["\"bad\""]), "{at}");
    }
}

/// Without Next, TLC drops a constant-level TRUE invariant before checking whether Next is
/// required (TLC 2026.11.28): `SPECIFICATION Init` + `INVARIANT T` exits 75 with
/// `no_next_action`, `INIT Init` + `INVARIANT T` + `PROPERTY F` exits 13 on `F`, and a
/// state-level `INVARIANT Good` still stops at startup with exit 151
#[test]
fn missing_next_drops_constant_true_invariants_as_tlc_does() {
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nT == TRUE\nGood == x = 0\nF == x = 1\n====\n";

    for (run, code, v) in startup_runs(tla, "SPECIFICATION Init\nINVARIANT Good\n") {
        let at = format!("Good {run:?}: {v}");
        assert_eq!(code, Some(151), "{at}");
        assert_eq!(v["error"]["kind"], "config", "{at}");
    }

    for (run, code, v) in startup_runs(tla, "SPECIFICATION Init\nINVARIANT T\n") {
        if matches!(run, Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc) {
            assert_unsupported(code, &v, NO_ACTIONS, &[]);
            continue;
        }
        let at = format!("T {run:?}: {v}");
        assert_eq!(code, Some(75), "{at}");
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], "no_next_action", "{at}");
    }

    for (run, code, v) in startup_runs(tla, "INIT Init\nINVARIANT T\nPROPERTY F\n") {
        if matches!(run, Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc) {
            assert_unsupported(code, &v, NO_ACTIONS, &[]);
            continue;
        }
        let at = format!("F {run:?}: {v}");
        assert_eq!(code, Some(13), "{at}");
        assert_eq!(v["result"], "violation", "{at}");
        assert_eq!(v["violation"]["property"], "F", "{at}");
    }
}

const NO_ACTIONS: &str = "startup could not split Next into its actions";
pub(crate) const DEFERRED_ERROR: Answer<'static> = Answer::Error {
    exit: 75,
    trace: &["0"],
};
pub(crate) const NO_LAYOUT: &str =
    "unsupported feature: no state the search generates gives variable x a value";
pub(crate) const JAVA: &str = "a Java method without a proven operand plan";
pub(crate) const NO_VALUES: Answer<'static> = Answer::ForcedDecline(NO_LAYOUT, &Answer::Ok(0, 0));

/// TLC's answer to a check of a model whose one variable is `x` and that prints nothing, as
/// [`assert_tlc_or_stop`] compares a run with it
#[derive(Clone, Copy, Debug)]
pub(crate) enum Answer<'a> {
    /// A forced compiler cannot execute this model; automatic selection must give the answer
    ForcedDecline(&'a str, &'a Answer<'a>),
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
/// default cold check, and on each exact backend the same answer, with compact storage rejected before startup
/// (exit 1, `"stopped"`) that carries no part of an answer: no counts, violation, trace,
/// simulation or print
pub(crate) fn assert_tlc_or_stop(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    want: Answer<'_>,
) {
    assert_tlc_or_stop_showing(what, tla, cfg, others, want, Shown::default());
}

/// Asserts checking module `M` with `tla` and `cfg` beside `others` refuses on every backend
/// and storage mode, the default cold check included (exit 1, `"stopped"`, unsupported), with
/// no part of an answer: no counts, violation, trace, simulation or print
pub(crate) fn assert_refused_everywhere(what: &str, tla: &str, cfg: &str, others: &[(&str, &str)]) {
    for backend in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, others, backend) {
            let at = format!("{what} on {at}");
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for field in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                assert_eq!(v[field], Value::Null, "{at}: {field}: {v}");
            }
            assert_eq!(v["prints"], value!([]), "{at}: {v}");
        }
    }
}

/// What TLC's run shows beside its [`Answer`]: the lines it printed, those it prints again
/// re-evaluating a state to locate an error included, and, for an error, its message
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Shown<'a> {
    pub(crate) prints: &'a [&'a str],
    pub(crate) message: Option<&'a str>,
}

/// [`assert_tlc_or_stop`] for a check that prints `shown.prints` or reports `shown.message`:
/// a run that answers prints them, and a stop carries none
pub(crate) fn assert_tlc_or_stop_showing(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    want: Answer<'_>,
    shown: Shown<'_>,
) {
    for backend in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, others, backend) {
            let at = format!("{what} on {at}");
            let want = match want {
                Answer::ForcedDecline(message, _) if matches!(backend, "jit" | "rustc") => {
                    assert_unsupported(code, &v, message, &[]);
                    continue;
                }
                Answer::ForcedDecline(_, answer) => *answer,
                answer => answer,
            };
            assert_eq!(v["simulation"], Value::Null, "{at}: {v}");
            assert_eq!(v["prints"], value!(shown.prints), "{at}: {v}");
            match want {
                Answer::ForcedDecline(..) => {
                    panic!("nested compiler expectation")
                }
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
                    if let Some(m) = shown.message {
                        assert_eq!(v["error"]["message"], m, "{at}: {v}");
                    }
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
        ("failing, no state", "x \\in {}", failing, inv, NO_VALUES),
        ("failing, one state", "x = 0", failing, inv, DEFERRED_ERROR),
    ];
    for (what, init, defs, cfg, want) in cases {
        assert_tlc_or_stop(what, &spec(init, defs), cfg, &[], want);
    }
}

/// A use the cfg replaces by a definition runs the written body afresh, uncached, while TLC's
/// startup keeps the value on the replacement's own declaration: with `P == PrintT("p")`,
/// `Foo == 1` and `Foo <- P`, scoped or not, declaring `P` first prints "p" four times and
/// declaring `Foo` first three times, whichever order `Init == x = <<.., .., Foo>>` reads them
/// in (TLC 2026.11, exit 0, 1 distinct, 2 generated). A compiled check may stop instead,
/// carrying no part of an answer
#[test]
fn a_replaced_use_invokes_the_written_body_at_each_use() {
    let p = "P == PrintT(\"p\")";
    for (decls, prints) in [([p, "Foo == 1"], 4), (["Foo == 1", p], 3)] {
        for (init, scope) in [
            ("<<P, Foo, Foo>>", ""),
            ("<<Foo, P, Foo>>", ""),
            ("<<P, Foo, Foo>>", "[M] "),
            ("<<Foo, P, Foo>>", "[M] "),
        ] {
            let [first, second] = decls;
            let tla = format!(
                "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\n{first}\n{second}\n\
                 Init == x = {init}\nNext == UNCHANGED x\n====\n"
            );
            let cfg = format!("INIT Init\nNEXT Next\nCONSTANT Foo <- {scope}P\n");
            let want = Value::Array(vec![value!("\"p\""); prints]);
            for (run, code, v) in startup_runs(&tla, &cfg) {
                let at = format!("{first:?} first, {init} {scope:?} on {run:?}");
                if matches!(run, Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc) {
                    let startup = vec!["\"p\""; prints - 2];
                    assert_unsupported(
                        code,
                        &v,
                        "unsupported effect: the compilation is granted no effects",
                        &startup,
                    );
                    continue;
                }
                let v = assert_report(&at, code, v, &Tlc::Passed((1, 2, 1)));
                assert_eq!(v["prints"], want, "{at}: {v}");
            }
        }
    }
}

/// TLC computes a replaced definition that a module other than the root wrote at startup in
/// that module's place, running the replacing definition once more than for a replaced root
/// definition, which it computes nothing for. With `Foo == 1` in `Z`, `Q == PrintT("q")`,
/// `P == PrintT("p")` and `Init == x = 1`, TLC prints `"p" "p" "q"` (TLC 2026.11, exit 0, 1
/// distinct, 2 generated) whether `M` extends `Z` (`Foo <- P`, `Foo <- [Z] P`,
/// `Foo <- [M] P`), instantiates it (`INSTANCE Z` with the same three) or names an instance
/// of it (`I == INSTANCE Z` with `Foo <- [Z] P`), where the interpreter prints "p" once. A
/// replacing `P` that prints or sets a register (`TLCSet(1, 7)`, which TLC passes the same
/// way) is refused everywhere, and one that does neither checks as TLC does
#[test]
fn a_replaced_definition_outside_the_root_that_shows_is_refused() {
    let z = "---- MODULE Z ----\nFoo == 1\n====\n";
    let cases = [
        ("EXTENDS TLC, Z\n", "Foo <- P"),
        ("EXTENDS TLC, Z\n", "Foo <- [Z] P"),
        ("EXTENDS TLC, Z\n", "Foo <- [M] P"),
        ("EXTENDS TLC\nINSTANCE Z\n", "Foo <- P"),
        ("EXTENDS TLC\nINSTANCE Z\n", "Foo <- [Z] P"),
        ("EXTENDS TLC\nINSTANCE Z\n", "Foo <- [M] P"),
        ("EXTENDS TLC\nI == INSTANCE Z\n", "Foo <- [Z] P"),
    ];
    for (head, entry) in cases {
        let cfg = format!("INIT Init\nNEXT Next\nCONSTANT {entry}\n");
        let tla = |p: &str| {
            format!(
                "---- MODULE M ----\n{head}VARIABLE x\nQ == PrintT(\"q\")\nP == {p}\n\
                 Init == x = 1\nNext == UNCHANGED x\n====\n"
            )
        };
        let what = |p: &str| format!("{} {entry} {p}", head.replace('\n', " "));
        for p in ["PrintT(\"p\")", "TLCSet(1, 7)"] {
            assert_refused_everywhere(&what(p), &tla(p), &cfg, &[("Z", z)]);
        }
        assert_tlc_or_stop_showing(
            &what("2"),
            &tla("2"),
            &cfg,
            &[("Z", z)],
            Answer::Ok(1, 2),
            Shown {
                prints: &["\"q\""],
                message: None,
            },
        );
    }
}

/// TLC computes only constant definitions at startup, so a replacement that reads a variable
/// runs where the replaced name is used and nowhere else. `Init` and `Good` are written in `Z`,
/// and each replacement prints once for the one initial state, unless it is scoped to `Z`,
/// which never uses it. A false ASSUME is reported before either runs (TLC 2026.11, exit 10).
/// The compiled backends leave a run with effects to the interpreter
#[test]
fn a_state_level_replacement_outside_the_root_runs_only_where_it_is_used() {
    let z =
        "---- MODULE Z ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 5\nGood == x < 9\n====\n";
    let tla =
        |p: &str| format!("---- MODULE M ----\nEXTENDS TLC, Z\n{p}\nNext == UNCHANGED x\n====\n");
    let init = "INIT Init\nNEXT Next\nCONSTANT Init <- P\n";
    let scoped = "INIT Init\nNEXT Next\nCONSTANT Init <- [Z] P\n";
    let good = "INIT Init\nNEXT Next\nINVARIANT Good\nCONSTANT Good <- P\n";
    let passes = Answer::Ok(1, 2);
    let interpreted = Answer::ForcedDecline(
        "unsupported effect: the compilation is granted no effects",
        &passes,
    );
    for (what, p, cfg, prints, want) in [
        (
            "Init prints",
            r#"P == x = 1 /\ PrintT("p")"#,
            init,
            &["\"p\""][..],
            interpreted,
        ),
        (
            "[Z] Init prints",
            r#"P == x = 1 /\ PrintT("p")"#,
            scoped,
            &[],
            passes,
        ),
        (
            "Init sets a register",
            r"P == x = 1 /\ TLCSet(1, 7)",
            init,
            &[],
            interpreted,
        ),
        (
            "Good prints",
            r#"P == x < 7 /\ PrintT("p")"#,
            good,
            &["\"p\""],
            interpreted,
        ),
    ] {
        assert_tlc_or_stop_showing(
            what,
            &tla(p),
            cfg,
            &[("Z", z)],
            want,
            Shown {
                prints,
                message: None,
            },
        );
    }
    assert_tlc_or_stop_showing(
        "a false ASSUME",
        &tla("ASSUME 1 = 2\nP == x = 1 /\\ PrintT(\"p\")"),
        init,
        &[("Z", z)],
        Answer::Error {
            exit: 10,
            trace: &[],
        },
        Shown {
            prints: &[],
            message: Some("Assumption line 3, col 8 to line 3, col 12 of module M is false"),
        },
    );
}

/// TLC reads INIT and NEXT after startup has computed the constant definitions and after the
/// INVARIANTs: it refuses an entry startup folded to a value ("cannot be a constant", exit
/// 151, after startup's prints), but reads the written body of a definition a module-scoped
/// binding sits on, and one whose computation failed, as the predicate (TLC 2026.11.28):
/// `Next == FALSE` under `Next = [M] TRUE` deadlocks on the one initial state (exit 11, or
/// exit 0 with 1 distinct, 1 generated under `CHECK_DEADLOCK FALSE`), `Init == FALSE` under
/// `Init = [M] TRUE` or `Init <- [M] Good` finds no state, and a failing `Init` or `Next` is
/// an evaluation error (exit 75 with no state, exit 255 after the initial state)
#[test]
fn init_and_next_are_read_after_startup() {
    let spec = |init: &str, next: &str, defs: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\n{defs}Init == {init}\n\
             Next == {next}\n====\n"
        )
    };
    let div = "The second argument of \\div is 0.";
    let shown = |message| Shown {
        prints: &[],
        message: Some(message),
    };
    let cases = [
        (
            "Next = [M] TRUE over Next == FALSE",
            spec("x = 0", "FALSE", ""),
            "INIT Init\nNEXT Next\nCONSTANT Next = [M] TRUE\n",
            Answer::Error {
                exit: 11,
                trace: &["0"],
            },
            Shown::default(),
        ),
        (
            "Next = [M] TRUE over Next == FALSE without deadlock",
            spec("x = 0", "FALSE", ""),
            "INIT Init\nNEXT Next\nCONSTANT Next = [M] TRUE\nCHECK_DEADLOCK FALSE\n",
            Answer::Ok(1, 1),
            Shown::default(),
        ),
        (
            "Init = [M] TRUE over Init == FALSE",
            spec("FALSE", "x' = x", ""),
            "INIT Init\nNEXT Next\nCONSTANT Init = [M] TRUE\n",
            NO_VALUES,
            Shown::default(),
        ),
        (
            "Init <- [M] Good over Init == FALSE",
            spec("FALSE", "x' = x", "Good == TRUE\n"),
            "INIT Init\nNEXT Next\nCONSTANT Init <- [M] Good\n",
            NO_VALUES,
            Shown::default(),
        ),
        (
            "a failing Init",
            spec("1 \\div 0", "x' = x", ""),
            "INIT Init\nNEXT Next\n",
            Answer::Error {
                exit: 75,
                trace: &[],
            },
            shown(div),
        ),
        (
            "a failing Next",
            spec("x = 0", "1 \\div 0", ""),
            "INIT Init\nNEXT Next\n",
            Answer::Error {
                exit: 255,
                trace: &["0"],
            },
            shown(div),
        ),
        (
            "a constant Init after startup prints",
            spec("TRUE", "x' = x", "P == PrintT(\"hi_startup\")\n"),
            "INIT Init\nNEXT Next\n",
            Answer::Error {
                exit: 151,
                trace: &[],
            },
            Shown {
                prints: &["\"hi_startup\""],
                message: Some("The initial predicate Init cannot be a constant."),
            },
        ),
        (
            "a FALSE constant INVARIANT after startup prints",
            "---- MODULE M ----\nEXTENDS TLC\nCONSTANT I\nVARIABLE x\n\
             P == PrintT(\"hi_startup\")\nInit == x = 0\nNext == x' = x\n====\n"
                .to_owned(),
            "INIT Init\nNEXT Next\nINVARIANT I\nCONSTANT I = FALSE\n",
            Answer::Error {
                exit: 151,
                trace: &[],
            },
            Shown {
                prints: &["\"hi_startup\""],
                message: Some("The invariant of I is equal to FALSE"),
            },
        ),
    ];
    for (what, tla, cfg, want, shown) in cases {
        assert_tlc_or_stop_showing(what, &tla, cfg, &[], want, shown);
    }
}

/// TLC stops on a FALSE constant INVARIANT once startup has run, before it reads a later
/// CONSTRAINT (TLC 2026.11.28: exit 151, "The invariant of I is equal to FALSE"), so a cfg
/// error in that CONSTRAINT must not hide the invariant's failure
#[test]
fn a_later_cfg_error_behind_a_deferred_invariant_stop_is_refused() {
    let tla = "---- MODULE M ----\nCONSTANT I\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
    assert_tlc_or_stop_showing(
        "an undefined CONSTRAINT after a FALSE constant INVARIANT",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT I\nCONSTRAINT Nope\nCONSTANT I = FALSE\n",
        &[],
        Answer::Error {
            exit: 151,
            trace: &[],
        },
        Shown {
            prints: &[],
            message: Some("The invariant of I is equal to FALSE"),
        },
    );
    assert_tlc_or_stop_showing(
        "an undefined CONSTRAINT",
        tla,
        "INIT Init\nNEXT Next\nCONSTRAINT Nope\nCONSTANT I = FALSE\n",
        &[],
        Answer::Error {
            exit: 151,
            trace: &[],
        },
        Shown {
            prints: &[],
            message: Some(
                "The constraint Nope specified in the configuration file\nis not defined in the specification.",
            ),
        },
    );
}

/// TLC computes `Unused` at startup, which ranks the prefix it makes before `"zz"`, so CHOOSE
/// takes the prefix and breaks `Inv` (exit 12, 2 generated, 2 distinct). Tier 0 once skipped the
/// definition and passed. A compiled backend that cannot rank the strings gives no answer
#[test]
fn a_string_an_unused_constant_makes_decides_a_later_choose() {
    let tla = r#"---- MODULE M ----
EXTENDS SequencesExt
VARIABLE x
Unused == LongestCommonPrefix({"reviewprefix1", "reviewprefix2"})
Init == x = ""
Next == x' = CHOOSE s \in {"z" \o "z", SubSeq("reviewprefix1", 1, 12)} : TRUE
Inv == x = "" \/ Len(x) = 2
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (run, code, v) in startup_runs(tla, cfg) {
        let at = format!("{run:?}");
        if code == Some(1) {
            assert!(!matches!(run, Run::Interp | Run::AutoCold), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for field in ["stats", "violation", "trace"] {
                assert_eq!(v[field], Value::Null, "{at} {field}: {v}");
            }
            continue;
        }
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(counts(&v), (2, 2, 2), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        assert_trace(&at, &v, &[r#""""#, r#""reviewprefix""#]);
    }
}

/// The same prefix used as a state's value is an ordinary constant (2 generated, 1 distinct)
#[test]
fn a_common_prefix_of_strings_is_an_ordinary_constant() {
    let tla = r#"---- MODULE M ----
EXTENDS SequencesExt
VARIABLE x
Prefix == LongestCommonPrefix({"reviewprefix1", "reviewprefix2"})
Init == x = Prefix
Next == UNCHANGED x
====
"#;
    assert_verdict(
        "Prefix",
        tla,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Ok(1, 2),
    );
}

/// A definition nothing runs reads nothing, so `K` leaves `G` a function the check only applies,
/// which compiles. Where a check uses `K`, TLC shares `G`, and only the interpreter keeps it
/// (TLC: exit 0, 2 distinct, 3 generated for both)
#[test]
fn a_definition_nothing_runs_never_shares_the_function_it_reads() {
    let tla = r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
D == {0, 1} \X {0, 1} \X {0, 1}
G == [k \in D |-> k[1] + 1]
K(y) == [G EXCEPT ![<<0, 0, 0>>] = y]
Init == x = 0
Next == x' = (x + 1) % 2
Applied == G[x % 2, 1, 1] = x + 1
Whole == K(1)[0, 0, 0] = 1 + 0 * x
====
";
    for (invariants, shared) in [("Applied", false), ("Applied Whole", true)] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANTS {invariants}\n");
        for (run, code, v) in startup_runs(tla, &cfg) {
            let at = format!("{invariants} {run:?}");
            match run {
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc if shared => {
                    assert_report(&at, code, v.clone(), &Tlc::Unsupported);
                    let why = v["error"]["message"].as_str().unwrap();
                    assert!(why.contains("G, which K reads whole"), "{at}: {why}");
                }
                Run::Jit
                | Run::JitCompact
                | Run::JitSpill
                | Run::Rustc
                | Run::Interp
                | Run::AutoCold
                | Run::AutoWarm => {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    let (distinct, generated, _) = counts(&v);
                    assert_eq!((distinct, generated), (2, 3), "{at}: {v}");
                }
            }
        }
    }
}

/// A replacement that reads the state runs where the search uses it, so TLC writes its file
/// once, for the one initial state, and startup has nothing to repeat (TLC: exit 0, 1 distinct,
/// 2 generated, and the file holds the state)
#[test]
fn a_scoped_replacement_writes_its_file_as_the_search_runs_it() {
    let z =
        "---- MODULE Z ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 5\nStart == Init\n====\n";
    for backend in [BACKENDS.as_slice(), &["interp"]].concat() {
        let dir = tempfile::tempdir().expect("temp dir");
        let out = dir.path().join("out.json");
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Json, Z\n\
             P == x = 1 /\\ JsonSerialize({:?}, <<x>>)\nNext == UNCHANGED x\n====\n",
            arg(&out)
        );
        let cfg = "INIT Start\nNEXT Next\nCONSTANT Init <- [Z] P\n";
        std::fs::write(dir.path().join("Z.tla"), z).expect("write a module");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
        let (code, v) = check(&spec, &conf, backend, &[]);
        match backend {
            "jit" | "rustc" => {
                assert_report(backend, code, v, &Tlc::Unsupported);
                assert!(!out.exists(), "{backend} wrote a file with no answer");
            }
            _ => {
                assert_eq!(code, Some(0), "{backend}: {v}");
                let (distinct, generated, _) = counts(&v);
                assert_eq!((distinct, generated), (1, 2), "{backend}: {v}");
                let wrote = std::fs::read_to_string(&out).expect("the file TLC writes");
                assert_eq!(wrote.trim(), "[1]", "{backend}");
            }
        }
    }
}

/// A replacement that reads a file gives startup one value each time it computes it, unless the
/// spec may write the file. Only a writer that runs may, so an unused one changes nothing. TLC
/// passes both (exit 0, 1 distinct, 2 generated), and WarpSpec refuses the one it cannot prove
#[test]
fn only_a_writer_that_runs_makes_a_replacement_that_reads_its_file_refuse() {
    for (next, refused) in [("UNCHANGED x", false), ("W /\\ UNCHANGED x", true)] {
        let dir = tempfile::tempdir().expect("temp dir");
        let input = dir.path().join("in.json");
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Json, Z\nVARIABLE x\n\
             P == JsonDeserialize({file:?}) = <<1>>\nW == x = 1 /\\ JsonSerialize({file:?}, <<1>>)\n\
             Init == x = 1 /\\ Foo\nNext == {next}\n====\n",
            file = arg(&input)
        );
        std::fs::write(&input, "[1]").expect("write the input");
        for (run, code, v) in check_every_run(
            &tla,
            "INIT Init\nNEXT Next\nCONSTANT Foo <- P\n",
            &[("Z", "---- MODULE Z ----\nFoo == 1\n====\n")],
            &[],
        ) {
            let at = format!("{next} {run:?}");
            if refused {
                assert_report(&at, code, v.clone(), &Tlc::Unsupported);
                let why = v["error"]["message"].as_str().unwrap();
                assert!(why.contains("reads one the spec may change"), "{at}: {why}");
            } else {
                assert_eq!(code, Some(0), "{at}: {v}");
                let (distinct, generated, _) = counts(&v);
                assert_eq!((distinct, generated), (1, 2), "{at}: {v}");
            }
        }
    }
}
