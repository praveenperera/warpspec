//! The cfg's ALIAS against TLC: each counterexample of `tests/specs/AliasTrace.tla`,
//! `AliasShapes.tla`, `AliasCfg.tla` and `AliasLasso.tla` printed through an ALIAS, on every backend, compared
//! with TLC's single-worker logs in `results/tlc/regress/alias_*-w1.log`

#[path = "support/harness.rs"]
mod harness;

use std::collections::BTreeMap;

use harness::{counts, json, repo, run, stdout, warpspec};
use serde_json::{Value, json};

const SPEC: &str = "tests/specs/AliasTrace.tla";

fn cfg(alias: &str) -> String {
    format!("tests/specs/AliasTrace{alias}.cfg")
}

const SHAPES: &str = "tests/specs/AliasShapes.tla";

fn shapes(alias: &str) -> String {
    format!("tests/specs/AliasShapes{alias}.cfg")
}

const CFG_SPEC: &str = "tests/specs/AliasCfg.tla";

const BACKENDS: [&str; 4] = ["interp", harness::AUTO_COLD, "jit", "rustc"];

/// The counterexample from each CPU backend
fn answers(spec: &str, cfg: &str) -> Vec<(&'static str, std::process::Output)> {
    harness::active_backends(&BACKENDS)
        .into_iter()
        .map(|backend| {
            let args = ["check", spec, cfg, "--cpu", "--cpu-backend", backend];
            (backend, check(&args))
        })
        .collect()
}

/// The counterexample a TLC log prints, without TLC's location suffix on action names
fn tlc(log: &str) -> String {
    let path = repo().join("results/tlc/regress").join(log);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path:?}: {e}"));
    let lines: Vec<String> = text
        .lines()
        .skip_while(|l| !l.starts_with("Error: "))
        .take_while(|l| !l.contains("states generated") && !l.starts_with("Finished checking"))
        .map(|l| match (l.find(" line "), l.ends_with('>')) {
            (Some(i), true) if l.contains(" of module ") => format!("{}>", &l[..i]),
            _ => l.to_string(),
        })
        .collect();
    lines.join("\n").trim_end().to_string()
}

/// The counterexample in warpspec's human report
fn ours(out: &std::process::Output) -> String {
    let text = stdout(out);
    let lines: Vec<&str> = text
        .lines()
        .skip_while(|l| !l.starts_with("Error: "))
        .take_while(|l| !l.contains("states generated"))
        .collect();
    lines.join("\n").trim_end().to_string()
}

/// Each state of a counterexample as (field, value) pairs, for the fallbacks TLC prints in its
/// own variable order, which is not the declaration order warpspec prints
fn states(text: &str) -> Vec<BTreeMap<String, String>> {
    let mut out: Vec<BTreeMap<String, String>> = Vec::new();
    for line in text.lines() {
        if line.starts_with("State ") {
            out.push(BTreeMap::new());
        } else if let Some((k, v)) = line.trim_start_matches("/\\ ").split_once(" = ")
            && let Some(s) = out.last_mut()
        {
            s.insert(k.to_string(), v.to_string());
        }
    }
    out
}

fn check(args: &[&str]) -> std::process::Output {
    let out = run(args);
    assert_eq!(
        out.status.code(),
        Some(12),
        "{}\n{}",
        stdout(&out),
        String::from_utf8_lossy(&out.stderr)
    );
    out
}

/// Fields the record constructor writes in its order, a primed field, a hidden variable, a
/// `_format` and `ENABLED` print as TLC prints them, whichever CPU backend found the trace
#[test]
fn aliased_traces_match_tlc_on_every_cpu_backend() {
    for (alias, log) in [
        ("Derived", "alias_trace_derived-w1.log"),
        ("Formatted", "alias_trace_formatted-w1.log"),
        ("Enabled", "alias_trace_enabled-w1.log"),
    ] {
        let want = tlc(log);
        for backend in
            crate::harness::active_backends(&["interp", harness::AUTO_COLD, "jit", "rustc"])
        {
            let out = check(&[
                "check",
                SPEC,
                &cfg(alias),
                "--cpu",
                "--cpu-backend",
                backend,
            ]);
            assert_eq!(
                ours(&out),
                want,
                "ALIAS {alias} with --cpu-backend {backend}"
            );
        }
    }
}

/// `--json` gives the ALIAS's fields as each step's `vars` and `tla`, and the state's own
/// variables under `unaliased`
#[test]
fn json_steps_hold_the_alias_fields_and_the_state() {
    let out = check(&["check", SPEC, &cfg("Derived"), "--cpu", "--json"]);
    let v = json(&out);
    assert_eq!(
        v["alias"],
        serde_json::json!({"name": "Derived", "error": null, "warnings": []})
    );
    let steps = v["trace"].as_array().expect("a trace");
    assert_eq!(steps.len(), 4, "{v}");
    let last = &steps[3];
    assert_eq!(
        last["vars"],
        serde_json::json!({"history": [0, 1, 2], "label": "say \"hi\"", "next": 3, "pc": "busy", "total": 3})
    );
    assert_eq!(last["tla"]["history"], "<<0, 1, 2>>");
    assert_eq!(last["tla"]["label"], r#""say \"hi\"""#);
    assert_eq!(
        steps[0]["vars"]["next"], 1,
        "the primed field reads the next state"
    );
    assert_eq!(last["unaliased"]["vars"]["secret"], 7);
    assert_eq!(last["unaliased"]["tla"]["log"], "<<0, 1, 2>>");
    assert_eq!(last["action"], "Bump");

    // a model without ALIAS reports none and keeps its steps as they were
    let plain = check(&["check", SPEC, &cfg("None"), "--cpu", "--json"]);
    let p = json(&plain);
    assert!(p.get("alias").is_none(), "{p}");
    assert_eq!(p["trace"][3]["vars"]["secret"], 7);
    assert!(p["trace"][3].get("unaliased").is_none(), "{p}");
}

/// An error evaluating the ALIAS, a value that is no record and a constant ALIAS print the
/// state's variables as TLC does, with `_ALIASEvalError` where TLC adds it, and say so
#[test]
fn fallbacks_print_the_state_as_tlc_does() {
    for (alias, log) in [
        ("Failing", "alias_trace_failing-w1.log"),
        ("NotRecord", "alias_trace_not_record-w1.log"),
        ("Constant", "alias_trace_constant-w1.log"),
    ] {
        let want = states(&tlc(log));
        let out = check(&["check", SPEC, &cfg(alias), "--cpu"]);
        let got = states(&ours(&out));
        assert_eq!(got, want, "ALIAS {alias}");
        assert!(
            stdout(&out).contains(&format!("Warning: ALIAS {alias} ")),
            "{}",
            stdout(&out)
        );
    }

    let v = json(&check(&[
        "check",
        SPEC,
        &cfg("NotRecord"),
        "--cpu",
        "--json",
    ]));
    assert_eq!(
        v["alias"]["warnings"],
        serde_json::json!([
            "ALIAS NotRecord is no record on states 1, 2, 3, 4. These states show their variables."
        ])
    );
    assert_eq!(v["trace"][0]["vars"]["secret"], 7);
}

/// The last state of a lasso's cycle steps back to its first for the primed field
#[test]
fn a_lasso_is_aliased_as_tlc_aliases_it() {
    let want = tlc("alias_lasso-w1.log");
    let out = run(&["check", "tests/specs/AliasLasso.tla", "--cpu"]);
    assert_eq!(out.status.code(), Some(13), "{}", stdout(&out));
    assert_eq!(ours(&out), want);

    let v = json(&run(&[
        "check",
        "tests/specs/AliasLasso.tla",
        "--cpu",
        "--json",
    ]));
    let cycle = v["lasso_trace"]["cycle"].as_array().expect("a cycle");
    assert_eq!(cycle[2]["vars"], serde_json::json!({"now": 2, "then": 0}));
    assert_eq!(cycle[2]["unaliased"]["vars"]["hidden"], 0);
}

/// Under `--continue` the trace of a violation shows the ALIAS's rows, which TLC's `-continue`
/// prints as it finds the failure, and the search goes on to count every state
#[test]
fn a_continued_violation_is_aliased_as_tlc_aliases_it() {
    // TLC faafd17: 4 states generated, 4 distinct, depth 4
    let rows = [(0, 1), (1, 2), (2, 3), (3, 3)]
        .map(|(total, next)| serde_json::json!({"total": total, "next": next}));
    for backend in harness::active_backends(&BACKENDS) {
        let v = json(&check(&[
            "check",
            "tests/specs/AliasContinue.tla",
            "--cpu",
            "--continue",
            "--json",
            "--cpu-backend",
            backend,
        ]));
        assert_eq!(counts(&v), (4, 4, 4), "{backend}: {v}");
        let failures = v["violations"].as_array().expect("violations");
        assert_eq!(failures.len(), 1, "{backend}: {v}");
        assert_eq!(failures[0]["name"], "Small", "{backend}: {v}");
        assert_eq!(failures[0]["states"], 1, "{backend}: {v}");
        let shown: Vec<_> = (failures[0]["trace"].as_array().expect("a trace").iter())
            .map(|s| s["vars"].clone())
            .collect();
        assert_eq!(shown, rows, "{backend}: {v}");
    }
}

/// A continued violation and a random walk both show the ALIAS's fields in place of the
/// variables, and the last state of a walk steps to itself
#[test]
fn continued_and_simulated_traces_are_aliased() {
    for backend in harness::active_backends(&BACKENDS) {
        let args = ["check", SPEC, &cfg("Derived"), "--cpu-backend", backend];
        let out = run(&[&args[..], &["--cpu", "--continue", "--json"]].concat());
        let v = json(&out);
        // as in TLC, the deadlock that ends the search decides the exit
        assert_eq!(out.status.code(), Some(11), "{backend}: {v}");
        let failures = v["failures_before_stop"].as_array().expect("failures");
        let found: Vec<_> = (failures.iter())
            .map(|f| (f["kind"].clone(), f["name"].clone(), f["depth"].clone()))
            .collect();
        let small = (json!("invariant"), json!("Small"), json!(4));
        let deadlock = (json!("deadlock"), Value::Null, json!(7));
        assert_eq!(found, [small, deadlock], "{backend}: {v}");
        let first = &failures[0]["trace"][0];
        assert_eq!(first["vars"]["total"], 0, "{backend}: {v}");
        assert!(first["vars"].get("secret").is_none(), "{backend}: {v}");

        // seed 8 walks straight to the state that fails Small
        let v = json(&check(
            &[&args[..], &["--simulate", "--seed", "8", "--json"]].concat(),
        ));
        let rows: Vec<_> = (v["trace"].as_array().expect("a trace").iter())
            .map(|s| (s["vars"]["total"].clone(), s["vars"]["next"].clone()))
            .collect();
        let want = [(0, 1), (1, 2), (2, 3), (3, 3)].map(|(a, b)| (a.into(), b.into()));
        assert_eq!(rows, want, "{backend}: {v}");
    }
}

/// A lasso that stutters keeps its last header below the ALIAS's rows
#[test]
fn a_stuttering_lasso_is_aliased_as_tlc_aliases_it() {
    for backend in harness::active_backends(&BACKENDS) {
        let args = ["check", "tests/specs/AliasStutter.tla", "--cpu"];
        let out = run(&[&args[..], &["--cpu-backend", backend]].concat());
        assert_eq!(out.status.code(), Some(13), "{backend}: {}", stdout(&out));
        // TLC faafd17, without the action's place
        assert_eq!(
            ours(&out),
            "Error: Temporal property Reaches was violated.\n\n\
             Error: The following behavior constitutes a counter-example:\n\n\
             State 1: <Initial predicate>\n/\\ now = 0\n/\\ then = 1\n\n\
             State 2: <Next>\n/\\ now = 1\n/\\ then = 1\n\n\
             State 3: Stuttering",
            "{backend}"
        );
    }
}

/// A `_format` that ends in two line breaks keeps both after every state, the last included
#[test]
fn a_format_ending_in_blank_lines_prints_as_tlc_prints_it() {
    for backend in harness::active_backends(&BACKENDS) {
        let args = ["check", "tests/specs/AliasBlank.tla", "--cpu"];
        let out = check(&[&args[..], &["--cpu-backend", backend]].concat());
        // TLC faafd17, without the action's place
        assert!(
            stdout(&out).contains(
                "State 1: <Initial predicate>\nx=0\n\n\nState 2: <Next>\nx=1\n\n\n2 states generated"
            ),
            "{backend}: {}",
            stdout(&out)
        );
    }
}

/// A random walk through a model with one successor per state is the shortest counterexample, so
/// simulation prints the rows and fallbacks TLC prints
#[test]
fn simulated_traces_are_aliased() {
    for (alias, log) in [
        ("Cond", "cond"),
        ("Nested", "nested"),
        ("Missing", "missing"),
        ("Asserted", "asserted"),
    ] {
        let cfg = shapes(alias);
        let want = states(&tlc(&format!("alias_shapes_{log}-w1.log")));
        assert_eq!(want.len(), 3, "{want:?}");
        for backend in
            crate::harness::active_backends(&["interp", harness::AUTO_COLD, "jit", "rustc"])
        {
            let args = [
                "check",
                SHAPES,
                &cfg,
                "--simulate",
                "--seed",
                "1",
                "--cpu-backend",
                backend,
            ];
            let out = check(&args);
            assert_eq!(
                states(&ours(&out)),
                want,
                "{cfg} with --cpu-backend {backend}"
            );
        }
    }
    // a primed name reads the next state, and on the last state that state itself
    let derived = cfg("Derived");
    let args = [
        "check",
        SPEC,
        &derived,
        "--simulate",
        "--seed",
        "8",
        "--json",
    ];
    for backend in ["interp", "jit", "auto"] {
        let v = json(&check(&[&args[..], &["--cpu-backend", backend]].concat()));
        let trace = v["trace"].as_array().expect("a trace");
        assert!(trace.len() > 1, "{backend}: {v}");
        let last = &trace[trace.len() - 1]["vars"];
        assert_eq!(last["total"], 3, "{backend}: {v}");
        for (i, state) in trace.iter().enumerate() {
            let next = trace.get(i + 1).unwrap_or(state);
            assert!(state["vars"]["total"].is_u64(), "{backend}: {v}");
            assert_eq!(
                state["vars"]["next"], next["vars"]["total"],
                "{backend}: {v}"
            );
            assert!(state["vars"].get("secret").is_none(), "{backend}: {v}");
        }
    }
}

/// Records built through IF, CASE, LET, nested constructors, operator calls, field
/// selections and function constructors keep their constructors' field order; a function
/// constructor over an empty domain prints no fields, a `_format` runs into the next state's
/// header without `%n` and reuses an argument with `%<s`, a `_format` Java rejects only on a
/// step the trace does not take is no error, the cfg's substitution picks the operator the
/// ALIAS names whatever its level, and a model value named `Nat` reads back as one
#[test]
fn shaped_aliases_match_tlc() {
    let shaped = [
        ("Cond", "cond"),
        ("Cased", "cased"),
        ("Let", "let"),
        ("Nested", "nested"),
        ("Called", "called"),
        ("Picked", "picked"),
        ("FunOfRecs", "fun_of_recs"),
        ("EmptyFun", "empty_fun"),
        ("OneLine", "one_line"),
        ("Relative", "relative"),
        ("GuardedFormat", "guarded_format"),
        ("Subst", "subst"),
    ];
    let cases = shaped
        .iter()
        .map(|(a, log)| (SHAPES, shapes(a), format!("alias_shapes_{log}-w1.log")))
        .chain(
            [
                ("ToConstant", "to_constant"),
                ("FromConstant", "from_constant"),
            ]
            .map(|(a, log)| {
                (
                    CFG_SPEC,
                    format!("tests/specs/AliasCfg{a}.cfg"),
                    format!("alias_cfg_{log}-w1.log"),
                )
            }),
        );
    for (spec, cfg, log) in cases {
        for (backend, out) in answers(spec, &cfg) {
            assert_eq!(ours(&out), tlc(&log), "{cfg} with --cpu-backend {backend}");
        }
    }
    let v = json(&check(&[
        "check",
        SHAPES,
        &shapes("Nested"),
        "--cpu",
        "--json",
    ]));
    assert_eq!(v["trace"][1]["tla"]["outer"], "[z |-> 1, a |-> 1]");
    assert_eq!(v["trace"][1]["vars"]["value"], "Nat");
    assert_eq!(v["alias"]["warnings"], serde_json::json!([]));
}

/// An error evaluating the ALIAS on one state, a missing field, a failed `Assert` or a `CASE`
/// with no true condition, directly or inside `ENABLED`, prints that state's variables and
/// `_ALIASEvalError`, and every other state its fields; `<<>>` and a function on `1..0` are
/// no records and print the variables, and an ALIAS the cfg gives a value is a constant
#[test]
fn an_error_on_one_state_leaves_the_rest_aliased() {
    let cases = [
        ("Missing", "missing"),
        ("Asserted", "asserted"),
        ("EnabledAssert", "enabled_assert"),
        ("NoArm", "no_arm"),
        ("EmptyTup", "empty_tup"),
        ("SeqFun", "seq_fun"),
    ]
    .map(|(a, log)| (SHAPES, shapes(a), format!("alias_shapes_{log}-w1.log")))
    .into_iter()
    .chain([(
        CFG_SPEC,
        "tests/specs/AliasCfgValued.cfg".to_string(),
        "alias_cfg_valued-w1.log".to_string(),
    )]);
    let enabled = check(&["check", SHAPES, &shapes("EnabledErr"), "--cpu"]);
    assert_eq!(
        states(&ours(&enabled)),
        states(&tlc("alias_shapes_enabled_err-w1.log"))
    );
    for (spec, cfg, log) in cases {
        let want = states(&tlc(&log));
        assert_eq!(want.len(), 3, "{want:?}");
        for (backend, out) in answers(spec, &cfg) {
            assert_eq!(
                states(&ours(&out)),
                want,
                "{cfg} with --cpu-backend {backend}"
            );
        }
    }
}

/// A finalizer reads the completed search's counts on each row where they are requested
#[test]
fn alias_reads_distinct_after_search() {
    let later = json(&check(&[
        "check",
        SHAPES,
        &shapes("LaterRefused"),
        "--cpu",
        "--json",
    ]));
    assert_eq!(
        later["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["vars"]["a"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [0, 3, 3]
    );
    let all = json(&check(&[
        "check",
        SPEC,
        &cfg("Distinct"),
        "--cpu",
        "--json",
    ]));
    assert_eq!(counts(&all).0, 5);
    assert_eq!(all["trace"].as_array().unwrap().len(), 4);
    for (n, row) in all["trace"].as_array().unwrap().iter().enumerate() {
        assert_eq!(row["vars"], serde_json::json!({"count":n,"distinct":5}));
    }
}

/// A `_format` Java rejects, which stops TLC's trace, prints each state's variables and says
/// why, without padding a field to an absurd width
#[test]
fn a_format_java_rejects_prints_the_variables() {
    for (alias, spec) in [
        ("ZeroWidth", "\"%0s\""),
        ("HugeWidth", "\"%18446744073709551615s\""),
    ] {
        let out = check(&["check", SHAPES, &shapes(alias), "--cpu", "--json"]);
        assert_eq!(out.status.code(), Some(12));
        let v = json(&out);
        assert_eq!(v["violation"]["property"], "Small");
        assert_eq!(counts(&v), (3, 3, 3));
        let e = v["alias"]["error"].as_str().expect("an error");
        assert!(
            e.starts_with(&format!("ALIAS {alias}: the ALIAS's _format {spec}"))
                && e.ends_with("on states 1, 2, 3, those states print their variables"),
            "{e}"
        );
        for (x, row) in v["trace"].as_array().expect("a trace").iter().enumerate() {
            assert_eq!(row["vars"], serde_json::json!({"mv": "Nat", "x": x}));
            assert_eq!(row["unaliased"]["vars"], row["vars"]);
        }
        let text = stdout(&check(&["check", SHAPES, &shapes(alias), "--cpu"]));
        assert!(text.contains(&format!("Error: {e}.\n")), "{text}");
        assert!(text.contains("\nState 3: <Next>\n/\\ x = 2\n"), "{text}");
    }
}

/// TLC's exception where Java throws as its trace printer writes a state
fn thrown(class: &str, message: &str) -> String {
    format!(
        "Error: TLC threw an unexpected exception.\nThis was probably caused by an error in the \
         spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe \
         exception was a java.{class}\n: {message}\n"
    )
}

/// What a `tlc` run of `AliasThrows` with the cfg `cfg` exits with and says from its first
/// error on, without the fingerprint and time lines, by each CPU engine
fn throws(cfg: &str, options: &[&str]) -> [(&'static str, Option<i32>, String); 3] {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("AliasThrows.cfg");
    std::fs::write(&path, cfg).expect("the cfg");
    let path = path.to_str().expect("utf-8 path");
    ["interp", "jit", "auto"].map(|backend| {
        let mut args = vec!["tlc", "-workers", "1", "-noTE", "--cpu-backend", backend];
        args.extend(options);
        args.extend(["-config", path, "tests/specs/AliasThrows"]);
        let out = run(&args);
        let text = stdout(&out);
        let from = text.find("Error: ").unwrap_or(text.len());
        let said = text[from..]
            .lines()
            .take_while(|l| !l.starts_with("Finished in "))
            .map(|l| format!("{l}\n"))
            .collect();
        (backend, out.status.code(), said)
    })
}

/// Java throws as TLC writes a later state by its `_format`: TLC shows the states before it and
/// the exception under the verdict's exit code, then runs the POSTCONDITIONs (TLC 2026.11.28)
#[test]
fn a_format_java_rejects_ends_tlcs_trace() {
    let flag = thrown(
        "util.FormatFlagsConversionMismatchException",
        "Conversion = s, Flags = 0",
    );
    let cast = thrown(
        "lang.ClassCastException",
        "class tlc2.value.impl.IntValue cannot be cast to class tlc2.value.impl.StringValue \
         (tlc2.value.impl.IntValue and tlc2.value.impl.StringValue are in unnamed module of \
         loader 'app')",
    );
    let conversion = thrown(
        "util.IllegalFormatConversionException",
        "d != java.lang.String",
    );
    let behavior = "Error: The behavior up to this point is:\n";
    let first = "State 1: <Initial predicate>\nx=0\n\n";
    let small = format!("Error: Invariant Small is violated.\n{behavior}");
    let raised = format!(
        "Error: Evaluating invariant Raises failed.\nThe first argument of Assert evaluated to \
         FALSE; the second argument was:\n\"raised\"\n{behavior}{first}{flag}"
    );
    // the POSTCONDITION's counterexample evaluates the ALIAS on every state again
    let counterexample = "<<\"alias\", 0>>\n<<\"alias\", 1>>\n<<\"alias\", 2>>\n";
    let next = "INIT Init\nNEXT Next\n";
    let stop = "INIT Init\nNEXT Stop\n";
    for (cfg, code, said) in [
        (
            format!("{next}INVARIANT Small\nALIAS Later\n"),
            12,
            format!("{small}{first}{flag}"),
        ),
        (
            format!("{next}INVARIANT Small\nALIAS Number\n"),
            12,
            format!("{small}{first}{cast}"),
        ),
        (
            format!("{next}INVARIANT Small\nALIAS Printing\nPOSTCONDITION Post\n"),
            12,
            format!("{small}<<\"alias\", 0>>\n{conversion}{counterexample}"),
        ),
        (
            format!("{next}INVARIANT Small\nALIAS Later\nPOSTCONDITION PostFalse\n"),
            12,
            format!("{small}{first}{flag}Error: Postcondition PostFalse at "),
        ),
        (
            format!("{stop}ALIAS Later\n"),
            11,
            format!("Error: Deadlock reached.\n{behavior}{first}{flag}"),
        ),
        (format!("{next}INVARIANT Raises\nALIAS Later\n"), 76, raised),
    ] {
        for (backend, exit, text) in throws(&cfg, &[]) {
            assert_eq!(exit, Some(code), "{backend} {cfg}: {text}");
            assert!(text.starts_with(&said), "{backend} {cfg}: {text}");
            assert!(!text.contains("State 2:"), "{backend} {cfg}: {text}");
            assert!(
                text.contains("3 states generated, 3 distinct states found, "),
                "{backend} {cfg}: {text}"
            );
        }
    }
}

/// The exit code of a trace TLC cannot finish printing stays the verdict's where TLC gives its
/// own formatter's exception one: on an initial state (TLC exits 75), on a lasso (1) and in a
/// simulation (255). The text ends with TLC's exception
#[test]
fn a_format_java_rejects_keeps_the_verdict() {
    let flag = thrown(
        "util.FormatFlagsConversionMismatchException",
        "Conversion = s, Flags = 0",
    );
    let conversion = thrown(
        "util.IllegalFormatConversionException",
        "d != java.lang.String",
    );
    let first = "State 1: <Initial predicate>\nx=0\n\n";
    for (cfg, options, code, said) in [
        (
            "INIT Init\nNEXT Next\nINVARIANT Start\nALIAS Printing\n",
            &[][..],
            12,
            format!(
                "Error: Invariant Start is violated by the initial state:\nx = 0\n\n{conversion}"
            ),
        ),
        (
            "SPECIFICATION Fair\nPROPERTY Far\nALIAS Later\n",
            &[],
            13,
            format!(
                "Error: Temporal property Far was violated.\n\nError: The following behavior \
                 constitutes a counter-example:\n\n{first}{flag}"
            ),
        ),
        (
            "INIT Init\nNEXT Next\nINVARIANT Small\nALIAS Later\n",
            &["-simulate", "num=1", "-depth", "4", "-seed", "1"],
            12,
            format!(
                "Error: Invariant Small is violated.\nError: The behavior up to this point \
                 is:\n{}{flag}",
                first.replace(
                    "Initial predicate",
                    "Init line 8, col 9 to line 8, col 13 of module AliasThrows"
                )
            ),
        ),
    ] {
        for (backend, exit, text) in throws(cfg, options) {
            // TLC's output for a temporal property and for a simulation needs the interpreter
            if backend == "jit" && !cfg.contains("Start") {
                assert_eq!(exit, Some(1), "{text}");
                continue;
            }
            assert_eq!(exit, Some(code), "{backend} {cfg}: {text}");
            assert!(text.starts_with(&said), "{backend} {cfg}: {text}");
            for absent in [
                "State 2:",
                "Back to state",
                "The number of states generated",
            ] {
                assert!(!text.contains(absent), "{backend} {cfg}: {text}");
            }
        }
    }
}

/// The text of a trace TLC ends at a state whose ALIAS overflowed Java's stack
const OVERFLOWED: &str = "Error: TLC threw an unexpected exception.\nThis was probably caused by \
    an error in the spec or model.\nSee the User Output or TLC Console for clues to what \
    happened.\nThe exception was a java.lang.StackOverflowError\njava.lang.StackOverflowError\n\n";

/// An ALIAS that never returns overflows Java's stack: TLC shows the states before it and the
/// exception under the verdict's exit code, builds no counterexample and runs no POSTCONDITION
/// (TLC 2026.12.27). On an initial state (TLC exits 75) and in a simulation (255) the exit code
/// stays the verdict's too
#[test]
fn an_alias_that_never_returns_ends_tlcs_trace() {
    let behavior = "Error: The behavior up to this point is:\n";
    let first = "State 1: <Initial predicate>\nx = 0\n\n";
    let small = format!("Error: Invariant Small is violated.\n{behavior}");
    let next = "INIT Init\nNEXT Next\n";
    for (cfg, code, said, aliased) in [
        (
            format!("{next}INVARIANT Small\nALIAS Endless\nPOSTCONDITION PostFalse\n"),
            12,
            format!("{small}{first}{OVERFLOWED}3 states generated, "),
            0,
        ),
        (
            format!("{next}INVARIANT Small\nALIAS Announced\nPOSTCONDITION PostFalse\n"),
            12,
            format!("{small}<<\"alias\", 0>>\n{OVERFLOWED}<<\"alias\", 0>>\n3 states generated, "),
            2,
        ),
        (
            "INIT Init\nNEXT Stop\nALIAS Endless\nPOSTCONDITION PostFalse\n".into(),
            11,
            format!("Error: Deadlock reached.\n{behavior}{first}{OVERFLOWED}"),
            0,
        ),
        (
            format!("{next}INVARIANT Raises\nALIAS Endless\n"),
            76,
            format!(
                "Error: Evaluating invariant Raises failed.\nThe first argument of Assert \
                 evaluated to FALSE; the second argument was:\n\"raised\"\n{behavior}{first}\
                 {OVERFLOWED}"
            ),
            0,
        ),
        (
            format!("{next}INVARIANT Start\nALIAS Announced\nPOSTCONDITION PostFalse\n"),
            12,
            format!(
                "Error: Invariant Start is violated by the initial state:\nx = 0\n\n{OVERFLOWED}"
            ),
            0,
        ),
    ] {
        for (backend, exit, text) in throws(&cfg, &[]) {
            assert_eq!(exit, Some(code), "{backend} {cfg}: {text}");
            assert!(text.starts_with(&said), "{backend} {cfg}: {text}");
            assert!(!text.contains("State 2:"), "{backend} {cfg}: {text}");
            assert!(!text.contains("Postcondition"), "{backend} {cfg}: {text}");
            let printed = text.matches("<<\"alias\", ").count();
            assert_eq!(printed, aliased, "{backend} {cfg}: {text}");
        }
    }
}

/// `warpspec check` shows each state such an ALIAS fails on by its variables and says why, on
/// every kind of trace, and keeps the verdict
#[test]
fn an_alias_that_never_returns_keeps_the_verdict() {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("AliasThrows.cfg");
    let post = "POSTCONDITION PostFalse\n";
    let small = "INIT Init\nNEXT Next\nINVARIANT Small\n";
    let simulate = &["--simulate", "--num-traces", "1", "--depth", "4"][..];
    for (cfg, options, code, on, xs) in [
        (
            format!("{small}ALIAS Endless\n{post}"),
            &[][..],
            12,
            "on state 2, that state prints its variables",
            &[0, 1, 2][..],
        ),
        (
            format!("{small}ALIAS Announced\n{post}"),
            &[],
            12,
            "on states 1, 2, 3, those states print their variables",
            &[0, 1, 2],
        ),
        (
            format!("INIT Init\nNEXT Next\nINVARIANT Start\nALIAS Announced\n{post}"),
            &[],
            12,
            "on state 1, that state prints its variables",
            &[0],
        ),
        (
            "SPECIFICATION Fair\nPROPERTY Far\nALIAS Endless\n".into(),
            &[],
            13,
            "on state 2, that state prints its variables",
            &[0, 1],
        ),
        (
            format!("{small}ALIAS Endless\n"),
            simulate,
            12,
            "on state 2, that state prints its variables",
            &[0, 1, 2],
        ),
    ] {
        std::fs::write(&path, &cfg).expect("the cfg");
        let path = path.to_str().expect("utf-8 path");
        for backend in ["interp", "jit", "auto"] {
            let mut args = vec![
                "check",
                "tests/specs/AliasThrows.tla",
                path,
                "--cpu",
                "--json",
            ];
            args.extend(["--threads", "1", "--cpu-backend", backend]);
            args.extend(options);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{backend} {cfg}: {v}");
            assert_eq!(out.status.code(), Some(code), "{at}");
            assert_eq!(v["result"], "violation", "{at}");
            let error = v["alias"]["error"]
                .as_str()
                .unwrap_or_else(|| panic!("{at}"));
            assert!(
                error.starts_with("ALIAS ") && error.contains("Down") && error.ends_with(on),
                "{at}"
            );
            // the states of a lasso are in its stem and its cycle
            let parts = match code {
                13 => vec![&v["lasso_trace"]["stem"], &v["lasso_trace"]["cycle"]],
                _ => vec![&v["trace"]],
            };
            let shown: Vec<_> = (parts.iter())
                .flat_map(|part| part.as_array().unwrap_or_else(|| panic!("{at}")))
                .map(|s| s["vars"]["x"].as_i64().expect("x"))
                .collect();
            assert_eq!(shown, xs, "{at}");
            assert!(v["postcondition"].is_null(), "{at}");
        }
    }
}

/// Java's stack decides how often an ALIAS that prints as it recurses prints, so the check
/// stops with no part of an answer
#[test]
fn an_alias_that_prints_without_end_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("AliasThrows.cfg");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Small\nALIAS Shouting\n";
    std::fs::write(&path, cfg).expect("the cfg");
    let path = path.to_str().expect("utf-8 path");
    for backend in ["interp", "jit", "auto"] {
        let engine = ["--cpu", "--cpu-backend", backend, "--json"];
        let out = run(&[&["check", "tests/specs/AliasThrows.tla", path][..], &engine].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        let message = v["error"]["message"].as_str().expect("error message");
        assert!(message.contains("Loud"), "{backend}: {message}");
        for part in ["stats", "trace", "violation", "stopped_bfs"] {
            assert!(v[part].is_null(), "{backend} {part}: {v}");
        }
    }
}

/// A `_format` past what is written, which TLC prints in full, leaves the states' variables in
/// its place and says so, on every state
#[test]
fn a_format_too_wide_to_write_prints_the_variables() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Small\nALIAS Wide\n";
    for (backend, exit, text) in throws(cfg, &[]) {
        assert_eq!(exit, Some(12), "{backend}: {text}");
        for (k, x) in [(1, 0), (2, 1), (3, 2)] {
            assert!(
                text.contains(&format!(
                    "Warning: State {k} prints its variables, as the ALIAS's _format \
                     \"%2000000s%n\" is not reproduced: "
                )),
                "{backend}: {text}"
            );
            assert!(text.contains(&format!(">\nx = {x}\n")), "{backend}: {text}");
        }
        assert!(!text.contains("unexpected exception"), "{backend}: {text}");
    }
}

/// `check --continue` shows every violation by its states and says why in `alias.error`
#[test]
fn a_format_java_rejects_leaves_continued_violations() {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("AliasThrows.cfg");
    let cfg = "INIT Init\nNEXT Stop\nINVARIANT Small\nALIAS Later\n";
    std::fs::write(&path, cfg).expect("the cfg");
    let path = path.to_str().expect("utf-8 path");
    let spec = "tests/specs/AliasThrows.tla";
    for backend in ["interp", "jit", "auto"] {
        let engine = ["--cpu", "--cpu-backend", backend, "--continue", "--json"];
        let out = run(&[&["check", spec, path][..], &engine].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(11), "{backend}: {v}");
        let error = v["alias"]["error"]
            .as_str()
            .unwrap_or_else(|| panic!("{v}"));
        assert!(
            error.starts_with("ALIAS Later: the ALIAS's _format \"%0s\"")
                && error.ends_with("on state 2, that state prints its variables"),
            "{backend}: {error}"
        );
        let kinds = v["failures_before_stop"].as_array().expect("the failures");
        let kinds: Vec<_> = kinds.iter().map(|k| &k["kind"]).collect();
        assert_eq!(kinds, ["invariant", "deadlock"], "{backend}: {v}");
    }
}

/// The ALIAS only rewrites traces: the generated model is the one without it
#[test]
fn alias_changes_no_generated_code() {
    let dir = tempfile::tempdir().expect("temp dir");
    let model = |alias: &str| {
        let path = dir.path().join(format!("{alias}.rs"));
        let out = warpspec(&["gen", SPEC, &cfg(alias), path.to_str().expect("utf-8 path")])
            .output()
            .expect("run warpspec gen");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        std::fs::read_to_string(&path).expect("the generated model")
    };
    let plain = model("None");
    assert!(!plain.is_empty());
    for alias in ["Derived", "Formatted", "Failing", "Enabled"] {
        assert_eq!(model(alias), plain, "ALIAS {alias}");
    }
}

/// A trace the Metal backend found is aliased as the CPU's is
#[cfg(all(target_os = "macos", feature = "metal"))]
#[test]
fn metal_traces_are_aliased_as_tlc_aliases_them() {
    let out = check(&["check", SPEC, &cfg("Derived"), "--gpu"]);
    assert_eq!(ours(&out), tlc("alias_trace_derived-w1.log"));
    let lasso = run(&["check", "tests/specs/AliasLasso.tla", "--gpu"]);
    assert_eq!(lasso.status.code(), Some(13), "{}", stdout(&lasso));
    assert_eq!(ours(&lasso), tlc("alias_lasso-w1.log"));
}

/// An ALIAS reads files against the directory warpspec runs in, as the generation and TLC
/// do, not against the spec's
#[test]
fn an_alias_reads_files_where_the_check_runs() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec_dir, run_dir) = (dir.path().join("a/b"), dir.path().join("run"));
    std::fs::create_dir_all(&spec_dir).expect("spec dir");
    std::fs::create_dir_all(&run_dir).expect("run dir");
    std::fs::write(dir.path().join("data.json"), "[7]").expect("data.json");
    std::fs::write(
        spec_dir.join("Read.tla"),
        "---- MODULE Read ----\nEXTENDS Naturals, Json\nVARIABLE x\n\
         Init == x = 0\nNext == x' = x + 1\nInv == x < 1\n\
         Seen == [x |-> x, d |-> JsonDeserialize(\"../data.json\")]\n====\n",
    )
    .expect("write Read.tla");
    std::fs::write(
        spec_dir.join("Read.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Seen\n",
    )
    .expect("write Read.cfg");
    let spec = spec_dir.join("Read.tla");
    let out = warpspec(&[
        "check",
        spec.to_str().expect("utf-8 path"),
        "--cpu",
        "--json",
    ])
    .current_dir(&run_dir)
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(
        v["trace"][1]["vars"],
        serde_json::json!({"x": 1, "d": [7]}),
        "{v}"
    );
}

/// TLCExt's Trace in an ALIAS is the behavior up to each state, as TLC 2026.12.01 prints it
/// for this spec
#[test]
fn an_alias_reads_the_behavior_up_to_each_state() {
    let out = run(&["check", "tests/specs/AliasTraceLen.tla", "--cpu"]);
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    let lens: Vec<(String, String)> = states(&ours(&out))
        .iter()
        .map(|s| (s["len"].clone(), s["first"].clone()))
        .collect();
    let tlc = |n: &str| (n.to_string(), "0".to_string());
    assert_eq!(lens, [tlc("1"), tlc("2"), tlc("3")], "{}", stdout(&out));
}

/// TLC prints both serialization results and writes the cells in UniqueString order.
/// The endpoints occur in the spec before the middle coordinate is made
#[test]
fn an_alias_writes_each_svg_frame_after_the_search() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("Frames.tla"), r#"---- MODULE Frames ----
EXTENDS Naturals, TLC, SVG, SequencesExt
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 1
Frame == LET cells == {SVGElem("g", ("z" :> ToString(i) @@ "a" :> ToString(x)), <<>>, "") : i \in 8..10}
         IN [x |-> x, result |-> SVGSerialize(Group(SetToSeq(cells), <<>>), "frame", 98 + TLCGet("level"))]
====
"#).unwrap();
    std::fs::write(
        dir.path().join("Frames.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Frame\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&[harness::AUTO_COLD, "jit", "rustc", "interp"])
    {
        let run = dir.path().join(backend);
        std::fs::create_dir(&run).unwrap();
        let mut cmd = warpspec(&[
            "check",
            "../Frames.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        // force an unknown environment order on Unix, as on Windows
        #[cfg(unix)]
        if backend == "interp" {
            use std::os::unix::ffi::OsStrExt;
            cmd.env("UNRANKED", std::ffi::OsStr::from_bytes(b"\xff"));
        }
        let out = cmd.current_dir(&run).output().unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        let counts = [&v["compiled_bfs"], &v["stopped_bfs"], &v["stats"]]
            .into_iter()
            .find(|s| s.is_object())
            .expect("search counts");
        for field in ["distinct", "generated", "depth"] {
            assert_eq!(counts[field], 2, "{v}");
        }
        assert_eq!(v["alias"]["warnings"], serde_json::json!([]), "{v}");
        for x in 0..2 {
            assert_eq!(
                v["trace"][x]["vars"]["result"],
                serde_json::json!({
                    "exitValue": 0, "stdout": "Finish writing to the file with success!", "stderr": ""
                }),
                "{v}"
            );
            let svg = std::fs::read_to_string(run.join(format!("frame{:03}.svg", x + 99))).unwrap();
            assert_eq!(
                svg,
                format!("<g><g a='{x}' z='8'></g><g a='{x}' z='10'></g><g a='{x}' z='9'></g></g>")
            );
        }
    }
}

/// Java and TLA+ strings share one interning order across the printed trace
#[test]
fn alias_orders_svg_text_before_a_later_string() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Ord.tla"),
        r#"---- MODULE Ord ----
EXTENDS Naturals, TLC, SVG
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 1
C == SVGElem("b", <<>>, <<>>, "")
Al == [x |-> x, p |-> SVGElemToString(SVGElem("g", <<>>, <<C>>, "")),
       t |-> ToString(x * 3 + 40 + 2),
       s |-> {SVGElemToString(C), ToString(x * 3 + 40 + 2)}]
====
"#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("Ord.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&[harness::AUTO_COLD, "jit", "rustc", "interp"])
    {
        let out = warpspec(&[
            "check",
            "Ord.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .current_dir(dir.path())
        .output()
        .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["trace"].as_array().unwrap().len(), 2);
        for x in 0..2 {
            assert_eq!(
                v["trace"][x]["tla"]["s"],
                format!(r#"{{"<b></b>", "{}"}}"#, x * 3 + 42),
                "{backend}: {v}"
            );
        }
    }
}

/// TLC checks the ALIAS's `_format` only as it prints a state, after it found the violation, and its
/// printer then ends with a Java cast error. The violation stands, and the state shows its variables
#[test]
fn alias_non_string_format_keeps_the_violation() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("BadFmt.tla");
    let cfg = dir.path().join("BadFmt.cfg");
    std::fs::write(
        &spec,
        "---- MODULE BadFmt ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n\
         Inv == x # 0\nA == [_format |-> 1, x |-> x]\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n").unwrap();

    for backend in ["interp", harness::AUTO_COLD, "jit"] {
        let out = run(&[
            "check",
            spec.to_str().unwrap(),
            cfg.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--no-cache",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["result"], "violation", "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 1, "{backend}: {v}");
        assert_eq!(trace[0]["vars"], json!({"x": 0}), "{backend}: {v}");
        let why = v["alias"]["error"].as_str().expect("the ALIAS's error");
        assert!(
            why.contains("_format 1 makes Java throw java.lang.ClassCastException")
                && why.ends_with("on state 1, that state prints its variables"),
            "{backend}: {why}"
        );
    }
}

/// A model's name, its ALIAS, the text of its state, and the JSON of the alias and of the variables
type AliasedState = (
    &'static str,
    &'static str,
    &'static str,
    Option<&'static str>,
    Option<&'static str>,
);

#[test]
fn records_print_as_tlc_prints_an_aliased_state() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n";
    let cases: &[AliasedState] = &[
        (
            "Two",
            "[sum |-> x + 1, nx |-> 0]",
            "/\\ sum = 2\n/\\ nx = 0\n",
            Some(r#"{"sum":"2","nx":"0"}"#),
            Some(r#"{"sum":2,"nx":0}"#),
        ),
        (
            "Quote",
            r#"[a |-> IF x = 1 THEN "q\"z" ELSE ""]"#,
            "a = \"q\\\"z\"\n",
            None,
            None,
        ),
        (
            "Empty",
            r"[k \in (IF x = 1 THEN {} ELSE {}) |-> 0]",
            "",
            Some("{}"),
            Some("{}"),
        ),
        (
            "DivErr",
            r"[bad |-> x \div 0]",
            "/\\ x = 1\n/\\ _ALIASEvalError = \"The second argument of \\\\div is 0.\"\n",
            None,
            None,
        ),
        ("NotRec", "x + 6", "x = 1\n", None, Some(r#"{"x":1}"#)),
        (
            "Nested",
            "[r |-> [z |-> x - 1, a |-> x]]",
            "r = [z |-> 0, a |-> 1]\n",
            None,
            None,
        ),
        (
            "FmtPos",
            r#"[_format |-> "%2$s<-%1$s%n", a |-> x - 1, b |-> x + 1]"#,
            "0<-a\n2<-b\n",
            None,
            None,
        ),
        (
            "FmtLine",
            r#"[_format |-> "%s=%s", a |-> x - 1, b |-> x + 1]"#,
            "a=0b=2",
            None,
            None,
        ),
    ];

    for &(name, alias_expr, want_text, want_tla, want_vars) in cases {
        let spec = dir.path().join(format!("Al{name}.tla"));
        let conf = dir.path().join(format!("Al{name}.cfg"));
        std::fs::write(
            &spec,
            format!(
                "---- MODULE Al{name} ----\nEXTENDS Integers\nVARIABLE x\n\
                 Init == x = 1\nNext == x' = x\nInv == x # 1\nA == {alias_expr}\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(&conf, cfg).unwrap();

        for backend in ["interp", harness::AUTO_COLD, "jit"] {
            let human = check(&[
                "check",
                spec.to_str().unwrap(),
                conf.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--no-cache",
            ]);
            let text = stdout(&human);
            if want_text.is_empty() {
                assert!(
                    !text.contains(" = "),
                    "{name} on {backend}: expected empty record, got:\n{text}"
                );
            } else {
                assert!(
                    text.contains(want_text),
                    "{name} on {backend}: missing {want_text:?} in:\n{text}"
                );
            }

            let out_json = check(&[
                "check",
                spec.to_str().unwrap(),
                conf.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--no-cache",
                "--json",
            ]);
            let v = json(&out_json);
            if let Some(tla_s) = want_tla {
                assert_eq!(
                    v["trace"][0]["tla"].to_string(),
                    tla_s,
                    "{name} tla on {backend}: {v}"
                );
            }
            if let Some(vars_s) = want_vars {
                assert_eq!(
                    v["trace"][0]["vars"].to_string(),
                    vars_s,
                    "{name} vars on {backend}: {v}"
                );
            }
            if name == "DivErr" {
                assert_eq!(
                    v["trace"][0]["vars"]["_ALIASEvalError"], "The second argument of \\div is 0.",
                    "{name} on {backend}: {v}"
                );
            }
        }
    }
}
