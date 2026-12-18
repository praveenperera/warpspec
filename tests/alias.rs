//! The cfg's ALIAS against TLC: each counterexample of `tests/specs/AliasTrace.tla`,
//! `AliasShapes.tla`, `AliasCfg.tla` and `AliasLasso.tla` printed through an ALIAS, on every backend, compared
//! with TLC's single-worker logs in `results/tlc/regress/alias_*-w1.log`

#[path = "support/harness.rs"]
mod harness;

use std::collections::BTreeMap;

use harness::{json, repo, run, stdout, warpspec};

const SPEC: &str = "tests/specs/AliasTrace.tla";

fn cfg(alias: &str) -> String {
    format!("tests/specs/AliasTrace{alias}.cfg")
}

const SHAPES: &str = "tests/specs/AliasShapes.tla";

fn shapes(alias: &str) -> String {
    format!("tests/specs/AliasShapes{alias}.cfg")
}

const CFG_SPEC: &str = "tests/specs/AliasCfg.tla";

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
        .take_while(|l| !l.starts_with("Times: "))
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
        for backend in ["jit", "rustc"] {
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
            "ALIAS NotRecord is no record on states 1, 2, 3, 4; as TLC does, those states print their variables"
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

/// `--continue` and `--simulate` print their traces through the ALIAS too. TLC's `-continue`
/// prints the one trace to `x = 3` as `total` and `next`, without `secret`, and finds 4
/// distinct states
#[test]
fn continued_and_simulated_traces_are_aliased() {
    let v = json(&check(&[
        "check",
        "tests/specs/AliasContinue.tla",
        "--cpu",
        "--continue",
        "--json",
    ]));
    assert_eq!(v["stats"]["distinct"], 4, "{v}");
    let trace = &v["violations"][0]["trace"];
    let shown: Vec<&serde_json::Value> = trace
        .as_array()
        .expect("a trace")
        .iter()
        .map(|s| &s["vars"])
        .collect();
    assert_eq!(
        shown,
        [
            &serde_json::json!({"total": 0, "next": 1}),
            &serde_json::json!({"total": 1, "next": 2}),
            &serde_json::json!({"total": 2, "next": 3}),
            &serde_json::json!({"total": 3, "next": 3}),
        ],
        "{v}"
    );

    let v = json(&check(&[
        "check",
        SPEC,
        &cfg("Derived"),
        "--simulate",
        "--seed",
        "1",
        "--json",
    ]));
    let trace = v["trace"].as_array().expect("a trace");
    let last = trace.last().expect("a state");
    assert_eq!(last["vars"]["total"], 3, "{v}");
    assert_eq!(last["vars"]["next"], 3, "the last state steps to itself");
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
        let out = check(&["check", spec, &cfg, "--cpu"]);
        assert_eq!(ours(&out), tlc(&log), "{cfg}");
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
    let shaped = [
        (
            "Missing",
            "missing",
            "to argument \\\"missing\\\", which is not in the domain of the function.",
        ),
        (
            "Asserted",
            "asserted",
            "The first argument of Assert evaluated to FALSE; the second argument was:\\n\\\"x is one\\\"",
        ),
        ("EnabledAssert", "enabled_assert", "an Assert is FALSE"),
        ("NoArm", "no_arm", "a CASE with no conditions true"),
        ("EmptyTup", "empty_tup", ""),
        ("SeqFun", "seq_fun", ""),
    ];
    let cases = shaped
        .iter()
        .map(|(a, log, msg)| {
            (
                SHAPES,
                shapes(a),
                format!("alias_shapes_{log}-w1.log"),
                *msg,
            )
        })
        .chain([(
            CFG_SPEC,
            "tests/specs/AliasCfgValued.cfg".to_string(),
            "alias_cfg_valued-w1.log".to_string(),
            "The alias Valued cannot be a constant.",
        )]);
    let enabled = check(&["check", SHAPES, &shapes("EnabledErr"), "--cpu"]);
    assert_eq!(
        states(&ours(&enabled)),
        states(&tlc("alias_shapes_enabled_err-w1.log"))
    );
    for (spec, cfg, log, msg) in cases {
        let mut want = states(&tlc(&log));
        let out = check(&["check", spec, &cfg, "--cpu"]);
        let mut got = states(&ours(&out));
        assert_eq!(want.len(), 3, "{want:?}");
        for (i, (w, g)) in want.iter_mut().zip(&mut got).enumerate() {
            // TLC words most of its errors its own way
            let (tlc_msg, ours_msg) = (w.remove("_ALIASEvalError"), g.remove("_ALIASEvalError"));
            assert_eq!(tlc_msg.is_some(), ours_msg.is_some(), "{cfg} state {i}");
            if let Some(m) = ours_msg {
                assert!(m.contains(msg), "{m}");
            }
        }
        assert_eq!(got, want, "{cfg}");
    }
}

/// A state the generator cannot fold the ALIAS on prints its variables and the check says
/// why, while the states it can fold keep their fields
#[test]
fn a_state_the_generator_cannot_fold_prints_its_variables_alone() {
    let out = check(&["check", SHAPES, &shapes("LaterRefused"), "--cpu", "--json"]);
    let v = json(&out);
    assert_eq!(v["trace"][0]["vars"], serde_json::json!({"a": 0}));
    assert_eq!(
        v["trace"][1]["vars"],
        serde_json::json!({"mv": "Nat", "x": 1})
    );
    let e = v["alias"]["error"].as_str().expect("an error");
    assert!(
        e.starts_with("ALIAS LaterRefused cannot be evaluated: ")
            && e.contains("TLCGet")
            && e.ends_with("on states 2, 3, those states print their variables"),
        "{e}"
    );
    let text = stdout(&check(&["check", SHAPES, &shapes("LaterRefused"), "--cpu"]));
    assert!(
        text.contains("Error: ALIAS LaterRefused cannot be evaluated: "),
        "{text}"
    );
    assert!(
        text.contains("State 1: <Initial predicate>\na = 0\n"),
        "{text}"
    );
}

/// An ALIAS the generator cannot fold on an initial state stops the check before the search,
/// naming it
#[test]
fn an_alias_the_generator_cannot_fold_is_refused() {
    let out = run(&["check", SPEC, &cfg("Distinct"), "--cpu", "--json"]);
    assert_eq!(out.status.code(), Some(1), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "generation");
    let msg = v["error"]["message"].as_str().expect("a message");
    assert!(
        msg.starts_with("ALIAS Distinct cannot be evaluated: ") && msg.contains("TLCGet"),
        "{msg}"
    );
}

/// A `_format` Java rejects, which stops TLC's trace, prints each state's variables and says
/// why, without padding a field to an absurd width
#[test]
fn a_format_java_rejects_prints_the_variables() {
    for (alias, spec) in [
        ("ZeroWidth", "\"%0s\""),
        ("HugeWidth", "\"%18446744073709551615s\""),
    ] {
        let v = json(&check(&[
            "check",
            SHAPES,
            &shapes(alias),
            "--cpu",
            "--json",
        ]));
        let e = v["alias"]["error"].as_str().expect("an error");
        assert!(
            e.starts_with(&format!("ALIAS {alias}: the ALIAS's _format {spec}"))
                && e.ends_with("on states 1, 2, 3, those states print their variables"),
            "{e}"
        );
        assert_eq!(
            v["trace"][2]["vars"],
            serde_json::json!({"mv": "Nat", "x": 2})
        );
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
    assert!(plain.contains("\"Small\""));
    // the header names the cfg it was generated from, as an absolute path in the platform's
    // own form, so the comparison leaves that line out
    let strip = |s: &str| {
        s.lines()
            .filter(|l| !l.starts_with("//! Generated by "))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(
        plain.starts_with("//! Generated by "),
        "{}",
        plain.lines().next().unwrap_or_default()
    );
    for alias in ["Derived", "Formatted", "Failing", "Enabled"] {
        assert_eq!(strip(&model(alias)), strip(&plain), "ALIAS {alias}");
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
    for backend in [harness::AUTO_COLD, "jit", "rustc", "interp"] {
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
    for backend in [harness::AUTO_COLD, "jit", "rustc", "interp"] {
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
