//! TLC distinguishes the way equal sets were constructed at each occurrence
#[path = "support/harness.rs"]
mod harness;
#[path = "support/live_tlc.rs"]
mod live_tlc;

use harness::{AUTO_COLD, stdout, warpspec};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::Path,
    process::{Command, Output},
};
use warpspec_interp::{AliasedTrace, DisplayKind, DisplayRow, ShownState, Stop};

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

fn check(dir: &Path, backend: &str, extra: &[&str]) -> Output {
    let mut cmd = warpspec(&["check", "M.tla", "--cpu", "--cpu-backend", backend]);
    if backend == AUTO_COLD {
        cmd.arg("--no-cache");
    }
    cmd.env("WARPSPEC_CACHE_DIR", harness::cache_dir())
        .args(extra)
        .current_dir(dir)
        .output()
        .unwrap()
}

fn oracle(dir: &Path, flags: &[&str], code: i32) -> Option<String> {
    let jar = live_tlc::jar()?;
    let out = Command::new("java")
        .current_dir(dir)
        .arg("-cp")
        .arg(jar)
        .args([
            "tlc2.TLC",
            "-workers",
            "1",
            "-seed",
            "42",
            "-cleanup",
            "-noGenerateSpecTE",
        ])
        .args(flags)
        .arg("M")
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(code),
        "{} {}",
        stdout(&out),
        String::from_utf8_lossy(&out.stderr)
    );
    Some(stdout(&out))
}

/// What `warpspec tlc` prints for a violated invariant
fn check_tlc(dir: &Path, flags: &[&str]) -> String {
    let out = warpspec(&["tlc"])
        .args(flags)
        .arg("M.tla")
        .current_dir(dir)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    stdout(&out)
}

/// The states in TLC's message frames
fn frames(text: &str) -> Vec<String> {
    text.split("@!@!@STARTMSG 2217:4 @!@!@\n")
        .skip(1)
        .map(|frame| {
            frame
                .split_once("\n@!@!@ENDMSG 2217 @!@!@")
                .unwrap()
                .0
                .to_owned()
        })
        .collect()
}

#[derive(Clone, Copy)]
enum Decline {
    SetOrder,
    PrintSet,
}

fn stopped(out: &Output, backend: &str, why: Decline) {
    let (kind, reason, message) = match why {
        Decline::SetOrder => (
            "runner",
            "unsettled",
            "result depends on TLC's Java set enumeration order",
        ),
        Decline::PrintSet => (
            "generation",
            "unsupported",
            "a print of a set that TLC may hold, and print, as an interval",
        ),
    };
    let v = harness::json(out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], kind, "{v}");
    assert_eq!(v["error"]["reason"], reason, "{v}");
    assert!(
        v["error"]["message"].as_str().unwrap().contains(message),
        "{v}"
    );
    if kind == "runner" {
        assert_eq!(v["cpu_backend"], backend, "{v}");
    } else {
        assert!(v["cpu_backend"].is_null(), "{v}");
    }
    for key in [
        "stats",
        "trace",
        "violation",
        "lasso_trace",
        "postcondition",
        "runner",
        "alias",
    ] {
        assert!(v[key].is_null(), "{key}: {v}");
    }
    assert_eq!(v["prints"], json!([]), "{v}");
}

fn assert_engine(v: &Value, backend: &str) {
    // the cold probe races compilation, so only a forced run fixes the engine
    if backend == AUTO_COLD {
        assert!(
            matches!(v["cpu_backend"].as_str(), Some("interp" | "jit")),
            "{v}"
        );
    } else {
        assert_eq!(v["cpu_backend"], backend, "{v}");
    }
}

fn model(dir: &Path, body: &str, cfg: &str) {
    fs::write(
        dir.join("M.tla"),
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, Sequences, TLC, TLCExt\nVARIABLES x, y\n{body}\n====\n"
        ),
    )
    .unwrap();
    fs::write(
        dir.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{cfg}\n"),
    )
    .unwrap();
}

const SHOW: &str = "Show == [x |-> x, text |-> ToString(x)]";
const POST: &str = r#"Post == PrintT(<<"post", ToTrace(CounterExample)[2].x, ToString(ToTrace(CounterExample)[2].x)>>)"#;
const EFFECTS: &str = r"y = 0 /\ PrintT(E) /\ PrintT(ToString(E)) /\ x' = Print(E, E)";

/// Keep the diagnostic and all user output in order, dropping only the source span on Next
fn trace(text: &str) -> String {
    text.lines()
        .skip_while(|l| !l.starts_with("Finished computing initial states:"))
        .skip(1)
        .take_while(|l| !l.contains("states generated,"))
        .map(|l| {
            if l.starts_with("State 2: <Next line ") {
                "State 2: <Next>"
            } else {
                l
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[derive(Clone, Copy)]
enum Transition {
    SetChange,
    Advance,
    Plain,
}

/// The values no compiled search tells TLC's form of where it prints them
const UNTOLD: [&str; 10] = [
    "DOMAIN <<y, 2>>",
    r"DOMAIN [i \in 1..2 |-> y]",
    "{DOMAIN <<y, 2>>}",
    "[r |-> 1..2, s |-> {1, 2}]",
    r"[i \in 2..3 |-> IF i = 2 THEN 1..2 ELSE {1, 2}]",
    "<<1..2, {1, 2}>>",
    "{1..2, {1, 2}}",
    "{{1, 2}, 1..2}",
    r"{} \cup (1..2)",
    r"[i \in {1..2} |-> y]",
];

#[test]
fn interval_and_enumeration_matrix() {
    use Transition::*;
    let cases = [
        (
            SetChange,
            r"DOMAIN <<y, 2>>",
            r"{}",
            ["{}", "1..2"],
            json!([[], [1, 2]]),
        ),
        (
            SetChange,
            r"1..2",
            r"{}",
            ["{}", "1..2"],
            json!([[], [1, 2]]),
        ),
        (
            SetChange,
            r"{1, 2}",
            r"{}",
            ["{}", "{1, 2}"],
            json!([[], [1, 2]]),
        ),
        (
            SetChange,
            r"DOMAIN [i \in 1..2 |-> y]",
            r"{}",
            ["{}", "1..2"],
            json!([[], [1, 2]]),
        ),
        (
            SetChange,
            r"DOMAIN [i \in {1, 2} |-> y]",
            r"{}",
            ["{}", "{1, 2}"],
            json!([[], [1, 2]]),
        ),
        (
            SetChange,
            r"{DOMAIN <<y, 2>>}",
            r"{}",
            ["{}", "{1..2}"],
            json!([[], [[1, 2]]]),
        ),
        (
            Advance,
            r"[r |-> 1..2, s |-> {1, 2}]",
            r"[r |-> {}, s |-> {}]",
            ["[r |-> {}, s |-> {}]", "[r |-> 1..2, s |-> {1, 2}]"],
            json!([{"r":[],"s":[]},{"r":[1,2],"s":[1,2]}]),
        ),
        (
            Advance,
            r"[i \in 2..3 |-> IF i = 2 THEN 1..2 ELSE {1, 2}]",
            r"[i \in 2..3 |-> {}]",
            ["(2 :> {} @@ 3 :> {})", "(2 :> 1..2 @@ 3 :> {1, 2})"],
            json!([{"2":[],"3":[]},{"2":[1,2],"3":[1,2]}]),
        ),
        (Advance, r"1..0", r"{}", ["{}", "{}"], json!([[], []])),
        (
            Advance,
            r"DOMAIN <<>>",
            r"{}",
            ["{}", "{}"],
            json!([[], []]),
        ),
        (Advance, r"{}", r"{}", ["{}", "{}"], json!([[], []])),
        (
            Advance,
            r"<<1..2, {1, 2}>>",
            r"<<{}, {}>>",
            ["<<{}, {}>>", "<<1..2, {1, 2}>>"],
            json!([[[], []], [[1, 2], [1, 2]]]),
        ),
        (
            Advance,
            r"{1..2, {1, 2}}",
            r"{}",
            ["{}", "{1..2}"],
            json!([[], [[1, 2]]]),
        ),
        (
            Advance,
            r"{{1, 2}, 1..2}",
            r"{}",
            ["{}", "{{1, 2}}"],
            json!([[], [[1, 2]]]),
        ),
        (Advance, r"2..2", r"{}", ["{}", "2..2"], json!([[], [2]])),
        (
            Advance,
            r"{2, 1}",
            r"{}",
            ["{}", "{1, 2}"],
            json!([[], [1, 2]]),
        ),
        (
            Advance,
            r"{1, 3}",
            r"{}",
            ["{}", "{1, 3}"],
            json!([[], [1, 3]]),
        ),
        (
            Advance,
            r"TLCEval(1..2)",
            r"{}",
            ["{}", "{1, 2}"],
            json!([[], [1, 2]]),
        ),
        (
            Advance,
            r"{} \cup (1..2)",
            r"{}",
            ["{}", "1..2"],
            json!([[], [1, 2]]),
        ),
        (
            Advance,
            r"{1} \cup (1..2)",
            r"{}",
            ["{}", "{1, 2}"],
            json!([[], [1, 2]]),
        ),
        (
            Advance,
            r"[i \in {1..2} |-> y]",
            r"[i \in {{1, 2}} |-> 0]",
            ["({1, 2} :> 0)", "(1..2 :> 0)"],
            json!([[[[1, 2], 0]], [[[1, 2], 0]]]),
        ),
        (
            Plain,
            r"<<y, 2>>",
            r"<<0, 0>>",
            ["<<0, 0>>", "<<0, 2>>"],
            json!([[0, 0], [0, 2]]),
        ),
        (Plain, r"y + 2", r"0", ["0", "2"], json!([0, 2])),
    ];
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut answers: BTreeMap<&str, usize> = BTreeMap::new();
    for (step, expr, init, x, values) in &cases {
        let (inv, y) = match step {
            SetChange => ("x = {}", "y"),
            Advance | Plain => ("y = 0", "1"),
        };
        for effects in [false, true] {
            let next = if effects { EFFECTS } else { "x' = E" };
            let end = if effects {
                "POSTCONDITION Post"
            } else {
                "CHECK_DEADLOCK FALSE"
            };
            let body = format!(
                "E == {expr}\nInit == x = {init} /\\ y = 0\nNext == {next} /\\ y' = {y}\nInv == {inv}\n{SHOW}\n{POST}"
            );
            let d = x[1];
            let block = format!("{d}\n\"{d}\"\n{d}  {d}\n");
            let post = format!("<<\"post\", {d}, \"{d}\">>");
            let prints = if effects {
                format!("{block}{block}{block}{post}")
            } else {
                String::new()
            };
            let block = if effects { block.as_str() } else { "" };
            for alias in [false, true] {
                model(
                    dir,
                    &body,
                    &format!("{end}\n{}", if alias { "ALIAS Show" } else { "" }),
                );
                let ys = [0, usize::from(matches!(step, Advance | Plain))];
                let row = |i: usize| {
                    let second = if alias {
                        format!("text = \"{}\"", x[i])
                    } else {
                        format!("y = {}", ys[i])
                    };
                    format!("/\\ x = {}\n/\\ {second}\n", x[i])
                };
                let mut want = format!(
                    "{block}Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n{}\n{block}State 2: <Next>\n{}",
                    row(0),
                    row(1)
                );
                if effects {
                    want.push('\n');
                    want.push_str(block);
                    want.push_str(&post);
                }
                if let Some(log) = oracle(dir, &[], 12) {
                    assert!(
                        log.contains(
                            "2 states generated, 2 distinct states found, 0 states left on queue."
                        ),
                        "{log}"
                    );
                    assert_eq!(trace(&log), want, "{body}");
                }
                let tool = check_tlc(dir, &[]);
                assert_eq!(trace(&tool), want, "{body}");
                let framed = check_tlc(dir, &["-tool"]);
                let rows = frames(&framed);
                assert_eq!(rows.len(), 2, "{framed}");
                // without an ALIAS, a frame names the action but not its location
                let at = |rows: Vec<String>| {
                    let split = rows.into_iter().map(|r| {
                        let (head, shown) = r.split_once('\n').unwrap();
                        let head = if alias {
                            head
                        } else {
                            head.split(" line ").next().unwrap()
                        };
                        (head.trim_end_matches('>').to_owned(), shown.to_owned())
                    });
                    split.collect::<Vec<_>>()
                };
                let rows = at(rows);
                assert_eq!(
                    rows[0],
                    ("1: <Initial predicate".to_owned(), row(0)),
                    "{body}"
                );
                assert!(rows[1].0.starts_with("2: <Next"), "{framed}");
                assert_eq!(rows[1].0.contains(" line "), alias, "{framed}");
                assert_eq!(rows[1].1, row(1), "{body}");
                if let Some(log) = oracle(dir, &["-tool"], 12) {
                    assert_eq!(rows, at(frames(&log)), "{body}");
                }
                let human = check(dir, "interp", &[]);
                assert_eq!(human.status.code(), Some(12), "{body}");
                assert_eq!(
                    stdout(&human),
                    format!(
                        "{want}\n2 states generated, 2 distinct states found, 0 states left on queue.\n"
                    ),
                    "{body}"
                );
                for backend in BACKENDS {
                    let out = check(dir, backend, &["--json"]);
                    if effects && UNTOLD.contains(expr) && matches!(backend, "jit" | "rustc") {
                        // where no step changes y, `y = 0` always holds and the compiler meets
                        // the print itself
                        let why = match step {
                            SetChange => Decline::PrintSet,
                            Advance | Plain => Decline::SetOrder,
                        };
                        stopped(&out, backend, why);
                        continue;
                    }
                    let v = harness::json(&out);
                    assert_eq!(out.status.code(), Some(12), "{backend} {body}: {v}");
                    assert_engine(&v, backend);
                    assert_eq!(v["result"], "violation");
                    assert_eq!(v["violation"]["property"], "Inv");
                    assert_eq!(harness::counts(&v), (2, 2, 2), "{v}");
                    assert_eq!(harness::closing(&v)["queue"], 0);
                    assert_eq!(
                        v["prints"],
                        json!(prints.lines().collect::<Vec<_>>()),
                        "{v}"
                    );
                    if effects {
                        assert_eq!(v["postcondition"]["printed"], json!([post]));
                        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true");
                    } else {
                        assert!(v["postcondition"].is_null());
                    }
                    let rows = v["trace"].as_array().unwrap();
                    assert_eq!(rows.len(), 2);
                    for (j, row) in rows.iter().enumerate() {
                        assert_eq!(row["state"], j + 1);
                        assert_eq!(row["action"], ["Initial predicate", "Next"][j]);
                        let raw = if alias {
                            assert_eq!(v["alias"]["name"], "Show");
                            assert_eq!(row["vars"], json!({"x":values[j],"text":x[j]}));
                            assert_eq!(row["tla"], json!({"x":x[j],"text":format!("\"{}\"",x[j])}));
                            &row["unaliased"]
                        } else {
                            assert!(v.get("alias").is_none() && row.get("unaliased").is_none());
                            row
                        };
                        assert_eq!(raw["vars"], json!({"x":values[j],"y":ys[j]}));
                        assert_eq!(raw["tla"], json!({"x":x[j],"y":ys[j].to_string()}));
                    }
                    *answers.entry(backend).or_default() += 1;
                }
            }
        }
    }
    let want = BACKENDS.into_iter().map(|backend| {
        let untold = if matches!(backend, "jit" | "rustc") {
            2 * UNTOLD.len()
        } else {
            0
        };
        let answered = 4 * cases.len() - untold;
        (backend, answered)
    });
    assert_eq!(answers, want.collect());
}

#[test]
fn short_and_extra_alias_rows_are_faults() {
    let row = DisplayRow {
        kind: DisplayKind::Record,
        shown: ShownState {
            text: "n = 1".into(),
            vars: json!({"n":1}),
            tla: json!({"n":"1"}),
        },
    };
    let alias = AliasedTrace {
        name: "Show".into(),
        rows: vec![row.clone(), row],
    };
    for n in [1, 3] {
        assert!(matches!(alias.checked_rows(n), Err(Stop::Fault(_))));
    }
    assert_eq!(alias.checked_rows(2).unwrap()[1].shown.vars, json!({"n":1}));
}

#[test]
fn alias_rows_keep_order_kind_and_action() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    model(
        dir,
        r"Init == x = 0 /\ y = 0
Bump == x < 2 /\ x' = x+1 /\ y' = y
Next == Bump
Inv == x < 2
Show == IF x = 1 THEN [r |-> 1 \div (1-x)] ELSE IF x = 2 THEN <<x>> ELSE [z |-> x', a |-> <<1..2,{2,1}>>, r |-> [w |-> x, b |-> 2]]",
        "ALIAS Show",
    );
    for backend in BACKENDS {
        let out = check(dir, backend, &["--json"]);
        let v = harness::json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        let rows = v["trace"].as_array().unwrap();
        assert_eq!(rows.len(), 3);
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(row["unaliased"]["vars"], json!({"x":i,"y":0}));
            assert_eq!(row["action"], ["Initial predicate", "Bump", "Bump"][i]);
        }
        assert_eq!(
            rows[0]["vars"].to_string(),
            r#"{"z":1,"a":[[1,2],[1,2]],"r":{"w":0,"b":2}}"#
        );
        assert_eq!(
            rows[1]["vars"],
            json!({"x":1,"y":0,"_ALIASEvalError":r"The second argument of \div is 0."})
        );
        assert_eq!(rows[2]["vars"], rows[2]["unaliased"]["vars"]);
        assert_eq!(v["alias"]["warnings"].as_array().unwrap().len(), 2);
    }
    let out = warpspec(&["tlc", "-tool", "M.tla"])
        .current_dir(dir)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    let text = stdout(&out);
    let got = frames(&text);
    assert_eq!(
        got,
        [
            r"1: <Initial predicate>
/\ z = 1
/\ a = <<1..2, {1, 2}>>
/\ r = [w |-> 0, b |-> 2]
",
            r#"2: <Bump line 5, col 9 to line 5, col 35 of module M>
/\ x = 1
/\ y = 0
/\ _ALIASEvalError = "@!@!@STARTMSG 2179:0 @!@!@\nThe second argument of \\div is 0.\n@!@!@ENDMSG 2179 @!@!@"
"#,
            r"3: <Bump line 5, col 9 to line 5, col 35 of module M>
/\ x = 2
/\ y = 0
"
        ]
    );
    if let Some(log) = oracle(dir, &["-tool"], 12) {
        assert_eq!(got, frames(&log));
    }
}

#[test]
fn dfid_uses_raw_rows_and_preserves_interval_form() {
    let tmp = tempfile::tempdir().unwrap();
    for alias in ["", "ALIAS Show"] {
        model(
            tmp.path(),
            &format!(
                "Init == x = {{}} /\\ y = 0\nNext == x' = DOMAIN <<y,2>> /\\ y' = y\nInv == x = {{}}\n{SHOW}\n{POST}"
            ),
            &format!("POSTCONDITION Post\n{alias}"),
        );
        if let Some(log) = oracle(tmp.path(), &["-dfid", "5"], 12) {
            assert!(
                log.contains("2 states generated, 2 distinct states found."),
                "{log}"
            );
            assert!(log.contains("/\\ x = 1..2\n/\\ y = 0"), "{log}");
            assert!(!log.contains("text =") && !log.contains("\"post\""));
        }
        for backend in BACKENDS {
            let out = check(tmp.path(), backend, &["--json", "--dfid", "5"]);
            let v = harness::json(&out);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(v["result"], "violation", "{backend}: {v}");
            assert_eq!(v["mode"], "dfid", "{backend}: {v}");
            assert_eq!(harness::counts(&v), (2, 2, 2), "{backend}: {v}");
            assert_eq!(
                v["trace"][0]["tla"],
                json!({"x": "{}", "y": "0"}),
                "{backend}: {v}"
            );
            assert_eq!(
                v["trace"][1]["tla"],
                json!({"x": "1..2", "y": "0"}),
                "{backend}: {v}"
            );
            assert!(v["trace"][0].get("unaliased").is_none(), "{backend}: {v}");
            assert!(v["postcondition"].is_null(), "{backend}: {v}");
            assert_eq!(v["prints"], json!([]), "{backend}: {v}");
        }
    }
}

fn compare_control(
    decline: Option<Decline>,
    body: &str,
    config: &str,
    code: i32,
    totals: Option<(u64, u64)>,
    verify: impl Fn(&Value, bool),
) {
    let tmp = tempfile::tempdir().unwrap();
    for alias in [false, true] {
        let cfg = format!("{config}\n{}", if alias { "ALIAS Show" } else { "" });
        model(tmp.path(), body, &cfg);
        let log = oracle(tmp.path(), &[], code);
        for backend in BACKENDS {
            let out = check(tmp.path(), backend, &["--json"]);
            if let Some(why) = decline
                && matches!(backend, "jit" | "rustc")
            {
                stopped(&out, backend, why);
                continue;
            }
            let v = harness::json(&out);
            assert_engine(&v, backend);
            assert_eq!(
                out.status.code(),
                Some(code),
                "{backend} {body}\n{cfg}\n{v}"
            );
            if let Some((generated, distinct)) = totals {
                assert_eq!(harness::closing(&v)["generated"], generated, "{v}");
                assert_eq!(harness::closing(&v)["distinct"], distinct, "{v}");
                assert_eq!(harness::closing(&v)["queue"], 0, "{v}");
                if let Some(log) = &log {
                    assert!(log.contains(&format!("{generated} states generated, {distinct} distinct states found, 0 states left on queue.")),"{log}");
                }
            } else {
                assert!(v["stats"].is_null());
                assert!(
                    !log.as_ref()
                        .is_some_and(|s| s.contains("states generated,"))
                );
            }
            if code == 0 {
                assert_eq!(v["result"], "ok", "{v}");
                assert!(v["trace"].is_null());
            } else {
                assert_eq!(v["violation"]["property"], "Inv");
                let rows = v["trace"].as_array().unwrap();
                assert!(!rows.is_empty());
                if let Some(log) = &log {
                    let printed = log
                        .lines()
                        .filter_map(|l| l.strip_prefix("/\\ "))
                        .collect::<Vec<_>>();
                    let shown = rows
                        .iter()
                        .flat_map(|r| {
                            r["tla"]
                                .as_object()
                                .unwrap()
                                .iter()
                                .map(|(k, v)| format!("{k} = {}", v.as_str().unwrap()))
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(printed, shown, "{log}");
                    for p in v["prints"].as_array().unwrap() {
                        assert!(log.lines().any(|line| Some(line) == p.as_str()), "{log}");
                    }
                }
            }
            verify(&v, alias);
        }
    }
}

fn x_rows(v: &Value, alias: bool, want: &[&str]) {
    let rows = v["trace"].as_array().unwrap();
    assert_eq!(rows.len(), want.len());
    for (row, &x) in rows.iter().zip(want) {
        assert_eq!(row["tla"]["x"], x);
        if alias {
            assert_eq!(row["vars"]["text"], x);
            assert_eq!(row["unaliased"]["tla"]["x"], x);
        }
    }
}

#[test]
fn direct_assignments_and_stored_forms() {
    for (expr, expected) in [
        ("DOMAIN <<y, 2>>", "1..2"),
        ("1..2", "1..2"),
        ("{1, 2}", "{1, 2}"),
        (r"DOMAIN [i \in 1..2 |-> y]", "1..2"),
        (r"DOMAIN [i \in {1,2} |-> y]", "{1, 2}"),
        ("{DOMAIN <<y, 2>>}", "{1..2}"),
    ] {
        let body = format!(
            "Init == x = {{}} /\\ y = 0\nNext == x' = {expr} /\\ y' = y\nInv == x = {{}}\n{SHOW}"
        );
        compare_control(
            None,
            &body,
            "CHECK_DEADLOCK FALSE",
            12,
            Some((2, 2)),
            |v, a| x_rows(v, a, &["{}", expected]),
        );
    }
    for (first, last, stored, end, generated, prints) in [
        (r"x' = 1..2", r"x' = {1, 2}", "1..2", "{1, 2}", 3, vec![]),
        (
            r"(x' = 1..2 \/ x' = {1, 2})",
            "x' = x",
            "1..2",
            "1..2",
            4,
            vec![],
        ),
        (
            r"(x' = {1, 2} \/ x' = 1..2)",
            "x' = x",
            "{1, 2}",
            "{1, 2}",
            4,
            vec![],
        ),
        (
            "x' = DOMAIN <<y,2>>",
            r#"PrintT(x) /\ PrintT(ToString(x)) /\ x' = Print(x,x)"#,
            "1..2",
            "1..2",
            3,
            ["1..2", "\"1..2\"", "1..2  1..2"].repeat(3),
        ),
    ] {
        let body = format!(
            "Init == x = {{}} /\\ y = 0\nNext == \\/ y = 0 /\\ {first} /\\ y' = 1\n        \\/ y = 1 /\\ {last} /\\ y' = 2\nInv == y < 2\n{SHOW}"
        );
        compare_control(
            (!prints.is_empty()).then_some(Decline::SetOrder),
            &body,
            "CHECK_DEADLOCK FALSE",
            12,
            Some((generated, 3)),
            |v, a| {
                x_rows(v, a, &["{}", stored, end]);
                assert_eq!(v["prints"], json!(prints));
            },
        );
    }
    let body = format!(
        "Init == x = {{}} /\\ y = 0\nNext == x' = Print({{1,2}}, DOMAIN <<y,2>>) /\\ y' = y\nInv == x = {{}}\n{SHOW}"
    );
    compare_control(
        Some(Decline::PrintSet),
        &body,
        "CHECK_DEADLOCK FALSE",
        12,
        Some((2, 2)),
        |v, a| {
            x_rows(v, a, &["{}", "1..2"]);
            assert_eq!(v["prints"], json!(["{1, 2}  1..2"].repeat(3)));
        },
    );
}

#[test]
fn text_can_determine_the_verdict_and_endpoints() {
    for (expr, decline, code) in [("1..2", Some(Decline::SetOrder), 12), ("{1, 2}", None, 0)] {
        let body = format!(
            "Init == x = {{}} /\\ y = 0\nNext == y = 0 /\\ x' = {expr} /\\ y' = 1\nInv == y = 0 \\/ ToString(x) = \"{{1, 2}}\"\n{SHOW}"
        );
        compare_control(
            decline,
            &body,
            "CHECK_DEADLOCK FALSE",
            code,
            Some((2, 2)),
            |v, a| {
                if code == 12 {
                    x_rows(v, a, &["{}", "1..2"]);
                }
            },
        );
    }
    let body = format!("Next == x' = DOMAIN <<y, 2>> /\\ y' = y\nInv == x = {{}}\n{SHOW}");
    compare_control(
        None,
        &format!("{body}\nInit == x = {{}} /\\ y = 0\nKeep == x = {{}}"),
        "CONSTRAINT Keep",
        12,
        Some((2, 1)),
        |v, a| {
            x_rows(v, a, &["{}", "1..2"]);
            assert_eq!(harness::closing(v)["depth"], 1);
            assert_eq!(v["trace"][1]["pruned"], true);
        },
    );
    compare_control(
        None,
        &format!("{body}\nInit == x = 1..2 /\\ y = 0"),
        "",
        12,
        None,
        |v, a| x_rows(v, a, &["1..2"]),
    );
}

#[test]
fn postcondition_reads_the_witness_record() {
    for domain in ["1..2", "{1, 2}"] {
        let tuple = "<<0, 0>>";
        let body = format!(
            "E == [i \\in {domain} |-> y]\nInit == x = {tuple} /\\ y = 0\nNext == {EFFECTS} /\\ y' = 1\nInv == y = 0\nShow == [x |-> DOMAIN x, text |-> ToString(DOMAIN x)]\n{POST}"
        );
        compare_control(
            None,
            &body,
            "POSTCONDITION Post",
            12,
            Some((2, 2)),
            |v, a| {
                let end = if a { domain } else { tuple };
                let rows = v["trace"].as_array().unwrap();
                assert_eq!(rows.len(), 2);
                for (i, row) in rows.iter().enumerate() {
                    let raw = if a {
                        let shown = ["1..2", domain][i];
                        assert_eq!(row["tla"]["x"], shown);
                        assert_eq!(row["vars"]["text"], shown);
                        &row["unaliased"]
                    } else {
                        row
                    };
                    assert_eq!(raw["tla"]["x"], tuple);
                }
                assert_eq!(
                    v["postcondition"]["printed"],
                    json!([format!("<<\"post\", {end}, \"{end}\">>")])
                );
            },
        );
    }
    let body = format!(
        "Init == x = {{}} /\\ y = 0\nNext == x' = DOMAIN <<y,2>> /\\ y' = y\nInv == x = {{}}\nShow == [shown |-> x, text |-> ToString(x)]\n{POST}"
    );
    compare_control(
        None,
        &body,
        "POSTCONDITION Post",
        12,
        Some((2, 2)),
        |v, a| {
            let post = &v["postcondition"];
            if a {
                assert_eq!(post["checked"][0]["outcome"], "failed");
                assert_eq!(
                    post["checked"][0]["message"],
                    "Attempted to select nonexistent field \"x\" from the record\n[shown |-> 1..2, text |-> \"1..2\"]\nline 8, col 26 to line 8, col 53 of module M"
                );
            } else {
                assert_eq!(post["printed"], json!([r#"<<"post", 1..2, "1..2">>"#]));
            }
        },
    );
}

#[test]
fn every_matched_occurrence_keeps_its_own_form() {
    let tmp = tempfile::tempdir().unwrap();
    let body = format!(
        "Init == x = 1..2 /\\ y = 0\nNext == \\/ y = 0 /\\ x' = {{1, 2}} /\\ y' = 1\n        \\/ y = 1 /\\ x' = 1..2 /\\ y' = 2\nInv == y < 2\n{SHOW}"
    );
    for alias in [false, true] {
        model(tmp.path(), &body, if alias { "ALIAS Show" } else { "" });
        if let Some(log) = oracle(tmp.path(), &[], 12) {
            assert_eq!(
                log.lines()
                    .filter_map(|l| l.strip_prefix("/\\ x = "))
                    .collect::<Vec<_>>(),
                ["1..2", "{1, 2}", "1..2"]
            );
        }
        for backend in BACKENDS {
            let out = check(tmp.path(), backend, &["--json"]);
            let v = harness::json(&out);
            assert_eq!(out.status.code(), Some(12), "{v}");
            assert_engine(&v, backend);
            assert_eq!(harness::counts(&v), (3, 3, 3));
            x_rows(&v, alias, &["1..2", "{1, 2}", "1..2"]);
        }
    }
}

#[test]
fn postconditions_see_the_same_fallback_as_the_trace() {
    let tmp = tempfile::tempdir().unwrap();
    for (expr, expected) in [
        ("<<x>>", "<<[x |-> {}, y |-> 0], [x |-> 1..2, y |-> 0]>>"),
        (r"[i \in {} |-> x]", "<<[], []>>"),
        (
            r"[n |-> 1 \div y]",
            r#"<<[x |-> {}, y |-> 0, _ALIASEvalError |-> "The second argument of \\div is 0."], [x |-> 1..2, y |-> 0, _ALIASEvalError |-> "The second argument of \\div is 0."]>>"#,
        ),
    ] {
        model(
            tmp.path(),
            &format!(
                "Init == x = {{}} /\\ y = 0\nNext == x' = DOMAIN <<y,2>> /\\ y' = y\nInv == x = {{}}\nShow == {expr}\nPost == PrintT(ToTrace(CounterExample))"
            ),
            "ALIAS Show\nPOSTCONDITION Post",
        );
        if let Some(log) = oracle(tmp.path(), &[], 12) {
            assert!(log.lines().any(|line| line == expected), "{log}");
        }
        for backend in ["interp", AUTO_COLD] {
            let out = check(tmp.path(), backend, &["--json"]);
            let v = harness::json(&out);
            assert_eq!(out.status.code(), Some(12), "{v}");
            assert_eq!(v["postcondition"]["printed"], json!([expected]));
            assert_eq!(v["trace"].as_array().unwrap().len(), 2);
        }
    }
}

#[test]
fn a_recorded_recovery_failure_ends_the_display_after_the_first_row() {
    let tmp = tempfile::tempdir().unwrap();
    model(
        tmp.path(),
        r#"Init == x = 0 /\ y = 0
Next == UNCHANGED y /\ x' \in {1,2} /\ (x'=1 \/ Assert(FALSE,"late"))
Inv == x = 0
Show == [n |-> x]"#,
        "ALIAS Show",
    );
    let out = check(tmp.path(), "interp", &["--json"]);
    let v = harness::json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["trace"].as_array().unwrap().len(), 1);
    assert_eq!(v["trace"][0]["vars"], json!({"n":0}));
    assert_eq!(v["trace"][0]["unaliased"]["vars"], json!({"x":0,"y":0}));
    let out = warpspec(&["tlc", "-tool", "M.tla"])
        .current_dir(tmp.path())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    for log in [Some(stdout(&out)), oracle(tmp.path(), &["-tool"], 12)]
        .into_iter()
        .flatten()
    {
        assert_eq!(log.matches("@!@!@STARTMSG 2217:4").count(), 1, "{log}");
        assert!(log.contains("1: <Initial predicate>\nn = 0\n"), "{log}");
        assert!(log.contains("@!@!@STARTMSG 2132:0"), "{log}");
    }
}

/// Each way to build a set keeps the form TLC gives it, in the trace and in `ToString`
#[test]
fn every_constructor_shows_tlc_form() {
    for (expr, shown) in [
        (r"(1..2) \cup {}", "{1, 2}"),
        (r"(1..2) \cup (2..3)", "{1, 2, 3}"),
        (r"(1..3) \cap (1..2)", "{1, 2}"),
        (r"(1..3) \ {3}", "{1, 2}"),
        (r"{i \in 1..2 : TRUE}", "{1, 2}"),
        (r"{i : i \in 1..2}", "{1, 2}"),
        ("IF y = 0 THEN 1..2 ELSE {1, 2}", "1..2"),
        ("CASE y = 0 -> 1..2 [] OTHER -> {1, 2}", "1..2"),
        (
            "LET s == {1, 2} IN <<s, 1..2, s>>",
            "<<{1, 2}, 1..2, {1, 2}>>",
        ),
        (r"CHOOSE s \in {1..2} : TRUE", "1..2"),
        ("UNION {1..2}", "{1, 2}"),
        ("DOMAIN Append(<<1>>, y)", "1..2"),
        (r#"DOMAIN [a |-> 1, b |-> y]"#, r#"{"a", "b"}"#),
        (r"DOMAIN [[i \in 1..2 |-> 0] EXCEPT ![1] = y]", "1..2"),
        ("DOMAIN (1 :> y @@ 2 :> 3)", "{1, 2}"),
        (r"DOMAIN [i \in 2..3 |-> y]", "2..3"),
        (
            r"[[i \in 1..2 |-> {1, 2}] EXCEPT ![1] = 1..2]",
            "<<1..2, {1, 2}>>",
        ),
        ("(y + 1)..(y + 2)", "1..2"),
        ("(0 - 1)..1", "-1..1"),
        ("<<1..0, {}, 5..3>>", "<<{}, {}, {}>>"),
    ] {
        let body = format!(
            "Init == x = {{}} /\\ y = 0\nNext == y = 0 /\\ x' = ({expr}) /\\ y' = 1\nInv == y = 0\n{SHOW}"
        );
        compare_control(
            None,
            &body,
            "CHECK_DEADLOCK FALSE",
            12,
            Some((2, 2)),
            |v, alias| {
                let rows = v["trace"].as_array().unwrap();
                assert_eq!(rows.len(), 2);
                assert_eq!(rows[1]["tla"]["x"], shown, "{expr}");
                if alias {
                    assert_eq!(rows[1]["vars"]["text"], shown, "{expr}");
                }
            },
        );
    }
}

/// TLC compares a key with each listed one, so an untyped model value leaves a function on
/// `{1, 2}` unchanged, where a tuple and a function built on `1..2` reject the key
#[test]
fn except_compares_every_listed_key() {
    let tmp = tempfile::tempdir().unwrap();
    for (f, code) in [
        (r"[i \in {1, 2} |-> 0]", 0),
        (r"[i \in (1..2) \cup {} |-> 0]", 0),
        (r"[i \in {y, 1} |-> 0]", 0),
        (r#"[i \in {"a", "b"} |-> 0]"#, 0),
        (r#"("a" :> 0 @@ "b" :> 1)"#, 0),
        ("(1 :> 0 @@ 2 :> 1)", 0),
        ("<<0, 0>>", 75),
        ("[a |-> 0]", 75),
    ] {
        model(
            tmp.path(),
            &format!(
                "CONSTANT mv\nInit == y = 0 /\\ x = {f}\nNext == x' = [x EXCEPT ![mv] = 1] /\\ y' = y\nInv == y = 0"
            ),
            "CONSTANT mv = mv",
        );
        oracle(tmp.path(), &[], code);
        for backend in ["interp", AUTO_COLD] {
            let out = check(tmp.path(), backend, &["--json"]);
            let v = harness::json(&out);
            assert_eq!(out.status.code(), Some(code), "{backend} {f}: {v}");
            if code == 0 {
                assert_eq!(harness::counts(&v), (1, 2, 1), "{backend} {f}: {v}");
            } else {
                assert_eq!(v["result"], "error", "{backend} {f}: {v}");
            }
        }
    }
}
