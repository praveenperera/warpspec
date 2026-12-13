//! TLC evaluates the constant definitions and then the ASSUMEs once, at startup, with their
//! file reads and writes. POSTCONDITION and ALIAS were evaluated by a second generator run
//! after the check's own writes, so they read what the check wrote rather than what TLC read,
//! that run skipped the ASSUMEs' writes, and `--build-only` made the writes a check makes again

use std::path::Path;

use serde_json::Value;
use tempfile::tempdir;

use crate::harness::{counts, json, warpspec};
use crate::support::{BACKENDS, arg, write_spec};

/// `warpspec check --json` of `name` in `dir`, run there as TLC runs in its working directory
fn check_in(dir: &Path, name: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let (p, c) = (
        dir.join(format!("{name}.tla")),
        dir.join(format!("{name}.cfg")),
    );
    let mut args = vec![
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = warpspec(&args)
        .current_dir(dir)
        .output()
        .expect("run warpspec");
    (out.status.code(), json(&out))
}

/// The lines of the CSV file `name` in `dir`
fn rows(dir: &Path, name: &str) -> usize {
    std::fs::read_to_string(dir.join(name))
        .expect("the CSV file")
        .lines()
        .count()
}

/// `N` reads the file before `W` appends to it, so TLC 2.19 evaluates `N = 1` and finds the
/// POSTCONDITION false (exit 10), leaving 2 rows; the second evaluation read the 2 rows and
/// passed
#[test]
fn a_postcondition_reads_the_files_as_startup_did() {
    let tla = "---- MODULE PC6 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nN == CSVRecords(\"PC6.csv\")\nW == CSVWrite(\"%1$s\", <<\"row\">>, \"PC6.csv\")\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") >= 0 /\\ N = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--compact", "16"][..]] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "PC6", tla, cfg);
            std::fs::write(dir.path().join("PC6.csv"), "row\n").unwrap();
            let (code, v) = check_in(dir.path(), "PC6", b, extra);
            assert_eq!(code, Some(10), "{b} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["kind"], "postcondition",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(v["violation"]["property"], "Post", "{b} {extra:?}: {v}");
            assert_eq!(rows(dir.path(), "PC6.csv"), 2, "{b} {extra:?}");
        }
    }
}

/// TLC 2.19 prints `n = 1`, what `N` read before `W` appended, in every state of the aliased
/// trace of `Inv`'s violation (exit 12, 3 states)
#[test]
fn an_alias_reads_the_files_as_startup_did() {
    let tla = "---- MODULE AL2 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nN == CSVRecords(\"AL2.csv\")\nW == CSVWrite(\"%1$s\", <<\"row\">>, \"AL2.csv\")\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x < 2\nAl == [x |-> x, n |-> N]\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "AL2", tla, cfg);
        std::fs::write(dir.path().join("AL2.csv"), "row\n").unwrap();
        let (code, v) = check_in(dir.path(), "AL2", b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        let got: Vec<(i64, i64)> = trace
            .iter()
            .map(|s| {
                (
                    s["vars"]["x"].as_i64().expect("x"),
                    s["vars"]["n"].as_i64().expect("n"),
                )
            })
            .collect();
        assert_eq!(got, [(0, 1), (1, 1), (2, 1)], "{b}: {v}");
        assert_eq!(rows(dir.path(), "AL2.csv"), 2, "{b}");
    }
}

/// TLC evaluates the ASSUMEs at startup, after the constant definitions, so `Post` reads the
/// row the ASSUME appended: TLC 2.19 prints "assumed" once, finds no error, 3 distinct of 3
/// generated states, depth 3, and leaves 2 rows. The second evaluation skipped the ASSUME and
/// read the file as it was before it, so `Post` was false (exit 10)
#[test]
fn a_postcondition_reads_what_an_assume_wrote() {
    let tla = "---- MODULE AW2 ----\nEXTENDS Naturals, TLC, CSV\nASSUME PrintT(\"assumed\") /\\ CSVWrite(\"%1$s\", <<\"row\">>, \"AW2.csv\")\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") >= 0 /\\ CSVRecords(\"AW2.csv\") = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--compact", "16"][..]] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "AW2", tla, cfg);
            std::fs::write(dir.path().join("AW2.csv"), "row\n").unwrap();
            let (code, v) = check_in(dir.path(), "AW2", b, extra);
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (3, 3, 3), "{b} {extra:?}: {v}");
            assert_eq!(
                v["postcondition"]["checked"][0]["outcome"], "true",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"assumed\""]),
                "{b} {extra:?}: {v}"
            );
            assert_eq!(rows(dir.path(), "AW2.csv"), 2, "{b} {extra:?}");
        }
    }
}

/// `--build-only` builds the model without the constants' prints and writes, so building and
/// then checking writes the row once, as one TLC run does; constants that need a process's
/// output to generate still run it, as the build needs it
#[test]
fn build_only_makes_no_writes_the_check_makes() {
    let tla = "---- MODULE G1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nC == PrintT(\"const\") /\\ CSVWrite(\"%1$s\", <<\"c\">>, \"G1.csv\")\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(
            dir.path(),
            "G1",
            tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let (code, v) = check_in(dir.path(), "G1", b, &["--build-only"]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert!(
            !dir.path().join("G1.csv").exists(),
            "{b}: --build-only wrote"
        );
        assert_eq!(v["prints"], Value::Array(Vec::new()), "{b}: {v}");
        let (code, v) = check_in(dir.path(), "G1", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["\"const\""]), "{b}: {v}");
        assert_eq!(rows(dir.path(), "G1.csv"), 1, "{b}");
    }
}

/// The ASSUME's command takes the time as an argument it ignores and sleeps past the second,
/// so an after-check evaluation that read the clock again missed the recorded run and started
/// the process a second time, leaving 2 rows and a false `Post` (exit 10). TLC 2.19 runs it
/// once: no error, 3 distinct of 3 generated states, depth 3, 1 row
#[test]
fn a_postcondition_replays_the_startup_process_and_clock() {
    let tla = "---- MODULE RT1 ----\nEXTENDS Naturals, TLC, CSV, IOUtils\nVARIABLE x\nASSUME IOExec(<<\"/bin/sh\", \"-c\", \"sleep 2; echo row >> RT1.csv\", ToString(JavaTime)>>).exitValue = 0\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") = 3 /\\ CSVRecords(\"RT1.csv\") = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "RT1", tla, cfg);
        std::fs::write(dir.path().join("RT1.csv"), "").unwrap();
        let (code, v) = check_in(dir.path(), "RT1", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{b}: {v}");
        assert_eq!(
            v["postcondition"]["checked"][0]["outcome"], "true",
            "{b}: {v}"
        );
        assert_eq!(rows(dir.path(), "RT1.csv"), 1, "{b}");
    }
}

/// A false ASSUME fails the build whatever the build skipped, so `--build-only` stops with
/// TLC's assumption error (exit 10) without printing or writing: it retried with the effects
/// performed whenever it had skipped any, and printed "assume" and wrote the row
#[test]
fn a_failed_build_only_makes_no_prints_or_writes() {
    let tla = "---- MODULE BF1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nASSUME PrintT(\"assume\") /\\ CSVWrite(\"%1$s\", <<\"row\">>, \"BF1.csv\") /\\ FALSE\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "BF1", tla, cfg);
        std::fs::write(dir.path().join("BF1.csv"), "").unwrap();
        let (code, v) = check_in(dir.path(), "BF1", b, &["--build-only"]);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["prints"], Value::Array(Vec::new()), "{b}: {v}");
        assert_eq!(rows(dir.path(), "BF1.csv"), 0, "{b}");
    }
}

/// An effectful startup definition that constructs a record with non-sorted fields must keep
/// its constructor field order when referenced in an ALIAS, printing the startup message once:
/// TLC prints `info = [z |-> 1, a |-> 2]` in both states of the trace (exit 12)
#[test]
fn an_alias_keeps_record_field_order_from_a_cached_startup_definition() {
    let tla = "---- MODULE AO1 ----\nEXTENDS Naturals, TLC\nVARIABLE x\nR == IF PrintT(\"startup\") THEN [z |-> 1, a |-> 2] ELSE [z |-> 3, a |-> 4]\nInit == x = 0\nNext == x' = x + 1\nInv == x = 0\nShow == [info |-> R, x |-> x]\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Show\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "AO1", tla, cfg);
        let (code, v) = check_in(dir.path(), "AO1", b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["\"startup\""]), "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{b}: {v}");
        for (i, step) in trace.iter().enumerate() {
            assert_eq!(
                step["tla"]["info"], "[z |-> 1, a |-> 2]",
                "{b} state {i}: {v}"
            );
            assert_eq!(step["tla"]["x"], i.to_string(), "{b} state {i}: {v}");
        }
    }
}

/// `Before` reads `graph.dot` once at startup before `--dump-dot graph.dot` writes the state
/// graph, while `POSTCONDITION`'s own `CSVRecords("graph.dot")` reads the live file after the
/// search finishes: TLC exits 10 (`Post` false)
#[test]
fn a_postcondition_reads_live_dump_file_after_startup_snapshot() {
    let tla = "---- MODULE DR1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nBefore == CSVRecords(\"graph.dot\")\nInit == x = 0\nNext == x < 500 /\\ x' = x + 1\nInv == x \\in 0..500\nPost == TLCGet(\"distinct\") = 501 /\\ CSVRecords(\"graph.dot\") = Before\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "DR1", tla, cfg);
        std::fs::write(dir.path().join("graph.dot"), "").unwrap();
        let (code, v) = check_in(dir.path(), "DR1", b, &["--dump-dot", "graph.dot"]);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Post", "{b}: {v}");
    }
}

/// `Started == JavaTime` is a constant-level definition that TLC evaluates once at startup
/// before `ASSUME` sleeps and writes the later timestamp, so `Post` is false (exit 10)
#[test]
fn a_startup_clock_definition_evaluates_before_assumes() {
    let tla = "---- MODULE SC1 ----\nEXTENDS Naturals, Sequences, TLC, CSV, IOUtils\nVARIABLE x\nStarted == JavaTime\nASSUME IOExec(<<\"/bin/sh\", \"-c\", \"sleep 2; date +%s > time.csv\">>).exitValue = 0\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") = 3 /\\ Started >= atoi(CSVRead(<<\"n\">>, \",\", \"time.csv\")[1].n)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "SC1", tla, cfg);
        let (code, v) = check_in(dir.path(), "SC1", b, &[]);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Post", "{b}: {v}");
    }
}

/// A record field ALIAS's shape check finds missing evaluated its operand once to look and
/// again for the value, so an Assert in a startup definition wrote the file twice. TLC 2.19
/// appends one row, so `Post` reads 1 row and is false (exit 10)
#[test]
fn a_startup_assert_writes_once() {
    let tla = "---- MODULE DoubleWrite ----\nEXTENDS Integers, TLC, CSV\nVARIABLE x\nSetup == [ok |-> Assert(CSVWrite(\"%1$s\", <<1>>, \"events.csv\"), \"unexpected\"), a |-> 0]\nInit == x = Setup.a\nNext == UNCHANGED x\nPost == TLCGet(\"distinct\") = 1 /\\ CSVRecords(\"events.csv\") # 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--no-trace"][..]] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "DoubleWrite", tla, cfg);
            let (code, v) = check_in(dir.path(), "DoubleWrite", b, extra);
            assert_eq!(code, Some(10), "{b} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["kind"], "postcondition",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(v["violation"]["property"], "Post", "{b} {extra:?}: {v}");
            assert_eq!(rows(dir.path(), "events.csv"), 1, "{b} {extra:?}");
        }
    }
}

/// The same twice-evaluated operand printed a startup PrintT twice; TLC 2.19 prints
/// "started" once and finds no error in its 1 state
#[test]
fn a_startup_assert_prints_once() {
    let tla = "---- MODULE DoublePrint ----\nEXTENDS Integers, TLC\nVARIABLE x\nSetup == [b |-> Assert(PrintT(\"started\"), \"unexpected\"), a |-> 0]\nInit == x = Setup.a\nNext == UNCHANGED x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "DoublePrint", tla, cfg);
        let (code, v) = check_in(dir.path(), "DoublePrint", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["\"started\""]), "{b}: {v}");
        assert_eq!(counts(&v).0, 1, "{b}: {v}");
    }
}

/// Java TLC generates 41 distinct states and prints each line once. The compiled search
/// runs out of integer bits at 32 and must replay the first run's observations
#[test]
fn startup_and_finalizers_publish_once_across_widening() {
    let tla = r#"---- MODULE Once ----
EXTENDS Naturals, TLC, CSV, Json, IOUtils
VARIABLE x
ASSUME PrintT("begin") /\ Print("ready", TRUE)
ASSUME CSVWrite("%1$s", <<1>>, "events.csv")
ASSUME JsonSerialize("out.json", <<1, 2>>)
ASSUME Serialize("a", "io.txt", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"CREATE", "APPEND">>]).exitValue = 0
Init == x = 0
Next == x < 40 /\ x' = x + 1
Post == TLCGet("distinct") = 41 /\ PrintT("done") /\ CSVWrite("%1$s", <<2>>, "events.csv")
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for flags in [
            &[][..],
            &["--compact", "64"],
            &["--compact", "64", "--spill", "pages", "--spill-ram", "0"],
        ] {
            if backend == "interp" && !flags.is_empty() {
                continue;
            }
            let dir = tempdir().unwrap();
            let d = dir.path();
            write_spec(d, "Once", tla, cfg);
            let (code, v) = check_in(d, "Once", backend, flags);
            assert_eq!(code, Some(0), "{backend} {flags:?}: {v}");
            assert_eq!(counts(&v), (41, 41, 41), "{v}");
            assert_eq!(
                v["prints"],
                serde_json::json!([r#""begin""#, r#""ready"  TRUE"#]),
                "{v}"
            );
            assert_eq!(
                v["postcondition"]["printed"],
                serde_json::json!([r#""done""#]),
                "{v}"
            );
            if backend != "interp" {
                assert_eq!(v["auto_widen"]["steps"][0]["to"]["int_bits"], 10, "{v}");
            }
            for (file, expected) in [
                ("events.csv", "1\n2\n"),
                ("io.txt", "a"),
                ("out.json", "[1,2]"),
            ] {
                assert_eq!(
                    std::fs::read_to_string(d.join(file)).unwrap(),
                    expected,
                    "{backend} {flags:?} {file}"
                );
            }
        }
    }
}

/// TLC evaluates the ALIAS when printing the trace and when constructing the counterexample
/// for its postcondition. A checker that cannot preserve both must refuse before either writes
#[test]
fn an_effectful_alias_cannot_publish_a_partial_trace() {
    let tla = r#"---- MODULE AliasWrite ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME PrintT("start")
Init == x = 0
Next == x' = 1
Inv == x = 0
A == [x |-> x, ok |-> CSVWrite("%1$s", <<x>>, "alias.csv")]
Post == TLCGet("distinct") > 0 /\ CSVWrite("%1$s", <<2>>, "alias.csv")
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\nPOSTCONDITION Post\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempdir().unwrap();
        let d = dir.path();
        write_spec(d, "AliasWrite", tla, cfg);
        let (code, v) = check_in(d, "AliasWrite", backend, &["--dump-dot", "graph.dot"]);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["prints"], serde_json::json!([]), "{v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("trace")),
            "{v}"
        );
        for file in ["graph.dot", "alias.csv"] {
            assert!(!d.join(file).exists(), "{backend} published {file}: {v}");
        }
    }
}

/// The compiled search overflows after startup has appended a row. The interpreter
/// inherits that write and owns the postcondition
#[test]
fn a_fallback_after_overflow_withholds_the_committed_write() {
    let dir = tempdir().unwrap();
    let d = dir.path();
    write_spec(
        d,
        "Once",
        r#"---- MODULE Once ----
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
ASSUME PrintT("begin") /\ Print("ready", TRUE)
ASSUME CSVWrite("%1$s", <<1>>, "events.csv")
ASSUME JsonSerialize("out.json", <<1, 2>>)
Init == x = 0
Next == x < 40 /\ x' = x + 1
Post == TLCGet("distinct") = 41 /\ PrintT("done") /\ CSVWrite("%1$s", <<2>>, "events.csv")
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n",
    );
    let (code, v) = check_in(d, "Once", crate::harness::AUTO_COLD, &["--no-auto-widen"]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    assert_eq!(counts(&v), (41, 41, 41));
    assert_eq!(
        v["prints"],
        serde_json::json!([r#""begin""#, r#""ready"  TRUE"#])
    );
    assert_eq!(
        v["postcondition"]["printed"],
        serde_json::json!([r#""done""#])
    );
    assert_eq!(
        std::fs::read_to_string(d.join("events.csv")).unwrap(),
        "1\n2\n"
    );
    assert_eq!(
        std::fs::read_to_string(d.join("out.json")).unwrap(),
        "[1,2]"
    );
}

/// A refused postcondition cannot publish its prefix or the search's staged graph
#[test]
fn a_refused_postcondition_discards_its_output() {
    let tla = r#"---- MODULE Refused ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME PrintT("start")
Init == x = 0
Next == x' = x
Post == TLCGet("distinct") = 1 /\ PrintT("post") /\ CSVWrite("%1$s", <<1>>, "events.csv") /\ TLCGet("unknown") = 0
====
"#;
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempdir().unwrap();
        let d = dir.path();
        write_spec(
            d,
            "Refused",
            tla,
            "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
        );
        std::fs::write(d.join("graph.dot"), "previous").unwrap();
        let (code, v) = check_in(d, "Refused", backend, &["--dump-dot", "graph.dot"]);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(
            v["postcondition"]["checked"][0]["outcome"], "refused",
            "{v}"
        );
        assert_eq!(v["prints"], serde_json::json!([]), "{v}");
        assert_eq!(v["postcondition"]["printed"], serde_json::json!([]), "{v}");
        assert!(!d.join("events.csv").exists(), "{v}");
        assert_eq!(
            std::fs::read_to_string(d.join("graph.dot")).unwrap(),
            "previous"
        );
    }
}

/// TLCSet returns TRUE after the search has ended. TLC exits successfully and
/// keeps the row written by the preceding conjunct
#[test]
fn exit_in_a_postcondition_keeps_the_preceding_write() {
    let tla = r#"---- MODULE Exit ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Post == TLCGet("distinct") = 4 /\ CSVWrite("%1$s", <<2>>, "p.csv") /\ TLCSet("exit", TRUE)
====
"#;
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempdir().unwrap();
        let d = dir.path();
        write_spec(
            d,
            "Exit",
            tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n",
        );
        let (code, v) = check_in(d, "Exit", backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (4, 4, 4));
        assert_eq!(std::fs::read_to_string(d.join("p.csv")).unwrap(), "2\n");
    }
}

/// The generator can replay its own startup stream. A speculative interpreter
/// must leave the whole check to it when a later pass needs the same draw
#[test]
fn a_startup_draw_survives_widening_postconditions_and_explanation() {
    for backend in BACKENDS {
        let dir = tempdir().unwrap();
        let d = dir.path();
        write_spec(
            d,
            "Draw",
            r#"---- MODULE Draw ----
EXTENDS Naturals, TLC
C == RandomElement({1})
VARIABLE x
Init == x = 0
Next == x < 40 /\ x' = x + C
Post == TLCGet("distinct") = 40 + C
====
"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n",
        );
        let (code, v) = check_in(d, "Draw", backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (41, 41, 41));
        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true", "{v}");

        write_spec(
            d,
            "ExplainDraw",
            r#"---- MODULE ExplainDraw ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 2147483600
C == RandomElement({30})
Next == x' = x + C
====
"#,
            "INIT Init\nNEXT Next\n",
        );
        let (code, v) = check_in(d, "ExplainDraw", backend, &["--tlc-ints"]);
        assert_eq!(code, Some(255), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "int_overflow", "{v}");
    }
}
