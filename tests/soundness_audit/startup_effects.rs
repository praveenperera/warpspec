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
/// then checking writes the row once, as one TLC run does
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

/// A build makes none of startup's writes, so what a later read finds stands for no check: the
/// build stops with no answer where the ASSUME would fail on the row it did not write, and a
/// read of a file nothing wrote still builds
#[test]
fn build_only_stops_at_a_read_of_a_write_it_did_not_make() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for (assume, want) in [
        (
            "CSVWrite(\"%1$s\", <<\"row\">>, \"BR1.csv\") /\\ CSVRecords(\"BR1.csv\") = 1",
            1,
        ),
        ("CSVRecords(\"BR1.csv\") = 0", 0),
    ] {
        let tla = format!(
            "---- MODULE BR1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nASSUME {assume}\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n"
        );
        for b in BACKENDS {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "BR1", &tla, cfg);
            std::fs::write(dir.path().join("BR1.csv"), "").unwrap();
            let (code, v) = check_in(dir.path(), "BR1", b, &["--build-only"]);
            assert_eq!(code, Some(want), "{b} {assume}: {v}");
            let result = if want == 0 { "built" } else { "stopped" };
            assert_eq!(v["result"], result, "{b} {assume}: {v}");
            assert_eq!(rows(dir.path(), "BR1.csv"), 0, "{b}");
            let (code, v) = check_in(dir.path(), "BR1", b, &[]);
            assert_eq!(code, Some(0), "{b} {assume}: {v}");
        }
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

/// A startup that settles the check settles the build, with the check's exit code and error but
/// no print or write. TLC 2.19 exits 10 for BF1, BF2, BF4, BF7 and BF8, 0 for
/// BF3 and 151 for BF5
#[test]
fn a_failed_build_only_makes_no_prints_or_writes() {
    const ROW: &str = "CSVWrite(\"%1$s\", <<\"row\">>, \"out.csv\")";
    const NO_DIR: &str = "CSVWrite(\"%1$s\", <<\"row\">>, \"missing/out.csv\")";
    let search = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let counter = "Init == x = 0\nNext == x < 2 /\\ x' = x + 1\n";
    let empty = "Init == x \\in {}\nNext == x' = x\n";
    let assume = |what: &str, spec: &str| format!("VARIABLE x\nASSUME {what}\n{spec}");
    let cases = [
        (
            "BF0",
            assume("PrintT(\"assume\") /\\ FALSE", counter),
            search,
            10,
            0,
        ),
        (
            "BF1",
            assume(&format!("PrintT(\"assume\") /\\ {ROW} /\\ FALSE"), counter),
            search,
            10,
            1,
        ),
        (
            "BF2",
            assume(&format!("{NO_DIR}\nASSUME FALSE"), counter),
            search,
            10,
            0,
        ),
        ("BF3", format!("ASSUME {ROW}\n"), "", 0, 1),
        ("BF4", format!("ASSUME {NO_DIR}\n"), "", 10, 0),
        (
            "BF5",
            format!("C == {ROW}\nVARIABLE x\nInit == FALSE\nNext == x' = x\n"),
            search,
            151,
            1,
        ),
        ("BF7", assume(NO_DIR, empty), search, 10, 0),
        (
            "BF8",
            assume(&format!("{ROW} /\\ 1 \\div 0 = 1"), counter),
            search,
            10,
            1,
        ),
    ];
    for (name, body, cfg, exit, written) in cases {
        let tla = format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC, CSV\n{body}====\n");
        for b in BACKENDS {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), name, &tla, cfg);
            let (code, built) = check_in(dir.path(), name, b, &["--build-only"]);
            assert_eq!(code, Some(exit), "{name} {b}: {built}");
            assert_eq!(
                built["prints"],
                Value::Array(Vec::new()),
                "{name} {b}: {built}"
            );
            assert!(
                !dir.path().join("out.csv").exists(),
                "{name} {b}: --build-only wrote"
            );

            let (code, checked) = check_in(dir.path(), name, b, &[]);
            assert_eq!(code, Some(exit), "{name} check {b}: {checked}");
            for field in ["result", "violation", "error"] {
                assert_eq!(built[field], checked[field], "{name} {b}: {field}");
            }
            let rows = if written == 0 {
                0
            } else {
                rows(dir.path(), "out.csv")
            };
            assert_eq!(rows, written, "{name} check {b}");
        }
    }
}

/// How a search keeps its states does not reach startup, so a false ASSUME ends a build as it
/// ends the check under every storage option, and under `--gpu`. TLC 2.19 exits 10
#[test]
fn a_false_assume_ends_a_build_under_every_option() {
    let tla = "---- MODULE BO1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nASSUME PrintT(\"assume\") /\\ CSVWrite(\"%1$s\", <<\"row\">>, \"out.csv\") /\\ FALSE\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for options in [
        &["--cpu", "--compact", "1000"][..],
        &["--cpu", "--spill", "disk", "--spill-ram", "512M"],
        &["--cpu", "--auto-ram", "512M"],
        &["--cpu", "--fp128"],
        &["--cpu", "--slots", "1024"],
        &["--cpu", "--no-dense-bitmap"],
        &["--cpu", "--checkpoint", "saved"],
        &["--cpu", "--dfid", "3"],
        &["--cpu", "--continue"],
        &["--cpu", "--tlc-ints"],
        &["--gpu"],
        &["--gpu", "--compact", "1000"],
        &["--gpu", "--slots", "1024"],
        &["--gpu", "--frontier", "1024"],
    ] {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "BO1", tla, cfg);
        let args = [&["check", "BO1.tla", "--build-only", "--json"], options].concat();
        let out = warpspec(&args).current_dir(dir.path()).output().unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(10), "{options:?}: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{options:?}: {v}");
        assert_eq!(v["prints"], Value::Array(Vec::new()), "{options:?}: {v}");
        assert!(!dir.path().join("out.csv").exists(), "{options:?} wrote");
        assert!(!dir.path().join("saved").exists(), "{options:?} saved");
    }
}

/// An empty Init reaches the compiler, so the build gives the code of a model with no state and
/// makes no write
#[test]
fn a_build_of_an_empty_init_makes_no_write() {
    let tla = "---- MODULE BF6 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nASSUME CSVWrite(\"%1$s\", <<\"row\">>, \"BF6.csv\")\nInit == x \\in {}\nNext == x' = x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "BF6", tla, cfg);
        let (code, v) = check_in(dir.path(), "BF6", b, &["--build-only"]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["result"], "built", "{b}: {v}");
        assert!(v["stats"].is_null(), "{b}: {v}");
        assert!(
            !dir.path().join("BF6.csv").exists(),
            "{b}: --build-only wrote"
        );
    }
    for b in ["interp", crate::harness::AUTO_COLD] {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "BF6", tla, cfg);
        let (code, v) = check_in(dir.path(), "BF6", b, &[]);
        assert_eq!(code, Some(0), "check {b}: {v}");
        assert_eq!(rows(dir.path(), "BF6.csv"), 1, "check {b}");
    }
}

/// The JSON write makes the directory the CSV write needs, and a build makes neither, so it
/// stops with no answer where the check finds the ASSUME false
#[test]
fn a_build_stops_at_a_directory_a_skipped_write_makes() {
    let tla = "---- MODULE BD1 ----\nEXTENDS Naturals, TLC, CSV, Json\nVARIABLE x\nASSUME JsonSerialize(\"new/a.json\", <<1>>) /\\ CSVWrite(\"%1$s\", <<\"row\">>, \"new/b.csv\") /\\ FALSE\nInit == x = 0\nNext == x' = x\n====\n";
    let cfg = "INIT Init\nNEXT Next\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "BD1", tla, cfg);
        let (code, v) = check_in(dir.path(), "BD1", b, &["--build-only"]);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "usage", "{b}: {v}");
        assert!(!dir.path().join("new").exists(), "{b}");
        let (code, v) = check_in(dir.path(), "BD1", b, &[]);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(rows(dir.path(), "new/b.csv"), 1, "{b}");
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

/// TLC sees its open dump change before Post (exit 10). Atomic publication cannot
/// expose that intermediate file, even through another spelling of the destination
#[test]
fn a_postcondition_reads_live_dump_file_after_startup_snapshot() {
    let tla = "---- MODULE DR1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nBefore == CSVRecords(\"graph.dot\")\nInit == x = 0\nNext == x < 500 /\\ x' = x + 1\nInv == x \\in 0..500\nPost == TLCGet(\"distinct\") = 501 /\\ CSVRecords(\"graph.dot\") = Before\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "DR1", tla, cfg);
        std::fs::write(dir.path().join("graph.dot"), "").unwrap();
        std::fs::create_dir(dir.path().join("sub")).unwrap();
        for flag in ["--dump-dot", "--dump-states"] {
            for target in ["graph.dot", "./graph.dot", "sub/../graph.dot"] {
                let (code, v) = check_in(dir.path(), "DR1", b, &[flag, target]);
                assert_eq!(code, Some(1), "{b}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{b}: {v}");
                assert!(
                    v["error"]["message"].as_str().unwrap().contains(flag),
                    "{b}: {v}"
                );
                assert!(v["stats"].is_null() && v["violation"].is_null(), "{b}: {v}");
                assert_eq!(std::fs::read(dir.path().join("graph.dot")).unwrap(), b"");
            }
        }
    }
}

/// TLC (2026.11.28, 1 worker) writes each initial state to its dump as it keeps it, and closes
/// the dump on an error it reports there, whichever part of the check raises it: the states
/// kept before it stand, with the one an invariant or a PROPERTY fails on. A violation there
/// leaves the dump empty
#[test]
fn an_error_in_init_dumps_the_states_kept_before_it() {
    let states = |xs: &[i64]| -> String {
        let state = |(i, x): (usize, &i64)| format!("State {}:\nx = {x}\n\n", i + 1);
        xs.iter().enumerate().map(state).collect()
    };
    let raises = r"1 \div (3 - x) >= 0";
    for (at, init, check, code, kept) in [
        (
            "VIEW",
            r"x \in 1..4",
            "VIEW V\n".to_owned(),
            75,
            &[1, 2][..],
        ),
        (
            "CONSTRAINT",
            r"x \in 1..4",
            "CONSTRAINT Raises\n".into(),
            75,
            &[1, 2],
        ),
        (
            "pruned",
            r"x \in 1..4",
            "VIEW V\nCONSTRAINT Pruned\n".into(),
            75,
            &[2],
        ),
        (
            "INVARIANT",
            r"x \in 1..4",
            "INVARIANT Raises\n".into(),
            75,
            &[1, 2, 3],
        ),
        (
            "PROPERTY",
            r"x \in 1..4",
            "PROPERTY Raises\n".into(),
            75,
            &[1, 2, 3],
        ),
        (
            "Init",
            r"\E y \in 1..3 : x = 6 \div (3 - y)",
            String::new(),
            75,
            &[3, 6],
        ),
        (
            "violation",
            r"x \in 1..4",
            "INVARIANT Small\n".into(),
            12,
            &[],
        ),
    ] {
        let dir = tempdir().unwrap();
        let d = dir.path();
        let tla = format!(
            "---- MODULE InitDump ----\nEXTENDS Naturals\nVARIABLE x\nInit == {init}\n\
             Next == x' = x\nV == 6 \\div (3 - x)\nRaises == {raises}\nPruned == x # 1\n\
             Small == x < 3\n====\n"
        );
        write_spec(
            d,
            "InitDump",
            &tla,
            &format!("INIT Init\nNEXT Next\n{check}"),
        );
        for backend in BACKENDS.iter().copied().chain(["interp"]) {
            let (exit, v) = check_in(d, "InitDump", backend, &["--dump-states", "states.dump"]);
            assert_eq!(exit, Some(code), "{at} on {backend}: {v}");
            let dump = std::fs::read_to_string(d.join("states.dump")).unwrap();
            assert_eq!(dump, states(kept), "{at} on {backend}");
            let (exit, v) = check_in(d, "InitDump", backend, &["--dump-dot", "graph.dot"]);
            assert_eq!(exit, Some(code), "{at} on {backend}: {v}");
            let graph = std::fs::read_to_string(d.join("graph.dot")).unwrap();
            let shown: Vec<_> = graph
                .lines()
                .filter_map(|l| l.split_once("[label=\"x = ")?.1.split_once('"'))
                .map(|(x, _)| x.parse::<i64>().unwrap())
                .collect();
            assert_eq!(shown, kept, "{at} on {backend}: {graph}");
        }
    }
}

/// A symlink still names the staged destination, but a neighboring input
/// remains readable and the completed dump replaces the old file
#[cfg(unix)]
#[test]
fn dump_reads_resolve_aliases_without_blocking_neighbors() {
    let tla = r#"---- MODULE AliasRead ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME CSVRecords("input") = 1
Init == x = 0
Next == x' = x
===="#;
    for flag in ["--dump-dot", "--dump-states"] {
        let dir = tempdir().unwrap();
        let d = dir.path();
        write_spec(d, "AliasRead", tla, "INIT Init NEXT Next");
        std::fs::write(d.join("graph.dot"), "old\n").unwrap();
        std::os::unix::fs::symlink("graph.dot", d.join("input")).unwrap();
        let (code, v) = check_in(d, "AliasRead", "interp", &[flag, "graph.dot"]);
        assert_eq!(code, Some(1), "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert_eq!(std::fs::read(d.join("graph.dot")).unwrap(), b"old\n");
        std::fs::remove_file(d.join("input")).unwrap();
        std::fs::write(d.join("input"), "one\n").unwrap();
        let (code, v) = check_in(d, "AliasRead", "interp", &[flag, "graph.dot"]);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(counts(&v), (1, 2, 1), "{v}");
        let dump = std::fs::read_to_string(d.join("graph.dot")).unwrap();
        assert!(dump.contains("x = 0"), "{dump}");
        assert_eq!(std::fs::read(d.join("input")).unwrap(), b"one\n");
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

/// TLC appends one row and passes with 132 generated, 66 distinct, depth 1. The process
/// forces pending writes to disk before ToString makes the generator retry with an enum
#[cfg(unix)]
#[test]
fn nullable_retry_keeps_the_first_write() {
    if !Path::new("/usr/bin/true").is_file() {
        return;
    }
    let append = r#"ASSUME CSVWrite("%s", <<1>>, "out.csv")"#;
    let run = r#"ASSUME IOExec(<<"/usr/bin/true">>).exitValue = 0"#;
    let read = r#"ASSUME CSVRecords("out.csv") = 1"#;
    let show = r#"ToString(x) # """#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT NULL = NULL\nINVARIANT Inv\n";
    for (startup, inv) in [
        ([append, run, ""], show),
        ([append, run, read], show),
        ([run, append, read], show),
        ([append, run, read], r"x = NULL \/ x.f <= 64"),
    ] {
        let tla = format!(
            r"---- MODULE Retry ----
EXTENDS Naturals, TLC, CSV, IOUtils
CONSTANT NULL
VARIABLE x
{}
Init == x \in {{NULL}} \cup [f : 0..64]
Next == UNCHANGED x
Inv == {inv}
====
",
            startup.join("\n")
        );
        for backend in crate::gen_error_class::EVERY_BACKEND {
            let dir = tempdir().unwrap();
            let (p, c) = write_spec(dir.path(), "Retry", &tla, cfg);
            let csv = dir.path().join("out.csv");
            if backend == "jit" && startup == [append, run, read] && inv == show {
                let probe = crate::harness::gen_cmd()
                    .current_dir(dir.path())
                    .args(["--no-effects", arg(&p), arg(&c), "probe.rs"])
                    .output()
                    .unwrap();
                assert!(!probe.status.success());
                assert!(String::from_utf8_lossy(&probe.stderr).contains("--no-effects"));
                assert!(!csv.exists());
            }
            let (code, v) = check_in(dir.path(), "Retry", backend, &[]);
            let at = format!("{tla} on {backend}: {v}");
            assert_eq!(std::fs::read(csv).unwrap(), b"1\n", "{at}");
            if crate::gen_error_class::forced(backend) && inv == show {
                crate::gen_error_class::Decline::ToString.assert(&at, code, &v);
                continue;
            }
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(counts(&v), (66, 132, 1), "{at}");
            assert!(v["trace"].is_null(), "{at}");
            assert_eq!(v["prints"], serde_json::json!([]), "{at}");
        }
    }
}

/// A spec defining `Prep`, which starts a process that appends a line to `log.txt` and gives
/// the count of lines, with `init` as its initial predicate
fn process_spec(init: &str) -> String {
    format!(
        "---- MODULE P ----\nEXTENDS Naturals, TLC, IOUtils\nCONSTANT C\nVARIABLE x\nPrep == IOExec(<<\"/bin/sh\", \"-c\", \"echo r >> log.txt; wc -l < log.txt\">>).stdout\nInit == {init}\nNext == x' = x\n====\n"
    )
}

/// TLC implements `IOExec` with `minLevel = 1`, so it never computes `Prep` at startup: an
/// unused one starts no process (exit 0, 1 distinct, 2 generated, no `log.txt`). The cfg's
/// `C <- Prep` starts it once for the substitution and again at each use of `C`, printing
/// `"2\n"`, or once when the spec never reads `C`. Every backend refuses the substitution
/// before it starts a process (TLC 2026.11.28)
#[test]
fn a_process_definition_runs_only_where_tlc_runs_it() {
    let unused = "INIT Init\nNEXT Next\nCONSTANT C = 1\nCHECK_DEADLOCK FALSE\n";
    let substituted = "INIT Init\nNEXT Next\nCONSTANT C <- Prep\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "P", &process_spec("x = 0"), unused);
        let (code, v) = check_in(dir.path(), "P", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
        assert!(!dir.path().join("log.txt").exists(), "{b}: {v}");

        for init in ["x = 0 /\\ PrintT(C)", "x = 0"] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "P", &process_spec(init), substituted);
            let (code, v) = check_in(dir.path(), "P", b, &[]);
            assert_eq!(code, Some(1), "{b} {init}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{b} {init}: {v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{b} {init}: {v}");
            assert!(v["stats"].is_null(), "{b} {init}: {v}");
            assert!(!dir.path().join("log.txt").exists(), "{b} {init}: {v}");
        }
    }
}

/// Startup and the postcondition each publish once as the search reaches 41 states
#[test]
fn startup_and_finalizers_publish_once() {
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
                serde_json::json!([r#""begin""#, r#""ready"  TRUE"#, r#""done""#]),
                "{v}"
            );
            assert_eq!(
                v["postcondition"]["printed"],
                serde_json::json!([r#""done""#]),
                "{v}"
            );
            assert!(v["trace"].is_null(), "{v}");
            assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true", "{v}");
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

/// TLC evaluates the ALIAS for each node of a DOT graph, when printing the trace and when
/// constructing the counterexample for its postcondition. A checker that cannot preserve all
/// three must refuse before any of them writes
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
        assert_eq!(v["prints"], serde_json::json!([r#""start""#]), "{v}");
        // the compiler declines the ALIAS, and the interpreter stops before its search
        let kind = match backend {
            "jit" | "rustc" => "generation",
            _ => "runner",
        };
        assert_eq!(v["error"]["kind"], kind, "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        assert!(v["trace"].is_null(), "{v}");
        assert!(v["postcondition"].is_null(), "{backend}: {v}");
        for file in ["graph.dot", "alias.csv"] {
            assert!(!d.join(file).exists(), "{backend} published {file}: {v}");
        }
    }
}

/// The compiled search overflows after startup has appended a row. The interpreter
/// inherits that write and owns the postcondition, whose print and write the fallback's
/// report and output keep. A guard after the step leaves `x` no proven bound: TLC 2026.11.28 (`-workers 1`) prints `"done"` after its search and
/// before its verdict, exits 0 with 41 distinct states, and leaves `events.csv` with both rows
#[test]
fn a_fallback_after_overflow_withholds_the_committed_write() {
    let spec = r#"---- MODULE Once ----
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
ASSUME PrintT("begin") /\ Print("ready", TRUE)
ASSUME CSVWrite("%1$s", <<1>>, "events.csv")
ASSUME JsonSerialize("out.json", <<1, 2>>)
Init == x = 0
Next == x' = x + 1 /\ x < 40
Post == TLCGet("distinct") = 41 /\ PrintT("done") /\ CSVWrite("%1$s", <<2>>, "events.csv")
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    let files = |d: &Path| {
        assert_eq!(
            std::fs::read_to_string(d.join("events.csv")).unwrap(),
            "1\n2\n"
        );
        assert_eq!(
            std::fs::read_to_string(d.join("out.json")).unwrap(),
            "[1,2]"
        );
    };
    let dir = tempdir().unwrap();
    let d = dir.path();
    write_spec(d, "Once", spec, cfg);
    let (code, v) = check_in(d, "Once", crate::harness::AUTO_COLD, &["--no-auto-widen"]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    assert_eq!(counts(&v), (41, 41, 41));
    assert_eq!(
        v["prints"],
        serde_json::json!([r#""begin""#, r#""ready"  TRUE"#, r#""done""#])
    );
    assert_eq!(
        v["postcondition"]["printed"],
        serde_json::json!([r#""done""#]),
        "{v}"
    );
    files(d);

    let dir = tempdir().unwrap();
    let d = dir.path();
    write_spec(d, "Once", spec, cfg);
    let (tla, cfg) = (d.join("Once.tla"), d.join("Once.cfg"));
    let out = warpspec(&[
        "check",
        arg(&tla),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        crate::harness::AUTO_COLD,
        "--no-auto-widen",
    ])
    .current_dir(d)
    .output()
    .expect("run warpspec");
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{text}");
    let lines: Vec<&str> = text.lines().collect();
    let at = |line: &str| lines.iter().position(|l| *l == line);
    let done = at(r#""done""#).expect(&text);
    let verdict = at("No error has been found.").expect(&text);
    assert!(done < verdict, "{text}");
    assert!(
        text.contains("41 states generated, 41 distinct states found, 0 states left on queue."),
        "{text}"
    );
    files(d);
}

/// A refused Post keeps its diagnostic lines but cannot publish its writes or the
/// staged graph. A failed Post is a result and publishes both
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
        for conflict in [true, false] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            let spec = if conflict {
                tla.replace(r#"TLCGet("unknown") = 0"#, r#"CSVRecords("graph.dot") = 0"#)
            } else {
                tla.to_owned()
            };
            write_spec(
                d,
                "Refused",
                &spec,
                "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
            );
            let graph = d.join("graph.dot");
            std::fs::write(&graph, "previous").unwrap();
            let (code, v) = check_in(d, "Refused", backend, &["--dump-dot", "graph.dot"]);
            assert_eq!(
                v["postcondition"]["printed"],
                serde_json::json!([r#""post""#]),
                "{v}"
            );
            let outcome = &v["postcondition"]["checked"][0]["outcome"];
            if conflict {
                assert_eq!(code, Some(1), "{backend}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert_eq!(outcome, "refused", "{v}");
                assert_eq!(v["prints"], serde_json::json!([r#""start""#]), "{v}");
                assert!(!d.join("events.csv").exists(), "{v}");
                assert_eq!(std::fs::read_to_string(graph).unwrap(), "previous");
            } else {
                assert_eq!(code, Some(10), "{backend}: {v}");
                assert_eq!(outcome, "failed", "{v}");
                assert_eq!(counts(&v), (1, 2, 1), "{v}");
                assert_eq!(
                    v["prints"],
                    serde_json::json!([r#""start""#, r#""post""#]),
                    "{v}"
                );
                assert_eq!(std::fs::read(d.join("events.csv")).unwrap(), b"1\n");
                assert!(std::fs::read_to_string(graph).unwrap().contains("x = 0"));
            }
        }
    }
}

#[test]
fn an_unreached_search_write_does_not_block_postcondition_replay() {
    let tla = r#"---- MODULE GuardedWrite ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3 /\ (x = 99 => CSVWrite("%1$s", <<x>>, "unused.csv"))
Post == TLCGet("distinct") = 3
====
"#;
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";
    for backend in ["interp", crate::harness::AUTO_COLD] {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "GuardedWrite", tla, cfg);
        let (code, v) = check_in(dir.path(), "GuardedWrite", backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (3, 4, 3));
        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true", "{v}");
        assert!(!dir.path().join("unused.csv").exists(), "{v}");
    }
}

#[test]
fn exit_after_the_last_state_returns_true() {
    let tla = r#"---- MODULE ExitOnly ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Post == TLCGet("distinct") = 4 /\ TLCSet("exit", TRUE)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "ExitOnly", tla, cfg);
        let (code, v) = check_in(dir.path(), "ExitOnly", backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (4, 4, 4));
        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true", "{v}");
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

/// A replay must see the draw the selected search used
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

/// TLC reuses C in Post and reads all three ordered writes there
#[test]
fn recorded_draw_and_state_writes_reach_post_once() {
    let spec = r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
C == RandomElement({1})
Log(i) == CSVWrite("%s", <<i>>, "log.csv") /\ JsonSerialize("last.json", <<i>>)
Init == x = 0 /\ Log(x)
Next == x < 2 /\ x' = x + C /\ Log(x')
Post == TLCGet("distinct") = 2 + C /\ CSVRecords("log.csv") = 3
====
"#;
    for backend in [crate::harness::AUTO_COLD, "interp"] {
        for fail in [false, true] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            let body = if fail {
                spec.replace("CSVRecords(\"log.csv\") = 3", "TLCGet(\"unknown\") = 0")
            } else {
                spec.to_string()
            };
            write_spec(
                d,
                "Main",
                &body,
                "INIT Init NEXT Next CHECK_DEADLOCK FALSE POSTCONDITION Post",
            );
            let (code, v) = check_in(d, "Main", backend, &[]);
            assert_eq!(code, Some(if fail { 10 } else { 0 }), "{backend}: {v}");
            assert_eq!(counts(&v), (3, 3, 3), "{backend}: {v}");
            assert_eq!(
                v["postcondition"]["checked"][0]["outcome"],
                if fail { "failed" } else { "true" },
                "{v}"
            );
            assert_eq!(std::fs::read(d.join("log.csv")).unwrap(), b"0\n1\n2\n");
            assert_eq!(std::fs::read(d.join("last.json")).unwrap(), b"[2]");
        }
    }
}

#[test]
fn alias_files_require_a_published_trace() {
    let spec = r#"---- MODULE TraceFile ----
EXTENDS Naturals, TLC, IOUtils, Sequences
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 1
Show == [x |-> x, ok |-> Serialize(ToString(x), "frame" \o ToString(x), [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"CREATE", "TRUNCATE_EXISTING", "WRITE">>]).exitValue]
Post == TLCGet("distinct") = 2 /\ TLCGet("unknown") = 0
====
"#;
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (failed_post, append) in [(false, false), (true, false), (false, true)] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            let post = if failed_post {
                "POSTCONDITION Post"
            } else {
                ""
            };
            write_spec(
                d,
                "TraceFile",
                &if append {
                    spec.replace("\"TRUNCATE_EXISTING\", \"WRITE\"", "\"APPEND\"")
                } else {
                    spec.to_owned()
                },
                &format!("INIT Init NEXT Next INVARIANT Inv ALIAS Show {post}"),
            );
            let (code, v) = check_in(d, "TraceFile", backend, &[]);
            // TLC appends in both of its passes over the counterexample, which the interpreter
            // finalizer reproduces across every backend
            let twice = append;
            if failed_post {
                assert_eq!(v["postcondition"]["checked"][0]["outcome"], "failed", "{v}");
            }
            assert_eq!(counts(&v), (2, 2, 2), "{v}");
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{v}");
            assert_eq!(code, Some(12), "{backend}: {v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 2);
            for x in 0..2 {
                assert_eq!(
                    v["trace"][x]["vars"],
                    serde_json::json!({"x":x,"ok":0}),
                    "{v}"
                );
                let once = x.to_string();
                let written = if twice { once.repeat(2) } else { once };
                assert_eq!(
                    std::fs::read(d.join(format!("frame{x}"))).unwrap(),
                    written.as_bytes(),
                    "{backend}: {v}"
                );
            }
        }
    }
}

/// A one-state budget discards tier 0 after Init. Only the selected search may publish
#[test]
fn promotion_and_fallback_publish_only_the_selected_rows() {
    for (init, next, post, outcome, rows) in [
        ("", "", " /\\ Log(2)", "promoted", "2\n"),
        (" /\\ Log(x)", " /\\ Log(x')", "", "fallback", "0\n1\n2\n"),
    ] {
        let dir = tempdir().unwrap();
        let d = dir.path();
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
Log(i) == CSVWrite("%s", <<i>>, "log.csv") /\ JsonSerialize("last.json", <<i>>)
Init == x = 0{init}
Next == x < 2 /\ x' = x + 1{next}
Post == TLCGet("distinct") = 3{post}
====
"#
        );
        write_spec(
            d,
            "Main",
            &spec,
            "INIT Init NEXT Next CHECK_DEADLOCK FALSE POSTCONDITION Post",
        );
        let out = warpspec(&[
            "check",
            "Main.tla",
            "--cpu",
            "--cpu-backend",
            crate::harness::AUTO_COLD,
            "--json",
        ])
        .current_dir(d)
        .env("WARPSPEC_TIER0_MAX_STATES", "1")
        .env("WARPSPEC_TIER0_RACE", "0")
        .output()
        .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["tier0"]["outcome"], outcome, "{v}");
        assert_eq!(counts(&v), (3, 3, 3));
        assert_eq!(std::fs::read(d.join("log.csv")).unwrap(), rows.as_bytes());
        assert_eq!(std::fs::read(d.join("last.json")).unwrap(), b"[2]");
    }
}

#[cfg(unix)]
#[test]
fn a_postcondition_process_cannot_overtake_a_write() {
    for backend in
        crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        for pending in [false, true] {
            let dir = tempdir().unwrap();
            let first = if pending {
                r#"CSVWrite("%s", <<1>>, "prior.csv")"#
            } else {
                "TRUE"
            };
            let tla = format!(
                r#"---- MODULE Main ----
EXTENDS Naturals, IOUtils, TLC, CSV
VARIABLE x
Init == x = 0
Next == x' = x
Post == TLCGet("distinct") = 1 /\ {first} /\ IOExec(<<"/bin/sh", "-c", "echo ran >> marker">>).exitValue = 0
====
"#
            );
            write_spec(
                dir.path(),
                "Main",
                &tla,
                "INIT Init NEXT Next POSTCONDITION Post",
            );
            let (code, v) = check_in(dir.path(), "Main", backend, &[]);
            let marker = dir.path().join("marker");
            assert!(!dir.path().join("prior.csv").exists());
            assert!(v["trace"].is_null(), "{v}");
            if pending {
                assert_eq!(code, Some(1), "{backend}: {v}");
                assert_eq!(v["result"], "stopped");
                assert!(v["stats"].is_null());
                assert!(!marker.exists());
            } else {
                assert_eq!(code, Some(0), "{backend}: {v}");
                assert_eq!(counts(&v), (1, 2, 1));
                assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true");
                assert_eq!(std::fs::read(marker).unwrap(), b"ran\n");
            }
        }
    }
}

/// TLC cannot read a write-only file after truncation, or count a directory as an empty CSV
#[cfg(unix)]
#[test]
fn pending_writes_preserve_file_access_and_create_parent_directories() {
    use std::fs::{self, Permissions};
    use std::os::unix::fs::PermissionsExt;

    use crate::harness::AUTO_COLD;

    for (path, read, invariant, in_post) in [
        (
            "state.json",
            r#"JsonDeserialize("state.json") = <<x>>"#,
            true,
            false,
        ),
        (
            "state.json",
            r#"JsonDeserialize("state.json") = <<0>>"#,
            false,
            false,
        ),
        (
            "state.json",
            r#"JsonDeserialize("state.json") = <<0>>"#,
            false,
            true,
        ),
        ("sub/a.json", r#"CSVRecords("sub") = 0"#, false, false),
        ("sub/a.json", r#"CSVRecords("sub") = 0"#, false, true),
    ] {
        let write = if in_post {
            format!(r#" /\ JsonSerialize("{path}", <<0>>)"#)
        } else {
            format!(r#" /\ JsonSerialize("{path}", <<x>>)"#)
        };
        let init = if in_post { "" } else { &write };
        let post = if in_post { &write } else { "" };
        let (property, cfg) = if invariant {
            (format!("Inv == {read}"), "INVARIANT Inv")
        } else {
            (
                format!(r#"Post == TLCGet("distinct") = 1{post} /\ {read}"#),
                "POSTCONDITION Post",
            )
        };
        let tla = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, TLC, CSV, Json\nVARIABLE x\nInit == x = 0{init}\nNext == x' = x\n{property}\n====\n"
        );
        for (backend, extra) in crate::harness::active_rows(
            [
                (AUTO_COLD, &[][..]),
                ("interp", &[]),
                ("jit", &[]),
                ("jit", &["--compact", "64"]),
                ("rustc", &[]),
            ],
            |row| row.0,
        ) {
            let dir = tempdir().unwrap();
            let file = dir.path().join(path);
            let restricted = path == "state.json";
            if restricted {
                fs::write(&file, "[9]").unwrap();
                fs::set_permissions(&file, Permissions::from_mode(0o200)).unwrap();
                // privileged users can read a write-only file
                if fs::read(&file).is_ok() {
                    continue;
                }
            }
            write_spec(
                dir.path(),
                "Main",
                &tla,
                &format!("INIT Init\nNEXT Next\n{cfg}\n"),
            );
            let (code, v) = check_in(dir.path(), "Main", backend, extra);
            // a trace can repeat the write, and compiled searches cannot order Init writes
            let stopped = invariant || (!in_post && matches!(backend, "jit" | "rustc"));
            assert!(v["trace"].is_null(), "{v}");
            if restricted {
                assert_eq!(
                    fs::metadata(&file).unwrap().permissions().mode() & 0o777,
                    0o200
                );
                fs::set_permissions(&file, Permissions::from_mode(0o600)).unwrap();
            }
            if stopped {
                assert_eq!(code, Some(1), "{backend} {extra:?}: {v}");
                assert_eq!(v["result"], "stopped");
                let kind = if backend == "interp" {
                    "runner"
                } else {
                    "generation"
                };
                assert_eq!(v["error"]["kind"], kind, "{v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert!(v["stats"].is_null() && v["violation"].is_null());
                if restricted {
                    assert_eq!(fs::read_to_string(file).unwrap(), "[9]");
                } else {
                    assert!(!dir.path().join("sub").exists());
                }
            } else {
                assert_eq!(code, Some(10), "{backend} {extra:?}: {v}");
                assert_eq!(counts(&v), (1, 2, 1));
                assert_eq!(v["stats"]["queue"], 0);
                assert_eq!(v["violation"]["kind"], "postcondition");
                assert_eq!(v["violation"]["property"], "Post");
                assert_eq!(v["postcondition"]["checked"][0]["outcome"], "failed");
                assert_eq!(fs::read_to_string(file).unwrap(), "[0]");
            }
        }
    }
}

/// TLC truncates the original inode, so both names read [1] before the check ends
#[cfg(unix)]
#[test]
fn a_hard_link_sees_an_init_write_in_invariants_and_postconditions() {
    use crate::harness::AUTO_COLD;
    use std::fs;

    for (property, cfg, exit) in [
        (
            r#"Inv == JsonDeserialize("link.json") = <<x - 1>>"#,
            "INVARIANT Inv",
            1,
        ),
        (
            r#"Inv == JsonDeserialize("link.json") = <<x>>"#,
            "INVARIANT Inv",
            0,
        ),
        (
            r#"Post == TLCGet("distinct") = 1 /\ JsonDeserialize("link.json") = <<0>>"#,
            "POSTCONDITION Post",
            10,
        ),
    ] {
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC, Json
VARIABLE x
Init == x = 1 /\ JsonSerialize("state.json", <<x>>)
Next == x' = x
{property}
====
"#
        );
        for backend in [AUTO_COLD, "interp"] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            fs::write(d.join("state.json"), "[0]").unwrap();
            fs::hard_link(d.join("state.json"), d.join("link.json")).unwrap();
            write_spec(d, "Main", &spec, &format!("INIT Init NEXT Next {cfg}"));
            let (code, v) = check_in(d, "Main", backend, &[]);
            assert_eq!(code, Some(exit), "{backend}: {v}");
            assert!(v["trace"].is_null());
            if exit == 1 {
                // TLC exits 12, but recovering the trace could repeat the write
                assert_eq!(v["result"], "stopped");
                assert!(v["stats"].is_null() && v["violation"].is_null());
            } else {
                assert_eq!(counts(&v), (1, 2, 1));
                if exit == 10 {
                    assert_eq!(v["violation"]["kind"], "postcondition");
                    assert_eq!(v["violation"]["property"], "Post");
                }
            }
            for name in ["state.json", "link.json"] {
                assert_eq!(
                    fs::read_to_string(d.join(name)).unwrap(),
                    if exit == 1 { "[0]" } else { "[1]" }
                );
            }
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn postconditions_read_case_aliases_of_new_and_existing_files() {
    use std::fs;
    let spec = r#"---- MODULE Main ----
EXTENDS Naturals, TLC, Json
VARIABLE x
Init == x = 1
Next == x' = x
Post == TLCGet("distinct") = 1 /\ JsonSerialize("Out.json", <<1>>) /\ JsonDeserialize("out.json") = <<1>>
====
"#;
    for existing in [false, true] {
        let dir = tempdir().unwrap();
        let d = dir.path();
        fs::write(d.join("Probe"), "").unwrap();
        if !d.join("probe").exists() {
            return;
        }
        if existing {
            fs::write(d.join("Out.json"), "[0]").unwrap();
        }
        write_spec(d, "Main", spec, "INIT Init NEXT Next POSTCONDITION Post");
        let (code, v) = check_in(d, "Main", "interp", &[]);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(counts(&v), (1, 2, 1));
        assert!(v["trace"].is_null());
        assert_eq!(fs::read_to_string(d.join("out.json")).unwrap(), "[1]");
    }
}

#[cfg(unix)]
mod pending_files {
    use super::*;
    use crate::harness::AUTO_COLD;
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};

    fn run(d: &Path, body: &str, cfg: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
        let spec = format!(
            "---- MODULE Main ----\nEXTENDS Naturals, TLC, Json, CSV, IOUtils, Sequences\nVARIABLE x\n{body}\n====\n"
        );
        write_spec(d, "Main", &spec, &format!("INIT Init NEXT Next {cfg}"));
        check_in(d, "Main", backend, extra)
    }

    fn stopped(code: Option<i32>, v: &Value) {
        assert_eq!(code, Some(1), "{v}");
        assert_eq!(v["result"], "stopped");
        assert!(v["trace"].is_null() && v["stats"].is_null() && v["violation"].is_null());
    }

    #[test]
    fn dangling_links_read_writes_from_startup_and_search() {
        let write = r#"CSVWrite("%s", <<1>>, "state.csv")"#;
        let read = r#"CSVRecords("link.csv") = 0"#;
        for backend in [AUTO_COLD, "interp", "jit"] {
            for (body, cfg) in [
                (format!("ASSUME {write} /\\ {read}\nInit == x = 1"), ""),
                (
                    format!("Init == x = 1 /\\ {write}\nInv == x = 1 /\\ {read}"),
                    "INVARIANT Inv",
                ),
                (
                    format!(
                        "Init == x = 1 /\\ {write}\nPost == TLCGet(\"distinct\") = 1 /\\ {read}"
                    ),
                    "POSTCONDITION Post",
                ),
            ] {
                let dir = tempdir().unwrap();
                let d = dir.path();
                symlink("state.csv", d.join("link.csv")).unwrap();
                let (code, v) = run(d, &format!("{body}\nNext == x' = x"), cfg, backend, &[]);
                match cfg {
                    "" => {
                        assert_eq!(code, Some(10), "{v}");
                        assert_eq!(v["error"]["kind"], "assumption");
                        assert_eq!(rows(d, "link.csv"), 1);
                    }
                    "POSTCONDITION Post" if backend != "jit" => {
                        assert_eq!(code, Some(10), "{v}");
                        assert_eq!(counts(&v), (1, 2, 1));
                        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "false");
                        assert_eq!(rows(d, "link.csv"), 1);
                    }
                    _ => {
                        stopped(code, &v);
                        assert!(!d.join("state.csv").exists());
                    }
                }
            }
        }
    }

    #[test]
    fn postconditions_follow_dangling_file_and_directory_links() {
        for (effect, exit, outcome) in [
            (
                r#"CSVWrite("%s", <<1>>, "state") /\ CSVRecords("link") = 0"#,
                10,
                "false",
            ),
            (
                r#"JsonSerialize("state/a.json", <<1>>) /\ CSVRecords("link") = 0"#,
                10,
                "failed",
            ),
            (
                r#"JsonSerialize("link", <<1>>) /\ JsonDeserialize("state") = <<1>>"#,
                0,
                "true",
            ),
            (
                r#"JsonSerialize("state", <<1>>) /\ JsonDeserialize("link") = <<1>>"#,
                0,
                "true",
            ),
        ] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            symlink("state", d.join("link")).unwrap();
            let body = format!(
                "Init == x = 1\nNext == x' = x\nPost == TLCGet(\"distinct\") = 1 /\\ {effect}"
            );
            let (code, v) = run(d, &body, "POSTCONDITION Post", "interp", &[]);
            assert_eq!(code, Some(exit), "{v}");
            assert_eq!(counts(&v), (1, 2, 1));
            assert_eq!(v["postcondition"]["checked"][0]["outcome"], outcome);
            assert!(v["trace"].is_null());
            assert!(d.join("link").is_symlink());
            if exit == 0 {
                assert_eq!(fs::read(d.join("state")).unwrap(), b"[1]");
            }
        }
    }

    #[test]
    fn alias_reads_the_pending_frame_and_publishes_only_a_valid_batch() {
        let body = r#"Init == x = 0
Next == x' = x + 1
Inv == x < 1
Show == [x |-> x, ok |-> Serialize(ToString(x), "frame" \o ToString(x), [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"CREATE", "TRUNCATE_EXISTING", "WRITE">>]).exitValue = 0 /\ CSVRecords("link0") = 1]
Post == TLCGet("level") >= 0 /\ JsonSerialize("frame0/sub", <<2>>)"#;
        for conflict in [false, true] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            symlink("frame0", d.join("link0")).unwrap();
            let post = if conflict { "POSTCONDITION Post" } else { "" };
            let (code, v) = run(
                d,
                body,
                &format!("INVARIANT Inv ALIAS Show {post}"),
                "interp",
                &[],
            );
            if conflict {
                stopped(code, &v);
                assert_eq!(v["error"]["kind"], "runner", "{v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert!(!d.join("frame0").exists() && !d.join("frame1").exists());
            } else {
                assert_eq!(code, Some(12), "{v}");
                assert_eq!(v["violation"]["property"], "Inv");
                assert_eq!(v["trace"].as_array().unwrap().len(), 2);
                for x in 0..2 {
                    assert_eq!(v["trace"][x]["vars"], serde_json::json!({"x":x,"ok":true}));
                    assert_eq!(
                        fs::read_to_string(d.join(format!("frame{x}"))).unwrap(),
                        x.to_string()
                    );
                }
            }
        }
    }

    #[test]
    fn a_process_cannot_run_before_the_state_dump_is_visible() {
        for (flag, name) in [
            ("--dump-dot", "graph.dot"),
            ("--dump-states", "states.dump"),
        ] {
            for test in ["! -e", "-s"] {
                let dir = tempdir().unwrap();
                let d = dir.path();
                let body = format!(
                    r#"Init == x = 1
Next == x' = x
Post == TLCGet("distinct") = 1 /\ IOExec(<<"/bin/sh", "-c", "echo ran > marker; test {test} {name}">>).exitValue = 0"#
                );
                let (code, v) = run(d, &body, "POSTCONDITION Post", AUTO_COLD, &[flag, name]);
                stopped(code, &v);
                assert!(!d.join("marker").exists() && !d.join(name).exists());
            }
        }
    }

    #[test]
    fn writing_over_a_pending_directory_is_a_postcondition_failure() {
        let dir = tempdir().unwrap();
        let d = dir.path();
        let body = r#"Init == x = 1 /\ JsonSerialize("foo/child", <<x>>)
Next == x' = x
Post == TLCGet("distinct") = 1 /\ JsonSerialize("foo", <<2>>)"#;
        let (code, v) = run(d, body, "POSTCONDITION Post", "interp", &[]);
        assert_eq!(code, Some(10), "{v}");
        assert_eq!(counts(&v), (1, 2, 1));
        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "failed");
        // TLC 2026.11.28 (`-workers 1`) made foo when Init wrote foo/child, so Java finds
        // the directory there
        let json = "public static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.serialize(tlc2.value.impl.StringValue,tlc2.value.impl.Value) throws java.io.IOException";
        assert_eq!(
            v["postcondition"]["checked"][0]["message"],
            java_error(json, "foo (Is a directory)"),
            "{v}"
        );
        assert_eq!(fs::read(d.join("foo/child")).unwrap(), b"[1]");
    }

    /// The Java method TLC names when the CommunityModules writer `method` raises
    fn java_error(method: &str, detail: &str) -> String {
        format!(
            "Attempted to apply the operator overridden by the Java method\n{method},\nbut it produced the following error:\n{detail}"
        )
    }

    /// A writer whose Java cannot open its file fails the POSTCONDITION with Java's error, as
    /// TLC's does: over a directory, and, for the writers that make no directories (the CSV
    /// writers and IOSerialize), in a missing one. TLC 2026.11.28 with
    /// CommunityModules-deps.jar (`tlc2.TLC -workers 1 -noTE Main`, `adir` a directory)
    /// exits 10 with 2 generated and 1 distinct, and writes nothing
    #[test]
    fn a_writer_that_cannot_open_its_file_fails_its_postcondition() {
        const STRING: &str = "tlc2.value.impl.StringValue";
        const VALUE: &str = "tlc2.value.impl.Value";
        let json = format!(
            "public static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.serialize({STRING},{VALUE}) throws java.io.IOException"
        );
        let nd = format!(
            "public static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.ndSerialize({STRING},{VALUE}) throws java.io.IOException"
        );
        let io = format!(
            "public static final tlc2.value.IValue tlc2.overrides.IOUtils.ioSerialize(tlc2.value.IValue,{STRING},tlc2.value.impl.BoolValue) throws java.io.IOException"
        );
        let csv = format!(
            "public static {VALUE} tlc2.overrides.CSV.write({STRING},{VALUE},{STRING}) throws java.io.IOException"
        );
        let record = format!(
            "public static {VALUE} tlc2.overrides.CSV.writeRecord({VALUE},{STRING},tlc2.value.impl.BoolValue,{STRING}) throws java.io.IOException"
        );
        let cases = [
            (
                r#"JsonSerialize("adir", <<2>>)"#,
                java_error(&json, "adir (Is a directory)"),
            ),
            (
                r#"ndJsonSerialize("adir", <<2>>)"#,
                java_error(&nd, "adir (Is a directory)"),
            ),
            (
                r#"CBORSerialize("adir", <<2>>)"#,
                "CBORSerialize could not write adir: java.nio.file.FileSystemException: adir: Is a directory.".to_string(),
            ),
            (
                r#"IOSerialize(<<2>>, "adir", TRUE)"#,
                java_error(&io, "adir (Is a directory)"),
            ),
            (
                r#"CSVWrite("%1$s", <<2>>, "adir")"#,
                java_error(&csv, "adir: Is a directory"),
            ),
            (
                r##"CSVWriteRecord([a |-> 2], "#", FALSE, "adir")"##,
                java_error(&record, "adir: Is a directory"),
            ),
            (
                r#"IOSerialize(<<2>>, "missing/x.bin", TRUE)"#,
                java_error(&io, "missing/x.bin (No such file or directory)"),
            ),
            (
                r#"CSVWrite("%1$s", <<2>>, "missing/x.csv")"#,
                java_error(&csv, "missing/x.csv"),
            ),
            (
                r##"CSVWriteRecord([a |-> 2], "#", FALSE, "missing/x.csv")"##,
                java_error(&record, "missing/x.csv"),
            ),
        ];
        for backend in ["interp", "jit", AUTO_COLD] {
            for (write, message) in &cases {
                let dir = tempdir().unwrap();
                let d = dir.path();
                fs::create_dir(d.join("adir")).unwrap();
                let spec = format!(
                    "---- MODULE Main ----\nEXTENDS Naturals, TLC, Json, CSV, IOUtils, CBOR\nVARIABLE x\nInit == x = 1\nNext == x' = x\nPost == TLCGet(\"distinct\") = 1 /\\ {write}\n====\n"
                );
                write_spec(d, "Main", &spec, "INIT Init NEXT Next POSTCONDITION Post");
                let (code, v) = check_in(d, "Main", backend, &[]);
                let at = format!("{backend} {write}: {v}");
                let post = &v["postcondition"]["checked"][0];
                assert_eq!(code, Some(10), "{at}");
                assert_eq!(counts(&v), (1, 2, 1), "{at}");
                assert_eq!(post["outcome"], "failed", "{at}");
                assert_eq!(post["message"], *message, "{at}");
                assert!(
                    d.join("adir").is_dir()
                        && fs::read_dir(d.join("adir")).unwrap().next().is_none(),
                    "{at}"
                );
                assert!(!d.join("missing").exists(), "{at}");
            }
        }
    }

    #[test]
    fn a_denied_json_write_fails_post_and_keeps_earlier_writes() {
        for (init, post, earlier) in [
            (
                "",
                r#"JsonSerialize("new/ok.json", <<1>>) /\ JsonSerialize("ro.json", <<2>>)"#,
                "new/ok.json",
            ),
            (
                r#" /\ JsonSerialize("ok.json", <<x>>)"#,
                r#"JsonSerialize("ro.json", <<2>>)"#,
                "ok.json",
            ),
        ] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            let ro = d.join("ro.json");
            fs::write(&ro, "[9]").unwrap();
            fs::set_permissions(&ro, fs::Permissions::from_mode(0o400)).unwrap();
            if fs::File::options().write(true).open(&ro).is_ok() {
                continue;
            }
            let body = format!(
                r#"Init == x = 1{init}
Next == x' = x
Post == TLCGet("distinct") = 1 /\ {post}"#
            );
            let (code, v) = run(d, &body, "POSTCONDITION Post", "interp", &[]);
            assert_eq!(code, Some(10), "{v}");
            assert_eq!(counts(&v), (1, 2, 1));
            let checked = &v["postcondition"]["checked"][0];
            assert_eq!(checked["name"], "Post");
            assert_eq!(checked["outcome"], "failed");
            assert!(
                checked["message"]
                    .as_str()
                    .unwrap()
                    .ends_with("ro.json (Permission denied)")
            );
            assert_eq!(fs::read(ro).unwrap(), b"[9]");
            assert_eq!(fs::read(d.join(earlier)).unwrap(), b"[1]");
        }
    }

    #[test]
    fn an_invalid_destination_leaves_no_partial_files_or_directories() {
        for (init, post) in [
            (
                "",
                r#"JsonSerialize("foo", <<1>>) /\ JsonSerialize("foo/bar.json", <<2>>)"#,
            ),
            (
                r#" /\ JsonSerialize("foo", <<x>>)"#,
                r#"JsonSerialize("foo/child", <<2>>)"#,
            ),
        ] {
            let dir = tempdir().unwrap();
            let d = dir.path();
            let body = format!(
                r#"Init == x = 1{init}
Next == x' = x
Post == TLCGet("distinct") = 1 /\ {post}"#
            );
            let (code, v) = run(d, &body, "POSTCONDITION Post", "interp", &[]);
            stopped(code, &v);
            assert!(!d.join("foo").exists(), "foo leaked on stop");
        }
    }
}
