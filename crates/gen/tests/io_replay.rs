//! `--io-record`, `--io-replay` and `--no-effects`: a second generator run over the same
//! inputs sees the files and processes as the first saw them, and with `--no-effects`
//! writes nothing and starts nothing

use std::path::Path;
use std::process::{Command, Output};

/// Writes a CSV row, starts a process that counts the rows, logs that it ran and empties the
/// file, then counts the rows again: a live run sees 1 and then 0, and a run after it, over
/// the files that one left, sees the same only by replaying its record
const SPEC: &str = r#"---- MODULE Rp ----
EXTENDS TLC, IOUtils, CSV
VARIABLE x
ASSUME CSVWrite("%1$s", <<1>>, "rows.csv")
ASSUME IOExec(<<"sh", "-c", "echo run >> log.txt; wc -l < rows.csv | tr -d ' '; : > rows.csv">>).stdout = "1\n"
ASSUME CSVRecords("rows.csv") = 0
Init == x = 0
Next == UNCHANGED x
====
"#;

fn generate(dir: &Path, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
        .args(["Rp.tla", "Rp.cfg", "out.rs"])
        .args(extra)
        .current_dir(dir)
        .output()
        .expect("run the generator")
}

fn text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn read(dir: &Path, f: &str) -> String {
    std::fs::read_to_string(dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"))
}

#[test]
fn replay_sees_what_the_recorded_run_saw() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    std::fs::write(dir.join("Rp.tla"), SPEC).expect("write the spec");
    std::fs::write(dir.join("Rp.cfg"), "INIT Init\nNEXT Next\n").expect("write the cfg");

    // the first run writes the row before the process starts, which then empties the file,
    // and runs the process once although the generator stages the model several times
    let out = generate(dir, &["--io-record", "rec.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "log.txt"), "run\n");
    assert_eq!(read(dir, "rows.csv"), "");
    let rec: serde_json::Value = serde_json::from_str(&read(dir, "rec.json")).expect("JSON");
    assert_eq!(rec["ran"].as_object().map(|m| m.len()), Some(1), "{rec}");
    assert!(
        rec["seen"]
            .as_object()
            .is_some_and(|m| m.keys().any(|k| k.ends_with("rows.csv"))),
        "{rec}"
    );

    // a live second run would count no rows, and so fail the ASSUME; the replay counts the
    // one the first run saw and starts nothing
    let out = generate(dir, &["--no-effects", "--io-replay", "rec.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "log.txt"), "run\n");
    assert_eq!(read(dir, "rows.csv"), "");

    // with nothing to replay, --no-effects refuses the process rather than start it, and
    // writes no row before it
    std::fs::write(dir.join("empty.json"), "{}").expect("write the record");
    let out = generate(dir, &["--no-effects", "--io-replay", "empty.json"]);
    assert!(!out.status.success(), "{}", text(&out));
    assert!(
        text(&out).contains("which --no-effects forbids and no --io-replay record holds"),
        "{}",
        text(&out)
    );
    assert_eq!(read(dir, "log.txt"), "run\n");
    assert_eq!(read(dir, "rows.csv"), "");

    // a record missing its parts replays a run that did nothing, so a live run proceeds
    std::fs::write(dir.join("rows.csv"), "").expect("empty rows.csv");
    let out = generate(dir, &["--io-replay", "empty.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "log.txt"), "run\nrun\n");

    // a field no record has is refused rather than read as nothing, such as a map from
    // path to text
    std::fs::write(dir.join("old.json"), r#"{"rows.csv": "1\n"}"#).expect("write the record");
    let out = generate(dir, &["--io-replay", "old.json"]);
    assert!(!out.status.success(), "{}", text(&out));
    assert!(
        text(&out).contains(r#"an I/O record with the field "rows.csv""#),
        "{}",
        text(&out)
    );
}

/// Reads a file before any process runs, through a directory and a link that the last
/// process removes, then runs one that rewrites it and writes another, and one that replaces
/// that other with a directory; TLC passes every ASSUME
#[cfg(unix)]
const ORDER_SPEC: &str = r#"---- MODULE Rp ----
EXTENDS TLC, IOUtils
VARIABLE x
O == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE">>]
ASSUME Deserialize("f.txt", O).stdout = "one"
ASSUME Deserialize("sub/../f.txt", O).stdout = "one" /\ Deserialize("ln/g.txt", O).stdout = "g"
ASSUME IOExec(<<"sh", "-c", "printf two > f.txt; printf a > d">>).exitValue = 0
ASSUME Deserialize("f.txt", O).stdout = "two" /\ Deserialize("d", O).stdout = "a"
ASSUME IOExec(<<"sh", "-c", "rm d; mkdir d; rm -r sub ln real">>).exitValue = 0
ASSUME Deserialize("d", O).stderr = "Deserialize error reading from the file: java.io.IOException: Is a directory"
Init == x = 0
Next == UNCHANGED x
====
"#;

// the fixture makes a symbolic link, which Windows lets only some users make
#[cfg(unix)]
#[test]
fn replay_keeps_reads_before_processes_and_files_they_replace() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    std::fs::write(dir.join("Rp.tla"), ORDER_SPEC).expect("write the spec");
    std::fs::write(dir.join("Rp.cfg"), "INIT Init\nNEXT Next\n").expect("write the cfg");
    std::fs::write(dir.join("f.txt"), "one").expect("write f.txt");
    std::fs::create_dir(dir.join("sub")).expect("make sub");
    std::fs::create_dir(dir.join("real")).expect("make real");
    std::fs::write(dir.join("real/g.txt"), "g").expect("write g.txt");
    std::os::unix::fs::symlink("real", dir.join("ln")).expect("link ln");

    let out = generate(dir, &["--io-record", "rec.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "f.txt"), "two");
    assert!(dir.join("d").is_dir());
    assert!(!dir.join("sub").exists() && !dir.join("ln").exists());

    // the disk now holds what the processes left, so only the record shows the first read
    // saw "one" through sub and ln, which are gone, and the file d before it became a
    // directory
    let out = generate(dir, &["--no-effects", "--io-replay", "rec.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "f.txt"), "two");
}

/// An ASSUME that passes the time to a process that logs each run, with an ALIAS the check
/// evaluates afterwards
const TIMED_SPEC: &str = r#"---- MODULE Rp ----
EXTENDS TLC, IOUtils
VARIABLE x
ASSUME IOExec(<<"sh", "-c", "echo run >> log.txt", ToString(JavaTime)>>).exitValue = 0
Init == x = 0
Next == UNCHANGED x
Al == [n |-> x]
====
"#;

/// The ALIAS request of a one-state trace of `TIMED_SPEC`
const REQUEST: &str = r#"{"states":[{"x":"0"}],"steps":[[0,0]]}"#;

/// An evaluation after the check repeats the check's startup from its record: the time the
/// ASSUME read and the process it ran come from it, and one the record lacks stops the
/// evaluation rather than run the process again, which TLC ran once
#[test]
fn an_after_check_evaluation_never_runs_a_startup_process_again() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    std::fs::write(dir.join("Rp.tla"), TIMED_SPEC).expect("write the spec");
    std::fs::write(dir.join("Rp.cfg"), "INIT Init\nNEXT Next\nALIAS Al\n").expect("write the cfg");
    std::fs::write(dir.join("req.json"), REQUEST).expect("write the request");

    let out = generate(dir, &["--io-record", "rec.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "log.txt"), "run\n");
    let mut rec: serde_json::Value = serde_json::from_str(&read(dir, "rec.json")).expect("JSON");
    assert_eq!(rec["times"].as_object().map(|m| m.len()), Some(1), "{rec}");

    let eval = |record: &str| {
        Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
            .args(["Rp.tla", "Rp.cfg", "alias.json", "--io-replay", record])
            .args(["--eval-alias", "req.json"])
            .current_dir(dir)
            .output()
            .expect("run the generator")
    };
    // a second later the clock reads another time, which only the record keeps
    std::thread::sleep(std::time::Duration::from_millis(1100));
    let out = eval("rec.json");
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "log.txt"), "run\n");
    let alias: serde_json::Value = serde_json::from_str(&read(dir, "alias.json")).expect("JSON");
    assert_eq!(alias["alias"], "Al", "{alias}");

    // without the time, the replay cannot name the command TLC ran
    rec["times"] = serde_json::json!({});
    std::fs::write(dir.join("untimed.json"), rec.to_string()).expect("write the record");
    let out = eval("untimed.json");
    assert!(!out.status.success(), "{}", text(&out));
    assert!(
        text(&out).contains("which its --io-replay record does not hold"),
        "{}",
        text(&out)
    );
    assert_eq!(read(dir, "log.txt"), "run\n");
}

/// Each evaluation after the check refuses an OUT that is its `--io-replay` record, as a
/// generation does, before it reads or writes anything
#[test]
fn an_after_check_evaluation_never_writes_over_its_replay_record() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    std::fs::write(dir.join("Rp.tla"), TIMED_SPEC).expect("write the spec");
    std::fs::write(dir.join("Rp.cfg"), "INIT Init\nNEXT Next\nALIAS Al\n").expect("write the cfg");
    std::fs::write(dir.join("req.json"), REQUEST).expect("write the request");
    let record = r#"{"files":{},"ran":{},"seen":{},"probed":{}}"#;
    for flag in ["--eval-alias", "--eval-postcondition", "--explain-error"] {
        std::fs::write(dir.join("rec.json"), record).expect("write the record");
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
            .args(["Rp.tla", "Rp.cfg", "rec.json", "--io-replay", "rec.json"])
            .args([flag, "req.json", "--meta-out", "meta.json"])
            .current_dir(dir)
            .output()
            .expect("run the generator");
        assert!(!out.status.success(), "{flag}: {}", text(&out));
        assert!(
            text(&out).contains("OUT rec.json is the same file as --io-replay"),
            "{flag}: {}",
            text(&out)
        );
        assert_eq!(read(dir, "rec.json"), record, "{flag}");
        assert!(!dir.join("log.txt").exists(), "{flag}");
    }
}

/// `--no-effects` says in its `--meta-out` record when it refused a process the run needed
/// the result of, and not when it only skipped a print or a write
#[test]
fn a_run_without_effects_says_when_it_needed_one() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    std::fs::write(dir.join("Rp.cfg"), "INIT Init\nNEXT Next\n").expect("write the cfg");
    let withheld = |spec: &str| {
        std::fs::write(dir.join("Rp.tla"), spec).expect("write the spec");
        let out = generate(dir, &["--no-effects", "--meta-out", "meta.json"]);
        assert!(!out.status.success(), "{}", text(&out));
        let meta: serde_json::Value = serde_json::from_str(&read(dir, "meta.json")).expect("JSON");
        meta["withheld"].as_bool().expect("withheld")
    };
    assert!(withheld(
        TIMED_SPEC
            .replace("x = 0\nNext", "x = 0 /\\ FALSE\nNext")
            .as_str()
    ));
    assert!(!dir.join("log.txt").exists());
    let printed = "---- MODULE Rp ----\nEXTENDS TLC, CSV\nVARIABLE x\nASSUME PrintT(\"assume\") /\\ CSVWrite(\"%1$s\", <<\"row\">>, \"rows.csv\") /\\ FALSE\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    assert!(!withheld(printed));
    assert!(!dir.join("rows.csv").exists());
}

/// The same startup request feeds trace projection and postcondition evaluation
#[test]
fn startup_draws_require_the_same_calls_in_order() {
    use serde_json::{Value, json};
    use warpspec_tlc_value::draw::{DrawCall, DrawRecorder, Input, StartupDraw};
    use warpspec_tlc_value::{Budget, Lazy, Value as Tla};

    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    std::fs::write(
        dir.join("Rp.tla"),
        r#"---- MODULE Rp ----
EXTENDS Naturals, TLC
VARIABLE x
Low == RandomElement(1..3)
High == RandomElement(8..10)
Init == x = 0
Next == UNCHANGED x
A == [pair |-> <<Low, High>>, state |-> x]
V == <<Low, High, x>>
Post == PrintT(<<Low, High, TLCGet("generated")>>)
====
"#,
    )
    .unwrap();
    let input = |v| Input::new(&v, Budget::OUTSIDE_EVAL).unwrap();
    let draw = |lo, hi, result: &str| StartupDraw {
        call: DrawCall::RandomElement(input(Tla::Lazy(Lazy::Interval(lo, hi).into()))),
        result: result.to_owned(),
    };
    let record = |draws: &[StartupDraw]| {
        let mut recorder = DrawRecorder::default();
        for draw in draws {
            recorder.push(draw.clone());
        }
        json!(recorder.finish())
    };
    let low = draw(1, 3, "2");
    let high = draw(8, 10, "9");
    let other = StartupDraw {
        call: DrawCall::RandomSubset(
            input(Tla::Int(1)),
            input(Tla::Lazy(Lazy::Interval(1, 3).into())),
        ),
        result: "{2}".to_owned(),
    };
    for (flag, view) in [
        ("--eval-alias", false),
        ("--eval-alias", true),
        ("--eval-postcondition", false),
    ] {
        let projection = if view { "VIEW V" } else { "ALIAS A" };
        std::fs::write(
            dir.join("Rp.cfg"),
            format!("INIT Init\nNEXT Next\n{projection}\nPOSTCONDITION Post\n"),
        )
        .unwrap();
        let eval = |draws: Value| {
            let mut req: Value = serde_json::from_str(REQUEST).unwrap();
            req["startup_draws"] = draws;
            req["view"] = json!(view);
            req["counters"] = json!({"generated": 2});
            std::fs::write(dir.join("req.json"), req.to_string()).unwrap();
            Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
                .args([
                    "Rp.tla",
                    "Rp.cfg",
                    "out.json",
                    flag,
                    "req.json",
                    "--meta-out",
                    "meta.json",
                ])
                .current_dir(dir)
                .output()
                .unwrap()
        };
        let out = eval(record(&[low.clone(), high.clone()]));
        assert!(out.status.success(), "{}", text(&out));
        let v: Value = serde_json::from_str(&read(dir, "out.json")).unwrap();
        if flag == "--eval-postcondition" {
            assert_eq!(v["printed"], json!(["<<2, 9, 2>>"]), "{v}");
        } else if view {
            assert_eq!(v["steps"][0]["text"], "<<2, 9, 0>>", "{v}");
        } else {
            assert_eq!(v["steps"][0]["vars"]["pair"], json!([2, 9]), "{v}");
        }
        std::fs::remove_file(dir.join("out.json")).unwrap();
        for bad in [
            record(&[high.clone(), low.clone()]),
            record(&[draw(1, 4, "2"), high.clone()]),
            record(&[other.clone(), high.clone()]),
            record(std::slice::from_ref(&low)),
            record(&[low.clone(), high.clone(), high.clone()]),
            json!({"inputs": [], "draws": [{"call":{"RandomElement": 0},"result":"2"}]}),
            json!([["RandomElement", "2"], ["RandomElement", "9"]]),
        ] {
            let out = eval(bad.clone());
            assert_eq!(
                out.status.code(),
                Some(1),
                "{projection} {flag} {bad}: {}",
                text(&out)
            );
            let meta: warpspec_trace::gen_meta::GenMeta =
                serde_json::from_str(&read(dir, "meta.json")).unwrap();
            assert!(
                matches!(
                    meta.failure,
                    Some(warpspec_trace::gen_meta::GenFailure::DrawReplay(_))
                ),
                "{meta:?}"
            );
            assert!(!dir.join("out.json").exists());
        }
    }
}

#[cfg(unix)]
#[test]
fn a_process_can_remove_a_directory_created_by_an_earlier_write() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let spec = r#"---- MODULE Rp ----
EXTENDS TLC, IOUtils, Json, CSV
VARIABLE x
ASSUME JsonSerialize("sub/a.json", <<0>>)
ASSUME IOExec(<<"sh", "-c", "rm sub/a.json && rmdir sub">>).exitValue = 0
ASSUME CSVRecords("sub") = 0
Init == x = 0
Next == UNCHANGED x
====
"#;
    std::fs::write(dir.join("Rp.tla"), spec).unwrap();
    std::fs::write(dir.join("Rp.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for args in [
        &["--io-record", "rec.json"][..],
        &["--no-effects", "--io-replay", "rec.json"],
    ] {
        let out = generate(dir, args);
        assert!(out.status.success(), "{}", text(&out));
        assert!(!dir.join("sub").exists());
        let record: serde_json::Value = serde_json::from_str(&read(dir, "rec.json")).unwrap();
        assert_eq!(record["ran"].as_object().unwrap().len(), 1);
    }
}

#[cfg(unix)]
#[test]
fn replay_keeps_the_file_identity_seen_before_a_link_was_replaced() {
    use std::fs;

    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let spec = r#"---- MODULE Rp ----
EXTENDS TLC, Json
VARIABLE x
ASSUME JsonSerialize("state.json", <<1>>)
ASSUME JsonDeserialize("link.json") = <<1>>
Init == x = 0
Next == UNCHANGED x
====
"#;
    fs::write(dir.join("Rp.tla"), spec).unwrap();
    fs::write(dir.join("Rp.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    fs::write(dir.join("state.json"), "[0]").unwrap();
    fs::hard_link(dir.join("state.json"), dir.join("link.json")).unwrap();
    let out = generate(dir, &["--io-record", "rec.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "link.json"), "[1]");
    fs::remove_file(dir.join("link.json")).unwrap();
    fs::write(dir.join("link.json"), "[2]").unwrap();
    let out = generate(dir, &["--no-effects", "--io-replay", "rec.json"]);
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(read(dir, "link.json"), "[2]");
}
