//! `warpspec pcal` on copies of `pcal/tests/fixtures`: the files it writes match pcal.trans's
//! (`pcal/tests/fixtures/expected`), `--check` tells a current translation from a stale one,
//! and `--json` reports errors with their positions

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("crates/pcal/tests/fixtures")
}

fn pcal(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("pcal")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run warpspec pcal")
}

fn copy_fixture(dir: &Path, name: &str) -> String {
    let text = fs::read_to_string(fixtures().join(format!("{name}.tla"))).unwrap();
    fs::write(dir.join(format!("{name}.tla")), &text).unwrap();
    text
}

fn expected(name: &str, ext: &str) -> String {
    fs::read_to_string(fixtures().join("expected").join(format!("{name}.{ext}"))).unwrap()
}

fn json(o: &Output) -> Value {
    serde_json::from_slice(&o.stdout).unwrap_or_else(|e| {
        panic!(
            "not one JSON object ({e}): {}\n{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    })
}

#[test]
fn writes_what_pcal_trans_writes() {
    let dir = tempfile::tempdir().unwrap();
    let original = copy_fixture(dir.path(), "CMultiProc");
    // pcal.trans's own spelling of the options, and the file named without .tla
    let out = pcal(dir.path(), &["-wf", "CMultiProc"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let tla = fs::read_to_string(dir.path().join("CMultiProc.tla")).unwrap();
    // -wf only adds fairness to processes that have none, and both are already fair
    assert_eq!(tla, expected("CMultiProc", "tla"));
    assert_eq!(
        fs::read_to_string(dir.path().join("CMultiProc.cfg")).unwrap(),
        expected("CMultiProc", "cfg")
    );
    assert_eq!(
        fs::read_to_string(dir.path().join("CMultiProc.old")).unwrap(),
        original
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("New file CMultiProc.cfg written."),
        "{stdout}"
    );
}

#[test]
fn check_reports_stale_translations_without_writing() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("Renamed.tla");
    fs::write(&path, expected("Renamed", "tla")).unwrap();
    let current = pcal(dir.path(), &["--check", "--json", "Renamed.tla"]);
    assert!(current.status.success());
    assert_eq!(json(&current)["up_to_date"], Value::Bool(true));

    let stale = expected("Renamed", "tla").replace("t_A' = [t_A EXCEPT", "t_A' = [t_A  EXCEPT");
    fs::write(&path, &stale).unwrap();
    let out = pcal(dir.path(), &["--check", "--json", "Renamed.tla"]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["up_to_date"], Value::Bool(false));
    assert_eq!(v["ok"], Value::Bool(false));
    assert_eq!(
        fs::read_to_string(&path).unwrap(),
        stale,
        "--check must not write"
    );
    assert!(!dir.path().join("Renamed.old").exists());
    assert!(!dir.path().join("Renamed.cfg").exists());
}

#[test]
fn errors_carry_positions() {
    let dir = tempfile::tempdir().unwrap();
    copy_fixture(dir.path(), "MissingLabel");
    let out = pcal(dir.path(), &["--json", "--nocfg", "MissingLabel.tla"]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["ok"], Value::Bool(false));
    assert_eq!(v["error"]["kind"], "parse");
    assert_eq!(
        v["error"]["message"],
        expected("MissingLabel", "err").trim_end()
    );
    assert_eq!(
        (v["error"]["line"].as_u64(), v["error"]["column"].as_u64()),
        (Some(7), Some(6))
    );

    let text = pcal(dir.path(), &["MissingLabel.tla"]);
    let stderr = String::from_utf8_lossy(&text.stderr);
    assert!(
        stderr.starts_with("MissingLabel.tla:7:6: error: Missing label"),
        "{stderr}"
    );
    assert!(!dir.path().join("MissingLabel.old").exists());
}

#[test]
fn bad_options_are_refused() {
    let dir = tempfile::tempdir().unwrap();
    copy_fixture(dir.path(), "UniFeatures");
    let out = pcal(dir.path(), &["--line-width", "40", "UniFeatures.tla"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("at least 60"));
    let out = pcal(dir.path(), &["--wf", "--sf", "UniFeatures.tla"]);
    assert!(!out.status.success());
    let out = pcal(dir.path(), &["UniFeatures.txt"]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("extension other than tla"));
}

/// A one-process module, with `extra` on the line before the algorithm
fn tiny(name: &str, extra: &str, vars: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Naturals\n{extra}\n(* --algorithm {name}\nvariables {vars};\nbegin\n  a: x := x + 1;\nend algorithm *)\n====\n"
    )
}

#[test]
fn a_dotted_name_keeps_its_own_old_and_cfg() {
    let dir = tempfile::tempdir().unwrap();
    let text = tiny("S", "", "x = 0");
    fs::write(dir.path().join("S.copy.tla"), &text).unwrap();
    fs::write(dir.path().join("S.old"), "keep old").unwrap();
    fs::write(dir.path().join("S.cfg"), "keep cfg").unwrap();
    let out = pcal(dir.path(), &["S.copy.tla"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    // pcal.trans names the files after `S.copy`, never `S`
    assert_eq!(
        fs::read_to_string(dir.path().join("S.old")).unwrap(),
        "keep old"
    );
    assert_eq!(
        fs::read_to_string(dir.path().join("S.cfg")).unwrap(),
        "keep cfg"
    );
    assert_eq!(
        fs::read_to_string(dir.path().join("S.copy.old")).unwrap(),
        text
    );
    assert!(
        fs::read_to_string(dir.path().join("S.copy.cfg"))
            .unwrap()
            .contains("SPECIFICATION Spec")
    );
}

#[cfg(unix)]
#[test]
fn an_old_link_is_replaced_not_written_through() {
    let dir = tempfile::tempdir().unwrap();
    let text = tiny("S", "", "x = 0");
    fs::write(dir.path().join("S.tla"), &text).unwrap();
    std::os::unix::fs::symlink("S.tla", dir.path().join("S.old")).unwrap();
    let out = pcal(dir.path(), &["S.tla"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let old = dir.path().join("S.old");
    assert!(!fs::symlink_metadata(&old).unwrap().is_symlink());
    assert_eq!(fs::read_to_string(&old).unwrap(), text);
    assert!(
        fs::read_to_string(dir.path().join("S.tla"))
            .unwrap()
            .contains("\\* BEGIN TRANSLATION")
    );
}

#[cfg(unix)]
#[test]
fn a_hard_linked_old_keeps_the_old_text() {
    // renaming a file onto a hard link to itself does nothing, so writing the module in place
    // would overwrite `.old` through the shared inode
    let dir = tempfile::tempdir().unwrap();
    let text = tiny("S", "", "x = 0");
    fs::write(dir.path().join("S.tla"), &text).unwrap();
    fs::hard_link(dir.path().join("S.tla"), dir.path().join("S.old")).unwrap();
    let out = pcal(dir.path(), &["S.tla"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(fs::read_to_string(dir.path().join("S.old")).unwrap(), text);
    assert!(
        fs::read_to_string(dir.path().join("S.tla"))
            .unwrap()
            .contains("\\* BEGIN TRANSLATION")
    );
    let names: Vec<_> = fs::read_dir(dir.path())
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|n| n.ends_with(".tmp"))
        .collect();
    assert!(names.is_empty(), "staged files left behind: {names:?}");
}

#[test]
fn an_unreadable_cfg_is_an_error() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("S.tla"), tiny("S", "", "x = 0")).unwrap();
    fs::create_dir(dir.path().join("S.cfg")).unwrap();
    let out = pcal(dir.path(), &["--json", "S.tla"]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["ok"], Value::Bool(false));
    assert_eq!(v["error"]["message"], "Error reading file S.cfg.");
}

#[test]
fn json_usage_errors_have_the_pcal_shape() {
    let dir = tempfile::tempdir().unwrap();
    let out = pcal(dir.path(), &["--json", "--wf", "--sf", "S.tla"]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["ok"], Value::Bool(false));
    assert_eq!(v["error"]["kind"], "options");
    assert!(v.get("result").is_none(), "{v}");
}

#[test]
fn a_bad_option_in_the_file_is_reported_and_translation_goes_on() {
    let dir = tempfile::tempdir().unwrap();
    let options = "\\* PlusCal options (-wf, terminaton)";
    fs::write(dir.path().join("S.tla"), tiny("S", options, "x = 0")).unwrap();
    let out = pcal(dir.path(), &["--json", "S.tla"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let v = json(&out);
    assert!(
        v["messages"][0].as_str().unwrap().contains("terminaton"),
        "{v}"
    );
    // the options before the bad one still apply, as with pcal.trans
    assert!(
        fs::read_to_string(dir.path().join("S.tla"))
            .unwrap()
            .contains("/\\ WF_vars(Next)")
    );
}

#[test]
fn redefinitions_carry_their_position() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("S.tla"), tiny("S", "", "x = 1, x = 2")).unwrap();
    let v = json(&pcal(dir.path(), &["--json", "S.tla"]));
    assert_eq!(v["error"]["kind"], "symbol_table");
    let message = v["error"]["message"].as_str().unwrap();
    assert!(
        message.contains("redefined at line 5, column 18"),
        "{message}"
    );
    assert_eq!(v["error"]["line"], 5);
    assert_eq!(v["error"]["column"], 18);
}
