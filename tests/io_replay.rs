//! Startup's files, processes and draws, end to end through `warpspec check`: the check runs
//! startup once on its interpreter machine, as TLC does, and whichever engine searches after
//! it starts from what startup left, so no process runs and no file is written twice, a
//! read sees the files as they stood where TLC read them, and the ALIAS and POSTCONDITION
//! read startup's values rather than computing them again. Each answer is TLC 2026.11.28's
//! with CommunityModules, one worker and `-fp 0`, or a refusal that names what warpspec
//! cannot reproduce, with nothing after startup done

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{BackendList, json, tier0};
use serde_json::{Value, json};

/// The CPU backends a check can take: the default, which may hand the search to a compiled
/// engine or fall back to the interpreter, and each one forced
const BACKENDS: BackendList = BackendList {
    all: &["auto", "interp", "jit", "rustc"],
    fast: &["auto", "interp", "jit"],
};

/// A directory holding `spec` as `Rp.tla` and `cfg` as `Rp.cfg`, after `setup` made its files
fn workdir(spec: &str, cfg: &str, setup: impl FnOnce(&Path)) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(dir.path().join("Rp.tla"), spec).expect("write the spec");
    std::fs::write(dir.path().join("Rp.cfg"), cfg).expect("write the cfg");
    setup(dir.path());
    dir
}

/// The exit code and JSON report of checking the spec in `dir` on `backend`, with no GPU
fn check(dir: &Path, backend: &str) -> (Option<i32>, Value) {
    let out = tier0(&[
        "check",
        "Rp.tla",
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ])
    .env("WARPSPEC_NO_GPU", "1")
    .env("WARPSPEC_CACHE_DIR", harness::cache_dir())
    .current_dir(dir)
    .output()
    .expect("run warpspec check");
    (out.status.code(), json(&out))
}

#[cfg(unix)]
fn read(dir: &Path, f: &str) -> String {
    std::fs::read_to_string(dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"))
}

/// Writes a CSV row, starts a process that counts the rows, logs that it ran and empties the
/// file, then counts the rows again: run once, the process sees 1 row and the last count 0,
/// as TLC's do (exit 0, 1 distinct state, 2 generated)
#[cfg(unix)]
const ONCE: &str = r#"---- MODULE Rp ----
EXTENDS TLC, IOUtils, CSV
VARIABLE x
ASSUME CSVWrite("%1$s", <<1>>, "rows.csv")
ASSUME IOExec(<<"sh", "-c", "echo run >> log.txt; wc -l < rows.csv | tr -d ' '; : > rows.csv">>).stdout = "1\n"
ASSUME CSVRecords("rows.csv") = 0
Init == x = 0
Next == UNCHANGED x
====
"#;

// IOExec is refused on non-Unix systems because Java's process launcher differs there
#[cfg(unix)]
#[test]
fn startup_effects_happen_once_whichever_engine_searches() {
    for b in BACKENDS {
        let dir = workdir(ONCE, "INIT Init\nNEXT Next\n", |_| {});
        let (code, v) = check(dir.path(), b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{b}: {v}");
        assert_eq!(v["stats"]["generated"], 2, "{b}: {v}");
        assert_eq!(read(dir.path(), "log.txt"), "run\n", "{b}");
        assert_eq!(read(dir.path(), "rows.csv"), "", "{b}");
    }
}

/// Reads a file before any process runs, through a directory and a link the last process
/// removes, then runs one that rewrites it and writes another, and one that replaces that
/// other with a directory; TLC passes every ASSUME
#[cfg(unix)]
const ORDER: &str = r#"---- MODULE Rp ----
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
fn reads_before_a_process_see_the_files_it_replaces() {
    for b in BACKENDS {
        let dir = workdir(ORDER, "INIT Init\nNEXT Next\n", |d| {
            std::fs::write(d.join("f.txt"), "one").expect("write f.txt");
            std::fs::create_dir(d.join("sub")).expect("make sub");
            std::fs::create_dir(d.join("real")).expect("make real");
            std::fs::write(d.join("real/g.txt"), "g").expect("write g.txt");
            std::os::unix::fs::symlink("real", d.join("ln")).expect("link ln");
        });
        let (code, v) = check(dir.path(), b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(read(dir.path(), "f.txt"), "two", "{b}");
        assert!(dir.path().join("d").is_dir(), "{b}");
        assert!(
            !dir.path().join("sub").exists() && !dir.path().join("ln").exists(),
            "{b}"
        );
    }
}

/// A startup definition that runs a process, read by the ALIAS and the POSTCONDITION after an
/// invariant fails at `x = 2`. TLC computes the definition afresh at each of them and runs
/// the process 8 times (exit 12); warpspec evaluates the ALIAS on the machine that ran
/// startup, which refuses a process outside startup rather than run it again, so every
/// backend stops after startup's one run with no trace or print
#[cfg(unix)]
const AFTER: &str = r#"---- MODULE Rp ----
EXTENDS Naturals, TLC, IOUtils
VARIABLE x
Run == IOExec(<<"sh", "-c", "echo run >> log.txt; echo hi">>).stdout
ASSUME Run = "hi\n"
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2
Al == [x |-> x, out |-> Run]
Post == PrintT(Run)
====
"#;

// IOExec is refused on non-Unix systems because Java's process launcher differs there
#[cfg(unix)]
#[test]
fn a_finalizer_never_runs_a_startup_process_again() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\nPOSTCONDITION Post\n";
    for b in BACKENDS {
        let dir = workdir(AFTER, cfg, |_| {});
        let (code, v) = check(dir.path(), b);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        assert!(v["trace"].is_null() && v["violation"].is_null(), "{b}: {v}");
        assert_eq!(v["prints"], json!([]), "{b}: {v}");
        assert_eq!(read(dir.path(), "log.txt"), "run\n", "{b}");
    }
}

/// Two startup draws, which the ALIAS shows on every state of the trace to the failure of
/// Inv at `x = 2` and the POSTCONDITION prints, once, as startup checks it as a constant. TLC
/// draws each once (exit 12) and shows the same pair throughout; warpspec reads the values
/// startup drew, whichever engine searches
const DRAWS: &str = r#"---- MODULE Rp ----
EXTENDS Naturals, TLC
VARIABLE x
Low == RandomElement(1..3)
High == RandomElement(8..10)
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2
A == [pair |-> <<Low, High>>, state |-> x]
Post == PrintT(<<Low, High>>)
====
"#;

#[test]
fn startup_draws_stay_put_in_the_alias_and_postcondition() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\nPOSTCONDITION Post\n";
    for b in BACKENDS {
        let dir = workdir(DRAWS, cfg, |_| {});
        let (code, v) = check(dir.path(), b);
        let printed = v["prints"].as_array().expect("the prints");
        assert_eq!(printed.len(), 1, "{b}: {v}");
        let pair = printed[0].as_str().expect("a print");
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"], json!({"property": "Inv"}), "{b}: {v}");
        let shown: Vec<String> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| {
                let p = &s["vars"]["pair"];
                format!("<<{}, {}>>", p[0], p[1])
            })
            .collect();
        assert_eq!(shown, [pair; 3], "{b}: {v}");
    }
}

/// A write that makes a directory, then a process that removes it: TLC's later read finds
/// no file (exit 0), and the directory is gone
#[cfg(unix)]
const REMOVED: &str = r#"---- MODULE Rp ----
EXTENDS TLC, IOUtils, Json, CSV
VARIABLE x
ASSUME JsonSerialize("sub/a.json", <<0>>)
ASSUME IOExec(<<"sh", "-c", "rm sub/a.json && rmdir sub">>).exitValue = 0
ASSUME CSVRecords("sub") = 0
Init == x = 0
Next == UNCHANGED x
====
"#;

#[cfg(unix)]
#[test]
fn a_process_can_remove_a_directory_an_earlier_write_made() {
    for b in BACKENDS {
        let dir = workdir(REMOVED, "INIT Init\nNEXT Next\n", |_| {});
        let (code, v) = check(dir.path(), b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert!(!dir.path().join("sub").exists(), "{b}");
    }
}

/// A write through one name of a hard-linked file, read back through the other: TLC reads
/// what it wrote (exit 0)
#[cfg(unix)]
const LINKED: &str = r#"---- MODULE Rp ----
EXTENDS TLC, Json
VARIABLE x
ASSUME JsonSerialize("state.json", <<1>>)
ASSUME JsonDeserialize("link.json") = <<1>>
Init == x = 0
Next == UNCHANGED x
====
"#;

#[cfg(unix)]
#[test]
fn a_write_through_one_hard_link_is_read_through_the_other() {
    for b in BACKENDS {
        let dir = workdir(LINKED, "INIT Init\nNEXT Next\n", |d| {
            std::fs::write(d.join("state.json"), "[0]").expect("write state.json");
            std::fs::hard_link(d.join("state.json"), d.join("link.json")).expect("link");
        });
        let (code, v) = check(dir.path(), b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(read(dir.path(), "link.json"), "[1]", "{b}");
    }
}

/// Startup runs a process whose command names the clock, and an invariant then fails: the
/// ALIAS of that state runs nothing again, where the clock would name another command (exit
/// 12, `n = 0`, one run)
#[cfg(unix)]
const TIMED: &str = r#"---- MODULE Rp ----
EXTENDS Naturals, TLC, IOUtils
VARIABLE x
ASSUME IOExec(<<"sh", "-c", "echo run >> log.txt", ToString(JavaTime)>>).exitValue = 0
Init == x = 0
Next == x' = x
Inv == x # 0
Al == [n |-> x]
====
"#;

#[cfg(unix)]
#[test]
fn an_after_check_evaluation_never_runs_a_startup_process_again() {
    for b in BACKENDS {
        let dir = workdir(
            TIMED,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
            |_| {},
        );
        let (code, v) = check(dir.path(), b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"], json!({"property": "Inv"}), "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 1, "{b}: {v}");
        assert_eq!(trace[0]["vars"], json!({"n": 0}), "{b}: {v}");
        assert_eq!(read(dir.path(), "log.txt"), "run\n", "{b}");
    }
}

/// An ASSUME reads a file, the next replaces it and a third reads what was written: each read
/// sees the file as it stands there, whichever engine searches after (exit 0)
#[test]
fn a_replayed_run_reads_what_the_first_run_read() {
    let spec = r#"---- MODULE Rp ----
EXTENDS Naturals, Json
VARIABLE x
ASSUME JsonDeserialize("d.json") = <<0>>
ASSUME JsonSerialize("d.json", <<1>>)
ASSUME JsonDeserialize("d.json") = <<1>>
Init == x = 0
Next == x' = x
Inv == TRUE
====
"#;
    for b in BACKENDS {
        let dir = workdir(spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n", |d| {
            std::fs::write(d.join("d.json"), "[0]").expect("write d.json");
        });
        let (code, v) = check(dir.path(), b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{b}: {v}");
        assert_eq!(v["stats"]["generated"], 2, "{b}: {v}");
        let written = std::fs::read_to_string(dir.path().join("d.json")).expect("read d.json");
        assert_eq!(written, "[1]", "{b}");
    }
}
