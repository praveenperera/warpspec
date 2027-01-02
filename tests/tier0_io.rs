//! Startup's effects and the CommunityModules operators TLC computes in Java, end to end. The
//! check's one interpreter machine runs startup live, once, as TLC does: a compiled search
//! after it starts from the values startup left, and the ALIAS and POSTCONDITIONs read them, so
//! no write, process or print of startup happens twice whichever engine searches. The Java
//! fixtures reach TLC's exit code, or every CPU backend refuses with the same named reason
//! where the interpreter cannot reproduce TLC's Java
//!
//! Each check runs in a directory of its own, as the specs write and read files relative to
//! it. The counts and files are TLC 1.8.0's with CommunityModules (2026.12.04)
//!
//! The fixtures make links, file modes and named pipes, start programs found on `PATH`, and
//! compare against TLC's output on Unix, whose line separator the CSV operators write, so the
//! suite runs on Unix alone; elsewhere tier 0 refuses the process operators outright

#![cfg(unix)]

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;
use std::process::Output;

use serde_json::Value;
use tempfile::TempDir;

use harness::{counts, json, repo, stdout, tier0};

/// A directory holding `spec`'s module and cfg from `dir`, after `setup` made its files
fn workdir(dir: &str, spec: &str, setup: impl FnOnce(&Path)) -> TempDir {
    let d = tempfile::tempdir().expect("a temporary directory");
    for ext in ["tla", "cfg"] {
        std::fs::copy(
            repo().join(format!("{dir}/{spec}.{ext}")),
            d.path().join(format!("{spec}.{ext}")),
        )
        .expect("copy the fixture");
    }
    setup(d.path());
    d
}

/// `warpspec check spec.tla --cpu --no-cache` in `d` with tier 0 on, the environment `env`
/// and `more` flags
fn check(d: &Path, spec: &str, env: &[(&str, &str)], more: &[&str]) -> Output {
    let file = format!("{spec}.tla");
    let mut args = vec!["check", file.as_str(), "--cpu", "--no-cache"];
    args.extend(more);
    let mut cmd = tier0(&args);
    cmd.current_dir(d).envs(env.iter().copied());
    cmd.output().expect("run warpspec")
}

fn read(d: &Path, f: &str) -> String {
    std::fs::read_to_string(d.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"))
}

const TIER0: &str = "tests/specs/tier0";

#[test]
fn json_and_line_reads_keep_gson_field_names_and_quotes() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(
        d.join("Lenient.tla"),
        r#"---- MODULE Lenient ----
EXTENDS Json
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ JsonDeserialize("single") = [a |-> "x", b |-> 1]
       /\ ndJsonDeserialize("many") = <<[a |-> "x", b |-> 1], "a'\"b">>
====
"#,
    )
    .unwrap();
    std::fs::write(d.join("Lenient.cfg"), "INIT Init NEXT Next INVARIANT Inv").unwrap();
    std::fs::write(d.join("single"), "{a: 'x', b: 1}").unwrap();
    std::fs::write(d.join("many"), "{a: 'x', b: 1}\r\n\r\n'a\\'\"b'\n").unwrap();
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let out = check(d, "Lenient", &[], &["--cpu-backend", backend, "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 2, "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{backend}: {v}");
    }
}

#[test]
fn a_record_read_from_json_sizes_init_and_is_written_back() {
    let spec = r#"---- MODULE ReadWrite ----
EXTENDS Naturals, Json, CSV
VARIABLE x
In == JsonDeserialize("in.json")
ASSUME In = [n |-> 2, xs |-> <<1, 2>>]
ASSUME /\ JsonSerialize("out.json", <<In.n, In.xs>>)
       /\ JsonDeserialize("out.json") = <<2, <<1, 2>>>>
ASSUME CSVWrite("%1$s#%2$s", <<In.n, {3}>>, "out.csv")
Init == x \in 1 .. In.n
Next == x' = x
Inv == TRUE
====
"#;
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("ReadWrite.tla"), spec).unwrap();
        std::fs::write(
            d.join("ReadWrite.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .unwrap();
        std::fs::write(d.join("in.json"), r#"{"n": 2, "xs": [1, 2]}"#).unwrap();
        let out = check(d, "ReadWrite", &[], &["--cpu-backend", backend, "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (2, 4, 1), "{backend}: {v}");
        assert_eq!(read(d, "out.json"), "[2,[1,2]]", "{backend}");
        assert_eq!(read(d, "out.csv"), "2#{3}\n", "{backend}");
    }
}

#[test]
fn formatting_must_succeed_before_writing_or_starting_a_process() {
    // TLC raises an evaluation error from Init and an assumption error at startup; startup
    // runs on the interpreter machine for every backend, and the JIT alone stops at a write
    // in Init, which no compiled search makes
    let cases = [
        (
            "CSV",
            r#"Init == x = CSVWrite("%1$s", <<{1,"a"}>>, "out.csv")"#,
            75,
        ),
        (
            "CSV",
            r#"Init == x = CSVWriteRecord([k |-> {1,"a"}], ",", TRUE, "out.csv")"#,
            75,
        ),
        (
            "CSV, TLC",
            r#"Init == x = 1
ASSUME CSVWrite("%1$s", <<({1,"a"} :> 0)>>, "out.csv")"#,
            10,
        ),
        (
            "IOUtils",
            r#"Init == x = 1
ASSUME IOEnvExec([K |-> {1,"a"}], <<"touch", "ran">>).exitValue = 0"#,
            10,
        ),
        // a function key retains its original field order through deep normalization;
        // the interpreter preserves TLC's written record order and writes TLC's exact line
        (
            "CSV, TLC",
            r#"Init == x = 1
ASSUME [aa_first |-> 0] = [aa_first |-> 0]
ASSUME CSVWrite("%1$s", <<([zz_second |-> 1, aa_first |-> 2] :> 0)>>, "out.csv")"#,
            0,
        ),
        (
            "CSV, TLC",
            r#"Init == x = 1
ASSUME [aa_first |-> 0] = [aa_first |-> 0]
ASSUME CSVWriteRecord([k |-> ([zz_second |-> 1, aa_first |-> 2] :> 0)], ";", FALSE, "out.csv")"#,
            0,
        ),
    ];
    for (modules, body, expected) in cases {
        for backend in ["interp", "auto", "jit"] {
            let d = tempfile::tempdir().unwrap();
            let spec = format!(
                "---- MODULE Main ----\nEXTENDS {modules}\nVARIABLE x\n{body}\nNext == x' = x\n====\n"
            );
            std::fs::write(d.path().join("Main.tla"), spec).unwrap();
            std::fs::write(d.path().join("Main.cfg"), "INIT Init\nNEXT Next\n").unwrap();
            let out = check(d.path(), "Main", &[], &["--cpu-backend", backend, "--json"]);
            let report = json(&out);
            let code = if backend == "jit" && body.starts_with("Init == x = CSV") {
                1
            } else {
                expected
            };
            assert_eq!(out.status.code(), Some(code), "{backend} {body}: {report}");
            if code == 0 {
                assert_eq!(
                    std::fs::read_to_string(d.path().join("out.csv")).unwrap(),
                    "([zz_second |-> 1, aa_first |-> 2] :> 0)\n",
                    "{backend} {body}: {report}"
                );
                assert!(!d.path().join("ran").exists(), "{backend} {body}: ran");
            } else {
                if code == 1 {
                    assert_eq!(report["error"]["reason"], "unsupported", "{report}");
                } else {
                    assert_eq!(
                        report["error"]["kind"],
                        if code == 75 {
                            "init_evaluation"
                        } else {
                            "assumption"
                        },
                        "{report}"
                    );
                }
                for path in ["out.csv", "ran"] {
                    assert!(!d.path().join(path).exists(), "{backend} {body}: {path}");
                }
            }
        }
    }
}

#[test]
fn a_compiled_check_starts_from_startup_s_one_run_of_its_effects() {
    for (more, engine) in crate::harness::active_rows(
        [
            (&["--json"][..], "jit"),
            (&["--json", "--cpu-backend", "jit"], "jit"),
            (&["--json", "--cpu-backend", "rustc"], "rustc"),
        ],
        |row| row.1,
    ) {
        let d = workdir(TIER0, "IoWrites", |_| {});
        let out = check(d.path(), "IoWrites", &[], more);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{more:?}: {v}");
        assert_eq!(v["cpu_backend"], engine, "{more:?}: {v}");
        assert_eq!(counts(&v), (3, 4, 3), "{more:?}");
        assert_eq!(
            v["prints"],
            serde_json::json!(["\"ran\\n\""]),
            "{more:?}: {v}"
        );
        // one row and one run: the compiled search repeated neither
        assert_eq!(read(d.path(), "log.csv"), "1#\"a\"\n", "{more:?}");
        assert_eq!(read(d.path(), "runs.txt"), "ran\n", "{more:?}");
    }
}

#[test]
fn the_interpreter_alone_makes_each_write_once() {
    for extra in [&[][..], &["--tlc-ints"]] {
        let d = workdir(TIER0, "IoWrites", |_| {});
        let out = check(
            d.path(),
            "IoWrites",
            &[],
            &[&["--json", "--cpu-backend", "interp"][..], extra].concat(),
        );
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["cpu_backend"], "interp", "{v}");
        assert_eq!(counts(&v), (3, 4, 3));
        assert_eq!(v["prints"], serde_json::json!(["\"ran\\n\""]), "{v}");
        assert_eq!(read(d.path(), "log.csv"), "1#\"a\"\n");
        assert_eq!(read(d.path(), "runs.txt"), "ran\n");
    }
}

/// Whether the default backend fell back to the interpreter after the compiler declined
fn fell_back(v: &Value) -> bool {
    v["cpu_backend"] == "interp"
        && v["notes"].as_array().is_some_and(|n| {
            n.iter()
                .any(|n| n.as_str().is_some_and(|n| n.contains("unsupported")))
        })
}

#[test]
fn a_fallback_redoes_nothing_startup_did() {
    // the compiler refuses the sets of no bound, and the interpreter searches from where the
    // machine's startup left off, writing nothing again
    let d = workdir(TIER0, "FallbackWrite", |_| {});
    let out = check(d.path(), "FallbackWrite", &[], &["--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert!(fell_back(&v), "{v}");
    assert_eq!(counts(&v), (6, 7, 6), "{v}");
    assert_eq!(read(d.path(), "out.csv"), "1\n");

    // a read and a print change nothing, and print once
    let d = workdir(TIER0, "FallbackRead", |p| {
        std::fs::write(p.join("in.csv"), "a\nb\n").expect("write in.csv")
    });
    let out = check(d.path(), "FallbackRead", &[], &["--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert!(fell_back(&v), "{v}");
    assert_eq!(counts(&v), (6, 7, 6));
    assert_eq!(v["prints"], serde_json::json!(["2"]), "{v}");
}

#[test]
fn the_interpreter_computes_each_startup_definition_once_as_tlc_does() {
    // only the interpreter: the generator writes out.csv twice and looks for echo on the
    // child's PATH
    let d = workdir(TIER0, "StartupCached", |_| {});
    let out = check(
        d.path(),
        "StartupCached",
        &[],
        &["--json", "--cpu-backend", "interp"],
    );
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (1, 2, 1));
    assert_eq!(v["prints"], serde_json::json!(["\"ok\\n\""]), "{v}");
    assert_eq!(read(d.path(), "out.csv"), "1\n");

    // TLC writes out.csv for the cfg's substitution, then again for each definition in
    // module order, and so does the interpreter: TLC leaves the lines 2, 1 and 2
    let d = workdir(TIER0, "StartupSubstituted", |_| {});
    let out = check(
        d.path(),
        "StartupSubstituted",
        &[],
        &["--json", "--cpu-backend", "interp"],
    );
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (1, 2, 1));
    assert_eq!(read(d.path(), "out.csv"), "2\n1\n2\n");
}

/// What `--cpu-backend interp` gives for a fixture: TLC's exit code, or a refusal naming why
#[derive(Clone, Copy, Debug)]
enum Interp {
    Exits(i32),
    Refuses(&'static str),
}

/// The fixtures of the generator's Java operators, each with TLC's exit code and what the
/// interpreter gives
const FIXTURES: &[(&str, &str, i32, Interp)] = &[
    // CSVRead of multiple rows whose columns are out of TLC's name order shares one mutable
    // names array in TLC's Java, so normalizing one row swaps the other rows' fields
    (
        "tests/specs",
        "CommunityIO",
        0,
        Interp::Refuses("CSVRead of 3 lines whose columns are not in TLC's order of their names"),
    ),
    ("tests/specs", "CommunityViz", 0, Interp::Exits(0)),
    ("tests/specs", "CommunityCBOR", 0, Interp::Exits(0)),
    ("tests/specs", "CommunityIOEdges", 0, Interp::Exits(0)),
    ("tests/specs/review", "AnyPrints", 10, Interp::Exits(10)),
    ("tests/specs/review", "CborDeep", 0, Interp::Exits(0)),
    (
        "tests/specs/review",
        "CborSetUnordered",
        10,
        Interp::Exits(10),
    ),
    ("tests/specs/review", "CborSetOrdered", 0, Interp::Exits(0)),
    ("tests/specs/review", "ChiSquareZero", 10, Interp::Exits(10)),
    // IOExec's record printed whole by ToString, in the Java's order of its fields
    (
        "tests/specs/review",
        "ExecShapeBuilt",
        0,
        Interp::Refuses("result record taken whole"),
    ),
    // a record literal keeps its written order, so ToString prints it as TLC does
    (
        "tests/specs/review",
        "ExecShapeLiteral",
        10,
        Interp::Exits(10),
    ),
    (
        "tests/specs/review",
        "CounterExampleLiteral",
        10,
        Interp::Exits(10),
    ),
    // {1, "a"}, which TLC sorts only once SetToSeq compares its members
    ("tests/specs/review", "SetToSeqMixed", 10, Interp::Exits(10)),
    (
        "tests/specs/review",
        "SetToSeqInterned",
        0,
        Interp::Exits(0),
    ),
    ("tests/specs/review", "SetToSeqSparse", 0, Interp::Exits(0)),
    (
        "tests/specs/review",
        "SvgComputedNames",
        0,
        Interp::Exits(0),
    ),
    ("tests/specs/review", "TextErrors", 0, Interp::Exits(0)),
    ("tests/specs/review", "JavaParity", 0, Interp::Exits(0)),
    ("tests/specs/review", "StartupEffects", 0, Interp::Exits(0)),
    ("tests/specs/review", "TextLinks", 0, Interp::Exits(0)),
];

/// The files `spec`'s check reads, as `tests/check.rs` makes them; false where this
/// user can write a read-only file, as root can, so TLC too would write it
fn setup(spec: &str, d: &Path) -> bool {
    let write = |f: &str, b: &[u8]| std::fs::write(d.join(f), b).expect("write a file");
    match spec {
        "CommunityIOEdges" => {
            std::fs::create_dir(d.join("adir")).expect("make adir");
            write("bad.txt", b"a\xff");
            write("over.txt", b"ab\xffcd");
        }
        "StartupEffects" => {
            write("t.txt", b"old");
            write("r.csv", b"y\n");
            write("c.cbor", &[1]);
        }
        "TextLinks" => {
            std::os::unix::fs::symlink("target.txt", d.join("dangling")).expect("link");
            write("writeonly.txt", b"old");
            set_mode(&d.join("writeonly.txt"), 0o200);
        }
        "TextErrors" => {
            for (f, b) in [
                ("f1", &b"a\xe2A"[..]),
                ("f2", b"a\xf0\x9f\x98Az"),
                ("f3", b"a\xf0\x9f"),
                ("f4", b"a\xf5A"),
                ("f5", b"a\xc3A"),
                ("f6", b"a\xed\xa0\x80z"),
                ("f7", b"a\xe0\x80\x80z"),
                ("f8", b"a\xf0\x9fA"),
                ("f9", b"a\xe0\x80"),
                ("f10", b"a\xf4\x90\x80\x80z"),
                ("f11", b"a\xc0\x80"),
                ("f12", b"a\xf0\x80"),
                ("trunc", b"a\xe2\x82"),
                ("mid", b"ab\xe2\x82cd"),
            ] {
                write(&format!("{f}.txt"), b);
            }
            write("ro.txt", b"old");
            set_mode(&d.join("ro.txt"), 0o444);
            if std::fs::OpenOptions::new()
                .write(true)
                .open(d.join("ro.txt"))
                .is_ok()
            {
                return false;
            }
        }
        _ => {}
    }
    true
}

fn set_mode(f: &Path, mode: u32) {
    let mut perm = std::fs::metadata(f).expect("a file").permissions();
    std::os::unix::fs::PermissionsExt::set_mode(&mut perm, mode);
    std::fs::set_permissions(f, perm).expect("set the mode");
}

/// What the fixtures leave on disk, as TLC leaves it
fn files_as_tlc_leaves_them(spec: &str, d: &Path) {
    match spec {
        "StartupEffects" => {
            assert!(d.join("frame003.svg").exists());
            // the process sits in a definition TLC computes only where it is used
            assert!(!d.join("e.txt").exists());
        }
        "TextErrors" => assert_eq!(read(d, "ro.txt"), "old"),
        "TextLinks" => {
            assert!(!d.join("target.txt").exists());
            set_mode(&d.join("writeonly.txt"), 0o600);
            assert_eq!(read(d, "writeonly.txt"), "b");
        }
        "CommunityCBOR" => assert_eq!(
            std::fs::read(d.join("out.cbor")).expect("out.cbor"),
            [
                163, 97, 97, 131, 1, 98, 195, 169, 217, 1, 2, 130, 216, 39, 97, 109, 216, 39, 97,
                110, 97, 98, 217, 128, 232, 130, 130, 2, 245, 130, 5, 217, 1, 2, 128, 97, 99, 57,
                1, 43
            ]
        ),
        _ => {}
    }
}

#[test]
fn java_fixtures_reach_tlcs_exit_code_or_the_interpreter_s_refusal_under_auto() {
    for &(dir, spec, tlc, interp) in FIXTURES {
        let mut writable = true;
        let d = workdir(dir, spec, |p| writable = setup(spec, p));
        if !writable {
            continue;
        }
        let out = check(d.path(), spec, &[], &["--json"]);
        let v = json(&out);
        match interp {
            Interp::Exits(_) => {
                assert_eq!(out.status.code(), Some(tlc), "{spec}: {v}");
                if tlc == 0 {
                    files_as_tlc_leaves_them(spec, d.path());
                }
            }
            // startup runs on the interpreter machine whatever searches after it, so a
            // refusal there is every backend's
            Interp::Refuses(why) => {
                assert_eq!(out.status.code(), Some(1), "{spec}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or("");
                assert!(message.contains(why), "{spec}: {v}");
            }
        }
    }
}

#[test]
fn java_fixtures_reach_tlcs_exit_code_or_a_named_refusal_under_interp() {
    for &(dir, spec, tlc, interp) in FIXTURES {
        let mut writable = true;
        let d = workdir(dir, spec, |p| writable = setup(spec, p));
        if !writable {
            continue;
        }
        let out = check(d.path(), spec, &[], &["--cpu-backend", "interp"]);
        let text = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
        match interp {
            Interp::Exits(code) => {
                assert_eq!(code, tlc, "{spec}: the table holds TLC's code");
                assert_eq!(out.status.code(), Some(code), "{spec}: {text}");
                if code == 0 {
                    files_as_tlc_leaves_them(spec, d.path());
                }
            }
            Interp::Refuses(why) => {
                assert_eq!(out.status.code(), Some(1), "{spec}: {text}");
                assert!(text.contains(why), "{spec}: {text}");
            }
        }
    }
}

/// `name \in DOMAIN IOEnv` asks whether one variable is set, without the whole record TLC
/// interns in a Java hash map's order: TLC finds 1 state with `WARPSPEC_ENV_K` unset and 3
/// with it set to 3 (2026.12.07), and tier 0 alone does too
#[test]
fn membership_in_the_environment_s_names_reads_one_variable() {
    for (k, want) in [(None, (1, 2, 1)), (Some("3"), (3, 4, 3))] {
        let d = workdir(TIER0, "EnvDomain", |_| {});
        let mut cmd = tier0(&[
            "check",
            "EnvDomain.tla",
            "--cpu-backend",
            "interp",
            "--no-cache",
            "--json",
        ]);
        cmd.current_dir(d.path()).env_remove("WARPSPEC_ENV_UNSET");
        match k {
            Some(k) => cmd.env("WARPSPEC_ENV_K", k),
            None => cmd.env_remove("WARPSPEC_ENV_K"),
        };
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "K={k:?}: {v}");
        assert_eq!(counts(&v), want, "K={k:?}");
    }
}

/// A named pipe gives what it holds to one reader, and TLC opens one again each time it
/// evaluates a read of it (fed once, TLC 1.8.0 blocks on `FifoRead`; fed three times, it
/// counts 4 records), so no engine reproduces its verdict: a cold check, the interpreter
/// alone and the compiled check each refuse the spec, and none opens the pipe first, which
/// would take what TLC or the engine after it reads
#[test]
fn a_named_pipe_is_refused_before_any_engine_reads_it() {
    for more in [
        &["--json"][..],
        &["--json", "--cpu-backend", "interp"],
        &["--json", "--cpu-backend", "jit"],
    ] {
        let d = workdir(TIER0, "FifoRead", |d| {
            let made = std::process::Command::new("mkfifo")
                .arg(d.join("in.fifo"))
                .status()
                .expect("run mkfifo");
            assert!(made.success(), "mkfifo");
        });
        // the writer blocks until a reader opens the pipe, so it is still running after the
        // check exactly when no engine opened it
        let mut writer = std::process::Command::new("sh")
            .args(["-c", "printf 'a\\nb\\n' > in.fifo"])
            .current_dir(d.path())
            .spawn()
            .expect("start the pipe's writer");
        let out = check(d.path(), "FifoRead", &[], more);
        let v = json(&out);
        let unread = writer.try_wait().expect("the writer's state").is_none();
        // drain the pipe so the writer ends, whatever the check did
        let left = if unread {
            read(d.path(), "in.fifo")
        } else {
            String::new()
        };
        writer.wait().expect("the writer ends");
        assert!(unread, "{more:?} opened the pipe: {v}");
        assert_eq!(left, "a\nb\n", "{more:?}");
        assert_eq!(out.status.code(), Some(1), "{more:?}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or("");
        assert!(
            message.contains("CSVRecords reading") && message.contains("which is no regular file"),
            "{more:?}: {v}"
        );
    }
}

/// TLC 1.8.0 on `AliasAfterWrite`, with `log.csv` empty: the ASSUME appends one row, and the
/// ALIAS, which counts the file's records, shows `count = 0` in both states of the trace to
/// the violated `Inv` (exit 12), as TLC evaluates it over what its startup read. The machine
/// that ran startup evaluates the ALIAS from the value startup computed, so every backend
/// writes the row once and shows TLC's trace
#[test]
fn an_alias_after_a_startup_write_sees_what_tlc_read() {
    for more in [
        &["--json"][..],
        &["--json", "--cpu-backend", "jit"],
        &["--json", "--cpu-backend", "interp"],
    ] {
        let d = workdir(TIER0, "AliasAfterWrite", |d| {
            std::fs::write(d.join("log.csv"), "").expect("an empty log")
        });
        let out = check(d.path(), "AliasAfterWrite", &[], more);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{more:?}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{more:?}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{more:?}: {v}");
        for (i, x) in ["0", "1"].into_iter().enumerate() {
            assert_eq!(trace[i]["tla"]["x"], x, "{more:?}: {v}");
            assert_eq!(trace[i]["tla"]["count"], "0", "{more:?}: {v}");
        }
        assert_eq!(read(d.path(), "log.csv"), "1\n", "{more:?}");
    }
}

/// TLC runs the command once and reaches six states. Startup ran it on the machine before the
/// compiler refused the spec, so the interpreter searching after the refusal starts from that
/// one run and gives TLC's answer
#[test]
fn a_process_before_a_compiler_refusal_runs_once() {
    let d = workdir(TIER0, "FallbackWrite", |d| {
        let tla = read(d, "FallbackWrite.tla")
            .replace("TLC, CSV", "TLC, CSV, IOUtils")
            .replace("ASSUME CSVWrite", r#"ASSUME PrintT("begin") /\ IOExec(<<"sh", "-c", "echo ran >> runs.txt">>).exitValue = 0
ASSUME CSVWrite"#);
        std::fs::write(d.join("FallbackWrite.tla"), tla).unwrap();
    });
    let out = check(d.path(), "FallbackWrite", &[], &["--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert!(fell_back(&v), "{v}");
    assert_eq!(counts(&v), (6, 7, 6), "{v}");
    assert_eq!(v["prints"], serde_json::json!(["\"begin\""]), "{v}");
    assert_eq!(read(d.path(), "runs.txt"), "ran\n");
    assert_eq!(read(d.path(), "out.csv"), "1\n");
}

/// A regular file passes the destination check. The child can open it but cannot
/// extend it, so only committing the held write fails
#[test]
fn a_failed_commit_publishes_only_a_fault_and_startup_prints() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(
        d.join("Main.tla"),
        r#"---- MODULE Main ----
EXTENDS TLC, CSV
VARIABLE x
ASSUME PrintT("startup")
Init == x = 0 /\ PrintT(x)
Next == x' = 1
Log == CSVWrite("%s", <<x>>, "held.csv")
Bad == FALSE
====
"#,
    )
    .unwrap();
    for post in ["", "POSTCONDITION Bad"] {
        std::fs::write(
            d.join("Main.cfg"),
            format!("INIT Init NEXT Next INVARIANT Log {post}"),
        )
        .unwrap();
        let out = std::process::Command::new("sh")
            .args([
                "-ec",
                r#"trap '' XFSZ
ulimit -f 0
exec "$@" "#,
                "check",
                env!("CARGO_BIN_EXE_warpspec"),
                "check",
                "Main.tla",
                "--cpu",
                "--cpu-backend",
                "interp",
                "--no-cache",
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
        let v: Value = serde_json::from_slice(&out.stdout).expect("one complete JSON report");
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["reason"], "fault", "{v}");
        assert_eq!(v["prints"], serde_json::json!(["\"startup\""]));
        for field in [
            "stats",
            "violation",
            "trace",
            "lasso_trace",
            "postcondition",
            "simulation",
            "cache",
        ] {
            assert!(v[field].is_null(), "{v}");
        }
        assert_eq!(std::fs::metadata(d.join("held.csv")).unwrap().len(), 0);
    }
}

#[test]
fn an_initial_invariant_cannot_read_a_later_register_write() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(d.join("Main.cfg"), "INIT Init NEXT Next INVARIANT Inv").unwrap();
    for seed in ["", r#"ASSUME TLCSet(1, "hello")"#] {
        std::fs::write(
            d.join("Main.tla"),
            format!(
                r#"---- MODULE Main ----
EXTENDS TLC
VARIABLE x
{seed}
Init == (x = 0) \/ (x = 1 /\ TLCSet(1, 5))
Next == x' = x
Inv == (x = 0 /\ TLCGet(1) = 0) \/ (x = 1 /\ TLCGet(1) = 5)
====
"#
            ),
        )
        .unwrap();
        for backend in crate::harness::active_backends(&["interp", "jit", "rustc", "auto"]) {
            let out = check(d, "Main", &[], &["--cpu-backend", backend, "--json"]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(75), "{backend} {seed}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation");
            assert_eq!(v["error"]["invariant"], "Inv");
            assert_eq!(harness::closing(&v)["generated"], 1);
            assert_eq!(harness::closing(&v)["distinct"], 1);
            assert_eq!(harness::closing(&v)["queue"], 1);
            assert_eq!(v["trace"].as_array().unwrap().len(), 1);
            assert_eq!(v["trace"][0]["vars"]["x"], 0);
        }
    }
}

#[test]
fn a_failed_postcondition_keeps_the_invariant_and_its_trace() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(
        d.join("Post.cfg"),
        "INIT Init NEXT Next INVARIANT Inv POSTCONDITION Bad",
    )
    .unwrap();
    std::fs::write(
        d.join("Post.tla"),
        r#"---- MODULE Post ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
Bad == Assert(FALSE, "post")
====
"#,
    )
    .unwrap();
    let out = check(d, "Post", &[], &["--cpu-backend", "interp", "--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Inv");
    assert_eq!(harness::closing(&v)["generated"], 2);
    assert_eq!(harness::closing(&v)["distinct"], 2);
    assert_eq!(v["postcondition"]["checked"][0]["outcome"], "failed");
    assert_eq!(v["trace"][0]["vars"]["x"], 0);
    assert_eq!(v["trace"][1]["vars"]["x"], 1);
}

#[test]
fn a_pruned_register_check_can_fall_back_without_running_forced_searches() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(
        d.join("Main.cfg"),
        "INIT Init NEXT Next CONSTRAINT Keep INVARIANT Inv",
    )
    .unwrap();
    std::fs::write(
        d.join("Main.tla"),
        r#"---- MODULE Main ----
EXTENDS TLC
VARIABLE x
Init == (x = 0 /\ TLCSet(1, 4)) \/ (x = 1 /\ TLCSet(1, 5))
Next == x' = x
Keep == x = 1
Inv == (x = 0 /\ TLCGet(1) = 4) \/ (x = 1 /\ TLCGet(1) = 5)
====
"#,
    )
    .unwrap();
    for backend in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
        let out = check(d, "Main", &[], &["--cpu-backend", backend, "--json"]);
        let v = json(&out);
        if backend == "auto" {
            assert_eq!(out.status.code(), Some(0), "{v}");
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(v["stats"]["distinct"], 1);
            assert_eq!(v["stats"]["generated"], 3);
        } else {
            assert_eq!(out.status.code(), Some(1), "{v}");
            assert_eq!(v["result"], "stopped");
            assert_eq!(v["error"]["reason"], "unsupported");
            assert!(v["stats"].is_null());
        }
    }
}
