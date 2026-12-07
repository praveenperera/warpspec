//! `warpspec sany` and `warpspec java` end to end: SANY's verdicts, exit codes and error
//! locations on the modules in `tests/specs/sany`, module lookup through the built-in
//! CommunityModules, `--lib`, `TLA_PATH` and `-DTLA-Library`, and `java` command lines
//! dispatched to `warpspec tlc`, `warpspec sany` and `warpspec pcal`
//!
//! The exit codes and locations are SANY's (tla2tools.jar, `tla2sany.SANY -error-codes`): 0
//! for an accepted spec, 4 for a semantic error and 255 for a spec that is missing or does not
//! parse

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::{Value, json};

use harness::{cache_dir, json, repo, stdout};

const DIR: &str = "cli/tests/specs/sany";

fn warpspec(cmd: &str, args: &[&str]) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    c.arg(cmd)
        .args(args)
        .env_remove("TLA_PATH")
        .current_dir(repo());
    c
}

fn sany(args: &[&str]) -> Output {
    warpspec("sany", args).output().expect("run warpspec sany")
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn spec(name: &str) -> String {
    format!("{DIR}/{name}")
}

#[test]
fn accepted_specs_exit_zero_silently() {
    let lib = spec("lib");
    for args in [
        vec![spec("Valid.tla")],
        // SANY adds the extension a bare name lacks
        vec![spec("Valid")],
        // CommunityModules are built in
        vec![spec("Community.tla")],
        vec!["--lib".into(), lib.clone(), spec("UsesLib.tla")],
        vec![
            format!("--lib={lib}"),
            "-error-codes".into(),
            spec("UsesLib"),
        ],
        vec![spec("Valid.tla"), spec("Community.tla")],
    ] {
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let out = sany(&args);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {}", stderr(&out));
        assert_eq!((stdout(&out), stderr(&out)), (String::new(), String::new()));
    }

    let out = warpspec("sany", &[&spec("UsesLib.tla")])
        .env("TLA_PATH", spec("lib"))
        .output()
        .expect("run warpspec sany");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));

    // a spec whose path starts with a dash, after `--`, and an extension in capitals
    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::create_dir_all(dir.path().join("-spec")).expect("create -spec");
    std::fs::copy(
        repo().join(spec("Valid.tla")),
        dir.path().join("-spec/Valid.tla"),
    )
    .expect("copy Valid.tla");
    let upper = std::fs::read_to_string(repo().join(spec("Valid.tla")))
        .expect("read Valid.tla")
        .replace("MODULE Valid", "MODULE Upper");
    std::fs::write(dir.path().join("Upper.TLA"), upper).expect("write Upper.TLA");
    for args in [
        &["--", "-spec/Valid.tla"][..],
        &["--", "-spec/Valid"],
        &["Upper.TLA"],
    ] {
        let out = warpspec("sany", args)
            .current_dir(dir.path())
            .output()
            .expect("run warpspec sany");
        assert_eq!(out.status.code(), Some(0), "{args:?}: {}", stderr(&out));
    }
}

#[test]
fn errors_exit_with_sanys_codes_at_their_locations() {
    let cases: &[(&[&str], i32, &str)] = &[
        (
            &["cli/tests/specs/sany/ParseError.tla"],
            255,
            "cli/tests/specs/sany/ParseError.tla:6:1: parse error in module ParseError: was expecting an expression, encountered \"====\"\n",
        ),
        (
            &["-error-codes", "cli/tests/specs/sany/SemanticError"],
            4,
            "cli/tests/specs/sany/SemanticError.tla:5:14: semantic error in module SemanticError: Unknown operator: `y'.\n",
        ),
        // a module in a --lib directory that fails to parse is reported in its own file
        (
            &[
                "--lib",
                "cli/tests/specs/sany/lib",
                "cli/tests/specs/sany/UsesBroken.tla",
            ],
            255,
            "cli/tests/specs/sany/lib/Broken.tla:4:1: parse error in module Broken: was expecting an expression, encountered \"====\"\n",
        ),
        (
            &["cli/tests/specs/sany/UsesLib.tla"],
            255,
            "cli/tests/specs/sany/UsesLib.tla: load error in module UsesLib: cannot find source file for module Helper imported in module UsesLib\n",
        ),
        (
            &["cli/tests/specs/sany/Missing"],
            255,
            "cli/tests/specs/sany/Missing.tla: load error in module Missing: cannot read cli/tests/specs/sany/Missing.tla\n",
        ),
        // SANY stops at the first spec rejected, so the parse error is never reached
        (
            &[
                "cli/tests/specs/sany/SemanticError.tla",
                "cli/tests/specs/sany/Valid.tla",
                "cli/tests/specs/sany/ParseError.tla",
            ],
            4,
            "cli/tests/specs/sany/SemanticError.tla:5:14: semantic error in module SemanticError: Unknown operator: `y'.\n",
        ),
        // SANY's own Bags does not extend TLC, so Assert is unknown
        (
            &["cli/tests/specs/sany/UsesBags.tla"],
            4,
            "cli/tests/specs/sany/UsesBags.tla:4:6: semantic error in module UsesBags: Unknown operator: `Assert'.\n",
        ),
    ];
    for (args, code, err) in cases {
        let out = sany(args);
        assert_eq!(out.status.code(), Some(*code), "{args:?}: {}", stderr(&out));
        assert_eq!(stderr(&out), *err, "{args:?}");
        assert_eq!(stdout(&out), "", "{args:?}");
    }
}

#[test]
fn json_reports_each_spec_checked() {
    let out = sany(&["--json", &spec("Valid.tla"), &spec("SemanticError.tla")]);
    assert_eq!(out.status.code(), Some(4));
    assert_eq!(stderr(&out), "");
    assert_eq!(
        json(&out),
        json!({
            "accepted": false,
            "exit_code": 4,
            "specs": [
                {
                    "spec": "cli/tests/specs/sany/Valid.tla",
                    "module": "Valid",
                    "accepted": true,
                    "errors": [],
                    "warnings": [],
                },
                {
                    "spec": "cli/tests/specs/sany/SemanticError.tla",
                    "module": "SemanticError",
                    "accepted": false,
                    "errors": [{
                        "phase": "semantic",
                        "module": "SemanticError",
                        "file": "cli/tests/specs/sany/SemanticError.tla",
                        "range": {"begin_line": 5, "begin_col": 14, "end_line": 5, "end_col": 14},
                        "message": "Unknown operator: `y'.",
                    }],
                    "warnings": [],
                },
            ],
        })
    );

    let out = sany(&["--json", &spec("ParseError.tla")]);
    assert_eq!(out.status.code(), Some(255));
    let v = json(&out);
    assert_eq!(v["exit_code"], 255);
    assert_eq!(
        v["specs"][0]["errors"][0]["range"],
        json!({"begin_line": 6, "begin_col": 1, "end_line": 6, "end_col": 4})
    );

    // a bad command line still gives one JSON object
    let out = sany(&["--json", "-S", &spec("Valid.tla")]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["accepted"], false);
    assert_eq!(v["specs"], Value::Array(Vec::new()));
    assert!(v["error"].as_str().is_some_and(|e| e.contains("-S")), "{v}");
}

/// A cycle among modules is reported in the file of the module it is found at
#[test]
fn a_cycle_names_its_file() {
    let out = sany(&["--json", &spec("cycle/CycleA.tla")]);
    assert_eq!(out.status.code(), Some(255), "{}", stdout(&out));
    let v = json(&out);
    let error = &v["specs"][0]["errors"][0];
    assert_eq!(error["phase"], "load", "{v}");
    assert!(
        error["message"]
            .as_str()
            .is_some_and(|m| m.contains("circular dependency")),
        "{v}"
    );
    let file = error["file"].as_str().expect("a file");
    assert!(
        [
            "cli/tests/specs/sany/cycle/CycleA.tla",
            "cli/tests/specs/sany/cycle/CycleB.tla"
        ]
        .contains(&file),
        "{v}"
    );
}

#[test]
fn java_runs_sany() {
    let java = |args: &[&str]| warpspec("java", args).output().expect("run warpspec java");
    let out = java(&[
        "-XX:+UseParallelGC",
        "-cp",
        "/nonexistent/tla2tools.jar",
        "tla2sany.SANY",
        &spec("Valid.tla"),
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    // SANY's banner and progress, which tools read to tell that SANY ran and passed
    assert_eq!(
        stdout(&out),
        format!(
            "\n****** SANY2 Version 2.2 (warpspec sany)\n\nParsing file {}\nParsing file (built-in) Naturals.tla\nParsing file (built-in) Sequences.tla\nSemantic processing of module Naturals\nSemantic processing of module Sequences\nSemantic processing of module Valid\n",
            spec("Valid.tla")
        )
    );

    // the same exit code and stderr as warpspec sany
    for spec in [spec("SemanticError.tla"), spec("ParseError.tla")] {
        let shim = java(&[
            "-cp",
            "tla2tools.jar",
            "tla2sany.SANY",
            "-error-codes",
            &spec,
        ]);
        let direct = sany(&["-error-codes", &spec]);
        assert_ne!(direct.status.code(), Some(0));
        assert_eq!(shim.status.code(), direct.status.code(), "{spec}");
        assert_eq!(stderr(&shim), stderr(&direct), "{spec}");
    }

    // -DTLA-Library is the search path, as --lib is
    let lib = format!("-DTLA-Library={}", spec("lib"));
    let out = java(&["-cp", "t.jar", &lib, "tla2sany.SANY", &spec("UsesLib.tla")]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    let out = java(&["-cp", "t.jar", "tla2sany.SANY", &spec("UsesLib.tla")]);
    assert_eq!(out.status.code(), Some(255), "{}", stderr(&out));
}

#[test]
fn java_refuses_other_main_classes() {
    for (args, says) in [
        (&["-cp", "t.jar", "tlc2.REPL"][..], "not tlc2.REPL"),
        (&["-cp", "t.jar"], "missing the main class"),
        (&["-jar", "other.jar", "S"], "cannot tell the main class"),
        (
            &["-bogus", "tlc2.TLC", "S"],
            "unrecognized java option: -bogus",
        ),
    ] {
        let out = warpspec("java", args).output().expect("run warpspec java");
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert!(stderr(&out).contains(says), "{args:?}: {}", stderr(&out));
        assert_eq!(stdout(&out), "", "{args:?}");
    }
}

#[test]
fn java_runs_pcal() {
    // the same translation into two copies, one through pcal.trans's java command line
    let fixture = repo().join("pcal/tests/fixtures/CMultiProc.tla");
    let [java, direct] = [(); 2].map(|()| {
        let dir = tempfile::tempdir().unwrap();
        std::fs::copy(&fixture, dir.path().join("CMultiProc.tla")).unwrap();
        dir
    });
    let run = |dir: &Path, cmd: &str, args: &[&str]| {
        let out = warpspec(cmd, args)
            .current_dir(dir)
            .output()
            .expect("run warpspec");
        assert!(out.status.success(), "{cmd} {args:?}: {}", stderr(&out));
        out
    };
    let via_java = run(
        java.path(),
        "java",
        &[
            "-cp",
            "tla2tools.jar",
            "pcal.trans",
            "-wf",
            "-nocfg",
            "CMultiProc",
        ],
    );
    let via_pcal = run(direct.path(), "pcal", &["-wf", "-nocfg", "CMultiProc"]);
    assert_eq!(stdout(&via_java), stdout(&via_pcal));
    let read = |dir: &tempfile::TempDir| {
        std::fs::read_to_string(dir.path().join("CMultiProc.tla")).unwrap()
    };
    assert!(
        read(&java).contains("\\* BEGIN TRANSLATION"),
        "{}",
        read(&java)
    );
    assert_eq!(read(&java), read(&direct));
    assert!(!java.path().join("CMultiProc.cfg").exists());

    // pcal.trans's command line is held to `warpspec pcal`'s options
    let out = warpspec("java", &["-cp", "t.jar", "pcal.trans", "-bogus", "S"])
        .output()
        .expect("run warpspec java");
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("unexpected argument") && err.contains("Usage: pcal.trans"),
        "{err}"
    );
}

/// `warpspec CMD ARGS` checking on the CPU, sharing the tests' generator and cache
fn checking(cmd: &str, args: &[&str]) -> Output {
    warpspec(cmd, args)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec")
}

/// TLC's output without what depends on the clock: the line that times the run, and every
/// timestamp, such as `Starting... (2026-12-04 03:26:40)`, which two runs may print a second
/// apart
fn untimed(o: &Output) -> String {
    stdout(o)
        .lines()
        .filter(|l| !l.starts_with("Finished in "))
        .map(|l| format!("{}\n", mask_timestamps(l)))
        .collect()
}

/// `line` with each `YYYY-MM-DD HH:MM:SS` replaced by `<time>`
fn mask_timestamps(line: &str) -> String {
    const SHAPE: &[u8] = b"dddd-dd-dd dd:dd:dd";
    let fits = |b: &[u8]| {
        b.len() >= SHAPE.len()
            && SHAPE.iter().zip(b).all(|(&want, &got)| match want {
                b'd' => got.is_ascii_digit(),
                _ => got == want,
            })
    };
    let bytes = line.as_bytes();
    let (mut out, mut at) = (String::new(), 0);
    let mut i = 0;
    while i < bytes.len() {
        if fits(&bytes[i..]) {
            out.push_str(&line[at..i]);
            out.push_str("<time>");
            i += SHAPE.len();
            at = i;
        } else {
            i += 1;
        }
    }
    out.push_str(&line[at..]);
    out
}

#[test]
fn masks_timestamps() {
    assert_eq!(
        mask_timestamps("Starting... (2026-12-04 03:26:40) at 2026-12-04 03:26:41."),
        "Starting... (<time>) at <time>."
    );
    assert_eq!(mask_timestamps("4 states generated"), "4 states generated");
}

#[test]
fn java_runs_tlc() {
    let jvm = ["-XX:+UseParallelGC", "-cp", "/nonexistent/tla2tools.jar"];
    for tlc_args in [
        &[
            "-config",
            "CounterInvariant.cfg",
            "cli/tests/specs/tlc/Counter",
        ][..],
        &["cli/tests/specs/tlc/ParseError"],
        &["-workers", "1", "cli/tests/specs/tlc/Counter.tla"],
    ] {
        let shim = checking("java", &[&jvm[..], &["tlc2.TLC"], tlc_args].concat());
        let direct = checking("tlc", tlc_args);
        assert_eq!(
            shim.status.code(),
            direct.status.code(),
            "{tlc_args:?}: {}",
            stderr(&shim)
        );
        assert_eq!(untimed(&shim), untimed(&direct), "{tlc_args:?}");
    }

    // -DTLA-Library reaches the check as --lib does
    let lib = format!("-DTLA-Library={}", spec("lib"));
    let out = checking(
        "java",
        &[&jvm[..], &[&lib, "tlc2.TLC", &spec("UsesLib")]].concat(),
    );
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}{}",
        stdout(&out),
        stderr(&out)
    );
    assert!(
        stdout(&out).contains("3 distinct states found"),
        "{}",
        stdout(&out)
    );
    let out = checking(
        "java",
        &[&jvm[..], &["tlc2.TLC", &spec("UsesLib")]].concat(),
    );
    assert_eq!(out.status.code(), Some(150), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("cannot find source file for module Helper"),
        "{}",
        stdout(&out)
    );
}

/// Where a `java` command line runs, and what it says, in the tree `java_tree` builds; `JAR`
/// stands for tla2tools.jar, which the shim never opens and real Java needs
struct JavaCase {
    /// The working directory, under the tree
    cwd: &'static str,
    args: &'static [&'static str],
    /// The exit code Java's SANY or TLC gives (tla2tools.jar, rev 40a7882)
    exit: i32,
}

const fn java_case(cwd: &'static str, args: &'static [&'static str], exit: i32) -> JavaCase {
    JavaCase { cwd, args, exit }
}

/// A module `Helper` in three places, each telling by its verdict which one was read: the
/// working directory `w1` holds one SANY accepts, the root spec's directory one with a semantic
/// error (exit 4) and `lib` one that does not parse (exit 255); `lib2` holds another accepted
/// one, `lib3` a root module `Main` whose `Dep` is only under a classpath directory's
/// `tla2sany/StandardModules`, and `tlc` a model whose `H` gives it an invariant violation
/// unless the working directory's `H` is read
const JAVA_CASES: &[JavaCase] = &[
    // SANY reads the working directory's Helper first
    java_case(
        "w1",
        &[
            "-cp",
            "JAR",
            "-DTLA-Library=../lib",
            "tla2sany.SANY",
            "-error-codes",
            "../root/Root.tla",
        ],
        0,
    ),
    // and then TLA-Library's, never the spec directory's
    java_case(
        "w0",
        &[
            "-cp",
            "JAR",
            "-DTLA-Library=../lib",
            "tla2sany.SANY",
            "-error-codes",
            "../root/Root.tla",
        ],
        255,
    ),
    java_case(
        "w0",
        &[
            "-cp",
            "JAR",
            "tla2sany.SANY",
            "-error-codes",
            "../root/Root.tla",
        ],
        255,
    ),
    // a property given twice takes its last value
    java_case(
        "w0",
        &[
            "-DTLA-Library=../lib",
            "-DTLA-Library=../lib2",
            "-cp",
            "JAR",
            "tla2sany.SANY",
            "-error-codes",
            "../root/Root.tla",
        ],
        0,
    ),
    java_case(
        "w0",
        &[
            "-DTLA-Library=../lib2",
            "-DTLA-Library=../lib",
            "-cp",
            "JAR",
            "tla2sany.SANY",
            "-error-codes",
            "../root/Root.tla",
        ],
        255,
    ),
    // a bare root module is found in TLA-Library, and its Dep on the classpath
    java_case(
        "w0",
        &[
            "-DTLA-Library=../lib3",
            "-cp",
            "../cp:JAR",
            "tla2sany.SANY",
            "-error-codes",
            "Main",
        ],
        0,
    ),
    java_case(
        "w0",
        &[
            "-DTLA-Library=../lib3",
            "-cp",
            "JAR",
            "tla2sany.SANY",
            "-error-codes",
            "Main",
        ],
        255,
    ),
    // SANY's Bags does not extend TLC
    java_case(
        "w0",
        &[
            "-cp",
            "JAR",
            "tla2sany.SANY",
            "-error-codes",
            "../root/UsesBags.tla",
        ],
        4,
    ),
    // SANY stops at the first spec rejected
    java_case(
        "root",
        &[
            "-cp",
            "JAR",
            "tla2sany.SANY",
            "-error-codes",
            "Sem.tla",
            "Parse.tla",
        ],
        4,
    ),
    // TLC reads the working directory's H before the spec directory's
    java_case(
        "tlc/w",
        &["-cp", "JAR", "tlc2.TLC", "-workers", "1", "../m/M"],
        0,
    ),
    java_case(
        "tlc/w0",
        &["-cp", "JAR", "tlc2.TLC", "-workers", "1", "../m/M"],
        12,
    ),
    // and finds a bare root spec and its cfg in TLA-Library
    java_case(
        "tlc/w0",
        &[
            "-cp",
            "JAR",
            "-DTLA-Library=../m",
            "tlc2.TLC",
            "-workers",
            "1",
            "M",
        ],
        12,
    ),
];

/// The tree the `JAVA_CASES` run in
fn java_tree() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let write = |rel: &str, text: &str| {
        let path = dir.path().join(rel);
        std::fs::create_dir_all(path.parent().expect("a parent")).expect("create a directory");
        std::fs::write(path, text).expect("write a module");
    };
    let helper = |body: &str| format!("---- MODULE Helper ----\n{body}\n====\n");
    write("w1/Helper.tla", &helper("Ok == 1"));
    std::fs::create_dir_all(dir.path().join("w0")).expect("create w0");
    write("root/Helper.tla", &helper("Bad == undefined"));
    write("lib/Helper.tla", &helper("Bad == 1 +"));
    write("lib2/Helper.tla", &helper("Ok == 2"));
    write(
        "root/Root.tla",
        "---- MODULE Root ----\nEXTENDS Helper\n====\n",
    );
    write(
        "root/UsesBags.tla",
        "---- MODULE UsesBags ----\nEXTENDS Bags\nA == Assert(TRUE, \"msg\")\n====\n",
    );
    write(
        "root/Sem.tla",
        "---- MODULE Sem ----\nA == undefined\n====\n",
    );
    write("root/Parse.tla", "---- MODULE Parse ----\nA == 1 +\n====\n");
    write(
        "lib3/Main.tla",
        "---- MODULE Main ----\nEXTENDS Dep\n====\n",
    );
    write(
        "cp/tla2sany/StandardModules/Dep.tla",
        "---- MODULE Dep ----\nV == 1\n====\n",
    );
    write(
        "tlc/m/M.tla",
        "---- MODULE M ----\nEXTENDS H\nVARIABLE x\nInit == x = V\nNext == x' = x\nInv == x = 1\n====\n",
    );
    write("tlc/m/M.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    write("tlc/m/H.tla", "---- MODULE H ----\nV == 2\n====\n");
    write("tlc/w/H.tla", "---- MODULE H ----\nV == 1\n====\n");
    std::fs::create_dir_all(dir.path().join("tlc/w0")).expect("create tlc/w0");
    dir
}

/// A case's arguments with `JAR` replaced by `jar`
fn with_jar(args: &[&str], jar: &Path) -> Vec<String> {
    args.iter()
        .map(|a| a.replace("JAR", &jar.to_string_lossy()))
        .collect()
}

#[test]
fn java_looks_up_modules_as_java_does() {
    let tree = java_tree();
    for c in JAVA_CASES {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("java")
            .args(with_jar(c.args, Path::new("/nonexistent/tla2tools.jar")))
            .current_dir(tree.path().join(c.cwd))
            .env_remove("TLA_PATH")
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .output()
            .expect("run warpspec java");
        assert_eq!(
            out.status.code(),
            Some(c.exit),
            "{} {:?}: {}{}",
            c.cwd,
            c.args,
            stdout(&out),
            stderr(&out)
        );
    }
}

/// tla2tools.jar, when it is at hand with a `java` to run it
fn tla2tools_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

/// The exit codes of `JAVA_CASES` and of the fixtures are those of Java's SANY and TLC; with
/// tla2tools.jar at hand (`TLA2TOOLS_JAR`, or `tools/tla2tools.jar`), this checks them
#[test]
fn the_java_codes_are_javas() {
    let Some(jar) = tla2tools_jar() else {
        eprintln!("skipped: no tla2tools.jar (set TLA2TOOLS_JAR, or put it in tools/) or no java");
        return;
    };
    let jar = std::path::absolute(&jar).expect("an absolute path");
    let tree = java_tree();
    let meta = tempfile::tempdir().expect("a temporary directory");
    for (i, c) in JAVA_CASES.iter().enumerate() {
        let mut args = with_jar(c.args, &jar);
        // TLC writes its states and trace specs beside the spec unless told otherwise
        if let Some(at) = args.iter().position(|a| a == "tlc2.TLC") {
            let metadir = meta.path().join(i.to_string());
            args.splice(
                at + 1..at + 1,
                [
                    "-noGenerateSpecTE".to_string(),
                    "-metadir".to_string(),
                    metadir.to_string_lossy().into_owned(),
                ],
            );
        }
        let out = Command::new("java")
            .args(&args)
            .current_dir(tree.path().join(c.cwd))
            .output()
            .expect("run java");
        assert_eq!(
            out.status.code(),
            Some(c.exit),
            "java {args:?} in {}: {}",
            c.cwd,
            stdout(&out)
        );
    }
    // and the fixtures' codes, which `warpspec sany` gives with the same specs
    for (fixture, exit) in [
        ("Valid.tla", 0),
        ("ParseError.tla", 255),
        ("SemanticError.tla", 4),
        ("UsesBags.tla", 4),
        ("cycle/CycleA.tla", 255),
    ] {
        let path = repo().join(spec(fixture));
        let out = Command::new("java")
            .arg("-cp")
            .arg(&jar)
            .args(["tla2sany.SANY", "-error-codes"])
            .arg(path.file_name().expect("a file name"))
            .current_dir(path.parent().expect("a directory"))
            .output()
            .expect("run java");
        assert_eq!(out.status.code(), Some(exit), "{fixture}: {}", stdout(&out));
        assert_eq!(
            sany(&[&spec(fixture)]).status.code(),
            Some(exit),
            "{fixture}"
        );
    }
}
