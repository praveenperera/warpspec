//! End-to-end TLC protocol checks for both launchers
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn command() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .env_remove("_JAVA_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("JAVA_TOOL_OPTIONS");
    cmd
}

fn run(args: &[&str]) -> Output {
    command().args(args).output().unwrap()
}

fn frames(out: &Output, exit: i32) -> Vec<(u16, u8)> {
    let text = std::str::from_utf8(&out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(exit), "{text} {:?}", out.stderr);
    assert!(out.stderr.is_empty(), "{:?}", out.stderr);
    let mut lines = text.lines();
    let mut result = vec![];
    while let Some(start) = lines.next() {
        let (code, class) = start
            .strip_prefix("@!@!@STARTMSG ")
            .unwrap()
            .strip_suffix(" @!@!@")
            .unwrap()
            .split_once(':')
            .unwrap();
        let end = format!("@!@!@ENDMSG {code} @!@!@");
        assert!(
            lines
                .by_ref()
                .take_while(|line| !line.starts_with("@!@!@STARTMSG"))
                .any(|line| line == end),
            "{text}"
        );
        result.push((code.parse().unwrap(), class.parse().unwrap()));
    }
    result
}

#[test]
fn native_and_java_keep_the_counterexample_in_order() {
    for launcher in [
        &["tlc"][..],
        &["java", "-cp", "tla2tools.jar", "tlc2.TLC"],
        &["java", "-jar", "tla2tools.jar"],
    ] {
        let args = [
            launcher,
            &[
                "-tool",
                "-config",
                "CounterInvariant",
                "-workers",
                "1",
                "tests/specs/tlc/Counter",
            ],
        ]
        .concat();
        let out = run(&args);
        assert_eq!(
            frames(&out, 12),
            [
                (2262, 0),
                (2187, 0),
                (2220, 0),
                (2219, 0),
                (2185, 0),
                (2189, 0),
                (2190, 0),
                (2110, 1),
                (2121, 1),
                (2217, 4),
                (2217, 4),
                (2217, 4),
                (2200, 0),
                (2199, 0),
                (2194, 0),
                (2186, 0)
            ]
        );
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(text.contains("3: <Next>\nx = 2\n"));
        assert!(
            text.contains("3 states generated, 3 distinct states found, 0 states left on queue.")
        );
    }
}

#[test]
fn java_properties_reach_startup_and_only_the_last_log() {
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    fs::write(
        file("ReadProp.tla"),
        r#"---- MODULE ReadProp ----
EXTENDS TLC
VARIABLE x
ASSUME PrintT(TLCGet("-Dmodel.key"))
Init == x = 0
Next == x' = x
===="#,
    )
    .unwrap();
    fs::write(file("ReadProp.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    fs::write(file("first"), "old").unwrap();
    let out = run(&[
        "java",
        "-Dmodel.key=wrong",
        "-Dmodel.key=right",
        "tlc2.TLC",
        "-tool",
        "-userFile",
        file("first").to_str().unwrap(),
        "-userFile",
        file("last").to_str().unwrap(),
        file("ReadProp").to_str().unwrap(),
    ]);
    assert_eq!(frames(&out, 0).last(), Some(&(2186, 0)));
    assert_eq!(fs::read(file("first")).unwrap(), b"");
    assert_eq!(fs::read(file("last")).unwrap(), b"\"right\"\n");
}

#[test]
fn runtime_events_survive_compiled_cpu_preferences() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("ReadJvm");
    fs::write(
        spec.with_extension("tla"),
        r#"---- MODULE ReadJvm ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet("-Dtest.option")
Next == UNCHANGED x
Inv == x = "from-env"
===="#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for cpu in ["jit", "rustc"] {
        let out = command()
            .env("WARPSPEC_CPU_BACKEND", cpu)
            .env("JAVA_TOOL_OPTIONS", "-Dtest.option=from-env")
            .args(["java", "tlc2.TLC", "-tool"])
            .arg(&spec)
            .output()
            .unwrap();
        assert!(frames(&out, 0).contains(&(2193, 0)));
        assert!(
            String::from_utf8(out.stdout)
                .unwrap()
                .contains("2 states generated, 1 distinct states found, 0 states left on queue.")
        );

        let out = command()
            .env("WARPSPEC_CPU_BACKEND", cpu)
            .args(["tlc", "-tool", "tests/specs/tlc/PostLiveStats"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(13));
        assert!(
            String::from_utf8(out.stdout)
                .unwrap()
                .contains("1: Back to state: <Next>\n\n@!@!@ENDMSG 2122 @!@!@\n3\n2\n")
        );
    }
}

#[test]
fn bad_arguments_and_unsupported_requests_never_publish_search_results() {
    for args in [
        &["-workers", "0"][..],
        &["-fp", "131"],
        &["-maxSetSize", "0"],
        &["--max-code-mb", "17592186044416"],
        &["-postCondition", "X"],
        &["-view"],
        &["-lncheck", "off"],
    ] {
        assert_eq!(
            frames(&run(&[&["tlc", "-tool"], args, &["Missing"]].concat()), 1),
            [(2262, 0), (1102, 1)]
        );
    }
    for args in [
        &["-dfid", "2"][..],
        &["-continue"],
        &[
            "-simulate",
            "num=3",
            "-depth",
            "-1",
            "-seed",
            "-9",
            "-aril",
            "2",
        ],
        &["-generate"],
        &["-checkpoint", "1", "-metadir", "dir"],
        &["-recover", "dir"],
        &["-coverage", "0"],
        &["-dump", "dot", "file"],
        &["-dumpTrace", "json", "trace"],
        &["-difftrace"],
    ] {
        assert_eq!(
            frames(&run(&[&["tlc", "-tool"], args, &["Missing"]].concat()), 1),
            [(2262, 0), (1000, 1), (2186, 0)],
            "{args:?}"
        );
    }
}

#[test]
fn compare_with_local_tlc_when_available() {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| Path::new("tools/tla2tools.jar").into());
    let passing = run(&["tlc", "-tool", "tests/specs/tlc/Counter"]);
    assert!(frames(&passing, 0).contains(&(2193, 0)));
    assert!(
        String::from_utf8_lossy(&passing.stdout)
            .contains("4 states generated, 3 distinct states found, 0 states left on queue.")
    );
    if !jar.is_file() {
        assert!(
            std::env::var_os("TLA2TOOLS_JAR").is_none(),
            "missing jar: {}",
            jar.display()
        );
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    for (name, exit) in [
        ("Counter", 0),
        ("CounterDeadlock", 11),
        ("CounterInvariant", 12),
        ("CounterActionProperty", 13),
        ("CounterInitProperty", 13),
        ("CounterLiveness", 13),
        ("CounterAssume", 10),
        ("Prints", 0),
    ] {
        let spec = if name == "Prints" {
            "tests/specs/tlc/Prints"
        } else {
            "tests/specs/tlc/Counter"
        };
        let args = ["-tool", "-workers", "1", "-config", name, spec];
        let log = dir.path().join("user.txt");
        let oracle = Command::new("java")
            .args(["-XX:+UseParallelGC", "-cp"])
            .arg(&jar)
            .args(["tlc2.TLC", "-metadir"])
            .arg(dir.path())
            .arg("-userFile")
            .arg(&log)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(oracle.status.code(), Some(exit), "{name}: {oracle:?}");
        let codes = std::str::from_utf8(&oracle.stdout)
            .unwrap()
            .lines()
            .filter_map(|line| line.strip_prefix("@!@!@STARTMSG "))
            .map(|line| {
                let (code, class) = line.split_once(' ').unwrap().0.split_once(':').unwrap();
                (code.parse::<u16>().unwrap(), class.parse::<u8>().unwrap())
            })
            .collect::<Vec<_>>();
        let expected = fs::read(&log).unwrap();
        fs::remove_file(&log).unwrap();
        let actual = run(&[&["tlc", "-userFile", log.to_str().unwrap()][..], &args].concat());
        assert_eq!(frames(&actual, exit), codes, "{name}");
        assert_eq!(fs::read(&log).unwrap(), expected, "{name}");
    }
}

fn events(text: &str) -> Vec<&str> {
    text.lines()
        .filter_map(|line| match line {
            "\"assume\"" | "\"init\"" | "\"next\"" | "3" | "2" => Some(line),
            _ => line.strip_prefix("@!@!@STARTMSG ")?.strip_suffix(" @!@!@"),
        })
        .collect()
}

fn compare(args: &[&str], exit: i32) -> String {
    let args = [&["-tool", "-workers", "1"][..], args].concat();
    let actual = run(&[&["tlc"][..], &args].concat());
    let text = String::from_utf8(actual.stdout).unwrap();
    assert_eq!(actual.status.code(), Some(exit), "{args:?}\n{text}");
    assert!(actual.stderr.is_empty(), "{:?}", actual.stderr);
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| Path::new("tools/tla2tools.jar").into());
    if jar.is_file() {
        let dir = tempfile::tempdir().unwrap();
        let oracle = Command::new("java")
            .args(["-XX:+UseParallelGC", "-cp"])
            .arg(jar)
            .args(["tlc2.TLC", "-metadir"])
            .arg(dir.path())
            .args(&args)
            .output()
            .unwrap();
        let expected = String::from_utf8(oracle.stdout).unwrap();
        assert_eq!(oracle.status.code(), Some(exit), "{args:?}\n{expected}");
        assert_eq!(
            events(&text),
            events(&expected),
            "{args:?}\n{text}\n{expected}"
        );
        if let Some(totals) = expected
            .lines()
            .find(|l| l.ends_with("states left on queue.") && !l.starts_with("Progress"))
        {
            assert!(
                text.lines().any(|l| l == totals),
                "{args:?}: {totals}\n{text}"
            );
        }
    }
    text
}

#[test]
fn passing_properties_and_prints_follow_the_checker() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Stages");
    fs::write(
        spec.with_extension("tla"),
        r#"---- MODULE Stages ----
EXTENDS TLC
VARIABLE x
ASSUME PrintT("assume")
Init == PrintT("init") /\ x = 0
Next == PrintT("next") /\ x' = x
Good == x = 0
Live == <>(x = 0)
===="#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nPROPERTY Live Good\n",
    )
    .unwrap();
    let text = compare(&[spec.to_str().unwrap()], 0);
    assert_eq!(
        events(&text),
        [
            "2262:0",
            "2187:0",
            "2220:0",
            "2219:0",
            "2185:0",
            "2255:3",
            "2212:0",
            "\"assume\"",
            "2189:0",
            "\"init\"",
            "2190:0",
            "\"next\"",
            "2200:0",
            "2192:0",
            "2267:0",
            "2193:0",
            "2200:0",
            "2199:0",
            "2194:0",
            "2268:0",
            "2186:0",
        ]
    );
    assert!(text.contains("The formula Good is a state-level formula"));
    assert!(text.contains("satisfiability problem has 1 branches."));
    let quiet = compare(&["-nowarning", spec.to_str().unwrap()], 0);
    assert!(!events(&quiet).contains(&"2255:3"));
    assert!(quiet.contains("Finished checking temporal properties"));
}

#[test]
fn temporal_warning_and_loop_closure() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Sym");
    fs::write(
        spec.with_extension("tla"),
        r#"---- MODULE Sym ----
EXTENDS TLC
CONSTANTS a, b
VARIABLE x
Init == x \in {a,b}
Next == x' = x
Perms == Permutations({a,b})
V == x
Live == <>(x \in {a,b})
===="#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nSYMMETRY Perms\nVIEW V\nPROPERTY Live\n",
    )
    .unwrap();
    let text = compare(&[spec.to_str().unwrap()], 0);
    assert!(
        text.contains("2279:3 @!@!@\nDeclaring symmetry during liveness checking is dangerous.")
    );
    let live = compare(&["tests/specs/tlc/PostLiveStats"], 13);
    assert!(
        live.contains("2122:4 @!@!@\n1: Back to state: <Next>\n\n@!@!@ENDMSG 2122 @!@!@\n3\n2\n")
    );
    let plain = command()
        .env_remove("WARPSPEC_CPU_BACKEND")
        .args(["tlc", "tests/specs/tlc/PostLiveStats"])
        .output()
        .unwrap();
    assert_eq!(plain.status.code(), Some(13));
    assert!(
        String::from_utf8(plain.stdout)
            .unwrap()
            .contains("Back to state: <Next>\n\n3\n2\n")
    );
}

#[test]
fn failures_keep_the_exception_and_replay_order() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Fail");
    fs::write(
        spec.with_extension("tla"),
        r#"---- MODULE Fail ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT("next") /\ x' = 1 \div x
===="#,
    )
    .unwrap();
    fs::write(spec.with_extension("cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let text = compare(&[spec.to_str().unwrap()], 255);
    assert_eq!(
        &events(&text)[7..],
        [
            "\"next\"", "2179:1", "2121:1", "2217:4", "\"next\"", "2103:1", "2200:0", "2199:0",
            "2194:0", "2186:0"
        ]
    );
    assert!(text.contains(r"The second argument of \div is 0."));
    assert!(text.contains("1: <Initial predicate>\nx = 0"));
    for (name, code, frame) in [
        ("ErrorsActionDiv", 255, "2179:0"),
        ("ErrorsActionAssert", 14, "2132:0"),
        ("ErrorsNextAssert", 14, "2132:1"),
        ("ErrorsInitDiv", 75, "2179:0"),
        ("ErrorsInitAssert", 75, "2132:0"),
        ("CounterNextError", 75, "2147:1"),
        ("CounterInvariantError", 76, "2111:1"),
    ] {
        let source = if name.starts_with("Errors") {
            "tests/specs/tlc/Errors"
        } else {
            "tests/specs/tlc/Counter"
        };
        let text = compare(&["-config", name, source], code);
        assert!(events(&text).contains(&frame), "{name}: {text}");
    }
    for (config, frame) in [("PostFalse", "2404:1"), ("PostFailed", "2405:1")] {
        let text = compare(&["-config", config, "tests/specs/tlc/Post"], 10);
        assert_eq!(
            &events(&text)[7..],
            [frame, "2200:0", "2199:0", "2194:0", "2186:0"]
        );
    }
    let initial = compare(&["-config", "InitBadInv", "tests/specs/tlc/InitBad"], 12);
    assert_eq!(&events(&initial)[5..], ["2189:0", "2107:1", "2186:0"]);
    assert!(initial.contains("Invariant Inv is violated by the initial state:\nx = 5"));
    let assumed = compare(&["tests/specs/tlc/AssertAssume"], 10);
    assert_eq!(&events(&assumed)[5..], ["2105:1", "2132:0", "2186:0"]);
}

#[test]
fn missing_action_depends_on_checks_and_the_initial_queue() {
    let text = compare(&["tests/specs/tlc/NoNextAction"], 75);
    assert_eq!(
        &events(&text)[5..],
        ["2189:0", "2190:0", "2115:1", "2186:0"]
    );
    assert!(text.contains("No next state actions defined to generate successor states from."));
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Bare");
    fs::write(spec.with_extension("tla"), "---- MODULE Bare ----\nVARIABLE x\nInit == x = 0 \\/ x = 0\nGood == x = 0\nDrop == x = 1\n====").unwrap();
    for (config, exit, tail) in [
        (
            "INIT Init",
            75,
            &["2189:0", "2191:0", "2115:1", "2186:0"][..],
        ),
        (
            "SPECIFICATION Init\nINVARIANT Good",
            151,
            &["2232:1", "2186:0"],
        ),
        (
            "SPECIFICATION Init\nCONSTRAINT Drop",
            0,
            &[
                "2189:0", "2191:0", "2193:0", "2200:0", "2199:0", "2194:0", "2186:0",
            ],
        ),
    ] {
        fs::write(spec.with_extension("cfg"), format!("{config}\n")).unwrap();
        let text = compare(&[spec.to_str().unwrap()], exit);
        assert_eq!(&events(&text)[5..], tail, "{config}: {text}");
    }
}

#[test]
fn diagnostics_do_not_depend_on_reopening_the_input() {
    let out = run(&["tlc", "-tool", "tests/specs/tlc/ParseError"]);
    assert_eq!(frames(&out, 150).last(), Some(&(2186, 0)));
    assert!(
        String::from_utf8(out.stdout)
            .unwrap()
            .contains("parse error in module ParseError")
    );
    let dir = tempfile::tempdir().unwrap();
    let cfg = dir.path().join("Bad.cfg");
    let args = [
        "tlc",
        "-tool",
        "-config",
        cfg.to_str().unwrap(),
        "tests/specs/tlc/Counter",
    ];
    for (contents, code) in [
        (None, 5001),
        (Some("INIT"), 5003),
        (Some("INIT Init\nINIT Init"), 5004),
    ] {
        if let Some(contents) = contents {
            fs::write(&cfg, contents).unwrap();
        }
        assert_eq!(frames(&run(&args), 151), [(2262, 0), (2187, 0), (code, 1)]);
    }
}

#[test]
fn environment_options_and_refusals_use_the_requested_names() {
    for (key, value, code) in [
        ("WARPSPEC_CACHE_DIR", "  ", 1102),
        ("WARPSPEC_CODE_CACHE_MAX", "bad", 1102),
        ("WARPSPEC_LIVE_SPILL_RAM", "1M", 1000),
        ("WARPSPEC_CPU_BACKEND", "invalid", 1102),
        ("WARPSPEC_CACHE_MAX", "bad", 1102),
    ] {
        let out = command()
            .env(key, value)
            .args(["tlc", "-tool", "tests/specs/tlc/Counter"])
            .output()
            .unwrap();
        assert_eq!(frames(&out, 1)[1], (code, 1));
        assert!(String::from_utf8(out.stdout).unwrap().contains(key));
    }
    let dir = tempfile::tempdir().unwrap();
    let out = command()
        .env("WARPSPEC_CACHE_DIR", dir.path())
        .env("WARPSPEC_CACHE_MAX", "2G")
        .env("WARPSPEC_CODE_CACHE_MAX", "0")
        .args(["tlc", "-tool", "tests/specs/tlc/Counter"])
        .output()
        .unwrap();
    assert!(frames(&out, 0).contains(&(2193, 0)));
    for args in [&["-continue"][..], &["-dfid", "1"]] {
        let out = run(&[&["tlc", "-tool"], args, &["S"]].concat());
        assert!(
            String::from_utf8(out.stdout)
                .unwrap()
                .contains(&format!("search mode {} is not supported", args[0]))
        );
    }
}

#[cfg(unix)]
#[test]
fn a_postcondition_log_write_failure_cannot_publish_a_pass() {
    use std::os::unix::process::CommandExt;
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Post");
    fs::write(
        spec.with_extension("tla"),
        r#"---- MODULE Post ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = x
Show == PrintT("after")
===="#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Show\n",
    )
    .unwrap();
    let mut cmd = command();
    cmd.args(["tlc", "-tool", "-userFile"])
        .arg(dir.path().join("user"))
        .arg(spec);
    // SAFETY: only async-signal-safe calls run in the child; its stdout is a pipe
    unsafe {
        cmd.pre_exec(|| {
            let limit = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            if libc::signal(libc::SIGXFSZ, libc::SIG_IGN) == libc::SIG_ERR
                || libc::setrlimit(libc::RLIMIT_FSIZE, &limit) != 0
            {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    assert_eq!(
        frames(&cmd.output().unwrap(), 1),
        [(2262, 0), (1000, 1), (2186, 0)]
    );
}
