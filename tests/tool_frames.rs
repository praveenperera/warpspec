//! End-to-end TLC protocol checks for both launchers
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(args)
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .env_remove("_JAVA_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("JAVA_TOOL_OPTIONS")
        .output()
        .unwrap()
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
fn bad_arguments_and_unsupported_requests_never_publish_search_results() {
    for args in [
        &["-workers", "0"][..],
        &["-fp", "131"],
        &["-maxSetSize", "0"],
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
    if !jar.is_file() {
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
