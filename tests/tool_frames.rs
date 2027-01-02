//! End-to-end TLC protocol checks for both launchers

#[path = "support/harness.rs"]
mod harness;
#[path = "support/live_tlc.rs"]
mod live_tlc;
use harness::SelectCpu;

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
    command().args_on(args).output().unwrap()
}

#[derive(Debug, PartialEq, Eq)]
enum Event<'a> {
    Start(&'a str),
    End(&'a str),
    Payload(&'a str),
    User(&'a str),
}

fn parse(text: &str) -> Vec<Event<'_>> {
    let mut result = vec![];
    let mut stack = vec![];
    for mut line in text.lines() {
        loop {
            let marker_at = line
                .find("@!@!@STARTMSG ")
                .into_iter()
                .chain(line.find("@!@!@ENDMSG "))
                .min();
            let Some(at) = marker_at else {
                result.push(if stack.is_empty() {
                    Event::User(line)
                } else {
                    Event::Payload(line)
                });
                break;
            };
            if at > 0 {
                assert!(!stack.is_empty(), "unexpected frame prefix {line}");
                result.push(Event::Payload(&line[..at]));
            }
            let (marker, rest) = line[at + 5..]
                .split_once(" @!@!@")
                .expect("complete marker");
            if let Some(id) = marker.strip_prefix("STARTMSG ") {
                let (code, class) = id.split_once(':').expect("class");
                code.parse::<u16>().unwrap();
                class.parse::<u8>().unwrap();
                stack.push(code);
                result.push(Event::Start(id));
            } else {
                let code = marker.strip_prefix("ENDMSG ").expect("end marker");
                assert_eq!(stack.pop(), Some(code), "{text}");
                result.push(Event::End(code));
            }
            if rest.is_empty() {
                break;
            }
            line = rest;
        }
    }
    assert!(stack.is_empty(), "unclosed frames {stack:?}");
    result
}

#[test]
fn frames_keep_nested_payloads_and_arbitrary_user_lines() {
    let text = "unlisted @!@!@ value\n@!@!@STARTMSG 1000:1 @!@!@\n: @!@!@STARTMSG 2132:0 @!@!@\nboom\n@!@!@ENDMSG 2132 @!@!@\n@!@!@ENDMSG 1000 @!@!@\n\nafter";
    assert_eq!(
        parse(text),
        [
            Event::User("unlisted @!@!@ value"),
            Event::Start("1000:1"),
            Event::Payload(": "),
            Event::Start("2132:0"),
            Event::Payload("boom"),
            Event::End("2132"),
            Event::End("1000"),
            Event::User(""),
            Event::User("after"),
        ]
    );
}

fn frames(out: &Output, exit: i32) -> Vec<(u16, u8)> {
    let text = std::str::from_utf8(&out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(exit), "{text} {:?}", out.stderr);
    assert!(out.stderr.is_empty(), "{:?}", out.stderr);
    parse(text)
        .into_iter()
        .filter_map(|event| match event {
            Event::Start(id) => {
                let (code, class) = id.split_once(':').unwrap();
                Some((code.parse().unwrap(), class.parse().unwrap()))
            }
            Event::User(line) => panic!("unexpected user output {line}"),
            Event::Payload(_) | Event::End(_) => None,
        })
        .collect()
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
    // a command that stops before the check runs, on its options or on what warpspec
    // refuses to run, leaves every -userFile untouched
    let spec = file("ReadProp");
    let (first, last) = (file("first"), file("last"));
    for (flags, exit) in [
        (&["-help"][..], 0),
        (&["-bogus"][..], 1),
        (&["-view", "-continue"][..], 1),
    ] {
        fs::write(&first, "old").unwrap();
        fs::write(&last, "old").unwrap();
        let mut args = vec!["tlc", "-tool"];
        args.extend([
            "-userFile",
            first.to_str().unwrap(),
            "-userFile",
            last.to_str().unwrap(),
        ]);
        args.extend(flags);
        args.push(spec.to_str().unwrap());
        let out = run(&args);
        assert_eq!(out.status.code(), Some(exit), "{flags:?}: {out:?}");
        assert_eq!(fs::read(&first).unwrap(), b"old", "{flags:?}");
        assert_eq!(fs::read(&last).unwrap(), b"old", "{flags:?}");
    }
}

/// A check refused before it answers leaves each `-userFile` as it was and creates none, and
/// one whose startup printed gives the last file those prints
#[test]
fn a_refused_check_touches_a_user_file_only_to_keep_prints() {
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    let cfg = "INIT Init\nNEXT Next\nALIAS A\n";
    let body = "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nA == [y |-> TLCGet(\"distinct\")]";
    for (prints, kept) in [
        ("", None),
        ("ASSUME PrintT(\"start\")\n", Some("\"start\"\n")),
    ] {
        let spec = fixture(dir.path(), &format!("{prints}{body}"), cfg);
        fs::write(file("old.log"), "old").unwrap();
        let _ = fs::remove_file(file("new.log"));
        let out = run(&[
            "tlc",
            "-tool",
            "--cpu-backend",
            "jit",
            "-userFile",
            file("old.log").to_str().unwrap(),
            "-userFile",
            file("new.log").to_str().unwrap(),
            "-dump",
            "dot",
            file("graph").to_str().unwrap(),
            &spec,
        ]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let text = |name: &str| fs::read_to_string(file(name)).ok();
        assert_eq!(text("new.log").as_deref(), kept);
        let old = if kept.is_some() { "" } else { "old" };
        assert_eq!(text("old.log").as_deref(), Some(old));
        assert_eq!(text("graph.dot"), None);
    }
}

/// An unwitnessed `_POSSIBLE` predicate has its own message, code 2780, and a false
/// POSTCONDITION 2404
#[test]
fn a_false_final_check_uses_its_kinds_own_frame() {
    for (spec, cfg, frame, start) in [
        (
            "Possible",
            "PossibleState.cfg",
            "2780:1",
            "The _POSSIBLE predicate Never at line 14, col 10 to line 14, col 14 of module Possible",
        ),
        (
            "Post",
            "PostFalse.cfg",
            "2404:1",
            "Postcondition Miscounted at ",
        ),
    ] {
        let spec = format!("tests/specs/tlc/{spec}");
        let out = run(&["tlc", "-tool", "-config", cfg, &spec]);
        let text = std::str::from_utf8(&out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(10), "{text}");
        let events = parse(text);
        let at = events.iter().position(|e| *e == Event::Start(frame));
        let Some(Event::Payload(first)) = at.and_then(|at| events.get(at + 1)) else {
            panic!("no {frame}: {text}");
        };
        assert!(first.starts_with(start), "{text}");
    }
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
    for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = command()
            .cpu_backend_env(cpu)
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
            .cpu_backend_env(cpu)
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
        &["-view", "-dfid", "3"],
    ] {
        assert_eq!(
            frames(&run(&[&["tlc", "-tool"], args, &["Missing"]].concat()), 1),
            [(2262, 0), (1102, 1)]
        );
    }
    // accepted options reach configuration loading, not an unsupported-mode error
    for args in [
        &["-continue"][..],
        &["-checkpoint", "1", "-metadir", "dir"],
        &["-recover", "dir"],
        &["-metadir", "dir"],
        &["-lncheck", "off"],
        &["-difftrace", "-continue"],
        &["-dumpTrace", "json", "t.json", "-continue"],
    ] {
        assert_eq!(
            frames(&run(&[&["tlc", "-tool"], args, &["Missing"]].concat()), 151),
            [(2262, 0), (2187, 0), (5001, 1)],
            "{args:?}"
        );
    }
    for args in [
        &["-simulate", "-difftrace"][..],
        &["-simulate", "-dumpTrace", "json", "t.json"],
        &["-generate", "-dumpTrace", "tla", "t.tla", "-difftrace"],
    ] {
        assert_eq!(
            frames(&run(&[&["tlc", "-tool"], args, &["Missing"]].concat()), 151),
            [(2262, 0), (2188, 0), (5001, 1)],
            "{args:?}"
        );
    }
    assert_eq!(
        frames(&run(&["tlc", "-tool", "-dfid", "2", "Missing"]), 151),
        [(2262, 0), (2271, 0), (5001, 1)]
    );
}

fn oracle_command(jar: &Path, dir: &Path, args: &[&str]) -> Command {
    let (spec, flags) = args.split_last().unwrap();
    let mut cmd = Command::new("java");
    cmd.current_dir(dir)
        .args(["-XX:+UseParallelGC", "-cp"])
        .arg(jar.canonicalize().unwrap())
        .args(["tlc2.TLC", "-metadir"])
        .arg(dir)
        .arg("-teSpecOutDir")
        .arg(dir)
        .args(flags)
        .arg(std::path::absolute(spec).unwrap());
    cmd
}

#[test]
fn the_fixtures_frames_are_tlcs() {
    let jar = live_tlc::jar();
    let passing = run(&["tlc", "-tool", "tests/specs/tlc/Counter"]);
    assert!(frames(&passing, 0).contains(&(2193, 0)));
    assert!(
        String::from_utf8_lossy(&passing.stdout)
            .contains("4 states generated, 3 distinct states found, 0 states left on queue.")
    );
    let Some(jar) = jar else {
        return;
    };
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
        let oracle = oracle_command(
            jar,
            dir.path(),
            &[&["-userFile", log.to_str().unwrap()][..], &args].concat(),
        )
        .output()
        .unwrap();
        assert_eq!(oracle.status.code(), Some(exit), "{name}: {oracle:?}");
        let codes = parse(std::str::from_utf8(&oracle.stdout).unwrap())
            .into_iter()
            .filter_map(|event| {
                if let Event::Start(id) = event {
                    let (code, class) = id.split_once(':').unwrap();
                    Some((code.parse::<u16>().unwrap(), class.parse::<u8>().unwrap()))
                } else {
                    None
                }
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
    // Java lists SANY input files between the two SANY messages
    let mut sany = false;
    parse(text)
        .into_iter()
        .filter_map(|event| match event {
            Event::Start(id) => {
                if id == "2220:0" {
                    sany = true;
                }
                if id == "2219:0" {
                    sany = false;
                }
                Some(id)
            }
            Event::User(line) if !sany => Some(line),
            Event::User(_) | Event::Payload(_) | Event::End(_) => None,
        })
        .collect()
}

fn compare(args: &[&str], exit: i32) -> String {
    let args = [&["-tool", "-workers", "1"][..], args].concat();
    let actual = run(&[&["tlc"][..], &args].concat());
    let text = String::from_utf8(actual.stdout).unwrap();
    assert_eq!(actual.status.code(), Some(exit), "{args:?}\n{text}");
    assert!(actual.stderr.is_empty(), "{:?}", actual.stderr);
    if let Some(jar) = live_tlc::jar() {
        let dir = tempfile::tempdir().unwrap();
        let oracle = oracle_command(jar, dir.path(), &args).output().unwrap();
        let expected = String::from_utf8(oracle.stdout).unwrap();
        assert_eq!(oracle.status.code(), Some(exit), "{args:?}\n{expected}");
        assert_eq!(
            events(&text),
            events(&expected),
            "{args:?}\n{text}\n{expected}"
        );
        assert_eq!(outdegree(&text), outdegree(&expected));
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
    let cfg = "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nSYMMETRY Perms\nPROPERTY Live\n";
    fs::write(spec.with_extension("cfg"), cfg).unwrap();
    // temporal properties are checked over every state, not TLC's symmetry orbits, so TLC's
    // warning that the orbits can miss a violation does not apply
    let sym = run(&["tlc", "-tool", "-workers", "1", spec.to_str().unwrap()]);
    let text = String::from_utf8(sym.stdout).unwrap();
    assert_eq!(sym.status.code(), Some(0), "{text}");
    assert!(!text.contains("2279:3"), "{text}");
    assert!(text.contains("@!@!@STARTMSG 2193:0 @!@!@"), "{text}");
    // a VIEW keys states apart from the ones the unreduced check walks, so the check stops
    // before it gives an answer
    fs::write(spec.with_extension("cfg"), format!("{cfg}VIEW V\n")).unwrap();
    let viewed = run(&["tlc", "-tool", "-workers", "1", spec.to_str().unwrap()]);
    let text = String::from_utf8(viewed.stdout).unwrap();
    assert_eq!(viewed.status.code(), Some(1), "{text}");
    assert!(!text.contains("2279:3"), "{text}");
    assert!(!text.contains("2193:0"), "{text}");
    assert!(!text.contains("states generated"), "{text}");
    // a fair behavior alternating Down(a) and Down(b) violates Prop, which TLC's check over
    // the orbits misses (exit 0)
    let edges = run(&["tlc", "-tool", "-workers", "1", "specs/regress/SymEdges"]);
    let text = String::from_utf8(edges.stdout).unwrap();
    assert_eq!(edges.status.code(), Some(13), "{text}");
    assert!(
        text.contains("@!@!@STARTMSG 2116:1 @!@!@\nTemporal property Prop was violated."),
        "{text}"
    );
    assert!(!text.contains("2279:3"), "{text}");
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
            .contains("Back to state 1: <Next>\n\n3\n2\n")
    );
}

/// Runs `warpspec tlc -tool` on `args` to stdout and again with `-userFile`, asserting `exit`
/// for both, and gives the stdout of the first run, the stdout of the second and the lines of
/// its user file
fn with_and_without_user_file(args: &[&str], exit: i32) -> (String, String, Vec<String>) {
    let base = [&["tlc", "-tool", "-workers", "1"][..], args].concat();
    let out = run(&base);
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(exit), "{text}");
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("user.txt");
    let logged = run(&[
        &base[..2],
        &["-userFile", log.to_str().unwrap()],
        &base[2..],
    ]
    .concat());
    let framed = String::from_utf8(logged.stdout).unwrap();
    assert_eq!(logged.status.code(), Some(exit), "{framed}");
    let lines = fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect();
    (text, framed, lines)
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
    // the worker prints before the error, then the call-stack replay prints after the trace
    let (text, framed, logged) = with_and_without_user_file(&[spec.to_str().unwrap()], 255);
    let trace = ["2179:1", "2121:1", "2217:4"];
    let tail = ["2103:1", "2200:0", "2199:0", "2194:0", "2186:0"];
    let print = &["\"next\""][..];
    assert_eq!(
        &events(&text)[7..],
        [print, &trace, print, &tail].concat(),
        "{text}"
    );
    assert_eq!(
        &events(&framed)[7..],
        [&trace[..], &tail].concat(),
        "{framed}"
    );
    assert_eq!(logged, ["\"next\"", "\"next\""]);
    for text in [&text, &framed] {
        assert!(
            text.contains(r"The second argument of \div is 0."),
            "{text}"
        );
        assert!(text.contains("1: <Initial predicate>\nx = 0"), "{text}");
        assert!(
            // the stack TLC prints, which its replay of the print does not change
            text.contains("positions:\n0. Line 5, column 9 to line 5, column 39 in Fail\n1. Line 5, column 9 to line 5, column 22 in Fail\n2. Line 5, column 27 to line 5, column 39 in Fail\n3. Line 5, column 32 to line 5, column 39 in Fail\n"),
            "{text}"
        );
        assert_totals(text, 1, 1, 0, 1);
    }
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
fn next_errors_end_at_the_expanded_state() {
    let dir = tempfile::tempdir().unwrap();
    for (divisor, depth) in [("x", 1), ("(1 - x)", 2)] {
        let spec = fixture(
            dir.path(),
            &format!(
                r"VARIABLE x
Init == x = 0
Next == x' = 1 \div {divisor}"
            ),
            "INIT Init NEXT Next",
        );
        let file = format!("{spec}.tla");
        for dfid in [false, true] {
            let mut check = vec!["check", &file, "--threads", "1"];
            let mut tlc = vec!["tlc", "-workers", "1"];
            if dfid {
                check.extend(["--dfid", "3"]);
                tlc.extend(["-dfid", "3"]);
            }
            let generated = if dfid && depth == 2 { 3 } else { depth };
            let out = run(&[&check[..], &["--json"]].concat());
            assert_eq!(out.status.code(), Some(255), "{out:?}");
            let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(v["result"], "error", "{v}");
            assert_eq!(v["exit_code"], 255, "{v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{v}");
            let totals = if dfid { &v["stats"] } else { stopped_at(&v) };
            assert_eq!(totals["generated"], generated, "{v}");
            assert_eq!(totals["distinct"], depth, "{v}");
            assert_eq!(totals["depth"], depth, "{v}");
            let trace = v["trace"].as_array().unwrap();
            assert_eq!(trace.len(), depth, "{v}");
            for (i, row) in trace.iter().enumerate() {
                assert_eq!(row["vars"]["x"], i, "{v}");
            }

            let human = run(&check);
            let text = std::str::from_utf8(&human.stdout).unwrap();
            assert_eq!(human.status.code(), Some(255), "{text}");
            assert!(
                text.contains(&format!("successor of state {depth} with action Next.")),
                "{text}"
            );
            assert_eq!(text.matches("State ").count(), depth, "{text}");

            tlc.extend(["-tool", &spec]);
            let out = run(&tlc);
            let codes = frames(&out, 255);
            let text = std::str::from_utf8(&out.stdout).unwrap();
            let state = if dfid { (2216, 4) } else { (2217, 4) };
            assert_eq!(
                codes.iter().filter(|&&code| code == state).count(),
                depth,
                "{text}"
            );
            if dfid {
                assert!(text.contains("1:\nx = 0\n\n@!@!@ENDMSG 2216"), "{text}");
                assert!(
                    codes.windows(2).any(|w| w == [(1000, 1), (2179, 0)]),
                    "{text}"
                );
                assert_eq!(codes.contains(&(2103, 1)), depth == 1, "{text}");
                assert!(!codes.contains(&(2194, 0)), "{text}");
                assert!(
                    text.contains(&format!(
                        "{generated} states generated, {depth} distinct states found."
                    )),
                    "{text}"
                );
            } else {
                assert!(codes.contains(&(2179, 1)), "{text}");
                assert_totals(text, generated as u64, depth as u64, 0, depth as u64);
            }
        }
    }
}

#[test]
fn dfid_reports_the_exception_that_escaped_the_step() {
    let dir = tempfile::tempdir().unwrap();
    // a constant non-boolean fails during the action split, before any expansion
    let spec = fixture(
        dir.path(),
        "VARIABLE x\nInit == x = 0\nNext == 1",
        "INIT Init NEXT Next",
    );
    let out = run(&["tlc", "-workers", "1", "-dfid", "3", "-tool", &spec]);
    assert!(frames(&out, 255).ends_with(&[(2185, 0), (1000, 1), (2186, 0)]));

    for (next, class) in [
        ("IF x = 0 THEN 1 ELSE 2", "java.lang.RuntimeException"),
        (r"x' = CHOOSE z \in {} : TRUE", "java.lang.RuntimeException"),
        (r"x' \in UNION {Nat}", "java.lang.RuntimeException"),
        (r"x' = 1 \div x", "tlc2.tool.EvalException"),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == x = 0\nNext == {next}"),
            "INIT Init NEXT Next",
        );
        for flags in [&["-tool"][..], &[]] {
            let args = [
                &["tlc", "-workers", "1", "-dfid", "3"][..],
                flags,
                &[spec.as_str()],
            ]
            .concat();
            let out = run(&args);
            let text = std::str::from_utf8(&out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(255), "{next}: {text}");
            let context = "The error occurred when TLC was computing the set of next states.";
            assert!(
                text.contains(&format!("{context}\nThe exception was a {class}\n: ")),
                "{next}: {text}"
            );
            assert!(
                text.contains("1 states generated, 1 distinct states found."),
                "{text}"
            );
            if !flags.is_empty() {
                let codes = frames(&out, 255);
                assert!(codes.contains(&(1000, 1)), "{text}");
                assert_eq!(
                    codes.iter().filter(|&&code| code == (2216, 4)).count(),
                    1,
                    "{text}"
                );
                assert_eq!(
                    codes.contains(&(2179, 0)),
                    class == "tlc2.tool.EvalException",
                    "{text}"
                );
                assert!(codes.contains(&(2103, 1)), "{text}");
            }
        }
    }
}

fn assert_positions(text: &str, line: u32, spans: &[(u32, u32)]) {
    let expected = spans
        .iter()
        .enumerate()
        .map(|(i, (start, end))| {
            format!("{i}. Line {line}, column {start} to line {line}, column {end} in Order")
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(text.contains(&format!(
        "@!@!@STARTMSG 2103:1 @!@!@\nThe error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n{expected}\n\n"
    )), "{text}");
    assert!(
        !text.contains("The error occurred when TLC was evaluating the nested expressions."),
        "{text}"
    );
}

#[test]
fn dfid_replays_whole_actions_after_the_trace() {
    let dir = tempfile::tempdir().unwrap();
    let body = r#"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Single == PrintT("next") /\ x' = 1 \div x
A1 == PrintT("a1") /\ x' = x + 1
A2 == PrintT("a2") /\ x' = 1 \div x
Pair == A1 \/ A2"#;
    for (next, prints, counts, distinct, line, spans) in [
        (
            "Single",
            &["\"next\""][..],
            [1, 1],
            1,
            5,
            [(11, 41), (11, 24), (29, 41), (34, 41)],
        ),
        (
            "Pair",
            &["\"a1\"", "\"a2\""][..],
            [2, 3],
            2,
            7,
            [(7, 35), (7, 18), (23, 35), (28, 35)],
        ),
    ] {
        let spec = module_fixture(dir.path(), body, &format!("INIT Init NEXT {next}"));
        for (bound, generated) in ["2", "3"].into_iter().zip(counts) {
            let out = run(&["tlc", "-tool", "-workers", "1", "-dfid", bound, &spec]);
            let text = std::str::from_utf8(&out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(255), "{text}");
            let mut expected = vec!["2208:0", "2205:0"];
            expected.extend_from_slice(prints);
            expected.extend(["1000:1", "2179:0", "2121:1", "2216:4"]);
            if bound == "3" {
                expected.extend_from_slice(prints);
                expected.push("2103:1");
                assert_positions(text, line, &spans);
            }
            expected.extend(["2206:0", "2204:0", "2186:0"]);
            assert!(events(text).ends_with(&expected), "{text}");
            assert!(
                text.contains(&format!(
                    "{generated} states generated, {distinct} distinct states found."
                )),
                "{text}"
            );
        }
    }
}

#[test]
fn dfid_has_no_stack_when_the_last_iteration_revisits_a_shallow_parent() {
    let dir = tempfile::tempdir().unwrap();
    let spec = module_fixture(
        dir.path(),
        r"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A0 == x = 0 /\ TLCSet(1, 0) /\ x' \in {1, 2}
A1 == x = 1 /\ x' = 3
A3 == x = 3 /\ TLCSet(1, 1) /\ x' = 4
A2 == x = 2 /\ x' = 5
Next == A0 \/ A1 \/ A3 \/ A2
P == [][IF x = 2 /\ TLCGet(1) = 1 THEN 1 \div 0 = 1 ELSE TRUE]_x",
        "INIT Init NEXT Next PROPERTY P CHECK_DEADLOCK FALSE",
    );
    // TLC can visit either branch first, while WarpSpec visits the writer first
    let out = run(&[
        "tlc", "-tool", "-workers", "1", "-dfid", "4", "-seed", "42", &spec,
    ]);
    let codes = frames(&out, 13);
    let text = std::str::from_utf8(&out.stdout).unwrap();
    assert!(
        codes.contains(&(2113, 1)) && !codes.contains(&(2103, 1)),
        "{text}"
    );
    assert!(
        text.contains("12 states generated, 6 distinct states found."),
        "{text}"
    );
    for (i, x) in [(1, 0), (2, 2), (3, 5)] {
        assert!(text.contains(&format!("{i}:\nx = {x}\n")), "{text}");
    }
}

#[test]
fn dfid_counts_a_quiet_replay_without_reporting_a_stack() {
    let dir = tempfile::tempdir().unwrap();
    let spec = module_fixture(
        dir.path(),
        r"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN TLCSet(1,0) /\ x' = 1
        ELSE IF TLCGet(1) = 0 THEN TLCSet(1,1) /\ x' = 1 \div 0 ELSE x' = 1",
        "INIT Init NEXT Next",
    );
    let out = run(&["tlc", "-tool", "-workers", "1", "-dfid", "4", &spec]);
    let codes = frames(&out, 255);
    let text = std::str::from_utf8(&out.stdout).unwrap();
    assert!(
        codes.contains(&(2179, 0)) && !codes.contains(&(2103, 1)),
        "{text}"
    );
    assert!(
        text.contains("4 states generated, 2 distinct states found."),
        "{text}"
    );
}

#[test]
fn dfid_replay_sets_the_exit_but_preserves_the_original_error_and_trace() {
    let dir = tempfile::tempdir().unwrap();
    // the register distinguishes the worker's expansion of x = 1 from the diagnostic pass
    let body = r"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Step == x = 0 /\ TLCSet(1,0) /\ x' = 1
B == x = 1 /\ TLCSet(1, TLCGet(1)+1)
Fail == 1 \div 0
First == Step \/ (B /\ x' = IF TLCGet(1) = 1 THEN Fail ELSE 7)
Second == Step \/ (B /\ x' = IF TLCGet(1) = 1 THEN 7 ELSE Fail)
Both == Step \/ (B /\ x' = 7)
Once == B /\ TLCGet(1) = 1
Stop == Step \/ (Once /\ x' = Fail)
End == Step \/ (Once /\ x' = 7)
Inv == x # 7
BadInv == x # 7 \/ Fail = 0
Act == [][x' # 7]_x
BadAct == [][x' # 7 \/ Fail = 0]_x
Guard == x # 7 \/ TLCGet(1) # 1 \/ Fail = 0";
    let empty = Some("    The error call stack is empty.");
    let successor = &[0, 1, 7][..];
    let next = (1000, "next_evaluation", &[0, 1][..], 255);
    let constraint = (1000, "next_evaluation", successor, 255);
    let action = (2113, "action_property_evaluation", successor, 13);
    let invariant = (2111, "evaluation", successor, 76);
    for (selection, first, exit, counts, stack) in [
        ("First INVARIANT Inv", next, 12, (4, 3), None),
        ("First PROPERTY Act", next, 13, (4, 3), None),
        (
            "First INVARIANT BadInv",
            next,
            76,
            (4, 3),
            Some("0. Line 15, column 11 to line 15, column 27 in Order"),
        ),
        (
            "Both CONSTRAINT Guard INVARIANT Inv",
            constraint,
            12,
            (5, 3),
            None,
        ),
        (
            "Second PROPERTY BadAct",
            action,
            255,
            (4, 3),
            Some("0. Line 9, column 20 to line 9, column 62 in Order"),
        ),
        ("Stop", next, 11, (3, 2), empty),
        ("End PROPERTY BadAct", action, 11, (4, 3), empty),
        ("End INVARIANT BadInv", invariant, 11, (4, 3), empty),
        ("First", next, 255, (4, 3), None),
        ("First CONSTRAINT Inv", next, 255, (4, 2), None),
    ] {
        let spec = module_fixture(dir.path(), body, &format!("INIT Init NEXT {selection}"));
        let (header, kind, expected, original) = first;
        let (generated, distinct) = counts;
        let file = format!("{spec}.tla");
        let disabled = (exit == 11).then_some((false, original, None));
        for (deadlock, code, location) in std::iter::once((true, exit, stack)).chain(disabled) {
            let mut tlc = vec!["tlc", "-tool", "-workers", "1", "-dfid", "4"];
            let mut check = vec!["check", "--json", "--dfid", "4"];
            if !deadlock {
                tlc.push("-deadlock");
                check.push("--no-deadlock");
            }
            tlc.push(&spec);
            check.push(&file);
            let out = run(&tlc);
            let codes = frames(&out, code);
            let text = std::str::from_utf8(&out.stdout).unwrap();
            let at = format!("{selection} {tlc:?}: {text}");
            assert!(codes.contains(&(header, 1)), "{at}");
            assert!(!codes.contains(&(2114, 1)), "{at}");
            assert_eq!(codes.contains(&(2103, 1)), location.is_some(), "{at}");
            if let Some(line) = location {
                assert!(
                    text.contains(&format!(
                        "expressions at the following positions:\n{line}\n"
                    )),
                    "{at}"
                );
            }
            assert!(
                text.contains(&format!(
                    "{generated} states generated, {distinct} distinct states found."
                )),
                "{at}"
            );

            let out = run(&check);
            let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(code), "{at}: {v}");
            assert_eq!(v["exit_code"], code, "{v}");
            assert_eq!(v["error"]["kind"], kind, "{v}");
            assert_eq!(v["stats"]["generated"], generated, "{v}");
            assert_eq!(v["stats"]["distinct"], distinct, "{v}");
            assert_eq!(v["stats"]["dfid"]["deadlock"], deadlock, "{v}");
            let trace = v["trace"].as_array().unwrap();
            assert_eq!(trace.len(), expected.len(), "{v}");
            for (row, x) in trace.iter().zip(expected) {
                assert_eq!(row["vars"]["x"], *x, "{v}");
            }
        }
    }
}

#[test]
fn dfid_only_diffs_a_false_invariant_and_replays_within_the_bound() {
    let dir = tempfile::tempdir().unwrap();
    let body = r"VARIABLE x, y
Init == x = 0 /\ y = 7
Next == x' = x+1 /\ UNCHANGED y
Dead == x < 1 /\ Next
Unassigned == x = 0
Inv == x = 0
Bad == 1 \div (1-x) = 1
Later == 1 \div (2-x) >= 0
Action == [][x' = x]_x
BadAct == [][1 \div x = 0]_x
Guard == 1 \div (1-x') = 1
LaterGuard == 1 \div (2-x') = 1
Index == x=0 \/ <<x>>[2] = 1";
    // the next iteration skips invariants on states already seen, not on pruned states
    let invariant_error = (76, 2111, None);
    let property_error = (13, 2113, None);
    let division = (255, 1000, Some(2179));
    let pruned = "Next CONSTRAINT Inv INVARIANT Bad";
    let late_action = "Next ACTION_CONSTRAINT LaterGuard";
    let spec = module_fixture(
        dir.path(),
        &format!("EXTENDS Integers, TLC\n{body}"),
        &format!("INIT Init NEXT {pruned}"),
    );
    let out = run(&["tlc", "-tool", "-workers", "1", &spec]);
    let text = std::str::from_utf8(&out.stdout).unwrap();
    assert!(frames(&out, 255).contains(&(2111, 1)), "{text}");
    assert_totals(text, 2, 1, 0, 1);
    assert_positions(text, 9, &[(8, 23), (8, 19)]);
    let bad = Some((9, &[(8, 23), (8, 19)][..]));
    for (selection, bound, (exit, error, nested), (depth, generated, distinct), stack) in [
        ("Next INVARIANT Inv", 3, (12, 2110, None), (2, 2, 2), None),
        ("Dead", 3, (11, 2114, None), (2, 3, 2), None),
        ("Unassigned", 3, (75, 2109, None), (2, 2, 1), None),
        ("Next PROPERTY Action", 3, (13, 2112, None), (2, 2, 2), None),
        ("Next PROPERTY BadAct", 2, property_error, (2, 2, 2), None),
        (
            "Next PROPERTY BadAct",
            3,
            property_error,
            (2, 3, 2),
            Some((12, &[(13, 28), (14, 25), (14, 21)][..])),
        ),
        ("Next INVARIANT Bad", 2, invariant_error, (2, 2, 2), None),
        ("Next INVARIANT Bad", 3, invariant_error, (2, 3, 2), None),
        ("Next INVARIANT Later", 3, invariant_error, (3, 4, 3), None),
        ("Next INVARIANT Later", 4, invariant_error, (3, 5, 3), None),
        (pruned, 2, invariant_error, (2, 2, 1), None),
        (pruned, 3, invariant_error, (2, 3, 1), bad),
        ("Next CONSTRAINT Bad", 2, division, (2, 2, 1), None),
        ("Next CONSTRAINT Bad", 3, division, (2, 3, 1), bad),
        ("Next CONSTRAINT Later", 3, division, (3, 4, 2), None),
        (
            "Next CONSTRAINT Later",
            4,
            division,
            (3, 5, 2),
            Some((10, &[(10, 26), (10, 21)][..])),
        ),
        ("Next ACTION_CONSTRAINT Guard", 2, division, (2, 2, 1), None),
        (
            "Next ACTION_CONSTRAINT Guard",
            3,
            division,
            (2, 3, 1),
            Some((13, &[(10, 26), (10, 22)][..])),
        ),
        (late_action, 3, division, (3, 4, 2), None),
        (
            late_action,
            4,
            division,
            (3, 5, 2),
            Some((14, &[(15, 31), (15, 27)][..])),
        ),
        (
            "Next CONSTRAINT Index",
            3,
            (255, 1000, None),
            (2, 3, 1),
            Some((15, &[(10, 28), (17, 28), (17, 24), (17, 21)][..])),
        ),
    ] {
        let spec = module_fixture(
            dir.path(),
            &format!("EXTENDS Integers, TLC\n{body}"),
            &format!("INIT Init NEXT {selection}"),
        );
        let limit = bound.to_string();
        for diff in [false, true] {
            let mut args = vec!["tlc", "-tool", "-workers", "1", "-dfid", &limit];
            if diff {
                args.push("-difftrace");
            }
            args.push(&spec);
            let out = run(&args);
            let codes = frames(&out, exit);
            let text = std::str::from_utf8(&out.stdout).unwrap();
            let at = format!("{selection} {args:?}: {text}");
            let mut expected = vec![(error, 1)];
            if let Some(code) = nested {
                expected.push((code, 0));
            }
            expected.push((2121, 1));
            let invariant = error == 2110;
            expected.extend(std::iter::repeat_n(
                (if invariant { 2217 } else { 2216 }, 4),
                depth,
            ));
            if let Some((line, spans)) = stack {
                assert_positions(text, line, spans);
                expected.push((2103, 1));
            }
            expected.extend([(2206, 0), (2204, 0), (2186, 0)]);
            assert!(codes.ends_with(&expected), "{at}");
            assert!(
                text.contains(&format!(
                    "{generated} states generated, {distinct} distinct states found."
                )),
                "{at}"
            );
            for i in 0..depth {
                let gap = if invariant { " " } else { "" };
                let vars = if i == 1 && error == 2109 {
                    "/\\ x = null\n/\\ y = null".to_owned()
                } else if i > 0 && diff && invariant {
                    format!("/\\ x = {i}")
                } else {
                    format!("/\\ x = {i}\n/\\ y = 7")
                };
                assert!(
                    text.contains(&format!("{}:{gap}\n{vars}\n\n@!@!@ENDMSG", i + 1)),
                    "{at}"
                );
            }
        }
    }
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
    fs::write(
        spec.with_extension("tla"),
        "---- MODULE Bare ----\nVARIABLE x\nInit == x = 0 \\/ x = 0\nGood == x = 0\nDrop == x = 1\nT == TRUE\nF == x = 1\n====",
    )
    .unwrap();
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
            "SPECIFICATION Init\nINVARIANT T",
            75,
            &["2149:3", "2189:0", "2191:0", "2115:1", "2186:0"],
        ),
        (
            "INIT Init\nINVARIANT T\nPROPERTY F",
            13,
            &["2149:3", "2255:3", "2189:0", "2108:1", "2186:0"],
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
    let bad_tool = run(&["tlc", "-tool", "-bogus"]);
    assert_eq!(frames(&bad_tool, 1), [(2262, 0), (1102, 1)]);
    let bad_tool_text = String::from_utf8(bad_tool.stdout).unwrap();
    assert!(
        bad_tool_text.contains("@!@!@STARTMSG 1102:1 @!@!@\nError: unrecognized option: -bogus\n"),
        "{bad_tool_text}"
    );
    let bad_plain = run(&["tlc", "-bogus"]);
    assert_eq!(bad_plain.status.code(), Some(1));
    let bad_plain_text = String::from_utf8(bad_plain.stdout).unwrap();
    assert!(
        bad_plain_text.contains("Error: unrecognized option: -bogus\n"),
        "{bad_plain_text}"
    );
    assert_eq!(
        bad_plain_text.matches("Error: ").count(),
        1,
        "{bad_plain_text}"
    );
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
    let args = ["-config", cfg.to_str().unwrap(), "tests/specs/tlc/Counter"];
    for (contents, code) in [
        (None, "5001:1"),
        (Some("INIT"), "5003:1"),
        (Some("INIT Init\nINIT Init"), "5004:1"),
    ] {
        if let Some(contents) = contents {
            fs::write(&cfg, contents).unwrap();
        }
        let mut expected = vec!["2262:0", "2187:0", code];
        if contents.is_some() {
            expected.push("2186:0");
        }
        assert_eq!(events(&compare(&args, 151)), expected);
        let plain = run(&[&["tlc"][..], &args].concat());
        assert_eq!(plain.status.code(), Some(151));
        let text = String::from_utf8(plain.stdout).unwrap();
        assert_eq!(
            text.matches("Finished in ").count(),
            usize::from(contents.is_some()),
            "{text}"
        );
    }
}

#[test]
fn environment_options_and_refusals_use_the_requested_names() {
    for (key, value, code) in [
        ("WARPSPEC_CACHE_DIR", "  ", 1102),
        ("WARPSPEC_CPU_BACKEND", "invalid", 1102),
    ] {
        let out = command()
            .env(key, value)
            .args(["tlc", "-tool", "tests/specs/tlc/Counter"])
            .output()
            .unwrap();
        assert_eq!(frames(&out, 1)[1], (code, 1));
        assert!(String::from_utf8(out.stdout).unwrap().contains(key));
    }
    // a value replaced by the default leaves the frames alone, with its note on stderr
    let set = |key: &str, value: &str, spec: &str| {
        let mut cmd = command();
        cmd.env(key, value).args(["tlc", "-tool", spec]);
        cmd.output().unwrap()
    };
    let noted = |out: &std::process::Output, key: &str| {
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).contains(key);
        (text(&out.stdout), text(&out.stderr))
    };
    let framed = |out: &std::process::Output, code| {
        let mut stdout_only = out.clone();
        stdout_only.stderr.clear();
        frames(&stdout_only, code)
    };
    for (key, value) in [
        ("WARPSPEC_CODE_CACHE_MAX", "bad"),
        ("WARPSPEC_CACHE_MAX", "bad"),
        ("WARPSPEC_LIVE_SPILL_RAM", "bad"),
    ] {
        let out = set(key, value, "tests/specs/tlc/Counter");
        let codes = framed(&out, 0);
        assert!(codes.contains(&(2193, 0)), "{key}: {codes:?}");
        assert_eq!(noted(&out, key), (false, true), "{key}: {out:?}");
    }
    // the interpreter's graph stays in memory, so the budget of a temporal check has no effect,
    // and one that is no byte count gives no answer
    let key = "WARPSPEC_LIVE_SPILL_RAM";
    let safety = set(key, "1M", "tests/specs/tlc/Counter");
    assert!(framed(&safety, 0).contains(&(2193, 0)), "{safety:?}");
    assert_eq!(noted(&safety, key), (false, false), "{safety:?}");
    let live = set(key, "1M", "tests/specs/tlc/LiveCounter");
    assert!(framed(&live, 0).contains(&(2193, 0)), "{live:?}");
    assert_eq!(noted(&live, key), (false, true), "{live:?}");
    let bad = set(key, "bad", "tests/specs/tlc/LiveCounter");
    let codes = framed(&bad, 1);
    assert!(codes.contains(&(1000, 1)), "{codes:?}");
    assert!(!codes.iter().any(|&(c, _)| c == 2193 || c == 2199));
    assert!(noted(&bad, key).0, "{bad:?}");
    let dir = tempfile::tempdir().unwrap();
    let out = command()
        .env("WARPSPEC_CACHE_DIR", dir.path())
        .env("WARPSPEC_CACHE_MAX", "2G")
        .env("WARPSPEC_CODE_CACHE_MAX", "0")
        .args(["tlc", "-tool", "tests/specs/tlc/Counter"])
        .output()
        .unwrap();
    assert!(frames(&out, 0).contains(&(2193, 0)));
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

fn fixture(dir: &Path, body: &str, cfg: &str) -> String {
    module_fixture(dir, &format!("EXTENDS Naturals, TLC\n{body}"), cfg)
}

fn module_fixture(dir: &Path, body: &str, cfg: &str) -> String {
    let path = dir.join("Order");
    fs::write(
        path.with_extension("tla"),
        format!("---- MODULE Order ----\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(path.with_extension("cfg"), cfg).unwrap();
    path.to_str().unwrap().to_owned()
}

/// The totals where a failure stopped the interpreter's search, whose statistics are withheld
fn stopped_at(report: &serde_json::Value) -> &serde_json::Value {
    assert!(report["stats"].is_null(), "{report}");
    &report["stopped_bfs"]
}

fn json_check(spec: &str, exit: i32) -> serde_json::Value {
    let out = run(&[
        "check",
        &format!("{spec}.tla"),
        &format!("{spec}.cfg"),
        "--cpu",
        "--cpu-backend",
        "interp",
        "--threads",
        "1",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(exit), "{out:?}");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["schema_version"], 1);
    assert_eq!(report["exit_code"], exit);
    report
}

const BEHAVIOR: &str = r#"VARIABLE x
Init == x = 0
Next == x' = 1-x
Done == x = 0 /\ x' = 1
Inv == x = 0
Act == [][x' = 0]_x
Live == <>[](x = 0)
Bad == PrintT(<<"post",TLCGet("distinct")>>) /\ FALSE
Thrown == PrintT(<<"post",TLCGet("distinct")>>) /\ Assert(FALSE,"end")
Show == [v |-> Print("alias",x)]"#;

#[test]
fn postconditions_follow_each_counterexample_and_preserve_its_exit() {
    let dir = tempfile::tempdir().unwrap();
    for (cfg, exit, primary, result) in [
        ("Next INVARIANT Inv", 12, "2110:1", "violation"),
        ("Done", 11, "2114:1", "deadlock"),
        ("Next PROPERTY Act", 13, "2112:1", "violation"),
        ("Next PROPERTY Live", 13, "2116:1", "violation"),
    ] {
        for (post, frame, held) in [("Bad", "2404:1", "false"), ("Thrown", "2405:1", "failed")] {
            let spec = fixture(
                dir.path(),
                BEHAVIOR,
                &format!("INIT Init NEXT {cfg} ALIAS Show POSTCONDITION {post}"),
            );
            let text = compare(&[&spec], exit);
            let ids = events(&text);
            let at = |s| {
                ids.iter()
                    .position(|&e| e == s)
                    .unwrap_or_else(|| panic!("missing {s}: {text}"))
            };
            assert!(at(primary) < at("2217:4"));
            let parsed = parse(&text);
            let header = parsed
                .iter()
                .skip_while(|e| **e != Event::Start(primary))
                .skip(1)
                .take_while(|e| !matches!(e, Event::End(_)));
            assert!(header.collect::<Vec<_>>().iter().all(|e| !matches!(e, Event::Payload(line) if line.contains("Postcondition") || line.contains("postcondition"))), "{text}");
            assert!(ids.iter().rposition(|&e| e == "2217:4").unwrap() < at(r#"<<"post", 2>>"#));
            assert!(at(r#"<<"post", 2>>"#) < at(frame));
            assert_eq!(ids.iter().filter(|&&e| e == frame).count(), 1);
            let report = json_check(&spec, exit);
            assert_eq!(report["result"], result);
            assert_eq!(report["postcondition"]["checked"][0]["outcome"], held);
            assert_eq!(
                report["postcondition"]["printed"],
                serde_json::json!([r#"<<"post", 2>>"#])
            );
            // a temporal violation comes after the whole search, whose statistics stand
            let totals = match cfg {
                "Next PROPERTY Live" => &report["stats"],
                _ => stopped_at(&report),
            };
            assert_eq!(totals["distinct"], 2);
            assert_eq!(
                report["prints"].as_array().unwrap().last().unwrap(),
                r#"<<"post", 2>>"#
            );
            assert!(report["error"].is_null());
            if cfg == "Next PROPERTY Live" {
                assert_eq!(report["violation"]["property"], "Live");
                assert_eq!(report["lasso_trace"]["cycle"][0]["vars"]["v"], 0);
            } else {
                assert_eq!(report["trace"][1]["vars"]["v"], 1);
            }
        }
    }
}

#[test]
fn recovery_aliases_and_witness_prints_stay_between_the_recorded_events() {
    let dir = tempfile::tempdir().unwrap();
    let spec = fixture(
        dir.path(),
        r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ PrintT(<<"next",x>>) /\ x' = x+1
Show == [v |-> Print("alias",x)]"#,
        "INIT Init NEXT Next ALIAS Show",
    );
    let text = compare(&[&spec], 11);
    let ids = events(&text);
    let n0 = r#"<<"next", 0>>"#;
    let n1 = r#"<<"next", 1>>"#;
    let a0 = r#""alias"  0"#;
    let a1 = r#""alias"  1"#;
    let a2 = r#""alias"  2"#;
    assert_eq!(
        &ids[7..],
        [
            n0, n1, "2114:1", n0, "2121:1", a0, "2217:4", a1, "2217:4", n1, a2, "2217:4", n0, n1,
            a0, a1, a2, "2200:0", "2199:0", "2194:0", "2186:0"
        ]
    );
    let path = dir.path().join("values");
    let out = run(&["tlc", "-tool", "-userFile", path.to_str().unwrap(), &spec]);
    assert_eq!(
        frames(&out, 11).iter().filter(|&&f| f == (2217, 4)).count(),
        3
    );
    assert_eq!(
        fs::read_to_string(path)
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        [n0, n1, n0, a0, a1, n1, a2, n0, n1, a0, a1, a2]
    );
}

#[test]
fn plain_progress_and_partial_initial_state() {
    let dir = tempfile::tempdir().unwrap();
    for (cfg, exit, progress) in [("INVARIANT Inv", 12, 0), ("PROPERTY Live", 13, 1)] {
        let spec = fixture(dir.path(), BEHAVIOR, &format!("INIT Init NEXT Next {cfg}"));
        let out = run(&["tlc", &spec]);
        assert_eq!(out.status.code(), Some(exit));
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(text.matches("Progress(").count(), progress);
        if progress == 1 {
            assert!(text.contains("Back to state 1: <Next>"), "{text}");
        }
        let framed = run(&["tlc", "-tool", &spec]);
        assert_eq!(
            frames(&framed, exit)
                .iter()
                .filter(|&&f| f == (2200, 0))
                .count(),
            progress + 1
        );
    }
    let spec = fixture(
        dir.path(),
        "VARIABLES x,y\nInit == x = 0\nNext == UNCHANGED <<x,y>>",
        "INIT Init NEXT Next",
    );
    let text = compare(&[&spec], 255);
    assert_eq!(&events(&text)[6..], ["2102:1", "2186:0"]);
    assert!(
        text.contains("While working on the initial state:\n/\\ x = 0\n/\\ y = null"),
        "{text}"
    );
}

#[test]
fn startup_prints_survive_configuration_errors_without_search_fields() {
    let dir = tempfile::tempdir().unwrap();
    for (cfg, code) in [
        ("INIT Init INVARIANT Inv", "2232:1"),
        ("INIT Init NEXT Next INVARIANT Bad", "2230:1"),
    ] {
        let spec = fixture(
            dir.path(),
            r#"VARIABLE x
Boot == PrintT("startup")
Init == x = 0
Next == x' = x
Inv == x = 0
Bad == FALSE"#,
            cfg,
        );
        let text = compare(&[&spec], 151);
        assert_eq!(
            &events(&text)[1..],
            [
                "2187:0",
                "2220:0",
                "2219:0",
                "2185:0",
                r#""startup""#,
                code,
                "2186:0"
            ]
        );
        let report = json_check(&spec, 151);
        assert_eq!(report["result"], "stopped");
        assert_eq!(report["prints"], serde_json::json!([r#""startup""#]));
        for key in ["trace", "stats", "violation", "lasso_trace", "simulation"] {
            assert_eq!(report.get(key), Some(&serde_json::Value::Null));
        }
    }
}

#[test]
fn refusals_keep_tlc_spelling_and_one_error_prefix() {
    for args in [
        &["-workers", "0"][..],
        &["-coverage", "x"],
        &["-coverage", "1", "-continue"],
        &["-dump", "dot,strict", "ignored"],
    ] {
        let out = run(&[&["tlc"], args, &["Missing"]].concat());
        assert_eq!(out.status.code(), Some(1));
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(text.matches("Error: ").count(), 1, "{text}");
        assert!(!text.contains("--"), "{text}");
        if args[0] != "-workers" {
            assert!(text.contains(args[0]), "{text}");
        }
    }
}

#[test]
fn exception_frames_belong_to_the_check_that_raised_them() {
    let dir = tempfile::tempdir().unwrap();
    let body = r#"VARIABLE x
Init == x = 0
Next == x' = 1-x
Div == 1 \div (1-x) > 0
Fail == Assert(x = 0, "boom")
ADiv == 1 \div (1-x') > 0
AFail == Assert(x' = 0, "boom")
LDiv == <>Div
LFail == <>Fail
IDiv == <>(1 \div x > 0)
IFail == <>Assert(x # 0,"boom")"#;
    for (cfg, exit, outer, inner) in [
        ("INVARIANT Div", 76, "2111:1", "2179:0"),
        ("INVARIANT Fail", 76, "2111:1", "2132:0"),
        ("PROPERTY IDiv", 255, "1000:1", "2179:0"),
        ("PROPERTY IFail", 255, "1000:1", "2132:0"),
        ("CONSTRAINT Div", 255, "2179:1", "2121:1"),
        ("CONSTRAINT Fail", 14, "2132:1", "2121:1"),
        ("ACTION_CONSTRAINT ADiv", 255, "2179:1", "2121:1"),
        ("ACTION_CONSTRAINT AFail", 14, "2132:1", "2121:1"),
        ("PROPERTY LDiv", 255, "2103:1", "2179:1"),
        ("PROPERTY LFail", 14, "2103:1", "2132:1"),
    ] {
        let spec = fixture(dir.path(), body, &format!("INIT Init NEXT Next {cfg}"));
        let text = compare(&[&spec], exit);
        assert!(
            events(&text).windows(2).any(|pair| pair == [outer, inner]),
            "{cfg}: {text}"
        );
        let problem = if cfg.ends_with("Div") {
            r"The second argument of \div is 0."
        } else {
            "The first argument of Assert evaluated to FALSE"
        };
        assert!(
            parse(&text)
                .iter()
                .any(|e| matches!(e,Event::Payload(line) if line.starts_with(problem))),
            "{cfg}: {text}"
        );
    }
}

#[test]
fn interrupted_recovery_shows_only_the_recovered_prefix() {
    let dir = tempfile::tempdir().unwrap();
    let spec = fixture(
        dir.path(),
        r#"VARIABLE x
Init == x = 0
Next == x' \in {1,2} /\ (x'=1 \/ Assert(FALSE,"late"))
Inv == x = 0"#,
        "INIT Init NEXT Next INVARIANT Inv",
    );
    let text = compare(&[&spec], 12);
    assert_eq!(
        &events(&text)[7..],
        [
            "2110:1", "2121:1", "2217:4", "1000:1", "2132:0", "2200:0", "2199:0", "2194:0",
            "2186:0"
        ]
    );
    assert!(text.contains("1: <Initial predicate>\nx = 0"));
    assert!(text.contains("\"late\""));
}

// compare the whole diagnostic, including nested payloads, state labels and spacing.
// TLC's default random fingerprint can change which tableau successor it visits first
fn diagnostic(spec: &str, exit: i32, first: &str) -> (String, String) {
    let args = ["-workers", "1", "-fp", "0", spec];
    let jar = live_tlc::jar();
    let run_mode = |tool: bool| {
        let flags = if tool { &["-tool"][..] } else { &[] };
        let actual = run(&[&["tlc"][..], flags, &args].concat());
        let text = String::from_utf8(actual.stdout).unwrap();
        assert_eq!(actual.status.code(), Some(exit), "{text}");
        assert!(actual.stderr.is_empty(), "{:?}", actual.stderr);
        if let Some(jar) = jar {
            let dir = tempfile::tempdir().unwrap();
            let oracle = oracle_command(jar, dir.path(), &[flags, &args].concat())
                .output()
                .unwrap();
            let expected = String::from_utf8(oracle.stdout).unwrap();
            assert_eq!(oracle.status.code(), Some(exit), "{expected}");
            if tool {
                assert_eq!(events(&text), events(&expected), "{text}\n{expected}");
            }
            let start = if tool {
                format!("@!@!@STARTMSG {first} ")
            } else {
                "Error: ".into()
            };
            let section = |s: &str| {
                let at = s.find(&start).unwrap_or_else(|| panic!("{s}"));
                s[at..]
                    .lines()
                    .take_while(|l| {
                        !l.starts_with("@!@!@STARTMSG 2200:")
                            && !l.starts_with("@!@!@STARTMSG 2186:")
                            && !l.starts_with("Finished in ")
                            && !l.ends_with("states left on queue.")
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            };
            assert_eq!(section(&text), section(&expected));
            if let Some(totals) = expected
                .lines()
                .find(|l| l.ends_with("states left on queue.") && !l.starts_with("Progress"))
            {
                assert!(text.lines().any(|l| l == totals), "{totals}\n{text}");
            }
        }
        text
    };
    (run_mode(true), run_mode(false))
}

#[test]
fn tableau_counterexample_keeps_the_return_to_the_initial_state_before_postconditions() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Counter");
    let source = include_str!("specs/tlc/Counter.tla");
    let base = "CONSTANT Limit = 3\nSPECIFICATION Spec\nPROPERTY BoxedName\n";
    fs::write(spec.with_extension("tla"), source).unwrap();
    fs::write(
        spec.with_extension("cfg"),
        format!("{base}POSTCONDITION Small\n"),
    )
    .unwrap();
    let (tool, plain) = diagnostic(spec.to_str().unwrap(), 12, "2116:1");
    assert_eq!(&events(&tool)[14..16], ["2405:1", "2280:0"]);
    assert!(plain.contains("x = 0\n\nError: Evaluating postcondition Small"));
    for post in [None, Some(""), Some(" /\\ FALSE")] {
        let mut cfg = base.to_owned();
        let body = if let Some(suffix) = post {
            cfg.push_str("POSTCONDITION Show\n");
            source
                .replace("EXTENDS Naturals", "EXTENDS Naturals, TLC")
                .replace(
                    "====",
                    &format!("Show == PrintT(TLCGet(\"distinct\")){suffix}\n===="),
                )
        } else {
            source.to_owned()
        };
        fs::write(spec.with_extension("tla"), body).unwrap();
        fs::write(spec.with_extension("cfg"), cfg).unwrap();
        let spec = spec.to_str().unwrap();
        let (tool, plain) = diagnostic(spec, 12, "2116:1");
        let mut tail = vec!["2116:1", "2264:1", "2217:4", "2217:4", "2217:4", "2217:4"];
        if post.is_some() {
            tail.push("3");
        }
        if post.is_some_and(|s| !s.is_empty()) {
            tail.push("2404:1");
        }
        tail.extend(["2200:0", "2199:0", "2194:0", "2186:0"]);
        assert_eq!(&events(&tool)[8..], tail);
        assert!(plain.contains("Error: Temporal property BoxedName was violated.\n\nError: The following behavior constitutes a counter-example:\n\nState 1: <Initial predicate>\nx = 0\n"));
        assert_eq!(
            plain
                .lines()
                .filter(|l| l.starts_with("x = "))
                .collect::<Vec<_>>(),
            ["x = 0", "x = 1", "x = 2", "x = 0"]
        );
        assert!(
            plain.contains("4 states generated, 3 distinct states found, 0 states left on queue.")
        );
        assert_eq!(plain.contains("x = 0\n\n3\n"), post.is_some());
        let report = json_check(spec, 12);
        assert_eq!(report["trace"][3]["vars"]["x"], 0);
        assert_eq!(report["violation"]["property"], "BoxedName");
        if let Some(suffix) = post {
            assert_eq!(
                report["postcondition"]["checked"][0]["outcome"],
                if suffix.is_empty() { "true" } else { "false" }
            );
        }
    }
}

#[test]
fn replay_distinguishes_nested_expression_errors_from_fingerprinting() {
    let dir = tempfile::tempdir().unwrap();
    let body = r#"LOCAL INSTANCE Sequences
VARIABLE x
Init == x = 0
Next == x' = 1-x
Pick == x' = CHOOSE y \in {} : TRUE
First == x' = Head(<<>>)
Act == [][x' = Head(<<>>)]_x
Stored == <<1>>
Read == x' = Stored[2]
Build == x' = <<1>>[2]"#;
    for (cfg, exit, first, stack) in [
        ("Pick", 75, "1000:1", "2103:1"),
        ("First", 255, "2184:1", "2103:1"),
        ("Next PROPERTY Act", 255, "2113:1", "2103:1"),
        ("Read", 75, "1000:1", "2103:1"),
        ("Build", 75, "1000:1", "2147:1"),
    ] {
        let spec = fixture(dir.path(), body, &format!("INIT Init NEXT {cfg}"));
        let (tool, plain) = diagnostic(&spec, exit, first);
        let ids = events(&tool);
        assert_eq!(ids[7], first);
        assert_eq!(ids[ids.len() - 5], stack);
        assert_eq!(
            ids.iter().filter(|&&id| id == "2217:4").count(),
            if first == "2113:1" { 2 } else { 1 }
        );
        assert_eq!(
            plain.contains("Error: TLC was unable to fingerprint."),
            stack == "2147:1"
        );
        assert_eq!(plain.contains("Error: The error occurred when TLC was evaluating the nested\nexpressions at the following positions:"), stack == "2103:1");
    }
}

#[test]
fn non_boolean_checks_keep_their_enclosing_error_and_source() {
    let dir = tempfile::tempdir().unwrap();
    for (check, exit, first) in [
        ("ASSUME 42", 10, "2105:1"),
        ("POSTCONDITION Post", 10, "2405:1"),
        ("INVARIANT Inv", 76, "2111:1"),
        ("CONSTRAINT Inv", 75, "1000:1"),
    ] {
        let (assume, cfg) = if first == "2105:1" {
            (check, "")
        } else {
            ("", check)
        };
        let spec = fixture(
            dir.path(),
            &format!(
                "VARIABLE x\n{assume}\nInit == x = 0\nNext == x' = 1-x\nInv == IF x = 0 THEN TRUE ELSE 42\nPost == TLCGet(\"distinct\")"
            ),
            &format!("INIT Init NEXT Next {cfg}"),
        );
        let (tool, plain) = diagnostic(&spec, exit, first);
        assert!(
            events(&tool).windows(2).any(|p| p == [first, "2215:0"]),
            "{tool}"
        );
        let reason = "TLC expected a boolean value, but did not find one.";
        assert!(tool.contains(&format!("@!@!@STARTMSG 2215:0 @!@!@\n{reason} ")));
        assert!(plain.contains(reason));
        if first == "2105:1" {
            assert!(plain.contains(&format!(
                "Error: Evaluating assumption 42 failed.\n{reason} 42\n"
            )));
        }
        if first == "1000:1" {
            assert!(events(&tool).contains(&"2103:1"));
            assert!(!events(&tool).contains(&"2147:1"));
        }
    }
}

#[test]
fn only_constant_invariants_warn_before_missing_next() {
    let dir = tempfile::tempdir().unwrap();
    for (decl, value, check, warn) in [
        ("T == TRUE", "", "PROPERTY T", false),
        ("T == 2 > 1", "", "PROPERTY T", false),
        ("CONSTANT T", "CONSTANT T = TRUE", "PROPERTY T", false),
        ("CONSTANT T", "CONSTANT T = TRUE", "INVARIANT T", true),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == x = 0\n{decl}"),
            &format!("{value}\nSPECIFICATION Init\n{check}"),
        );
        let (tool, plain) = diagnostic(&spec, 75, "2115:1");
        let mut tail = Vec::new();
        if warn {
            tail.push("2149:3");
        }
        tail.extend(["2189:0", "2190:0", "2115:1", "2186:0"]);
        assert_eq!(&events(&tool)[5..], tail);
        assert_eq!(
            plain.contains("Warning: The invariant T is a constant-level formula"),
            warn
        );
        assert!(!plain.contains("is a state-level formula"));
        assert!(
            plain.contains(
                "Error: No next state actions defined to generate successor states from."
            )
        );
    }
}

fn assert_totals(text: &str, generated: u64, distinct: u64, queued: u64, depth: u64) {
    assert!(text.lines().any(|l| l == format!("{generated} states generated, {distinct} distinct states found, {queued} states left on queue.")), "{text}");
    assert!(
        text.contains(&format!(
            "The depth of the complete state graph search is {depth}."
        )),
        "{text}"
    );
}

#[test]
fn stored_tuple_failure_uses_the_call_that_ran() {
    let dir = tempfile::tempdir().unwrap();
    let spec = fixture(
        dir.path(),
        r#"VARIABLES x,t
Init == x = 1 /\ t = <<1>>
Helper == t[x+1]
Next == /\ x' = <<1,2>>[x] /\ t' = <<Helper>>"#,
        "INIT Init NEXT Next",
    );
    let (tool, plain) = diagnostic(&spec, 75, "1000:1");
    assert_eq!(
        &events(&tool)[5..],
        [
            "2189:0", "2190:0", "1000:1", "2121:1", "2217:4", "2103:1", "2200:0", "2199:0",
            "2194:0", "2186:0"
        ]
    );
    for text in [tool, plain] {
        assert!(text.contains("1: <Initial predicate>\n/\\ t = <<1>>\n/\\ x = 1\n"));
        assert!(text.contains("6. Line 5, column 11 to line 5, column 16 in Order\n\n"));
        assert_totals(&text, 1, 1, 0, 1);
    }
}

#[test]
fn initial_check_errors_keep_their_state_and_exception_class() {
    let dir = tempfile::tempdir().unwrap();
    for (check, kept) in [("INVARIANT", 1), ("CONSTRAINT", 0)] {
        for (expr, first, inner) in [
            ("IF x = 0 THEN 7 ELSE TRUE", "2102:1", "2215:0"),
            (r"1 \div x = 2", "1000:1", "2179:0"),
        ] {
            let spec = fixture(
                dir.path(),
                &format!("VARIABLE x\nInit == x = 0\nNext == x' = 1-x\nInv == {expr}"),
                &format!("INIT Init NEXT Next {check} Inv"),
            );
            let (tool, plain) = diagnostic(&spec, 75, first);
            assert_eq!(
                &events(&tool)[5..],
                [
                    "2189:0", first, inner, "2103:1", "2200:0", "2199:0", "2194:0", "2186:0"
                ]
            );
            for text in [tool, plain] {
                assert_eq!(
                    text.contains("While working on the initial state:\nx = 0"),
                    first == "2102:1"
                );
                assert!(text.contains("0. Line 4, column 9 to line 4, column 13 in Order"));
                assert_totals(&text, 1, kept, kept, 1);
            }
            if check == "INVARIANT" {
                let report = json_check(&spec, 75);
                assert_eq!(report["error"]["kind"], "evaluation");
                assert_eq!(report["error"]["invariant"], "Inv");
            }
        }
    }
}

#[test]
fn property_warnings_use_the_whole_configured_property() {
    let dir = tempfile::tempdir().unwrap();
    let base = "VARIABLE x\nInit == x = 0\nNext == x' = 1-x";
    let spec = fixture(
        dir.path(),
        &format!("{base}\nP == x = 0 /\\ <>[](x = 1)"),
        "INIT Init NEXT Next PROPERTY P",
    );
    let text = compare(&[&spec], 13);
    assert_eq!(
        &events(&text)[5..],
        [
            "2212:0", "2189:0", "2190:0", "2200:0", "2192:0", "2116:1", "2264:1", "2217:4",
            "2218:4", "2257:3", "2267:0", "2200:0", "2199:0", "2194:0", "2186:0"
        ]
    );
    assert_totals(&text, 3, 2, 0, 2);
    assert!(!events(&compare(&["-nowarning", &spec], 13)).contains(&"2257:3"));
    let spec = fixture(
        dir.path(),
        &format!("{base}\nP == <>(x = 3)"),
        "INIT Init NEXT Next PROPERTY P",
    );
    let no_warning = compare(&[&spec], 13);
    assert!(events(&no_warning).contains(&"2218:4"));
    assert!(!events(&no_warning).contains(&"2257:3"));
    for names in ["P", "P P"] {
        let spec = fixture(
            dir.path(),
            &format!("{base}\nA == x = 0\nP == A /\\ x < 5"),
            &format!("INIT Init NEXT Next PROPERTY {names}"),
        );
        let text = compare(&[&spec], 0);
        assert_eq!(&events(&text)[5..7], ["2255:3", "2189:0"]);
        assert_eq!(
            events(&text).iter().filter(|&&id| id == "2255:3").count(),
            1
        );
        assert!(text.contains("The formula P is a state-level formula"));
        assert_totals(&text, 3, 2, 0, 2);
        let quiet = compare(&["-nowarning", &spec], 0);
        assert!(!events(&quiet).contains(&"2255:3"));
        assert_totals(&quiet, 3, 2, 0, 2);
    }
}

fn outdegree(text: &str) -> Option<&str> {
    text.lines()
        .find(|line| line.starts_with("The average outdegree"))
}

#[test]
fn outdegree_counts_new_successors_once_per_expansion() {
    let dir = tempfile::tempdir().unwrap();
    for (next, extra, exit, degree) in [
        ("= x", "", 0, Some((0, 0, 0, 0))),
        ("= 1", "", 0, Some((1, 0, 1, 1))),
        (r"\in 1..40", "", 0, Some((1, 0, 31, 0))),
        ("= 1-x", "INVARIANT Bad", 76, Some((1, 1, 1, 1))),
        ("= 1-x", "INVARIANT Good", 12, None),
        ("= 1-x", "CONSTRAINT Drop", 0, None),
        ("= 1-x", "INVARIANT Initial", 75, None),
    ] {
        let spec = fixture(
            dir.path(),
            &format!(
                "VARIABLE x\nInit == x = 0\nNext == x' {next}\nBad == IF x = 0 THEN TRUE ELSE 7\nGood == x = 0\nDrop == x # 0\nInitial == IF x = 0 THEN 7 ELSE TRUE"
            ),
            &format!("INIT Init NEXT Next {extra}"),
        );
        let tool = compare(&[&spec], exit);
        let plain = run(&["tlc", &spec]);
        assert_eq!(plain.status.code(), Some(exit));
        let expected = degree.map(|(avg,min,max,p95)| format!("The average outdegree of the complete state graph is {avg} (minimum is {min}, the maximum {max} and the 95th percentile is {p95})."));
        assert_eq!(events(&tool).contains(&"2268:0"), expected.is_some());
        let plain = String::from_utf8(plain.stdout).unwrap();
        if let Some(jar) = live_tlc::jar() {
            let temp = tempfile::tempdir().unwrap();
            let oracle = oracle_command(jar, temp.path(), &["-workers", "1", &spec])
                .output()
                .unwrap();
            assert_eq!(oracle.status.code(), Some(exit));
            assert_eq!(
                outdegree(&plain),
                outdegree(std::str::from_utf8(&oracle.stdout).unwrap())
            );
        }
        for text in [tool, plain] {
            assert_eq!(
                text.lines()
                    .filter(|line| line.contains("outdegree"))
                    .collect::<Vec<_>>(),
                expected.iter().collect::<Vec<_>>(),
                "{text}"
            );
        }
    }
}

#[test]
fn compiled_search_omits_unmeasured_outdegree() {
    for cpu in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "tlc",
            "-tool",
            "--cpu-backend",
            cpu,
            "tests/specs/tlc/Counter",
        ]);
        let ids = frames(&out, 0);
        assert!(ids.contains(&(2193, 0)));
        assert!(!ids.contains(&(2268, 0)));
        assert_totals(std::str::from_utf8(&out.stdout).unwrap(), 4, 3, 0, 3);
    }
}

#[test]
fn initial_check_publishes_search_prints_once() {
    let dir = tempfile::tempdir().unwrap();
    let spec = fixture(
        dir.path(),
        r#"VARIABLE x
Init == PrintT(1) /\ x = 0
Next == x' = 1-x
Inv == IF PrintT(2) /\ x = 0 THEN 7 ELSE TRUE
Post == PrintT(3)"#,
        "INIT Init NEXT Next INVARIANT Inv POSTCONDITION Post",
    );
    // TLC prints 1 and 2 again as its second pass over Init replays the failing check; that
    // pass only places the error, so each print is published once
    let (text, framed, logged) = with_and_without_user_file(&[&spec], 75);
    let tail = [
        "2102:1", "2215:0", "2103:1", "2200:0", "2199:0", "2194:0", "2186:0",
    ];
    assert_eq!(&events(&text)[5..9], ["3", "2189:0", "1", "2"], "{text}");
    assert_eq!(&events(&text)[9..], tail, "{text}");
    assert_eq!(
        &events(&framed)[5..],
        [&["2189:0"][..], &tail].concat(),
        "{framed}"
    );
    assert_eq!(logged, ["3", "1", "2"]);
    for text in [&text, &framed] {
        assert!(
            text.contains("TLC expected a boolean value, but did not find one. line 6, col 8 to line 6, col 45 of module Order\n@!@!@ENDMSG 2215 @!@!@\nWhile working on the initial state:\nx = 0\n"),
            "{text}"
        );
        assert!(
            text.contains("positions:\n0. Line 4, column 9 to line 4, column 26 in Order\n1. Line 4, column 9 to line 4, column 17 in Order\n2. Line 4, column 22 to line 4, column 26 in Order\n"),
            "{text}"
        );
        assert_totals(text, 1, 1, 1, 1);
    }
}

#[test]
fn lazy_target_and_stateless_read_use_the_selected_source() {
    let dir = tempfile::tempdir().unwrap();
    let body = "VARIABLE x\nInit == x = 0\nNext == x' = 1-x";
    let spec = fixture(
        dir.path(),
        &format!("{body}\nBad == x' = (IF x = 0 THEN <<1>> ELSE <<2>>)[2]"),
        "INIT Init NEXT Bad",
    );
    let (text, _) = diagnostic(&spec, 75, "1000:1");
    assert!(events(&text).contains(&"2147:1"));
    assert!(text.contains("2. Line 6, column 28 to line 6, column 32 in Order"));
    let spec = fixture(
        dir.path(),
        &format!("{body}\nHelper == x = 0\nPost == IF TRUE THEN Helper ELSE x = 1"),
        "INIT Init NEXT Next POSTCONDITION Post",
    );
    let (text, _) = diagnostic(&spec, 10, "2405:1");
    assert!(text.contains("line 6, col 11 to line 6, col 11 of module Order"));
}

#[test]
fn parallel_levels_measure_each_committed_parent() {
    let dir = tempfile::tempdir().unwrap();
    let spec = fixture(
        dir.path(),
        r#"VARIABLE x
Init == x \in 1..40
Next == x' = IF x <= 40 THEN x+40 ELSE x"#,
        "INIT Init NEXT Next",
    );
    for workers in ["1", "2"] {
        let out = run(&["tlc", "-tool", "-workers", workers, &spec]);
        assert!(frames(&out, 0).contains(&(2268, 0)));
        let text = std::str::from_utf8(&out.stdout).unwrap();
        assert_eq!(
            outdegree(text),
            Some(
                "The average outdegree of the complete state graph is 1 (minimum is 0, the maximum 1 and the 95th percentile is 1)."
            )
        );
        assert_totals(text, 120, 80, 0, 2);
    }
}

#[test]
fn initial_check_runtime_errors_replay_init_with_the_raising_stack() {
    let dir = tempfile::tempdir().unwrap();
    let choose = r"(CHOOSE y \in {} : TRUE) = 1";
    for (init, check, expr, stack, kept) in [
        ("x = 0", "INVARIANT", choose, "2103:1", 1),
        (r"x \in {0, 1}", "INVARIANT", choose, "2103:1", 1),
        (r"x \in {0, 1}", "PROPERTY", choose, "2103:1", 1),
        ("x = 0", "INVARIANT", "<<x>>[2] = 1", "2147:1", 1),
        ("x = <<1>>", "INVARIANT", "x[2] = 1", "2147:1", 1),
        ("x = <<1>>", "CONSTRAINT", "x[2] = 1", "2147:1", 0),
        ("x = [a |-> 1]", "INVARIANT", r#"x["b"] = 1"#, "2147:1", 1),
    ] {
        // the first state Init yields is the one TLC reports
        let shown = init.replace(r"\in {0, 1}", "= 0");
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == {init}\nNext == x' = x\nInv == {expr}"),
            &format!("INIT Init NEXT Next {check} Inv"),
        );
        let (tool, plain) = diagnostic(&spec, 75, "2102:1");
        let ids = events(&tool);
        assert_eq!(
            ids[ids.iter().position(|&id| id == "2102:1").unwrap() + 1],
            stack,
            "{tool}"
        );
        assert!(!ids.contains(&"1000:1"), "{tool}");
        for text in [&tool, &plain] {
            assert!(
                text.contains(&format!("While working on the initial state:\n{shown}\n")),
                "{text}"
            );
            assert_totals(text, 1, kept, kept, 1);
        }
        assert_eq!(
            plain.contains("Error: TLC was unable to fingerprint."),
            stack == "2147:1"
        );
    }
}

#[test]
fn initial_check_places_a_failure_on_a_constant_where_the_operation_is() {
    let dir = tempfile::tempdir().unwrap();
    let body = |init: &str| {
        format!("VARIABLE x\nStored == <<1>>\nInit == {init}\nNext == x' = x\nInv == x[2] = 1")
    };
    // SpecProcessor computed the constant at startup, with no source, so TLC raises the
    // failure on it where the operation is
    let spec = fixture(
        dir.path(),
        &body("x = Stored"),
        "INIT Init NEXT Next INVARIANT Inv",
    );
    let (tool, plain) = diagnostic(&spec, 75, "2102:1");
    let ids = events(&tool);
    assert_eq!(
        ids[ids.iter().position(|&id| id == "2102:1").unwrap() + 1],
        "2103:1"
    );
    for text in [&tool, &plain] {
        assert!(
            text.contains("While working on the initial state:\nx = <<1>>\n"),
            "{text}"
        );
        assert_totals(text, 1, 1, 1, 1);
    }
}

/// The fingerprint stack TLC prints for a failure on a value: the frames active at the
/// operation, then the source of the value it applied to
fn fingerprint_stack(text: &str) -> Vec<&str> {
    let at = text
        .find("Fingerprint Stack Trace:\n")
        .unwrap_or_else(|| panic!("{text}"));
    text[at..]
        .lines()
        .skip(1)
        .take_while(|l| !l.is_empty() && !l.starts_with("Reason:"))
        .collect()
}

#[test]
fn values_a_step_builds_keep_their_source_through_its_checks() {
    let dir = tempfile::tempdir().unwrap();
    let head = "VARIABLE x\nInit == x = <<>>\n";
    // each value the step assigns is built at the tuple on the last row of the stack
    for (next, cfg, first, source) in [
        (
            r"Next == x' = <<1>> /\ x'[2] = 1",
            "",
            "1000:1",
            "Line 5, column 14 to line 5, column 18 in Order",
        ),
        (
            r"Next == LET v == <<1>> IN x' = v /\ x'[2] = 1",
            "",
            "1000:1",
            "Line 5, column 18 to line 5, column 22 in Order",
        ),
        (
            "Next == x' = <<1>>\nCon == x = <<>> \\/ x[2] = 1",
            "CONSTRAINT Con",
            "1000:1",
            "Line 5, column 14 to line 5, column 18 in Order",
        ),
        (
            "Next == x' = <<1>>\nAct == [][x'[2] = 1]_x",
            "PROPERTY Act",
            "2113:1",
            "Line 5, column 14 to line 5, column 18 in Order",
        ),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("{head}{next}"),
            &format!("INIT Init NEXT Next {cfg}"),
        );
        let (tool, plain) = diagnostic(&spec, 75, first);
        let ids = events(&tool);
        assert_eq!(ids[7], first, "{tool}");
        assert_eq!(ids[ids.len() - 5], "2147:1", "{tool}");
        assert!(!ids.contains(&"2103:1"), "{tool}");
        for text in [&tool, &plain] {
            // each row is numbered by its depth in the stack
            let last = fingerprint_stack(text)
                .last()
                .map(|row| row.split_once(". ").unwrap().1);
            assert_eq!(last, Some(source), "{text}");
            assert!(
                text.contains(
                    "Attempted to access index 2 of tuple\n<<1>>\nwhich is out of bounds."
                )
            );
        }
    }
    // a constant SpecProcessor computed and a value of the state the step leaves hold no
    // source, so TLC raises the failure where the operation is
    for next in [
        "Stored == <<1>>\nNext == x' = Stored /\\ x'[2] = 1",
        "Next == x' = <<1>> /\\ x[2] = 1",
    ] {
        let spec = fixture(dir.path(), &format!("{head}{next}"), "INIT Init NEXT Next");
        let (tool, _) = diagnostic(&spec, 75, "1000:1");
        let ids = events(&tool);
        assert_eq!(ids[ids.len() - 5], "2103:1", "{tool}");
        assert!(!ids.contains(&"2147:1"), "{tool}");
    }
}

#[test]
fn evaluation_errors_answer_with_tlcs_exit_and_counts() {
    let dir = tempfile::tempdir().unwrap();
    let jar = live_tlc::jar();
    // TLC frames a failure on a value its replay built with the value's source (2147) and any
    // other with the nested expressions (2103), a stack the interpreter may print either way
    for (init, next, inv, first, shown, (generated, distinct, queued)) in [
        (
            "x = 0",
            "x' = IF 1 THEN 0 ELSE 1",
            "TRUE",
            "1000:1",
            "x = 0",
            (1, 1, 0),
        ),
        (
            "x = [a |-> 1]",
            "x' = x",
            "x.b = 1",
            "2102:1",
            "x = [a |-> 1]",
            (1, 1, 1),
        ),
        (
            r"x = [i \in {1} |-> i]",
            "x' = x",
            "x[2] = 1",
            "2102:1",
            "x = <<1>>",
            (1, 1, 1),
        ),
        (
            r"x \in {0, 1}",
            "x' = x",
            r"1 \in 2",
            "2102:1",
            "x = 0",
            (1, 1, 1),
        ),
        (
            "x = 0",
            r#"x' = [<<1>> EXCEPT !["a"] = 2]"#,
            "TRUE",
            "1000:1",
            "x = 0",
            (1, 1, 0),
        ),
        (
            "x = 0",
            r"x' = (1 \in (UNION {1}))",
            "TRUE",
            "1000:1",
            "x = 0",
            (1, 1, 0),
        ),
        (
            "x = 0",
            "x' = x",
            "(IF TRUE THEN <<1>> ELSE <<2>>)[2] = 1",
            "2102:1",
            "x = 0",
            (1, 1, 1),
        ),
        // TLC's second pass over Init goes past a failure on a value it built, counting the
        // initial state after it
        (
            r"x \in {0, 1}",
            "x' = x",
            "(IF TRUE THEN <<1>> ELSE <<2>>)[2] = 1",
            "2102:1",
            "x = 0",
            (2, 1, 1),
        ),
        (
            r"x \in {0, 1}",
            "x' = x",
            r"1 \in (UNION {1})",
            "2102:1",
            "x = 0",
            (2, 1, 1),
        ),
        // the interpreter does not track a set member's source, which changes no count where
        // no initial state follows it, nor on a step, which stops where it fails
        (
            r"x \in {<<1>>}",
            "x' = x",
            "x[2] = 1",
            "2102:1",
            "x = <<1>>",
            (1, 1, 1),
        ),
        (
            "x = 0",
            r"x' \in {<<1>>} /\ x'[2] = 1",
            "TRUE",
            "1000:1",
            "x = 0",
            (1, 1, 0),
        ),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == {init}\nNext == {next}\nInv == {inv}"),
            "INIT Init NEXT Next INVARIANT Inv",
        );
        let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(75), "{next} {inv}: {text}");
        let ids = events(&text);
        let at = ids.iter().position(|&id| id == first);
        let at = at.unwrap_or_else(|| panic!("{text}"));
        let stack = match first {
            "2102:1" => {
                assert!(
                    text.contains(&format!("While working on the initial state:\n{shown}\n")),
                    "{text}"
                );
                ids[at + 1]
            }
            _ => {
                assert_eq!(ids[at + 1..at + 3], ["2121:1", "2217:4"], "{text}");
                assert!(text.contains(&format!("1: <Initial predicate>\n{shown}\n")));
                ids[at + 3]
            }
        };
        assert!(matches!(stack, "2147:1" | "2103:1"), "{text}");
        assert_totals(&text, generated, distinct, queued, 1);
        let report = json_check(&spec, 75);
        assert_eq!(report["result"], "error", "{report}");
        let stats = stopped_at(&report);
        assert_eq!(
            (&stats["generated"], &stats["distinct"], &stats["queue"]),
            (&generated.into(), &distinct.into(), &queued.into()),
            "{report}"
        );
        if let Some(jar) = jar {
            let oracle = oracle_command(jar, dir.path(), &["-tool", "-workers", "1", &spec])
                .output()
                .unwrap();
            let expected = String::from_utf8(oracle.stdout).unwrap();
            assert_eq!(oracle.status.code(), Some(75), "{expected}");
            assert!(events(&expected).contains(&first), "{expected}");
            assert_totals(&expected, generated, distinct, queued, 1);
        }
    }
}

#[test]
fn tools_own_errors_checking_an_initial_state_stop_before_the_next() {
    let dir = tempfile::tempdir().unwrap();
    let jar = live_tlc::jar();
    // TLC's `Tool` raises these itself, outside any value's source, so its second pass over
    // Init stops at the first initial state and never counts the second
    let failures = [
        "IF 1 THEN TRUE ELSE FALSE",
        "~1",
        "CASE FALSE -> TRUE",
        r"[i \in {1} |-> i][2] = 1",
        "<<1>>.a = 1",
        // a scalar never has a source, whatever it is compared with or bound over
        "1 = {1}",
        r"\A y \in 1 : TRUE",
    ];
    // a state the check fails is neither distinct nor queued under a CONSTRAINT or VIEW
    let checks = [
        ("INVARIANT Inv", "Inv", (1, 1)),
        ("CONSTRAINT Inv", "Inv", (0, 0)),
        ("PROPERTY Prop", "Inv", (1, 1)),
        ("VIEW V", "<<x, Inv>>", (0, 0)),
    ];
    for failure in failures {
        for (cfg, view, (distinct, queued)) in checks {
            let spec = fixture(
                dir.path(),
                &format!(
                    "VARIABLE x\nInit == x \\in {{0, 1}}\nNext == x' = x\nInv == {failure}\nProp == Inv\nV == {view}"
                ),
                &format!("INIT Init NEXT Next {cfg}"),
            );
            let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(75), "{cfg} {failure}: {text}");
            let ids = events(&text);
            let at = ids.iter().position(|&id| id == "2102:1");
            let at = at.unwrap_or_else(|| panic!("{text}"));
            assert_eq!(ids[at + 1], "2103:1", "{cfg} {failure}: {text}");
            assert!(!ids.contains(&"2147:1"), "{text}");
            assert!(
                text.contains("While working on the initial state:\nx = 0\n"),
                "{text}"
            );
            assert_totals(&text, 1, distinct, queued, 1);
            let report = json_check(&spec, 75);
            assert_eq!(report["result"], "error", "{report}");
            let stats = stopped_at(&report);
            assert_eq!(
                (&stats["generated"], &stats["distinct"], &stats["queue"]),
                (&1.into(), &distinct.into(), &queued.into()),
                "{cfg} {failure}: {report}"
            );
            if let Some(jar) = jar {
                let oracle = oracle_command(jar, dir.path(), &["-tool", "-workers", "1", &spec])
                    .output()
                    .unwrap();
                let expected = String::from_utf8(oracle.stdout).unwrap();
                assert_eq!(oracle.status.code(), Some(75), "{expected}");
                let ids = events(&expected);
                let at = ids.iter().position(|&id| id == "2102:1").unwrap();
                assert_eq!(ids[at + 1], "2103:1", "{expected}");
                assert_totals(&expected, 1, distinct, queued, 1);
            }
        }
    }
}

fn initial_formatting_case(dir: &Path, definitions: &str, expr: &str) -> String {
    fixture(
        dir,
        &format!(
            "VARIABLE x\n{definitions}\nInit == x \\in {{0, 1}}\nNext == x' = x\nInv == {expr}"
        ),
        "INIT Init NEXT Next INVARIANT Inv",
    )
}

#[test]
fn formatting_an_operand_can_change_the_initial_state_count() {
    let dir = tempfile::tempdir().unwrap();
    for (definitions, expr) in [
        ("", r#"1 = {1, "a"}"#),
        ("", r#"1 # {1, "a"}"#),
        ("", "1 = UNION {1}"),
        ("", r#"1 = <<{1, "a"}>>"#),
        ("", r#"1 = [a |-> {1, "a"}]"#),
        ("", r#"1 = SUBSET {1, "a"}"#),
        ("", r#"1 = (1 :> {1, "a"})"#),
        ("", r#"{1, "a"} \in 2"#),
        ("", r"(UNION {1}) \in 2"),
        ("", r#"<<{1, "a"}>> \in 2"#),
        ("", r#"{1, "a"}.a = 1"#),
        ("", "(UNION {1}).a = 1"),
        ("", r#"[a |-> {1, "a"}].b = 1"#),
        (
            r"F == [i \in SUBSET {1}, j \in SUBSET {1} |-> i]",
            r#"F[{1, "a"}] = 1"#,
        ),
        ("R == [a |-> 1]", r#"R[{1, "a"}] = 1"#),
        ("T == <<1>>", r#"T[{1, "a"}] = 1"#),
        ("", r#"<<1>>[{1, "a"}] = 1"#),
        ("", r#"[a |-> 1][{1, "a"}] = 1"#),
        ("", r#"<<1>>[SUBSET {1, "a"}] = 1"#),
        ("", r#"[a |-> 1][SUBSET {1, "a"}] = 1"#),
        (r#"R == [a |-> {1, "a"}]"#, r#"R["b"] = 1"#),
        (r#"T == <<{1, "a"}>>"#, "T[2] = 1"),
        // TLC raises the error of printing the receiver, not of the missing key, though the
        // pass built the receiver
        ("", r#"[a |-> {1, "a"}]["b"] = 1"#),
        ("", r#"[a |-> UNION {1}]["b"] = 1"#),
        ("", r#"[a |-> (UNION {1}) \cup {2}]["b"] = 1"#),
        ("", r#"<<{1, "a"}>>[2] = 1"#),
        ("R == [a |-> UNION {1}]", r#"R["b"] = 1"#),
    ] {
        let spec = initial_formatting_case(dir.path(), definitions, expr);
        let out = run(&["tlc", "-tool", "-workers", "1", &spec]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(1), "{definitions} {expr}: {text}");
        assert!(!events(&text).contains(&"2103:1"), "{text}");
        assert!(!text.contains("states generated"), "{text}");
        let report = json_check(&spec, 1);
        assert_eq!(report["result"], "stopped", "{report}");
        assert_eq!(report["error"]["reason"], "unsupported", "{report}");
        for field in ["stats", "verdict", "trace", "violation"] {
            assert!(report[field].is_null(), "{expr}: {report}");
        }
    }
    // a function on the pairs of two bounds formats its key, a set it built, where the pass
    // built the function too, so either source gives TLC's count
    let spec = initial_formatting_case(
        dir.path(),
        "",
        r#"[i \in {1}, j \in {1} |-> i][{1, "a"}] = 1"#,
    );
    placed_failure(&spec, "2147:1", (2, 1, 1));
    // the pass built both sets, so TLC counts every state whichever of them refuses to print
    let spec = initial_formatting_case(dir.path(), "", r#"1 = ({1} \cup {"a"})"#);
    placed_failure(&spec, "2147:1", (2, 1, 1));
}

/// TLC lists `UNION S` by asking each member it kept whether it equals the next, outside any
/// set's own source, so only the member asked and the one it is compared with decide whether the
/// second pass goes past the failure and counts the state after it
#[test]
fn a_union_failure_is_placed_by_the_members_compared() {
    let dir = tempfile::tempdir().unwrap();
    let (nested, built) = (("2103:1", 1), ("2147:1", 2));
    for (definitions, expr, (stack, generated)) in [
        ("", r#"UNION {{1, "a"}} = {}"#, nested),
        ("", r#"UNION {{1}, {"a"}} = {}"#, nested),
        (r#"K == {{1, "a"}}"#, "UNION K = {}", nested),
        ("", r#"1 \in UNION {{1, "a"}}"#, nested),
        (
            "",
            r#"[i \in {1}, j \in {1} |-> i][UNION {{1, "a"}}] = 1"#,
            nested,
        ),
        // the number is asked, whatever it is compared with
        ("", "UNION {{1, <<1>>}} = {}", nested),
        ("", "UNION {{1, 2}, {<<1>>}} = {}", nested),
        ("", r"\A k \in {<<1>>} : UNION {{1, 2}, {k}} = {}", nested),
        // a function never holds a source
        (
            "",
            r#"UNION {{[i \in {1} |-> 1]}, {[i \in {1} |-> "a"]}} = {}"#,
            nested,
        ),
        ("", "UNION {{<<1>>, 1}} = {}", built),
        ("", r#"UNION {{<<1>>}, {<<"a">>}} = {}"#, built),
        ("", r#"UNION {{{1}, {2}}, {{"a"}}} = {}"#, built),
        ("", r#"UNION {{<<x>>, <<"a">>}} = {}"#, built),
        (r#"F(S) == UNION {S, {<<"a">>}}"#, "F({<<1>>}) = {}", built),
    ] {
        let spec = initial_formatting_case(dir.path(), definitions, expr);
        placed_failure(&spec, stack, (generated, 1, 1));
    }
}

/// Checks that the failure on the first initial state of `spec` is placed by the message `stack`,
/// with the generated, distinct and queued counts of `totals`, as TLC answers where it runs
fn placed_failure(spec: &str, stack: &str, totals: (u64, u64, u64)) {
    let (generated, distinct, queued) = totals;
    let flags = ["-tool", "-workers", "1", "-fp", "0", spec];
    let out = run(&[&["tlc"][..], &flags].concat());
    let mut answers = vec![out];
    if let Some(jar) = live_tlc::jar() {
        let dir = tempfile::tempdir().unwrap();
        answers.push(oracle_command(jar, dir.path(), &flags).output().unwrap());
    }
    for out in answers {
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(75), "{text}");
        let ids = events(&text);
        let at = ids.iter().position(|&id| id == "2102:1");
        let at = at.unwrap_or_else(|| panic!("{text}"));
        assert_eq!(ids[at + 1], stack, "{text}");
        assert_totals(&text, generated, distinct, queued, 1);
    }
    let report = json_check(spec, 75);
    assert_eq!(report["result"], "error", "{report}");
    for (field, count) in [
        ("generated", generated),
        ("distinct", distinct),
        ("queue", queued),
    ] {
        assert_eq!(stopped_at(&report)[field], count, "{field}: {report}");
    }
}

/// A wrong-kind key formats only the key in TLC (`TupleValue.apply` and `RecordValue.apply`),
/// never the receiver, so an unprintable member in the receiver does not prevent placing the
/// error for either a built or an unsourced receiver, and valid accesses that leave the mixed
/// set unused pass
#[test]
fn wrong_type_keys_do_not_format_the_receiver() {
    let dir = tempfile::tempdir().unwrap();
    let jar = live_tlc::jar();
    for (definitions, expr) in [
        ("", r#"<<{1, "a"}>>["a"] = 1"#),
        ("", r#"[a |-> {1, "a"}][1] = 1"#),
        (r#"T == <<{1, "a"}>>"#, r#"T["a"] = 1"#),
        (r#"R == [a |-> {1, "a"}]"#, "R[1] = 1"),
        ("", r#"<<{1, "a"}>>[<<1>>] = 1"#),
    ] {
        let spec = initial_formatting_case(dir.path(), definitions, expr);
        placed_failure(&spec, "2147:1", (2, 1, 1));
    }
    for (definitions, expr) in [
        ("T == <<SUBSET (1..30)>>", r#"T["a"] = 1"#),
        ("R == [a |-> SUBSET (1..30)]", "R[1] = 1"),
    ] {
        let spec = initial_formatting_case(dir.path(), definitions, expr);
        placed_failure(&spec, "2103:1", (1, 1, 1));
    }
    for view in [
        r#"IF x.a = 0 THEN <<{1, "a"}>>["a"] ELSE x"#,
        r#"IF x.a = 0 THEN [a |-> {1, "a"}][1] ELSE x"#,
    ] {
        let spec = fixture(
            dir.path(),
            &format!(
                "VARIABLE x\nInit == x \\in {{[a |-> 0], [a |-> 1]}}\nNext == UNCHANGED x\nV == {view}"
            ),
            "INIT Init NEXT Next VIEW V",
        );
        placed_failure(&spec, "2103:1", (1, 0, 0));
    }
    for (definitions, expr) in [
        ("", r#"<<1, {1, "a"}>>[1] = 1"#),
        ("", r#"[a |-> 1, b |-> {1, "a"}]["a"] = 1"#),
        (r#"T == <<1, {1, "a"}>>"#, "T[1] = 1"),
        (r#"R == [a |-> 1, b |-> {1, "a"}]"#, r#"R["a"] = 1"#),
    ] {
        let spec = initial_formatting_case(dir.path(), definitions, expr);
        let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{definitions} {expr}: {text}");
        assert_totals(&text, 4, 2, 0, 1);
        let report = json_check(&spec, 0);
        assert_eq!(report["result"], "ok", "{definitions} {expr}: {report}");
        assert_eq!(
            (
                &report["stats"]["generated"],
                &report["stats"]["distinct"],
                &report["stats"]["queue"],
            ),
            (&4.into(), &2.into(), &0.into()),
            "{definitions} {expr}: {report}"
        );
        if let Some(jar) = jar {
            let oracle = oracle_command(jar, dir.path(), &["-tool", "-workers", "1", &spec])
                .output()
                .unwrap();
            let expected = String::from_utf8(oracle.stdout).unwrap();
            assert_eq!(oracle.status.code(), Some(0), "{expected}");
            assert_totals(&expected, 4, 2, 0, 1);
        }
    }
}

/// A receiver the pass built raises through its source, which TLC's second pass goes past, so
/// both initial states count where printing the receiver raises nothing of its own
#[test]
fn printable_receivers_the_pass_built_count_every_initial_state() {
    let dir = tempfile::tempdir().unwrap();
    for set in [
        "{2, 1}",
        "SUBSET {1}",
        "SUBSET (1..30)",
        "[1..9 -> 1..9]",
        "<<SUBSET {1}, Nat>>",
        "Seq({1})",
        r"Nat \cap Int",
        r"(SUBSET {1}) \cup {{2}}",
        r"{i \in SUBSET {1} : i # {}}",
        r"Nat \ {1}",
        r#"{i \in SUBSET {1} : i = "a"}"#,
        r"[i \in SUBSET {1} |-> i]",
    ] {
        let body = format!(
            "EXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x \\in {{0, 1}}\nNext == x' = x\nInv == [a |-> {set}][\"b\"] = 1"
        );
        let spec = module_fixture(dir.path(), &body, "INIT Init NEXT Next INVARIANT Inv");
        placed_failure(&spec, "2147:1", (2, 1, 1));
    }
}

/// TLC prints set enumerations and unions via `normalize()` (`compareTo`) without
/// fingerprinting their members, and falls back on lazy filters and lambda domains, so
/// printable non-concrete values report TLC's exact stack and totals while unprintable
/// combinations stop without an answer
#[test]
fn non_concrete_sets_and_unions_follow_tlc_printing_rules() {
    let dir = tempfile::tempdir().unwrap();
    let jar = live_tlc::jar();
    let spec_for = |defs: &str, inv: &str| {
        let body = format!(
            "EXTENDS Naturals, Integers, Sequences, TLC\nVARIABLE x\n{defs}\nInit == x \\in {{0, 1}}\nNext == UNCHANGED x\nInv == {inv}"
        );
        module_fixture(dir.path(), &body, "INIT Init NEXT Next INVARIANT Inv")
    };

    // printable built-receiver cases: TLC reports frame 2147 after 2102 with 2/1/1
    for inv in [
        "<<1>>[{Nat}] = 1",
        r#"[a |-> {Nat}]["b"] = 1"#,
        "<<1>>[{1}] = 1",
        "<<1>>[{Int}] = 1",
        "<<1>>[{STRING}] = 1",
        "<<1>>[{SUBSET Nat}] = 1",
        "<<1>>[{Seq(Nat)}] = 1",
        "<<1>>[{Nat, Int}] = 1",
        "<<1>>[{Int, Nat}] = 1",
        "<<1>>[{Nat, Nat}] = 1",
        "<<1>>[{{Nat}, {Int}}] = 1",
        "<<1>>[{SUBSET Nat, SUBSET Int}] = 1",
        "<<1>>[UNION {{Nat}}] = 1",
        "<<1>>[UNION (SUBSET {Nat})] = 1",
        "<<1>>[UNION (SUBSET {Nat, Int})] = 1",
        r#"[a |-> UNION (SUBSET {Nat})]["b"] = 1"#,
        "<<1>>[SUBSET {Nat}] = 1",
        "<<1>>[SUBSET {Nat, Int}] = 1",
        r"<<1>>[{y \in Nat : y = 1}] = 1",
        r"<<1>>[{y \in SUBSET Nat : TRUE}] = 1",
        r"<<1>>[[y \in Nat \cup {Nat} |-> y]] = 1",
    ] {
        let spec = spec_for("", inv);
        placed_failure(&spec, "2147:1", (2, 1, 1));
        for backend in ["auto", "interp"] {
            let out = command()
                .cpu_backend_env(backend)
                .args(["tlc", "-tool", "-workers", "1", "-fp", "0", &spec])
                .output()
                .unwrap();
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(75), "{backend} {inv}: {text}");
            let ids = events(&text);
            let at = ids.iter().position(|&id| id == "2102:1").expect(&text);
            assert_eq!(ids[at + 1], "2147:1", "{backend} {inv}: {text}");
            assert_totals(&text, 2, 1, 1, 1);
        }
    }

    // neighboring passing case: accessing the valid field succeeds on both interp and auto
    let passing = spec_for("", r#"Nat \in [a |-> {Nat}]["a"]"#);
    for backend in ["auto", "interp"] {
        let out = command()
            .cpu_backend_env(backend)
            .args(["tlc", "-tool", "-workers", "1", "-fp", "0", &passing])
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{backend}: {text}");
        assert_totals(&text, 4, 2, 0, 1);
    }
    if let Some(jar) = jar {
        let oracle = oracle_command(jar, dir.path(), &["-tool", "-workers", "1", &passing])
            .output()
            .unwrap();
        let expected = String::from_utf8(oracle.stdout).unwrap();
        assert_eq!(oracle.status.code(), Some(0), "{expected}");
        assert_totals(&expected, 4, 2, 0, 1);
    }

    // unsourced single-element `{Nat}` prints without comparisons: frame 2103 with 1/1/1
    for (defs, inv) in [
        ("T == <<1>>", "T[{Nat}] = 1"),
        ("R == [a |-> {Nat}]", r#"R["b"] = 1"#),
        ("", "1 = {Nat}"),
    ] {
        let spec = spec_for(defs, inv);
        placed_failure(&spec, "2103:1", (1, 1, 1));
    }

    // unprintable multi-element, nested, UNION, filter and lazy-function domain cases:
    // TLC fails while printing the formatted value and replaces the original error, so
    // WarpSpec stops without an answer on both interp and auto
    for inv in [
        "<<1>>[{Nat, 1}] = 1",
        "<<1>>[{1, 2, Nat}] = 1",
        "<<1>>[{{Nat}, {1}}] = 1",
        r#"<<1>>[{{1, "a"}}] = 1"#,
        r#"[a |-> {{1, "a"}}]["b"] = 1"#,
        "<<1>>[UNION (SUBSET {Nat, 1})] = 1",
        r#"<<1>>[UNION (SUBSET {{1, "a"}})] = 1"#,
        r"<<1>>[UNION ((1..0) \cup {Nat})] = 1",
        r#"[a |-> UNION ((1..0) \cup {Nat})]["b"] = 1"#,
        "<<1>>[SUBSET {Nat, 1}] = 1",
        r#"<<1>>[SUBSET {{1, "a"}}] = 1"#,
        r#"<<1>>[{y \in SUBSET {1, "a"} : TRUE}] = 1"#,
        r#"<<1>>[[y \in Nat \cup {1, "a"} |-> y]] = 1"#,
        r#"[a |-> [y \in Nat \cup {1, "a"} |-> y]]["b"] = 1"#,
    ] {
        let spec = spec_for("", inv);
        for backend in ["auto", "interp"] {
            let out = command()
                .cpu_backend_env(backend)
                .args(["tlc", "-tool", "-workers", "1", "-fp", "0", &spec])
                .output()
                .unwrap();
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(1), "{backend} {inv}: {text}");
            assert!(
                !text.contains("states generated"),
                "{backend} {inv}: {text}"
            );
        }
        let report = json_check(&spec, 1);
        assert_eq!(report["result"], "stopped", "{inv}: {report}");
        assert_eq!(report["error"]["reason"], "unsupported", "{inv}: {report}");
        for field in ["stats", "verdict", "trace", "violation"] {
            assert!(report[field].is_null(), "{inv}: {report}");
        }
    }
}

#[test]
fn printable_operands_stop_at_the_first_initial_state() {
    let dir = tempfile::tempdir().unwrap();
    for (definitions, expr) in [
        ("", "1 = {1, 2}"),
        ("", "1 = 1..2"),
        ("", "1 = Nat"),
        ("", r"1 \in 2"),
        ("", "1.a = 1"),
        ("R == [a |-> 1]", "R[2] = 1"),
        ("R == [a |-> 1]", r#"R["b"] = 1"#),
        ("T == <<1>>", "T[2] = 1"),
        ("", r"[i \in {1}, j \in {1} |-> i][2] = 1"),
        ("", r#"1 = (1 :> 0 @@ "a" :> 0)"#),
    ] {
        let spec = initial_formatting_case(dir.path(), definitions, expr);
        let out = run(&["tlc", "-tool", "-workers", "1", &spec]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(75), "{definitions} {expr}: {text}");
        assert!(
            events(&text)
                .windows(2)
                .any(|pair| pair == ["2102:1", "2103:1"]),
            "{text}"
        );
        assert_totals(&text, 1, 1, 1, 1);
        let report = json_check(&spec, 75);
        assert_eq!(report["result"], "error", "{report}");
        for field in ["generated", "distinct", "queue"] {
            assert_eq!(stopped_at(&report)[field], 1, "{expr}: {report}");
        }
    }
}

#[test]
fn an_initial_failure_of_unknown_source_refuses_only_where_tlcs_count_depends_on_it() {
    let dir = tempfile::tempdir().unwrap();
    let jar = live_tlc::jar();
    let members = |init: &str| {
        format!(
            "VARIABLE x\nS == {{<<1>>, <<2>>}}\nInit == {init}\nNext == x' = x\nInv == x[2] = 1"
        )
    };
    // TLC goes past the failure, counting the state after it, when its second pass built the tuple
    let spec = fixture(
        dir.path(),
        &members(r"x \in {<<1>>, <<2>>}"),
        "INIT Init NEXT Next INVARIANT Inv",
    );
    placed_failure(&spec, "2147:1", (2, 1, 1));
    // SpecProcessor fails to compute the definition, so the pass builds the tuple whose EXCEPT fails
    let spec = fixture(
        dir.path(),
        "VARIABLE x\nS == [<<1>> EXCEPT ![\"a\"] = 2]\nInit == x \\in {0, 1}\nNext == x' = x\nInv == S = 1",
        "INIT Init NEXT Next INVARIANT Inv",
    );
    placed_failure(&spec, "2147:1", (2, 1, 1));
    // it stops there on a tuple SpecProcessor computed at startup, whose source the interpreter
    // does not track
    let spec = fixture(
        dir.path(),
        &members(r"x \in S"),
        "INIT Init NEXT Next INVARIANT Inv",
    );
    let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(
        text.contains(
            "@!@!@STARTMSG 1000:1 @!@!@\nan error checking an initial state, on a value \
             whose source the interpreter does not track"
        ),
<<<<<<< HEAD
        "{text}"
    );
    assert!(!text.contains("2102:1"), "{text}");
    assert!(!text.contains("states generated"), "{text}");
    let report = json_check(&spec, 1);
    assert_eq!(report["result"], "stopped", "{report}");
    assert_eq!(report["error"]["reason"], "unsupported", "{report}");
    assert!(report["stats"].is_null(), "{report}");
    if jar.is_file() {
        let oracle = oracle_command(&jar, dir.path(), &["-tool", "-workers", "1", &spec])
            .output()
            .unwrap();
        let expected = String::from_utf8(oracle.stdout).unwrap();
        assert_eq!(oracle.status.code(), Some(75), "{expected}");
        assert_totals(&expected, 1, 1, 1, 1);
||||||| 3e86a7b80
    ] {
        let spec = fixture(dir.path(), &body, "INIT Init NEXT Next INVARIANT Inv");
        let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(1), "{text}");
        assert!(
            text.contains(
                "@!@!@STARTMSG 1000:1 @!@!@\nan error checking an initial state, on a value \
                 whose source the interpreter does not track"
            ),
            "{text}"
        );
        assert!(!text.contains("2102:1"), "{text}");
        assert!(!text.contains("states generated"), "{text}");
        let report = json_check(&spec, 1);
        assert_eq!(report["result"], "stopped", "{report}");
        assert_eq!(report["error"]["reason"], "unsupported", "{report}");
        assert!(report["stats"].is_null(), "{report}");
        if jar.is_file() {
            let oracle = oracle_command(&jar, dir.path(), &["-tool", "-workers", "1", &spec])
                .output()
                .unwrap();
            let expected = String::from_utf8(oracle.stdout).unwrap();
            assert_eq!(oracle.status.code(), Some(75), "{expected}");
            assert_totals(&expected, generated, 1, 1, 1);
        }
=======
    ] {
        let spec = fixture(dir.path(), &body, "INIT Init NEXT Next INVARIANT Inv");
        let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(1), "{text}");
        assert!(
            text.contains(
                "@!@!@STARTMSG 1000:1 @!@!@\nan error checking an initial state, on a value \
                 whose source the interpreter does not track"
            ),
            "{text}"
        );
        assert!(!text.contains("2102:1"), "{text}");
        assert!(!text.contains("states generated"), "{text}");
        let report = json_check(&spec, 1);
        assert_eq!(report["result"], "stopped", "{report}");
        assert_eq!(report["error"]["reason"], "unsupported", "{report}");
        assert!(report["stats"].is_null(), "{report}");
        if let Some(jar) = jar {
            let oracle = oracle_command(jar, dir.path(), &["-tool", "-workers", "1", &spec])
                .output()
                .unwrap();
            let expected = String::from_utf8(oracle.stdout).unwrap();
            assert_eq!(oracle.status.code(), Some(75), "{expected}");
            assert_totals(&expected, generated, 1, 1, 1);
        }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }
    // with no initial state after the failure, TLC's count is the same either way
    let spec = fixture(
        dir.path(),
        "VARIABLE x\nS == {<<1>>}\nInit == x \\in S\nNext == x' = x\nInv == x[2] = 1",
        "INIT Init NEXT Next INVARIANT Inv",
    );
    let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(75), "{text}");
    assert!(text.contains("@!@!@STARTMSG 2102:1 @!@!@\n"), "{text}");
    assert_totals(&text, 1, 1, 1, 1);
    // TLC compares through the left value, a tuple its pass built, so the source is known
    let spec = fixture(
        dir.path(),
        "VARIABLE x\nInit == x \\in {0, 1}\nNext == x' = x\nInv == <<1>> = {1}",
        "INIT Init NEXT Next INVARIANT Inv",
    );
    placed_failure(&spec, "2147:1", (2, 1, 1));
}

#[test]
fn empty_sequence_errors_keep_their_code_everywhere() {
    let dir = tempfile::tempdir().unwrap();
    for (init, next, exit, first) in [
        // Init reports a standard module's error inside an unexpected-exception frame
        ("x = Head(<<>>)", "x' = x", 75, "1000:1"),
        ("x = 0", "x' = Tail(<<>>)", 255, "2184:1"),
        ("x = 0", "x' = Head(<<>>)", 255, "2184:1"),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("LOCAL INSTANCE Sequences\nVARIABLE x\nInit == {init}\nNext == {next}"),
            "INIT Init NEXT Next",
        );
        let (tool, plain) = diagnostic(&spec, exit, first);
        let ids = events(&tool);
        assert!(ids.contains(&"2184:0") || first == "2184:1", "{tool}");
        if first == "1000:1" {
            assert!(ids.windows(2).any(|p| p == ["1000:1", "2184:0"]), "{tool}");
        }
        assert_eq!(ids[ids.len() - 5], "2103:1", "{tool}");
        let op = if next.contains("Tail") {
            "Tail"
        } else {
            "Head"
        };
        let reason = format!("Attempted to apply {op} to the empty sequence.");
        for text in [&tool, &plain] {
            assert!(text.contains(&reason), "{text}");
        }
    }
}

#[test]
fn undefined_primed_variable_in_next_is_a_wrapped_runtime_exception() {
    let dir = tempfile::tempdir().unwrap();
    for (vars, init, next, name) in [
        ("x", "x = 0", "x' = x' + 1", "x"),
        ("x, y", r"x = 0 /\ y = 0", r"x' = 1 /\ y' = x' + y'", "y"),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLES {vars}\nInit == {init}\nNext == {next}"),
            "INIT Init NEXT Next",
        );
        let (tool, plain) = diagnostic(&spec, 75, "1000:1");
        assert_eq!(
            &events(&tool)[5..],
            [
                "2189:0", "2190:0", "1000:1", "2280:0", "2121:1", "2217:4", "2103:1", "2200:0",
                "2199:0", "2194:0", "2186:0"
            ]
        );
        assert!(tool.contains(
            "@!@!@STARTMSG 1000:1 @!@!@\nTLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.RuntimeException\n: "
        ));
        let reason =
            format!("In evaluation, the identifier {name} is either undefined or not an operator.");
        for text in [&tool, &plain] {
            assert!(text.contains(&reason), "{text}");
            assert!(!text.contains(&format!("identifier {name}'")), "{text}");
            assert_totals(text, 1, 1, 0, 1);
        }
        // a compiled run's claim must agree with the interpreter's replay of the error
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let out = command()
                .cpu_backend_env(backend)
                .args(["tlc", "-tool", "-workers", "1", "-fp", "0", &spec])
                .output()
                .unwrap();
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(75), "{backend}: {text}");
            assert_eq!(events(&text), events(&tool), "{backend}: {text}");
            assert!(text.contains(&reason), "{backend}: {text}");
            assert_totals(&text, 1, 1, 0, 1);
        }
    }
}

#[test]
fn loop_closure_names_the_call_that_returned() {
    let dir = tempfile::tempdir().unwrap();
    let spec = fixture(
        dir.path(),
        r"VARIABLE x
Init == x = 0
Step(v) == x = 1 - v /\ x' = v
Next == \E v \in {0, 1} : Step(v)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <>(x = 2)",
        "SPECIFICATION Spec PROPERTY Live",
    );
    let tool = compare(&["-fp", "0", &spec], 13);
    assert!(
        tool.contains("2122:4 @!@!@\n1: Back to state: <Step(0)>\n"),
        "{tool}"
    );
    assert_totals(&tool, 3, 2, 0, 2);
    let plain = run(&["tlc", "-workers", "1", "-fp", "0", &spec]);
    assert_eq!(plain.status.code(), Some(13));
    assert!(
        String::from_utf8(plain.stdout)
            .unwrap()
            .contains("Back to state 1: <Step(0)>\n")
    );
}

#[test]
fn repeated_constant_invariants_warn_once_per_name() {
    let dir = tempfile::tempdir().unwrap();
    for (names, warned) in [("T T", &["T"][..]), ("T U T", &["T", "U"][..])] {
        let spec = fixture(
            dir.path(),
            "VARIABLE x\nInit == x = 0\nNext == x' = 1-x\nT == TRUE\nU == 1 < 2",
            &format!("INIT Init NEXT Next INVARIANT {names}"),
        );
        let text = compare(&[&spec], 0);
        assert_eq!(
            events(&text).iter().filter(|&&id| id == "2149:3").count(),
            warned.len(),
            "{text}"
        );
        for name in warned {
            assert_eq!(
                text.matches(&format!("The invariant {name} is a constant-level formula"))
                    .count(),
                1
            );
        }
        assert_totals(&text, 3, 2, 0, 2);
    }
}

/// `text` without the lines that change from one run to the next
fn untimed(text: &str) -> String {
    text.lines()
        .filter(|l| {
            !l.starts_with("Starting... (")
                && !l.starts_with("Finished in ")
                && !l.starts_with("Progress(")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn compiled_backends_place_initial_check_errors_as_the_interpreter_does() {
    let dir = tempfile::tempdir().unwrap();
    for (init, inv, first, stack, generated) in [
        ("x = 0", r"1 \div x = 1", "1000:1", "2103:1", 1),
        ("x = 0", "<<1>>[2] = 1", "2102:1", "2147:1", 1),
        // TLC's second pass goes past the error, counting both initial states, and its frozen
        // stack keeps the second disjunct's expressions
        (r"x = <<1>> \/ x = <<2>>", "x[2] = 1", "2102:1", "2147:1", 2),
        (r"x \in {<<1>>, <<2>>}", "x[2] = 1", "2102:1", "2147:1", 2),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == {init}\nNext == x' = x\nInv == {inv}"),
            "INIT Init NEXT Next INVARIANT Inv",
        );
        let (tool, plain) = diagnostic(&spec, 75, first);
        let ids = events(&tool);
        assert_eq!(
            ids[ids.iter().position(|&id| id == first).unwrap() + 1..]
                .iter()
                .find(|id| id.ends_with(":1")),
            Some(&stack),
            "{tool}"
        );
        for text in [&tool, &plain] {
            assert_totals(text, generated, 1, 1, 1);
        }
        for backend in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
            for (flags, interpreted) in [(&["-tool"][..], &tool), (&[][..], &plain)] {
                let out = command()
                    .cpu_backend_env(backend)
                    .args(["tlc"])
                    .args(flags)
                    .args(["-workers", "1", "-fp", "0", &spec])
                    .output()
                    .unwrap();
                let text = String::from_utf8(out.stdout).unwrap();
                match out.status.code() {
                    // the same answer, stack and totals as the interpreter's
                    Some(75) => assert_eq!(untimed(&text), untimed(interpreted), "{backend}"),
                    // or no answer at all
                    Some(1) => {
                        assert_ne!(backend, "auto", "{text}");
                        assert!(!text.contains("states generated"), "{backend}: {text}");
                        assert!(!text.contains("initial state:"), "{backend}: {text}");
                        assert!(!text.contains("Fingerprint Stack"), "{backend}: {text}");
                    }
                    code => panic!("{backend}: exit {code:?}\n{text}"),
                }
            }
        }
    }
    // a failure on a value whose source the interpreter cannot place stops every backend
    let spec = fixture(
        dir.path(),
        "VARIABLE x\nS == {<<1>>, <<2>>}\nInit == x \\in S\nNext == x' = x\nInv == x[2] = 1",
        "INIT Init NEXT Next INVARIANT Inv",
    );
    for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
        let out = command()
            .cpu_backend_env(backend)
            .args(["tlc", "-tool", "-workers", "1", "-fp", "0", &spec])
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(1), "{backend}: {text}");
        assert_eq!(
            events(&text)
                .into_iter()
                .filter(|id| id.ends_with(":1"))
                .collect::<Vec<_>>(),
            ["1000:1"],
            "{backend}: {text}"
        );
        assert!(!text.contains("states generated"), "{backend}: {text}");
    }
}

#[test]
fn tuple_and_record_keys_of_the_wrong_kind_raise_through_the_literal() {
    let dir = tempfile::tempdir().unwrap();
    let tuple = "Attempted to access tuple at a non integral index: \"a\"";
    let field = "Attempted to access nonexistent field 'b' of record\n[a |-> 1]";
    let record = "Attempted to access record by a non-string argument: 1";
    // TupleValue and RecordValue raise these themselves, through the literal that built them
    for (expr, reason) in [
        (r#"[a |-> 1]["b"]"#, field),
        ("[a |-> 1][1]", record),
        (r#"<<1>>["a"]"#, tuple),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = {expr}"),
            "INIT Init NEXT Next",
        );
        let (tool, plain) = diagnostic(&spec, 75, "1000:1");
        assert_eq!(
            &events(&tool)[5..],
            [
                "2189:0", "2190:0", "1000:1", "2121:1", "2217:4", "2147:1", "2200:0", "2199:0",
                "2194:0", "2186:0"
            ],
            "{tool}"
        );
        for text in [&tool, &plain] {
            assert!(text.contains(&format!("Reason:\n{reason}")), "{text}");
            assert_totals(text, 1, 1, 0, 1);
        }
    }
    for (init, inv, reason) in [
        ("x = [a |-> 1]", r#"x["b"] = 1"#, field),
        ("x = [a |-> 1]", "x[1] = 1", record),
        ("x = <<1>>", r#"x["a"] = 1"#, tuple),
        ("x = 0", r#"[a |-> 1]["b"] = 1"#, field),
        ("x = 0", "[a |-> 1][1] = 1", record),
        ("x = 0", r#"<<1>>["a"] = 1"#, tuple),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == {init}\nNext == x' = x\nInv == {inv}"),
            "INIT Init NEXT Next INVARIANT Inv",
        );
        let (tool, plain) = diagnostic(&spec, 75, "2102:1");
        assert_eq!(
            &events(&tool)[5..],
            [
                "2189:0", "2102:1", "2147:1", "2200:0", "2199:0", "2194:0", "2186:0"
            ],
            "{tool}"
        );
        for text in [&tool, &plain] {
            assert!(
                text.contains(&format!("{reason}\nWhile working on the initial state:\n")),
                "{text}"
            );
            assert!(text.contains(&format!("Reason:\n{reason}")), "{text}");
            assert_totals(text, 1, 1, 1, 1);
        }
    }
}

#[test]
fn constant_invariant_warnings_precede_configuration_stops() {
    let dir = tempfile::tempdir().unwrap();
    let body = "VARIABLE x\nInit == x = 0\nNext == x' = x\nT == TRUE\nU == 1 < 2\nF == FALSE\nInv == x = 0";
    let warning = |name: &str| {
        format!(
            "Warning: The invariant {name} is a constant-level formula (i.e., it contains no variables, primes, or temporal operators) and evaluates to TRUE."
        )
    };
    let suffix = "(Use the -nowarning option to disable this warning.)";
    for (cfg, warned, stop, error) in [
        (
            "INIT Init\nINVARIANT T Inv",
            &["T"][..],
            "2232:1",
            "The configuration file did not specify the next state predicate.",
        ),
        (
            "INIT Init NEXT Next INVARIANT T CONSTRAINT F",
            &["T"],
            "2230:1",
            "The constraint of F is equal to FALSE",
        ),
        (
            "INIT Init NEXT Next INVARIANT T PROPERTY F",
            &["T"],
            "2230:1",
            "The property of F is equal to FALSE",
        ),
        (
            "INIT Init NEXT Next INVARIANT T U F",
            &["T", "U"],
            "2230:1",
            "The invariant of F is equal to FALSE",
        ),
        // TLC warns only about the invariants before the one it refuses
        (
            "INIT Init NEXT Next INVARIANT F T",
            &[],
            "2230:1",
            "The invariant of F is equal to FALSE",
        ),
    ] {
        let spec = fixture(dir.path(), body, cfg);
        let tool = compare(&[&spec], 151);
        let mut tail = vec!["2149:3"; warned.len()];
        tail.extend([stop, "2186:0"]);
        assert_eq!(&events(&tool)[5..], tail, "{tool}");
        // the first warning of a plain run says how to turn warnings off, and only the first
        let out = run(&["tlc", "-workers", "1", &spec]);
        assert_eq!(out.status.code(), Some(151));
        let plain = String::from_utf8(out.stdout).unwrap();
        let mut expected = Vec::new();
        for (i, name) in warned.iter().enumerate() {
            expected.push(warning(name));
            if i == 0 {
                expected.push(suffix.to_owned());
            }
        }
        expected.push(format!("Error: {error}"));
        assert_eq!(
            plain
                .lines()
                .filter(|l| l.starts_with("Warning: ") || l.starts_with("Error: ") || *l == suffix)
                .map(|l| l.split(" To assert").next().unwrap())
                .collect::<Vec<_>>(),
            expected,
            "{plain}"
        );
        let quiet = compare(&["-nowarning", &spec], 151);
        assert_eq!(&events(&quiet)[5..], [stop, "2186:0"], "{quiet}");
        let quiet = run(&["tlc", "-nowarning", "-workers", "1", &spec]);
        assert!(!String::from_utf8(quiet.stdout).unwrap().contains("Warning"));
    }
}

#[test]
fn configuration_warnings_fall_between_constant_and_assumption_prints() {
    let dir = tempfile::tempdir().unwrap();
    let head = "VARIABLE x\nD == PrintT(\"def\")\nASSUME PrintT(\"assume\")\nInit == x = 0\nNext == x' = x\n";
    // TLC evaluates constant definitions, then warns about the configuration, then checks
    // each ASSUME
    for (body, cfg, warnings) in [
        (
            "T == TRUE\nProp == x = 0",
            "INIT Init NEXT Next INVARIANT T PROPERTY Prop",
            &["2149:3", "2255:3"][..],
        ),
        (
            "Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == <>(x = 0)",
            "SPECIFICATION Spec PROPERTY Live",
            &["2212:0"],
        ),
    ] {
        let spec = fixture(dir.path(), &format!("{head}{body}"), cfg);
        let text = compare(&[&spec], 0);
        let mut expected = vec!["2185:0", r#""def""#];
        expected.extend(warnings);
        expected.extend([r#""assume""#, "2189:0"]);
        assert_eq!(&events(&text)[4..4 + expected.len()], expected, "{text}");
    }
    // a plain run prints them in the same order
    let spec = fixture(
        dir.path(),
        &format!("{head}T == TRUE"),
        "INIT Init NEXT Next INVARIANT T",
    );
    let out = run(&["tlc", "-workers", "1", &spec]);
    assert_eq!(out.status.code(), Some(0));
    let plain = String::from_utf8(out.stdout).unwrap();
    let at = |needle: &str| plain.find(needle).unwrap_or_else(|| panic!("{plain}"));
    assert!(at(r#""def""#) < at("Warning: The invariant T"), "{plain}");
    assert!(
        at("Warning: The invariant T") < at(r#""assume""#),
        "{plain}"
    );
}

#[test]
fn constant_invariant_warnings_precede_a_trivially_false_specification() {
    let dir = tempfile::tempdir().unwrap();
    // TLC finds the constant invariant before it finds the specification false, and stops
    // before it checks any ASSUME
    let spec = fixture(
        dir.path(),
        "VARIABLE x\nD == PrintT(\"def\")\nASSUME PrintT(\"assume\")\nT == TRUE\nF == FALSE\nInit == x = 0\nNext == x' = x\nSpec == Init /\\ [][Next]_x /\\ F",
        "SPECIFICATION Spec INVARIANT T",
    );
    let out = run(&["tlc", "-tool", "-workers", "1", &spec]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(151), "{text}");
    let ids = events(&text);
    assert_eq!(&ids[4..7], ["2185:0", r#""def""#, "2149:3"], "{text}");
    assert!(ids[7].ends_with(":1"), "{text}");
    assert_eq!(&ids[8..], ["2186:0"], "{text}");
    assert!(!text.contains("\"assume\""), "{text}");
}

#[test]
fn an_initial_view_failure_is_traced_as_tlc_fingerprints_the_state() {
    let dir = tempfile::tempdir().unwrap();
    let body =
        |init: &str, view: &str| format!("VARIABLE x\nInit == {init}\nNext == x' = x\nV == {view}");
    // TLC evaluates the VIEW outside its call-stack tool: a failure on a value Init built
    // names only that value's source
    let spec = fixture(
        dir.path(),
        &body("x = <<1>>", "x[2]"),
        "INIT Init NEXT Next VIEW V",
    );
    let (tool, plain) = diagnostic(&spec, 75, "2102:1");
    for text in [&tool, &plain] {
        assert_eq!(
            fingerprint_stack(text),
            ["0) line 4, col 13 to line 4, col 17 of module Order"],
            "{text}"
        );
        assert_totals(text, 1, 0, 0, 1);
    }
    // a tuple the VIEW builds has no source, so the failure is nested in Init's frames
    let spec = fixture(
        dir.path(),
        &body("x = 0", "<<x>>[2]"),
        "INIT Init NEXT Next VIEW V",
    );
    let (tool, plain) = diagnostic(&spec, 75, "2102:1");
    let ids = events(&tool);
    assert_eq!(
        ids[ids.iter().position(|&id| id == "2102:1").unwrap() + 1],
        "2103:1"
    );
    assert!(
        tool.contains("positions:\n0. Line 4, column 9 to line 4, column 13 in Order\n"),
        "{tool}"
    );
    assert_totals(&plain, 1, 0, 0, 1);
    // the interpreter does not track the source of a value read out of a record Init built,
    // which changes no count with no initial state after it, so it answers as TLC does with
    // either stack
    let spec = fixture(
        dir.path(),
        &body("x = [a |-> <<1>>]", "x.a[2]"),
        "INIT Init NEXT Next VIEW V",
    );
    let out = run(&["tlc", "-tool", "-workers", "1", "-fp", "0", &spec]);
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(75), "{text}");
    let ids = events(&text);
    let at = ids.iter().position(|&id| id == "2102:1");
    let at = at.unwrap_or_else(|| panic!("{text}"));
    assert!(matches!(ids[at + 1], "2147:1" | "2103:1"), "{text}");
    assert!(
        text.contains("While working on the initial state:\nx = [a |-> <<1>>]\n"),
        "{text}"
    );
    assert_totals(&text, 1, 0, 0, 1);
}

/// Whether TLC's second pass counts the initial states after a VIEW's failure depends on
/// whether the pass built the value the failure is on, so a VIEW that reads one either names
/// its source or stops without an answer
#[test]
fn an_initial_view_failure_counts_the_states_after_it_by_its_source() {
    let dir = tempfile::tempdir().unwrap();
    let body = |y: &str, view: &str| {
        format!(
            "VARIABLES x, y\nInit == y = {y} /\\ x \\in {{0, 1}}\nNext == UNCHANGED <<x, y>>\nV == {view}"
        )
    };
    let cfg = "INIT Init NEXT Next VIEW V";
    let symmetric = |first: &str, second: &str| {
        format!(
            "CONSTANTS a, b\nVARIABLE y\nS == Permutations({{a, b}})\nInit == y = <<{first}>> \\/ y = <<{second}>>\nNext == UNCHANGED y\nV == y[2]"
        )
    };
    let symmetry = "INIT Init NEXT Next VIEW V SYMMETRY S CONSTANTS a = a b = b";
    for (body, cfg, stack, generated) in [
        (body("<<1>>", "y[2]"), cfg, "2147:1", 2),
        // TLC compares through the left value, the tuple Init built
        (body("<<1>>", "y = 1"), cfg, "2147:1", 2),
        // the VIEW builds the tuple it applies, whatever it holds
        (body("<<1>>", "<<x, y>>[3]"), cfg, "2103:1", 1),
        (body("<<1>>", "[a |-> x, b |-> y].c"), cfg, "2103:1", 1),
        // a number never has a source, and the VIEW reads no other value
        (body("<<1>>", "x.foo"), cfg, "2103:1", 1),
        (body("<<1>>", "UNION {x}"), cfg, "2103:1", 1),
        (body("<<1>>", "1 = y"), cfg, "2103:1", 1),
        // the first state is its own least permutation, and TLC makes a new one of the second
        (symmetric("a", "b"), symmetry, "2147:1", 2),
        (symmetric("b", "a"), symmetry, "2103:1", 1),
    ] {
        let spec = fixture(dir.path(), &body, cfg);
        placed_failure(&spec, stack, (generated, 0, 0));
    }
    for body in [
        body("[a |-> <<1>>]", "y.a[2]"),
        body("<<1>>", "{y, 1}"),
        // a register keeps the source of the value Init wrote
        body(r"0 /\ TLCSet(1, <<1>>)", "TLCGet(1)[2]"),
    ] {
        let spec = fixture(dir.path(), &body, cfg);
        let report = json_check(&spec, 1);
        assert_eq!(report["result"], "stopped", "{body}: {report}");
        assert_eq!(report["error"]["reason"], "unsupported", "{body}: {report}");
        for field in ["stats", "verdict", "trace", "violation"] {
            assert!(report[field].is_null(), "{body}: {report}");
        }
    }
}

#[test]
fn continued_errors_keep_their_frames_without_an_earlier_violation() {
    let dir = tempfile::tempdir().unwrap();
    let bad = "Keep == IF x = 1 THEN <<1>>[x+4] = 1 ELSE TRUE";
    let cases = [
        (
            r"VARIABLE x
Init == x = 1 \div 0
Next == x' = x"
                .to_owned(),
            "INIT Init NEXT Next",
            75,
            &[2189, 1000, 2179, 2103, 2200, 2199, 2194, 2186][..],
        ),
        (
            "VARIABLES x,y\nInit == x = 0\nNext == UNCHANGED <<x,y>>".into(),
            "INIT Init NEXT Next",
            255,
            &[2189, 2102, 2186],
        ),
        (
            format!("VARIABLE x\nInit == x = 0\nNext == x' = 1\n{bad}"),
            "INIT Init NEXT Next CONSTRAINT Keep",
            75,
            &[
                2189, 2190, 1000, 2121, 2217, 2217, 2121, 2217, 2217, 2147, 2200, 2199, 2194, 2186,
            ],
        ),
        (
            format!("VARIABLE x\nInit == x = 1\nNext == x' = x\n{bad}"),
            "INIT Init NEXT Next CONSTRAINT Keep",
            75,
            &[2189, 2102, 2147, 2200, 2199, 2194, 2186],
        ),
        (
            "VARIABLE x\nSpec == x \\in 0..2\nKeep == x > 0".into(),
            "SPECIFICATION Spec CONSTRAINT Keep",
            75,
            &[2189, 2191, 2115, 2186],
        ),
    ];
    for (body, cfg, code, expected) in cases {
        let spec = fixture(dir.path(), &body, cfg);
        for backend in ["auto", "interp"] {
            let out = command()
                .args([
                    "tlc",
                    "-tool",
                    "-continue",
                    "-workers",
                    "1",
                    "--cpu-backend",
                    backend,
                    &spec,
                ])
                .output()
                .unwrap();
            let tail: Vec<_> = frames(&out, code)
                .into_iter()
                .map(|(id, _)| id)
                .skip_while(|id| *id != 2189)
                .collect();
            assert_eq!(tail, expected, "{body}: {backend}");
        }
    }
}

#[test]
fn continued_prints_stay_between_the_search_and_recovery_rows() {
    let dir = tempfile::tempdir().unwrap();
    for (body, expected) in [
        (
            r#"VARIABLE x
Init == x \in 0..2 /\ PrintT(<<"init", x>>)
Next == x' = x
Inv == x # 1"#,
            &[
                "<<\"init\", 0>>",
                "<<\"init\", 1>>",
                "2107:1",
                "<<\"init\", 2>>",
            ][..],
        ),
        (
            r#"VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in 1..3 /\ PrintT(<<"next", x'>>)
Inv == x # 2"#,
            &[
                "<<\"next\", 1>>",
                "<<\"next\", 2>>",
                "2110:1",
                "2121:1",
                "2217:4",
                "<<\"next\", 1>>",
                "<<\"next\", 2>>",
                "<<\"next\", 3>>",
                "2217:4",
                "<<\"next\", 3>>",
            ],
        ),
    ] {
        let spec = fixture(dir.path(), body, "INIT Init NEXT Next INVARIANT Inv");
        for backend in ["auto", "interp"] {
            let out = command()
                .args([
                    "tlc",
                    "-tool",
                    "-continue",
                    "-deadlock",
                    "--cpu-backend",
                    backend,
                    &spec,
                ])
                .output()
                .unwrap();
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(0), "{text}");
            let actual: Vec<_> = events(&text)
                .into_iter()
                .filter(|e| {
                    e.starts_with("<<") || matches!(*e, "2107:1" | "2110:1" | "2121:1" | "2217:4")
                })
                .collect();
            assert_eq!(actual, expected, "{backend}: {text}");
        }
    }
}

#[test]
fn continued_errors_include_the_reason_before_diagnostic_violations() {
    let dir = tempfile::tempdir().unwrap();
    for (init, next, inv, code, exit) in [
        (
            "x \\in 0..3",
            "x' = x",
            "IF x = 1 THEN <<1>>[x+4] = 1 ELSE TRUE",
            "2102:1",
            75,
        ),
        (
            "x = 0",
            "x = 0 /\\ x' \\in {1,2}",
            "IF x = 1 THEN <<1>>[x+4] = 1 ELSE x # 2",
            "2111:1",
            255,
        ),
        ("x = 0", "x' = <<1>>[x+4]", "x # 1", "1000:1", 75),
    ] {
        let spec = fixture(
            dir.path(),
            &format!("VARIABLE x\nInit == {init}\nNext == {next}\nInv == {inv}"),
            "INIT Init NEXT Next INVARIANT Inv",
        );
        let out = run(&["tlc", "-tool", "-continue", "-deadlock", &spec]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(exit), "{text}");
        let (_, after) = text.split_once(&format!("STARTMSG {code}")).expect(&text);
        let (frame, rest) = after.split_once("@!@!@ENDMSG").unwrap();
        assert!(frame.contains("which is out of bounds."), "{text}");
        if code == "2102:1" {
            assert!(
                frame.contains("While working on the initial state:\nx = 1"),
                "{text}"
            );
            assert!(!rest.contains("STARTMSG 2121"), "{text}");
        } else if code == "2111:1" {
            assert!(rest.contains("STARTMSG 2110:1"), "{text}");
            assert_eq!(text.matches("STARTMSG 2110:1").count(), 1);
        }
    }
}

#[test]
fn continued_errors_keep_each_recovery_print_with_its_trace_row() {
    let dir = tempfile::tempdir().unwrap();
    let next = r#"VARIABLE x
Init == x = 0
Next == \/ x < 3 /\ x' = x + 1 /\ PrintT(<<"p",x>>)
        \/ x = 3 /\ Assert(FALSE,"nx") /\ x' = 0"#;
    for (inv, deadlock, code) in [
        (r"x \in Nat", false, 14),
        (r#"x # 3 \/ Assert(FALSE,"inv")"#, false, 14),
        (r"x \in Nat", true, 11),
    ] {
        let cfg = if deadlock {
            "INIT Init NEXT Next INVARIANT Inv"
        } else {
            "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE"
        };
        let spec = fixture(dir.path(), &format!("{next}\nInv == {inv}"), cfg);
        let oracle = compare(&["-continue", &spec], code);
        let expected = events(&oracle);
        let before: Vec<_> = expected
            .iter()
            .copied()
            .take_while(|e| !e.starts_with("2132:"))
            .filter(|e| e.starts_with("<<"))
            .collect();
        assert_eq!(before, [r#"<<"p", 0>>"#, r#"<<"p", 1>>"#, r#"<<"p", 2>>"#]);
        assert_eq!(
            expected.iter().filter(|e| e.starts_with("2132:")).count(),
            if deadlock { 1 } else { 2 }
        );
        let auto = run(&["tlc", "-tool", "-continue", "--cpu-backend", "auto", &spec]);
        assert_eq!(auto.status.code(), Some(code));
        assert_eq!(events(std::str::from_utf8(&auto.stdout).unwrap()), expected);
    }
}

#[test]
fn zero_state_success_keeps_startup_prints_and_closing_frames() {
    let dir = tempfile::tempdir().unwrap();
    for (name, body, cfg, prints) in [
        ("AssumeOnly", r#"ASSUME PrintT("ass")"#, "", 1),
        ("ConstantOnly", "D == TRUE", "INVARIANT D", 0),
    ] {
        let spec = dir.path().join(name);
        fs::write(
            spec.with_extension("tla"),
            format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{body}\n===="),
        )
        .unwrap();
        fs::write(spec.with_extension("cfg"), cfg).unwrap();
        let arg = spec.to_str().unwrap();
        let tool = compare(&[arg], 0);
        assert!(events(&tool).ends_with(&[
            "2189:0", "2190:0", "2193:0", "2200:0", "2199:0", "2194:0", "2186:0"
        ]));
        let plain = run(&["tlc", arg]);
        assert!(plain.status.success());
        for text in [tool, String::from_utf8(plain.stdout).unwrap()] {
            assert_eq!(text.lines().filter(|l| *l == "\"ass\"").count(), prints);
            assert!(text.lines().any(
                |l| l == "0 states generated, 0 distinct states found, 0 states left on queue."
            ));
            assert!(text.contains("The depth of the complete state graph search is 0."));
        }
    }
}

#[test]
fn a_walk_without_variables_is_no_pass_but_a_search_is() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("M");
    fs::write(
        spec.with_extension("tla"),
        "---- MODULE M ----\nEXTENDS TLC\nASSUME PrintT(\"A\")\nT == TRUE\n====",
    )
    .unwrap();
    let arg = spec.to_str().unwrap();
    for cfg in ["", "INVARIANT T", "PROPERTY T"] {
        fs::write(spec.with_extension("cfg"), cfg).unwrap();
        for backend in ["auto", "interp"] {
            for tool in [&[][..], &["-tool"]] {
                let launch = |mode: &[&str]| {
                    let out = command()
                        .cpu_backend_env(backend)
                        .arg("tlc")
                        .args(tool)
                        .args(mode)
                        .arg(arg)
                        .output()
                        .unwrap();
                    let text = String::from_utf8(out.stdout).unwrap();
                    let what = format!("{cfg} {backend} {tool:?} {mode:?}: {text}");
                    assert_eq!(text.lines().filter(|l| *l == "\"A\"").count(), 1, "{what}");
                    (out.status.code(), text, what)
                };
                // TLC exits 255: "There is no state satisfying the initial state predicate."
                for mode in ["-simulate", "-generate"] {
                    let (code, text, what) = launch(&[mode, "num=1"]);
                    assert_eq!(code, Some(1), "{what}");
                    for pass in ["Model checking completed", "No error", "states generated"] {
                        assert!(!text.contains(pass), "{what}");
                    }
                }
                for mode in [&[][..], &["-dfid", "3"]] {
                    let (code, text, what) = launch(mode);
                    assert_eq!(code, Some(0), "{what}");
                    assert!(
                        text.contains("0 states generated, 0 distinct states found"),
                        "{what}"
                    );
                }
            }
        }
    }
}

#[test]
fn cfg_prints_run_at_startup_and_at_each_direct_use() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("PrintBody");
    for (field, next, exit, prints) in [
        ("POSTCONDITION D", "3 - x", 0, 2),
        ("INVARIANT D", "3 - x", 0, 3),
        ("ALIAS D INVARIANT Safe", "x + 1", 12, 7),
    ] {
        fs::write(
            spec.with_extension("tla"),
            format!(
                r#"---- MODULE PrintBody ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
D == PrintT("post")
Init == x = 1
Next == x' = {next}
Safe == x < 3
===="#
            ),
        )
        .unwrap();
        fs::write(
            spec.with_extension("cfg"),
            format!("INIT Init NEXT Next CONSTANT C <- D {field}"),
        )
        .unwrap();
        let text = compare(&[spec.to_str().unwrap()], exit);
        assert_eq!(
            text.lines().filter(|l| *l == "\"post\"").count(),
            prints,
            "{field}"
        );
    }
}

#[test]
fn initial_register_violation_precedes_compiler_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("InitialRead.tla");
    fs::write(
        &spec,
        r#"---- MODULE InitialRead ----
EXTENDS Naturals, TLC, TLCExt
CONSTANT C
VARIABLE x
D == TLCGetOrDefault(1, TRUE)
ASSUME TLCSet(1, FALSE)
Init == x = 1
Next == x' = 3 - x
===="#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init NEXT Next CONSTANT C <- D INVARIANT D",
    )
    .unwrap();
    let spill = dir.path().join("spill");
    for flags in crate::harness::active_rows(
        [
            &["--cpu-backend", "jit"][..],
            &["--cpu-backend", "rustc"],
            &["--compact", "64"],
            &["--spill", spill.to_str().unwrap()],
        ],
        |flags| crate::harness::selected(flags),
    ) {
        let out = command()
            .env_remove("WARPSPEC_CPU_BACKEND")
            .args(["check", "--json", "--cpu"])
            .args_on(flags)
            .arg(&spec)
            .output()
            .unwrap();
        let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(12), "{flags:?}: {report}");
        assert_eq!(report["violation"]["property"], "D");
        assert_eq!(report["trace"].as_array().unwrap().len(), 1);
        assert_eq!(report["trace"][0]["vars"]["x"], 1);
        assert!(report["stats"].is_null());
    }
}
