//! TLC's finalization fixtures (`tests/fixtures/finalize`, each with TLC's output and exit code
//! at 1, 2 and 4 workers, and the files TLC wrote) through `warpspec tlc` on the interpreter
//! backend: the ALIAS on the printed trace, the worker's counterexample and the POSTCONDITIONs.
//! Each run prints TLC's whole output, exits as TLC does and writes the files TLC writes, or
//! refuses where the interpreter cannot match TLC

#[path = "../crates/interp/tests/support/tlc_out.rs"]
mod tlc_out;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Output;

/// What a run left in its directory beside the spec and cfg: each file's name and contents
type Written = BTreeMap<String, Vec<u8>>;

/// The fixture `name` checked by `warpspec tlc` with `workers` workers on the interpreter, in
/// a copy of its directory, and the files the run wrote there
fn run(name: &str, workers: u32) -> (Output, Written) {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-finalize-{}-{name}-{workers}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");
    for file in ["R.tla", "R.cfg"] {
        std::fs::copy(tlc_out::fixture(name).join(file), dir.join(file)).expect("copy fixture");
    }
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "tlc",
            "-workers",
            &workers.to_string(),
            "-config",
            "R.cfg",
            "R.tla",
        ])
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .current_dir(&dir)
        .output()
        .expect("run warpspec tlc");
    let written = files_in(&dir, &["R.tla", "R.cfg"]);
    let _ = std::fs::remove_dir_all(Path::new(&dir));
    (out, written)
}

/// The files in `dir` but `skip`, by name, with their contents
fn files_in(dir: &Path, skip: &[&str]) -> Written {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Written::new();
    };
    entries
        .map(|e| e.expect("an entry").path())
        .filter_map(|p: PathBuf| {
            let name = p.file_name()?.to_string_lossy().into_owned();
            (!skip.contains(&name.as_str()))
                .then(|| (name, std::fs::read(&p).expect("a written file")))
        })
        .collect()
}

/// How `warpspec tlc` answered a fixture beside TLC
#[derive(Debug, PartialEq, Eq)]
enum Answer {
    /// TLC's whole output, exit code and written files
    Same,
    /// A refusal: exit 1 with no part of an answer
    Refused,
    /// Anything else, with what differed
    Differs(String),
}

/// The fixtures whose evaluation error `warpspec tlc` words otherwise than TLC, with its own
/// message and hint and without the positions of the nested expressions TLC lists. They
/// compare by their prints, printed states, the order of both and the counts, not whole
const ERROR_WORDED: &[&str] = &["boom", "err", "nexterrdeadpost"];

/// Whether `warpspec check` refuses the fixture `name` as unsupported, with no part of an answer
fn refuses(name: &str, workers: u32) -> bool {
    let dir = tlc_out::fixture(name);
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "check",
            "R.tla",
            "R.cfg",
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            "interp",
        ])
        .args(["--threads", &workers.to_string()])
        .current_dir(dir)
        .output()
        .expect("run warpspec check");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let unanswered = ["stats", "verdict", "violation", "trace"];
    out.status.code() == Some(1)
        && report["result"] == "stopped"
        && report["error"]["reason"] == "unsupported"
        && unanswered.iter().all(|field| report[field].is_null())
}

/// `text` with the frame of the exception TLC's printer meets on a state it could not recover as
/// the message `warpspec tlc` gives instead
fn recovered(text: &str) -> String {
    text.replace(
        "Error: TLC threw an unexpected exception.\n\
         This was probably caused by an error in the spec or model.\n\
         See the User Output or TLC Console for clues to what happened.\n\
         The exception was a java.lang.NullPointerException\n\
         : Cannot read field \"state\" because \"current\" is null\n",
        "Error: TLC could not recover the next state.\n",
    )
}

/// How `warpspec tlc` answers the fixture `name` with `workers` workers
fn answer(name: &str, workers: u32) -> Answer {
    let (tlc, exit) = tlc_out::tlc_whole(name, workers);
    let (out, written) = run(name, workers);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let text = format!("{stdout}{}", String::from_utf8_lossy(&out.stderr));
    if out.status.code() == Some(1) {
        let answered = [
            "is violated",
            "Error: Deadlock",
            "State 1:",
            "states generated",
        ];
        return match answered.iter().any(|part| text.contains(part)) || !refuses(name, workers) {
            true => Answer::Differs(format!("an unclean stop: {text}")),
            false => Answer::Refused,
        };
    }
    let same_output = match ERROR_WORDED.contains(&name) {
        false => {
            let (ours, theirs) = (tlc_out::whole(&stdout), tlc_out::whole(&recovered(&tlc)));
            (ours == theirs)
                .then_some(())
                .ok_or(format!("{ours:#?}\nTLC's\n{theirs:#?}"))
        }
        true => {
            let (ours, theirs) = (tlc_out::read(&stdout), tlc_out::read(&tlc));
            let same = (&ours.prints, &ours.states, &ours.order, ours.counts)
                == (&theirs.prints, &theirs.states, &theirs.order, theirs.counts);
            same.then_some(())
                .ok_or(format!("{ours:#?}\nTLC's\n{theirs:#?}"))
        }
    };
    let files = files_in(&tlc_out::fixture(name).join("files"), &[]);
    if out.status.code() != Some(exit) {
        Answer::Differs(format!(
            "exit {:?}, TLC's {exit}: {text}",
            out.status.code()
        ))
    } else if let Err(why) = same_output {
        Answer::Differs(format!("stdout\n{why}"))
    } else if written != files {
        let names = |w: &Written| w.keys().cloned().collect::<Vec<_>>();
        Answer::Differs(format!(
            "wrote {:?}, TLC wrote {:?}",
            names(&written),
            names(&files)
        ))
    } else {
        Answer::Same
    }
}

/// Every finalization fixture
fn fixtures() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(tlc_out::fixture(""))
        .expect("the fixtures")
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

/// The fixtures the interpreter finalizes as TLC does with one worker. It refuses the rest
const MATCHED: &[&str] = &[
    "aliasappend",
    "aliasappendpass",
    "aliasenabledlevel",
    "aliasprint",
    "aliasprintnopost",
    "boom",
    "dead",
    "default",
    "dp",
    "empty",
    "emptyCx",
    "err",
    "exit",
    "fail",
    "failingconstpostw",
    "failprint",
    "first",
    "framesone",
    "init",
    "lateconstant",
    "live",
    "long2",
    "never",
    "nexterrdeadpost",
    "noninitdead",
    "ok",
    "once",
    "order2",
    "order3",
    "ordering",
    "pair",
    "passmissingalias",
    "passmissingpost",
    "pick",
    "picked",
    "postmultiline",
    "postnamedassume",
    "recover",
    "repeated",
    "storedorder",
    "storedview",
    "totals",
    "twopost",
    "viol",
];

/// The fixtures it finalizes as TLC does with 2 and with 4 workers, where a worker's failure
/// leaves TLC's totals to the race between its workers. It refuses the rest
const MATCHED_PARALLEL: &[&str] = &[
    "aliasappend",
    "aliasappendpass",
    "aliasenabledlevel",
    "aliasprint",
    "aliasprintnopost",
    "boom",
    "dp",
    "empty",
    "emptyCx",
    "err",
    "exit",
    "fail",
    "failingconstpostw",
    "failprint",
    "first",
    "framesone",
    "init",
    "lateconstant",
    "live",
    "never",
    "noninitdead",
    "ok",
    "order3",
    "pair",
    "passmissingalias",
    "passmissingpost",
    "storedorder",
    "storedview",
    "twopost",
    "viol",
];

#[test]
fn each_fixture_prints_tlcs_whole_output_or_refuses() {
    for (workers, matched) in [(1, MATCHED), (2, MATCHED_PARALLEL), (4, MATCHED_PARALLEL)] {
        let (mut same, mut wrong) = (Vec::new(), Vec::new());
        for name in fixtures() {
            match answer(&name, workers) {
                Answer::Same => same.push(name),
                Answer::Refused => {}
                Answer::Differs(why) => wrong.push(format!("{name}: {why}")),
            }
        }
        assert!(wrong.is_empty(), "{workers} workers: {wrong:#?}");
        assert_eq!(same, matched, "{workers} workers");
    }
}

/// A finalizer that stops the check once the search is done leaves no part of the answer on
/// disk: the state dump the search wrote stays staged and goes with the stop. TLC ends this
/// check, a POSTCONDITION it refuses as a constant after an initial state's failure, with exit
/// 151 and a second pass over Init, which `warpspec tlc` does not reproduce
#[test]
fn a_finalizer_that_stops_the_check_leaves_no_dump() {
    let dir = std::env::temp_dir().join(format!("warpspec-finalize-dump-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");
    std::fs::write(
        dir.join("R.tla"),
        "---- MODULE R ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x # 0\n\
         Post == TRUE\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        dir.join("R.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .expect("write the cfg");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "tlc", "-workers", "1", "-dump", "states", "-config", "R.cfg", "R.tla",
        ])
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .current_dir(&dir)
        .output()
        .expect("run warpspec tlc");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let left: Vec<String> = std::fs::read_dir(&dir)
        .expect("the run directory")
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .filter(|n| n != "R.tla" && n != "R.cfg")
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(
        text.contains("a POSTCONDITION Post TLC cannot resolve"),
        "{text}"
    );
    // no violation or trace beside the stop
    assert!(!text.contains("is violated"), "{text}");
    assert_eq!(left, Vec::<String>::new(), "{text}");
}

/// TLC reports a POSTCONDITION it cannot resolve where the thread that runs it catches the
/// exception: a finished search ends with an unexpected exception and a simulation prints the
/// message alone, while a worker's violation swallows it. After an initial state's failure TLC
/// evaluates Init again, prints included, which no backend reproduces, so the check stops
#[test]
fn an_unresolved_postcondition_is_reported_as_the_thread_that_raises_it_reports_it() {
    const SPEC: &str = "---- MODULE R ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
        Next == x < 2 /\\ x' = x + 1\nLow == x < 2\nPositive == x # 0\nK == TRUE\nT(a) == x = a\n====\n";
    let simulate = ["-simulate", "num=1", "-depth", "4"];
    for (post, code, message) in [
        ("K", 2233, "The post condition K cannot be a constant."),
        (
            "Missing",
            2229,
            "The post condition Missing specified in the configuration file\n\
             is not defined in the specification.",
        ),
        (
            "T",
            2228,
            "TLC requires post condition not to take any argument, but one was given: T",
        ),
    ] {
        let run = |tag: &str, invariant: &str, backend: &str, flags: &[&str]| {
            let cfg = format!(
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{invariant}\nPOSTCONDITION {post}\n"
            );
            let flags = [&["-tool"][..], flags].concat();
            let out = run_inline_on(
                &format!("{tag}-{post}-{backend}"),
                SPEC,
                &cfg,
                backend,
                &flags,
            );
            (
                out.status.code(),
                String::from_utf8(out.stdout).expect("UTF-8"),
            )
        };
        for backend in ["interp", "auto"] {
            let (exit, text) = run("finished", "", backend, &[]);
            assert_eq!(exit, Some(255), "{backend}: {text}");
            let framed = format!(
                "@!@!@STARTMSG 1000:1 @!@!@\nTLC threw an unexpected exception.\n\
                 This was probably caused by an error in the spec or model.\n\
                 See the User Output or TLC Console for clues to what happened.\n\
                 The exception was a java.lang.RuntimeException\n\
                 : @!@!@STARTMSG {code}:0 @!@!@\n{message}\n@!@!@ENDMSG {code} @!@!@\n\
                 @!@!@ENDMSG 1000 @!@!@\n"
            );
            assert!(text.contains(&framed), "{backend}: {text}");

            let alone =
                format!("@!@!@STARTMSG {code}:1 @!@!@\n{message}\n@!@!@ENDMSG {code} @!@!@\n");
            for (invariant, violated) in [("", false), ("INVARIANT Low", true)] {
                let (exit, text) = run("simulated", invariant, backend, &simulate);
                assert_eq!(exit, Some(151), "{backend} {invariant}: {text}");
                assert!(text.contains(&alone), "{backend} {invariant}: {text}");
                assert_eq!(text.contains("STARTMSG 2110:1"), violated, "{text}");
            }

            let (exit, text) = run("violated", "INVARIANT Low", backend, &[]);
            assert_eq!(exit, Some(12), "{backend}: {text}");
            assert!(text.contains("STARTMSG 2110:1"), "{backend}: {text}");
            assert!(!text.contains(message), "{backend}: {text}");

            for flags in [&[][..], &simulate] {
                let (exit, text) = run("initial", "INVARIANT Positive", backend, flags);
                assert_eq!(exit, Some(1), "{backend} {flags:?}: {text}");
                for part in ["is violated", "states generated", message] {
                    assert!(!text.contains(part), "{backend} {flags:?}: {text}");
                }
            }
        }
    }
}

/// Runs `warpspec tlc` on an inline spec and cfg on the interpreter backend
fn run_inline(tag: &str, spec: &str, cfg: &str) -> Output {
    run_inline_on(tag, spec, cfg, "interp", &[])
}

/// Runs `warpspec tlc` with `flags` on an inline spec and cfg on `backend`
fn run_inline_on(tag: &str, spec: &str, cfg: &str, backend: &str, flags: &[&str]) -> Output {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-finalize-inline-{}-{tag}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");
    std::fs::write(dir.join("R.tla"), spec).expect("write the spec");
    std::fs::write(dir.join("R.cfg"), cfg).expect("write the cfg");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-workers", "1"])
        .args(flags)
        .args(["-config", "R.cfg", "R.tla"])
        .env("WARPSPEC_CPU_BACKEND", backend)
        .current_dir(&dir)
        .output()
        .expect("run warpspec tlc");
    let _ = std::fs::remove_dir_all(&dir);
    out
}

/// In TLC, prefix recovery prints land between `Error: Deadlock reached.` and
/// `Error: The behavior up to this point is:`, State 1's ALIAS prints land after
/// `Error: The behavior up to this point is:`, and this layout holds whether or not
/// the cfg names an ALIAS or POSTCONDITION
#[test]
fn tlc_cli_places_recovery_and_alias_prints_around_behavior_header() {
    let spec = "\
---- MODULE R ----
EXTENDS Naturals, TLC
VARIABLES x
Init == x = 0
Next == x < 2 /\\ PrintT(<<\"next\", x>>) /\\ x' = x + 1
P == TRUE
Al == [x |-> x, t |-> PrintT(<<\"alias\", x>>)]
====
";
    let key_lines = |stdout: &str| -> Vec<String> {
        stdout
            .lines()
            .filter(|l| {
                l.starts_with("Error: Deadlock reached.")
                    || l.starts_with("Error: The behavior up to this point is:")
                    || l.starts_with("State ")
                    || l.starts_with("<<\"next\"")
                    || l.starts_with("<<\"alias\"")
            })
            .map(|l| {
                if let Some(rest) = l.strip_prefix("State ") {
                    format!("State {}", rest.split(':').next().unwrap_or(""))
                } else {
                    l.to_string()
                }
            })
            .collect()
    };

    // no ALIAS, no POSTCONDITION
    let plain = run_inline("plain_order", spec, "INIT Init\nNEXT Next\n");
    assert_eq!(plain.status.code(), Some(11));
    assert_eq!(
        key_lines(&String::from_utf8_lossy(&plain.stdout)),
        [
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "Error: Deadlock reached.",
            "<<\"next\", 0>>",
            "Error: The behavior up to this point is:",
            "State 1",
            "State 2",
            "<<\"next\", 1>>",
            "State 3",
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
        ]
    );

    // POSTCONDITION (worker swallows constant POSTCONDITION on deadlock -> exit 11)
    let post = run_inline(
        "post_order",
        spec,
        "INIT Init\nNEXT Next\nPOSTCONDITION P\n",
    );
    assert_eq!(post.status.code(), Some(11));
    assert_eq!(
        key_lines(&String::from_utf8_lossy(&post.stdout)),
        [
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "Error: Deadlock reached.",
            "<<\"next\", 0>>",
            "Error: The behavior up to this point is:",
            "State 1",
            "State 2",
            "<<\"next\", 1>>",
            "State 3",
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
        ]
    );

    // printing ALIAS: prefix recovery before 2121, State 1 ALIAS after 2121
    let aliased = run_inline("alias_order", spec, "INIT Init\nNEXT Next\nALIAS Al\n");
    assert_eq!(aliased.status.code(), Some(11));
    assert_eq!(
        key_lines(&String::from_utf8_lossy(&aliased.stdout)),
        [
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "Error: Deadlock reached.",
            "<<\"next\", 0>>",
            "Error: The behavior up to this point is:",
            "<<\"alias\", 0>>",
            "State 1",
            "<<\"alias\", 1>>",
            "State 2",
            "<<\"next\", 1>>",
            "<<\"alias\", 2>>",
            "State 3",
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "<<\"alias\", 0>>",
            "<<\"alias\", 1>>",
            "<<\"alias\", 2>>",
        ]
    );
}

/// Bare numeral and string definitions stay unfolded (`POSTCONDITION` exits 10 with TLC's
/// non-boolean error, `SPECIFICATION` conjunct exits 151), while folded expressions (`-3`,
/// `1 + 2`, `TRUE`, `K_ref == K_num`) reject POSTCONDITION with TLC 2233 (exit 255)
#[test]
fn tlc_cli_bare_literal_postconditions_match_tlc_exit_codes() {
    let spec = "\
---- MODULE R ----
EXTENDS Integers, TLC
VARIABLES x
Init == x = 0
Next == UNCHANGED x
K_num == 3
K_str == \"s\"
K_neg == -3
K_add == 1 + 2
K_ref == K_num
SpecNum == K_num /\\ Init /\\ [][Next]_x
====
";
    for (name, expected_at) in [
        ("K_num", "3"),
        ("K_str", "line 7, col 10 to line 7, col 12 of module R"),
    ] {
        let out = run_inline(
            &format!("lit_post_{name}"),
            spec,
            &format!("INIT Init\nNEXT Next\nPOSTCONDITION {name}\n"),
        );
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(10), "{name}: {text}");
        assert!(
            text.contains(&format!(
                "Evaluating postcondition {name} at {expected_at} failed."
            )) && text.contains(&format!(
                "TLC expected a boolean value, but did not find one. {expected_at}"
            )),
            "{name}: {text}"
        );
    }
    for name in ["K_neg", "K_add", "K_ref"] {
        let out = run_inline(
            &format!("folded_post_{name}"),
            spec,
            &format!("INIT Init\nNEXT Next\nPOSTCONDITION {name}\n"),
        );
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(255), "{name}: {text}");
        assert!(
            text.contains(&format!("The post condition {name} cannot be a constant.")),
            "{name}: {text}"
        );
    }
    let spec_num = run_inline("spec_num", spec, "SPECIFICATION SpecNum\n");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&spec_num.stdout),
        String::from_utf8_lossy(&spec_num.stderr)
    );
    assert_eq!(spec_num.status.code(), Some(151), "{text}");
    assert!(
        text.contains("The operator K_num, which equals 3,")
            && text.contains("cannot be used as a spec"),
        "{text}"
    );
}

/// `warpspec check --cpu --no-trace` never silently skips an `ALIAS` (even without a
/// `POSTCONDITION`): a pure `ALIAS` evaluates on both `interp` and `jit` with `trace: null`,
/// and a printing `ALIAS` prints 4 times on `interp` while `jit` either matches or stops cleanly
#[test]
fn check_no_trace_evaluates_alias_identically_across_cpu_backends() {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-finalize-notrace-alias-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");

    let run_backend = |backend: &str, tla: &str, cfg: &str| -> (Option<i32>, serde_json::Value) {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                "--cpu",
                "--cpu-backend",
                backend,
                "--no-trace",
                "--json",
                tla,
                cfg,
            ])
            .current_dir(&dir)
            .output()
            .expect("run warpspec check");
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let json: serde_json::Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("{backend} ({tla}): {e}\n{stdout}{stderr}"));
        assert!(
            json.get("trace").is_none_or(serde_json::Value::is_null),
            "{backend} ({tla}): trace must be omitted under --no-trace: {json}"
        );
        (out.status.code(), json)
    };

    // Pure ALIAS without POSTCONDITION: directly exercises `has_alias` on both `interp` and `jit`
    let pure_spec = "\
---- MODULE Pure ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == x = 0
A == [y |-> x + 10]
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n";
    std::fs::write(dir.join("Pure.tla"), pure_spec).expect("write pure spec");
    std::fs::write(dir.join("Pure.cfg"), cfg).expect("write pure cfg");
    for backend in ["interp", "jit"] {
        let (code, json) = run_backend(backend, "Pure.tla", "Pure.cfg");
        assert_eq!(code, Some(12), "{backend}: {json}");
        assert_eq!(json["alias"]["name"], "A", "{backend}: {json}");
        assert!(json["alias"]["error"].is_null(), "{backend}: {json}");
    }

    // Printing ALIAS without POSTCONDITION: `interp` prints 4 times (2 display + 2 witness),
    // and `jit` either matches or stops cleanly without dropping prints
    let print_spec = "\
---- MODULE R ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == x = 0
A == [x |-> IF PrintT(\"alias_ran\") THEN x ELSE x]
====
";
    std::fs::write(dir.join("R.tla"), print_spec).expect("write print spec");
    std::fs::write(dir.join("R.cfg"), cfg).expect("write print cfg");
    let (interp_code, interp_json) = run_backend("interp", "R.tla", "R.cfg");
    let (jit_code, jit_json) = run_backend("jit", "R.tla", "R.cfg");
    let _ = std::fs::remove_dir_all(&dir);

    assert_eq!(interp_code, Some(12), "{interp_json}");
    let interp_prints = interp_json["prints"].as_array().expect("prints array");
    assert_eq!(interp_prints.len(), 4, "{interp_json}");
    match jit_code {
        Some(12) => assert_eq!(jit_json["prints"], interp_json["prints"], "{jit_json}"),
        Some(1) => {
            assert_eq!(jit_json["result"], "stopped", "{jit_json}");
            assert!(jit_json["violation"].is_null(), "{jit_json}");
        }
        other => panic!("unexpected jit exit {other:?}: {jit_json}"),
    }
}

/// Initial-state invariant and property evaluation errors skip `ALIAS` entirely, leaving no
/// `PrintT` output and no `IOSerialize` files on disk
#[test]
fn initial_state_eval_error_skips_alias_prints_and_file_writes() {
    for (tag, body, cfg) in [
        (
            "inv",
            "Inv == (1 \\div x) = 0",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
        ),
        (
            "prop",
            "Prop == []((1 \\div x) = 0)",
            "INIT Init\nNEXT Next\nPROPERTY Prop\nALIAS Al\n",
        ),
    ] {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-finalize-initerr-{}-{tag}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a run directory");
        let spec = format!(
            "---- MODULE R ----\nEXTENDS TLC, Naturals, IOUtils\nVARIABLE x\n\
             Init == x = 0\nNext == x' = x\n{body}\n\
             Al == [x |-> x, p |-> PrintT(\"ALIAS_RAN\"), w |-> IOSerialize(x, \"leaked.bin\", FALSE)]\n====\n"
        );
        std::fs::write(dir.join("R.tla"), spec).expect("write spec");
        std::fs::write(dir.join("R.cfg"), cfg).expect("write cfg");
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", "-config", "R.cfg", "R.tla"])
            .env("WARPSPEC_CPU_BACKEND", "interp")
            .current_dir(&dir)
            .output()
            .expect("run warpspec tlc");
        let written = files_in(&dir, &["R.tla", "R.cfg"]);
        let _ = std::fs::remove_dir_all(&dir);
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(75), "{tag}: {text}");
        assert!(!text.contains("ALIAS_RAN"), "{tag}: {text}");
        assert!(written.is_empty(), "{tag}: leaked files {written:?}");
    }
}

/// `warpspec tlc` matches TLC's `CounterExample` field order and nested aliased-record
/// normalization both under default SpecTE and under `-noGenerateSpecTE`
#[test]
fn tlc_cli_counterexample_matches_specte_and_no_specte_modes() {
    let spec = "\
---- MODULE R ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == x = 0
Al == [z |-> x, a |-> [b |-> x, a |-> x]]
Post == PrintT(ToString(CounterExample))
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\nPOSTCONDITION Post\n";

    let run_mode = |tag: &str, extra: &[&str]| {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-finalize-specte-{}-{tag}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a run directory");
        std::fs::write(dir.join("R.tla"), spec).expect("write spec");
        std::fs::write(dir.join("R.cfg"), cfg).expect("write cfg");
        let mut args = vec!["tlc", "-workers", "1"];
        args.extend_from_slice(extra);
        args.extend_from_slice(&["-config", "R.cfg", "R.tla"]);
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(args)
            .env("WARPSPEC_CPU_BACKEND", "interp")
            .current_dir(&dir)
            .output()
            .expect("run warpspec tlc");
        let _ = std::fs::remove_dir_all(&dir);
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_eq!(
            out.status.code(),
            Some(12),
            "{tag}: {stdout}{}",
            String::from_utf8_lossy(&out.stderr)
        );
        stdout
    };

    let with_te = run_mode("with_te", &[]);
    assert!(
        with_te.contains("\"[state |-> {<<1, [z |-> 0, a |-> [a |-> 0, b |-> 0]]>>"),
        "{with_te}"
    );
    let no_te = run_mode("no_te", &["-noGenerateSpecTE"]);
    assert!(
        no_te.contains("\"[action |-> {<<<<1, [z |-> 0, a |-> [b |-> 0, a |-> 0]]>>"),
        "{no_te}"
    );
}
