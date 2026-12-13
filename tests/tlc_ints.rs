//! `--tlc-ints` end to end: TLC's 32-bit integer errors, reported with TLC's message and exit
//! code by `warpspec check --tlc-ints` on the Cranelift JIT and the rustc runner, and by
//! `warpspec tlc`, on the models in `tests/specs/tlc_ints`
//!
//! The exit codes and messages in `CASES` are TLC's (2026.12.01, rev faafd17). With TLC's jar
//! at hand (`TLA2TOOLS_JAR`, or `tools/tla2tools.jar`) and `java` on the PATH,
//! `the_errors_are_tlcs` runs TLC on every case and checks them; TLC is a dev-time oracle
//! only

#[path = "support/harness.rs"]
mod harness;

use std::path::PathBuf;
use std::process::{Command, Output};

use harness::{AUTO_COLD, cache_dir, json, repo, run, stdout};

const DIR: &str = "tests/specs/tlc_ints";

/// One model: its module and cfg, TLC's exit code, the report's `error.kind` and what TLC's
/// error says, if the check fails
struct Case {
    spec: &'static str,
    cfg: &'static str,
    exit: i32,
    error: Option<Error>,
}

/// A failed check's error
struct Error {
    /// The JSON report's `error.kind`
    kind: &'static str,
    /// What an overflow was computing, the JSON report's `error.computing`
    computing: Option<&'static str>,
    /// TLC's message, which TLC and `warpspec tlc` print
    message: &'static str,
}

const fn case(cfg: &'static str, exit: i32, error: Option<Error>) -> Case {
    Case {
        spec: "Overflow",
        cfg,
        exit,
        error,
    }
}

const fn overflow(computing: &'static str, message: &'static str) -> Option<Error> {
    Some(Error {
        kind: "int_overflow",
        computing: Some(computing),
        message,
    })
}

const CASES: &[Case] = &[
    // in an action, TLC's general error
    case(
        "Add",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "Sub",
        255,
        overflow("-2147483648-1", "Overflow when computing -2147483648-1"),
    ),
    case(
        "Mul",
        255,
        overflow("100000*100000", "Overflow when computing 100000*100000"),
    ),
    case("Pow", 255, overflow("2^31", "Overflow when computing 2^31")),
    case(
        "Pow63",
        255,
        overflow("2^63", "Overflow when computing 2^63"),
    ),
    case(
        "Neg",
        255,
        overflow("--2147483648", "Overflow when computing --2147483648"),
    ),
    case(
        "Div",
        255,
        overflow(
            "-2147483648 \\div -1",
            "Overflow when computing -2147483648 \\div -1",
        ),
    ),
    case(
        "ZeroPow",
        255,
        Some(Error {
            kind: "int_error",
            computing: None,
            message: "0^0 is undefined.",
        }),
    ),
    case(
        "NegExp",
        255,
        Some(Error {
            kind: "int_error",
            computing: None,
            message: "The second argument of ^ should be a natural number, but instead it is:\n-1",
        }),
    ),
    // in the second action of a composition and a branch the level picks (in an
    // ACTION_CONSTRAINT, see `an_overflow_in_an_action_constraint_is_tlcs_error`)
    case(
        "Cdot",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "Level",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    // computing the initial states, including an invariant or a property on one
    case(
        "InitOver",
        75,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "InvInit",
        75,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "PropInit",
        75,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    // an invariant or a property on a state the search reached
    case(
        "InvLater",
        76,
        overflow(
            "2147483647+1",
            "Evaluating invariant Inv failed.\nOverflow when computing 2147483647+1",
        ),
    ),
    case(
        "PropLater",
        76,
        overflow(
            "2147483647+1",
            "Evaluating invariant Prop failed.\nOverflow when computing 2147483647+1",
        ),
    ),
    // within TLC's integers, past warpspec's default room
    case("Count", 0, None),
    // a numeral past TLC's integers, in a definition nothing uses or in the cfg
    Case {
        spec: "Big",
        cfg: "Big",
        exit: 255,
        error: Some(Error {
            kind: "number_too_big",
            computing: None,
            message: "TLC can't handle a number this big.\n2147483648",
        }),
    },
    Case {
        spec: "BigCfg",
        cfg: "BigCfg",
        exit: 255,
        error: Some(Error {
            kind: "number_too_big",
            computing: None,
            message: "TLC threw an unexpected exception.",
        }),
    },
];

/// The cases the rustc runner checks too, one per site, since each builds a runner
const RUSTC: &[&str] = &[
    "Add", "Neg", "ZeroPow", "Level", "InitOver", "InvLater", "Count",
];

fn spec(c: &Case) -> String {
    format!("{DIR}/{}.tla", c.spec)
}

fn cfg(c: &Case) -> String {
    format!("{DIR}/{}.cfg", c.cfg)
}

/// `warpspec check --tlc-ints --json` on the CPU backend `backend`, with `extra` flags
fn check(c: &Case, backend: &str, extra: &[&str]) -> Output {
    let mut args = vec![
        "check",
        "--cpu",
        "--cpu-backend",
        backend,
        "--tlc-ints",
        "--json",
    ];
    args.extend(extra);
    let (spec, cfg) = (spec(c), cfg(c));
    args.splice(1..1, [spec.as_str(), cfg.as_str()]);
    run(&args)
}

fn assert_check(c: &Case, backend: &str, out: &Output) {
    let v = json(out);
    let at = format!("{} on {backend}: {v}", c.cfg);
    assert_eq!(out.status.code(), Some(c.exit), "{at}");
    assert_eq!(v["exit_code"], c.exit, "{at}");
    match &c.error {
        Some(e) => {
            assert_eq!(v["error"]["kind"], e.kind, "{at}");
            if let Some(computing) = e.computing {
                assert_eq!(v["error"]["computing"], computing, "{at}");
                assert_eq!(
                    v["error"]["message"]
                        .as_str()
                        .map(|m| m.ends_with(e.message)),
                    Some(true),
                    "{at}"
                );
            }
        }
        None => assert_eq!(v["result"], "ok", "{at}"),
    }
}

#[test]
fn check_reports_tlcs_errors_on_the_jit() {
    std::thread::scope(|s| {
        let runs: Vec<_> = CASES
            .iter()
            .map(|c| s.spawn(move || (c, check(c, "jit", &[]))))
            .collect();
        for r in runs {
            let (c, out) = r.join().expect("the check finished");
            assert_check(c, "jit", &out);
        }
    });
}

#[test]
fn check_reports_tlcs_errors_on_the_rustc_runner() {
    for c in CASES.iter().filter(|c| RUSTC.contains(&c.cfg)) {
        assert_check(c, "rustc", &check(c, "rustc", &[]));
    }
}

#[test]
fn no_trace_keeps_the_verdict() {
    // the failing state tells TLC's error, so leaving the trace out changes nothing else
    for name in ["Add", "InvLater"] {
        let c = CASES.iter().find(|c| c.cfg == name).unwrap();
        let out = check(c, "jit", &["--no-trace"]);
        assert_check(c, "jit --no-trace", &out);
        let v = json(&out);
        assert!(v["trace"].is_null(), "{name}: {v}");
    }
}

#[test]
fn a_numeral_past_tlcs_integers_is_tlcs_error() {
    let big = CASES.iter().find(|c| c.cfg == "Big").unwrap();
    let v = json(&check(big, "jit", &[]));
    assert_eq!(v["error"]["numeral"], "2147483648", "{v}");
    assert_eq!(v["error"]["site"], "spec", "{v}");
    let cfg = CASES.iter().find(|c| c.cfg == "BigCfg").unwrap();
    let v = json(&check(cfg, "jit", &[]));
    assert_eq!(v["error"]["site"], "cfg", "{v}");
    // without the flag the spec's numeral is warpspec's own integer, as before
    let out = run(&["check", &spec(big), &self::cfg(big), "--cpu", "--json"]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
}

#[test]
fn an_overflow_names_its_action_and_trace() {
    let add = &CASES[0];
    let out = check(add, "jit", &[]);
    let v = json(&out);
    assert_eq!(v["error"]["site"], "next", "{v}");
    assert_eq!(v["error"]["action"], "Add", "{v}");
    let trace = v["trace"].as_array().expect("a trace");
    assert_eq!(trace.len(), 1, "{v}");
    assert_eq!(trace[0]["tla"]["x"], "2147483647", "{v}");
}

#[test]
fn without_the_flag_the_encoding_overflows_first() {
    // the default room stops a count TLC finishes, as the encoding's overflow, where the
    // layout is not widened past it
    let count = CASES.iter().find(|c| c.cfg == "Count").unwrap();
    let out = run(&[
        "check",
        &spec(count),
        &cfg(count),
        "--cpu",
        "--json",
        "--no-auto-widen",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
}

#[test]
fn a_range_too_wide_to_stage_narrows_the_room() {
    // a counter stored into a sequence lists its element's values, too many over TLC's range
    let out = run(&[
        "check",
        &format!("{DIR}/Log.tla"),
        &format!("{DIR}/Log.cfg"),
        "--cpu",
        "--tlc-ints",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    // TLC finds 4 distinct states
    assert_eq!(v["stats"]["distinct"], 4, "{v}");
    let notes = v["notes"].as_array().expect("notes");
    assert!(
        notes.iter().any(|n| {
            n.as_str().is_some_and(|n| {
                n.starts_with("--tlc-ints: an integer with an open side gets 8 bits")
            })
        }),
        "{v}"
    );
}

#[test]
fn a_narrower_room_keeps_the_helpers_its_wide_sequences_call() {
    // the 5-bit room stages and the 16 and 8-bit ones after it fail, so the model kept is
    // the 5-bit one, whose sequences past two words call helpers it must define; TLC: 2
    // states generated, 1 distinct
    for backend in ["jit", "rustc"] {
        let out = run(&[
            "check",
            &format!("{DIR}/WideFallback.tla"),
            &format!("{DIR}/WideFallback.cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--tlc-ints",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 2, "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{backend}: {v}");
        let notes = v["notes"].as_array().expect("notes");
        assert!(
            notes.iter().any(|n| {
                n.as_str().is_some_and(|n| {
                    n.starts_with("--tlc-ints: an integer with an open side gets 5 bits")
                })
            }),
            "{backend}: {v}"
        );
    }
}

/// TLC overflows in the ACTION_CONSTRAINT `x' + 1 > 0` on the successor x = 2147483647 and
/// traces it as Stay's error (exit 255, 2 states, the second pruned): the compiled backends,
/// tier 0 and `warpspec tlc` answer the same
#[test]
fn an_overflow_in_an_action_constraint_is_tlcs_error() {
    let constr = Case {
        spec: "Overflow",
        cfg: "Constr",
        exit: 255,
        error: overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    };
    for backend in ["jit", "rustc", "auto"] {
        for extra in [&[][..], &["--no-trace"]] {
            let out = check(&constr, backend, extra);
            assert_check(&constr, backend, &out);
            let v = json(&out);
            let at = format!("{backend} {extra:?}: {v}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["action"], "Stay", "{at}");
            assert_eq!(
                v["error"]["message"], "Error: Overflow when computing 2147483647+1",
                "{at}"
            );
            if extra.is_empty() {
                let trace = v["trace"].as_array().expect("a trace");
                assert_eq!(trace.len(), 2, "{at}");
                assert_eq!(trace[0]["action"], "Initial predicate", "{at}");
                assert_eq!(trace[0]["tla"]["x"], "2147483647", "{at}");
                assert!(trace[0]["pruned"].is_null(), "{at}");
                assert_eq!(trace[1]["action"], "Stay", "{at}");
                assert_eq!(trace[1]["tla"]["x"], "2147483647", "{at}");
                assert_eq!(trace[1]["pruned"], true, "{at}");
            } else {
                assert!(v["trace"].is_null(), "{at}");
            }
        }
    }
    let out = warpspec_tlc(&constr, false);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(255), "{text}");
    assert!(
        text.contains(
            "Error: Overflow when computing 2147483647+1\n\
             Error: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 2147483647\n\n\
             State 2: <Stay>\nx = 2147483647\n"
        ),
        "{text}"
    );
    assert!(
        text.contains("2 states generated, 1 distinct states found"),
        "{text}"
    );
}

/// `warpspec tlc` on case `c`, with `-tool` when `tool`
fn warpspec_tlc(c: &Case, tool: bool) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("tlc");
    if tool {
        cmd.arg("-tool");
    }
    cmd.args(["-config", &format!("{}.cfg", c.cfg)])
        .arg(format!("{DIR}/{}", c.spec))
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(repo())
        .output()
        .expect("run warpspec tlc")
}

#[test]
fn warpspec_tlc_uses_tlcs_integers() {
    std::thread::scope(|s| {
        let runs: Vec<_> = CASES
            .iter()
            .map(|c| s.spawn(move || (c, warpspec_tlc(c, false))))
            .collect();
        for r in runs {
            let (c, out) = r.join().expect("warpspec tlc finished");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(c.exit), "{}: {text}", c.cfg);
            if let Some(e) = &c.error {
                assert!(
                    text.contains(&format!("Error: {}", e.message)),
                    "{}: {text}",
                    c.cfg
                );
            }
        }
    });
}

#[test]
fn tool_frames_the_overflow_as_tlc_does() {
    let frame = |code: &str, text: &str| {
        let n = code.split(':').next().unwrap();
        format!("@!@!@STARTMSG {code} @!@!@\n{text}\n@!@!@ENDMSG {n} @!@!@\n")
    };
    let overflow = frame("2178:0", "Overflow when computing 2147483647+1");
    // TLC's general error holds the overflow computing the initial states, the invariant's
    // error holds it on a later state, and in an action it stands alone
    for (cfg, want) in [
        (
            "InitOver",
            format!("@!@!@STARTMSG 1000:1 @!@!@\n{overflow}@!@!@ENDMSG 1000 @!@!@\n"),
        ),
        (
            "InvInit",
            format!("@!@!@STARTMSG 1000:1 @!@!@\n{overflow}@!@!@ENDMSG 1000 @!@!@\n"),
        ),
        (
            "PropInit",
            format!("@!@!@STARTMSG 1000:1 @!@!@\n{overflow}@!@!@ENDMSG 1000 @!@!@\n"),
        ),
        (
            "InvLater",
            format!(
                "@!@!@STARTMSG 2111:1 @!@!@\nEvaluating invariant Inv failed.\n{overflow}@!@!@ENDMSG 2111 @!@!@\n"
            ),
        ),
        (
            "Add",
            frame("2178:1", "Overflow when computing 2147483647+1"),
        ),
        ("ZeroPow", frame("2180:1", "0^0 is undefined.")),
        (
            "NegExp",
            frame(
                "2169:1",
                "The second argument of ^ should be a natural number, but instead it is:\n-1",
            ),
        ),
        (
            "Big",
            frame("2265:1", "TLC can't handle a number this big.\n2147483648"),
        ),
    ] {
        let c = CASES.iter().find(|c| c.cfg == cfg).unwrap();
        let text = stdout(&warpspec_tlc(c, true));
        assert!(text.contains(&want), "{cfg}: want\n{want}\nin\n{text}");
    }
}

/// TLC's jar, when it is at hand
fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

#[test]
fn the_errors_are_tlcs() {
    let Some(jar) = tlc_jar() else {
        eprintln!("skipped: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java");
        return;
    };
    let meta = tempfile::tempdir().expect("a temporary directory");
    std::thread::scope(|s| {
        let runs: Vec<_> = CASES
            .iter()
            .map(|c| {
                let (jar, meta) = (&jar, meta.path());
                s.spawn(move || {
                    // TLC composes actions under the property its own tests set
                    let out = Command::new("java")
                        .arg("-Dtlc2.tool.impl.Tool.cdot=true")
                        .arg("-cp")
                        .arg(jar)
                        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-metadir"])
                        .arg(meta.join(c.cfg))
                        .args(["-config", &format!("{}.cfg", c.cfg)])
                        .arg(format!("{DIR}/{}", c.spec))
                        .current_dir(repo())
                        .output()
                        .expect("run TLC");
                    (c, out)
                })
            })
            .collect();
        for r in runs {
            let (c, out) = r.join().expect("TLC finished");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(c.exit), "TLC {}: {text}", c.cfg);
            if let Some(e) = &c.error {
                assert!(
                    text.contains(&format!("Error: {}", e.message)),
                    "TLC {}: {text}",
                    c.cfg
                );
            }
        }
    });
}

#[test]
fn wide_sequence_in_an_arena_keeps_full_width_counters() {
    for backend in ["jit", "rustc", "interp", AUTO_COLD] {
        let out = run(&[
            "check",
            &format!("{DIR}/WideLift.tla"),
            &format!("{DIR}/WideLift.cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--tlc-ints",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        let counts = [&v["stopped_bfs"], &v["compiled_bfs"]]
            .into_iter()
            .find(|s| !s.is_null())
            .unwrap_or_else(|| panic!("{backend}: {v}"));
        for key in ["generated", "distinct", "depth"] {
            assert_eq!(counts[key], 3, "{backend}: {v}");
        }
        let states = v["trace"].as_array().unwrap();
        assert_eq!(states.len(), 3);
        for (i, state) in states.iter().enumerate() {
            assert_eq!(state["vars"]["x"], i * 1024, "{backend}: {v}");
        }
        assert_eq!(states[2]["vars"]["log"][1]["e"], 1024, "{backend}: {v}");
    }
}
