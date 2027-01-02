//! A CPU compiler named by `--cpu-backend` answers a search itself or stops with exit 1 and no
//! part of an answer, under `warpspec check` and `warpspec tlc` alike. `WARPSPEC_CPU_BACKEND`
//! forces a `check` the same way, but in a plain breadth-first `warpspec tlc` it leaves the
//! interpreter to answer where TLC's messages need it. The default backend and the interpreter give TLC
//! 2026.11.28.004411's exits, counts and prints with `-workers 1`

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{SelectCpu, counts, json, stdout, warpspec};
use serde_json::json;

const ENGINES: crate::harness::BackendList = crate::harness::BackendList {
    all: &["auto", "interp", "jit", "rustc"],
    fast: &["auto", "interp", "jit"],
};

/// What a compiled search lacks to answer the model
#[derive(Clone, Copy, PartialEq, Eq)]
enum Needs {
    Nothing,
    /// The interpreter, for effects in the search's order
    Interpreter,
    /// The interpreter, but only for the messages TLC writes as it checks properties
    Transcript,
}

struct Model {
    name: &'static str,
    invariant: &'static str,
    property: &'static str,
    needs: Needs,
    exit: i32,
    prints: &'static [&'static str],
}

const MODELS: [Model; 4] = [
    Model {
        name: "Plain",
        invariant: "x < 4",
        property: "",
        needs: Needs::Nothing,
        exit: 0,
        prints: &[],
    },
    Model {
        name: "Print",
        invariant: "PrintT(x)",
        property: "",
        needs: Needs::Interpreter,
        exit: 0,
        prints: &["0", "1", "2", "3"],
    },
    Model {
        name: "Register",
        invariant: "TLCSet(1, x)",
        property: "",
        needs: Needs::Interpreter,
        exit: 0,
        prints: &[],
    },
    Model {
        name: "Temporal",
        invariant: "x < 4",
        property: "PROPERTY Live\n",
        needs: Needs::Transcript,
        exit: 13,
        prints: &[],
    },
];

impl Model {
    fn write(&self, dir: &Path) {
        let Self {
            name,
            invariant,
            property,
            ..
        } = self;
        std::fs::write(
            dir.join(format!("{name}.tla")),
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
                 Next == x < 3 /\\ x' = x + 1\nInv == {invariant}\nLive == <>(x = 3)\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{property}CHECK_DEADLOCK FALSE\n"),
        )
        .unwrap();
    }
}

fn forced(engine: &str) -> bool {
    matches!(engine, "jit" | "rustc")
}

/// How a command names its CPU engine
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Named {
    Flag,
    Variable,
}

/// Runs `args` on the model in `dir`, tagging the reason `warpspec tlc` stops with
fn run(dir: &Path, named: Named, engine: &str, args: &[&str]) -> std::process::Output {
    let mut cmd = warpspec(args);
    match named {
        Named::Flag => cmd.cpu_backend_arg(engine),
        Named::Variable => cmd.cpu_backend_env(engine),
    }
    .current_dir(dir)
    .env("WARPSPEC_NO_GPU", "1")
    .env("WARPSPEC_TLC_STOP_TAG", "1")
    .output()
    .unwrap()
}

/// The lines of a `warpspec tlc` run that the models print
fn printed(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| !line.is_empty() && line.bytes().all(|b| b.is_ascii_digit()))
        .collect()
}

fn assert_check_stopped(at: &str, out: &std::process::Output) {
    let v = json(out);
    assert_eq!(out.status.code(), Some(1), "check {at}: {v}");
    assert_eq!(v["result"], "stopped", "check {at}: {v}");
    assert_eq!(v["error"]["reason"], "unsupported", "check {at}: {v}");
    for part in ["stats", "stopped_bfs", "violation", "trace", "lasso_trace"] {
        assert!(v[part].is_null(), "check {at} {part}: {v}");
    }
    assert_eq!(v["prints"], json!([]), "check {at}: {v}");
}

fn assert_tlc_stopped(at: &str, out: &std::process::Output) {
    let text = stdout(out);
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{at}: {text}{said}");
    assert!(
        said.lines().any(|line| line.starts_with("unsupported:")),
        "{at}: {said}"
    );
    for part in ["states generated", "No error has been found", "State 1:"] {
        assert!(!text.contains(part), "{at}: {text}");
    }
    assert!(printed(&text).is_empty(), "{at}: {text}");
}

#[test]
fn a_required_compiler_never_gives_the_interpreters_answer() {
    let dir = tempfile::tempdir().unwrap();
    for model in &MODELS {
        model.write(dir.path());
        let spec = format!("{}.tla", model.name);
        for engine in ENGINES {
            for named in [Named::Flag, Named::Variable] {
                let at = format!("{} on {engine} by {named:?}", model.name);
                let out = run(
                    dir.path(),
                    named,
                    engine,
                    &["check", &spec, "--cpu", "--json"],
                );
                let v = json(&out);
                if forced(engine) && model.needs == Needs::Interpreter {
                    assert_check_stopped(&at, &out);
                } else {
                    assert_eq!(out.status.code(), Some(model.exit), "check {at}: {v}");
                    assert_eq!(counts(&v), (4, 4, 4), "check {at}: {v}");
                    assert_eq!(v["prints"], json!(model.prints), "check {at}: {v}");
                    if engine != "auto" {
                        assert_eq!(v["cpu_backend"], engine, "check {at}: {v}");
                    }
                }

                let out = run(dir.path(), named, engine, &["tlc", &spec]);
                if named == Named::Flag && forced(engine) && model.needs != Needs::Nothing {
                    assert_tlc_stopped(&format!("tlc {at}"), &out);
                } else {
                    let text = stdout(&out);
                    assert_eq!(out.status.code(), Some(model.exit), "tlc {at}: {text}");
                    assert!(
                        text.contains("\n4 states generated, 4 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 4.\n"),
                        "tlc {at}: {text}"
                    );
                    assert_eq!(printed(&text), model.prints, "tlc {at}: {text}");
                }
            }
        }
    }
}

#[test]
fn a_required_compiler_stops_printing_searches_in_every_mode() {
    let dir = tempfile::tempdir().unwrap();
    let print = MODELS.iter().find(|m| m.name == "Print").unwrap();
    print.write(dir.path());
    for mode in [
        &["-dfid", "9"][..],
        &["-simulate", "num=1", "-depth", "5"],
        &["-continue"],
    ] {
        for engine in ENGINES {
            for named in [Named::Flag, Named::Variable] {
                let at = format!("{mode:?} on {engine} by {named:?}");
                let args = [&["tlc"][..], mode, &["Print.tla"]].concat();
                let out = run(dir.path(), named, engine, &args);
                if forced(engine) {
                    assert_tlc_stopped(&at, &out);
                } else {
                    let text = stdout(&out);
                    assert_eq!(out.status.code(), Some(0), "{at}: {text}");
                    assert_eq!(printed(&text), print.prints, "{at}: {text}");
                }
            }
        }
    }
}
