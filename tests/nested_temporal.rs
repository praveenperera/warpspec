//! A PROPERTY of deeply nested `~>` and `[]<>`, whose tableau TLC builds before Init
//! (`Liveness.processLiveness`) in well under a second: each backend gives TLC's verdict, exit
//! code and counts, whether Init raises or the search runs to a pass or a violation. Splitting
//! a tableau node on a `\/` or `<>` it already satisfied once kept every backend here past a
//! minute. TLC's answers are from TLC 2026.12.27 (`tools/tla2tools.jar`, one worker)

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::Output;

use serde_json::Value;

use harness::{counts, json, tier0};

/// One model of [`module`] with TLC's exit code and generated and distinct states
struct Case {
    name: &'static str,
    init: &'static str,
    next: &'static str,
    /// The innermost `~>`'s right side
    goal: &'static str,
    exit: i32,
    counts: (u64, u64),
}

const CASE_ERROR: &str = "Attempted to evaluate a CASE with no conditions true.";

const CASES: &[Case] = &[
    Case {
        name: "InitRaises",
        init: "var0 \\in {CASE 1 = 2 -> TRUE}",
        next: "FALSE",
        goal: "step = 9",
        exit: 75,
        counts: (0, 0),
    },
    Case {
        name: "Passes",
        init: "var0 = TRUE",
        next: "TRUE",
        goal: "step = 9",
        exit: 0,
        counts: (12, 6),
    },
    Case {
        name: "FalseFromTheFirstStep",
        init: "var0 = TRUE",
        next: "FALSE",
        goal: "step = 9",
        exit: 13,
        counts: (12, 6),
    },
    Case {
        name: "AlwaysFalse",
        init: "var0 = FALSE",
        next: "FALSE",
        goal: "step >= 0",
        exit: 13,
        counts: (12, 6),
    },
    Case {
        name: "FalseAtTheStart",
        init: "var0 = FALSE",
        next: "TRUE",
        goal: "step = 9",
        exit: 13,
        counts: (12, 6),
    },
];

fn module(c: &Case) -> String {
    let Case {
        init, next, goal, ..
    } = c;
    format!(
        "---- MODULE M ----
EXTENDS Integers
VARIABLES var0, step
Init == {init} /\\ step = 0
Next == (step < 5 /\\ var0' = {next} /\\ step' = step + 1) \\/ UNCHANGED <<var0, step>>
Spec == Init /\\ [][Next]_<<var0, step>>
Prop ==
  ~var0
    ~> ([](<>(([](<>([](<>([]([]var0)
        ~> ({goal}))
      ~> FALSE)))
      ~> var0
      => FALSE)
      ~> var0))
      ~> FALSE)
====
"
    )
}

/// `c`'s module and cfg in a new directory for `how`
fn write(c: &Case, how: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("nested-temporal")
        .join(format!("{}-{how}", c.name));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create the model's directory");
    std::fs::write(dir.join("M.tla"), module(c)).expect("write the module");
    std::fs::write(
        dir.join("M.cfg"),
        "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    dir
}

fn check(dir: &Path, backend: &str, extra: &[&str]) -> Output {
    let at = |name: &str| dir.join(name).to_str().expect("a UTF-8 path").to_owned();
    let (tla, cfg) = (at("M.tla"), at("M.cfg"));
    let mut args = vec!["check", &tla, &cfg, "--cpu", "--cpu-backend", backend];
    args.extend(["--threads", "1", "--json"]);
    args.extend(extra);
    tier0(&args).output().expect("run warpspec")
}

fn assert_answer(c: &Case, how: &str, out: &Output) {
    let v = json(out);
    let at = format!("{} {how}: {v}", c.name);
    assert_eq!(out.status.code(), Some(c.exit), "{at}");
    let (distinct, generated, _) = counts(&v);
    assert_eq!((generated, distinct), c.counts, "{at}");
    match c.exit {
        0 => assert!(v["violation"].is_null(), "{at}"),
        13 => {
            assert_eq!(v["violation"]["kind"], "temporal", "{at}");
            assert_eq!(v["violation"]["property"], "Prop", "{at}");
            assert_violating_lasso(c, &v, &at);
        }
        _ => {
            let message = v["error"]["message"].as_str().expect("a message");
            assert!(message.contains(CASE_ERROR), "{at}");
        }
    }
}

/// The lasso is a behavior of the model that violates `Prop`. Each of these behaviors ends in
/// one repeated state, on which the right side of the first `~>` is false whatever `var0` is,
/// so it violates `Prop` exactly where `var0` is false in some state
fn assert_violating_lasso(c: &Case, v: &Value, at: &str) {
    let part = |k: &str| {
        let states = v["lasso_trace"][k].as_array().expect("a lasso");
        states.iter().map(|s| {
            let s = &s["vars"];
            let var0 = s["var0"].as_bool().expect("a Boolean var0");
            (var0, s["step"].as_u64().expect("a natural step"))
        })
    };
    assert_eq!(part("cycle").count(), 1, "{at}");
    let states: Vec<(bool, u64)> = part("stem").chain(part("cycle")).collect();
    assert_eq!(states[0], (c.init == "var0 = TRUE", 0), "{at}");
    for w in states.windows(2) {
        assert_eq!(w[1], (c.next == "TRUE", w[0].1 + 1), "{at}");
    }
    assert!(states.len() <= 6, "{at}");
    assert!(states.iter().any(|&(var0, _)| !var0), "{at}");
}

#[test]
fn the_interpreter_gives_tlcs_answer() {
    for c in CASES {
        let dir = write(c, "interp");
        assert_answer(c, "interp", &check(&dir, "interp", &["--no-cache"]));
    }
}

#[test]
fn a_cold_and_a_warm_default_check_give_tlcs_answer() {
    for c in CASES {
        let dir = write(c, "auto");
        let cache = dir.join("cache");
        let flags = ["--cache-dir", cache.to_str().expect("a UTF-8 path")];
        assert_answer(c, "auto cold", &check(&dir, "auto", &flags));
        assert_answer(c, "auto warm", &check(&dir, "auto", &flags));
    }
}

/// A compiled backend has no layout for a variable no state gives a value, so it refuses the
/// model whose Init raises, which the default check leaves to the interpreter
fn compiled_gives_tlcs_answer(backend: &str) {
    for c in CASES {
        let out = check(&write(c, backend), backend, &[]);
        if c.exit == 75 {
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        } else {
            assert_answer(c, backend, &out);
        }
    }
}

#[test]
fn the_jit_gives_tlcs_answer() {
    compiled_gives_tlcs_answer("jit");
}

#[test]
fn the_rustc_runner_gives_tlcs_answer() {
    compiled_gives_tlcs_answer("rustc");
}
