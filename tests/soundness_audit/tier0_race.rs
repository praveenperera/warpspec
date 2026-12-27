//! Past its head start, tier 0's probe races the CPU's native build: a build that ran for
//! minutes or took gigabytes on a spec the interpreter checks in seconds once held the default
//! check up. Whichever side answers, the verdict, counts and prints are TLC's, and a probe
//! that would print leaves the prints to the compiled check

use serde_json::{Value, json};

use crate::harness::{counts, json, tier0};
use crate::support::{arg, write_spec};

/// A cold default check of `spec` and `cfg`, promoted after one state, with the race on
fn raced(spec: &str, cfg: &str) -> (Option<i32>, Value) {
    raced_with(spec, cfg, &[])
}

/// [`raced`] with the extra environment variables `env`
fn raced_with(spec: &str, cfg: &str, env: &[(&str, &str)]) -> (Option<i32>, Value) {
    let out = tier0(&["check", spec, cfg, "--cpu", "--no-cache", "--json"])
        .env("WARPSPEC_TIER0_MAX_STATES", "1")
        .env("WARPSPEC_TIER0_RACE", "on")
        .envs(env.iter().copied())
        .output()
        .expect("run warpspec");
    (out.status.code(), json(&out))
}

#[test]
fn tier0_answers_the_race_when_the_generator_refuses_the_spec() {
    // the compiler has no operand plan for the Java override of IsInjective
    let dir = tempfile::tempdir().unwrap();
    let (s, c) = write_spec(
        dir.path(),
        "Race",
        "---- MODULE Race ----
EXTENDS Naturals, Functions
VARIABLE x
Init == x = 0
Next == x' = IF x < 5 THEN x + 1 ELSE x
Inv == IsInjective(<<x, x + 1>>)
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let (spec, cfg) = (arg(&s), arg(&c));
    let (code, v) = crate::support::check(&s, &c, "jit", &[]);
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "generation", "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
    let (code, v) = raced(spec, cfg);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (6, 7, 6), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["speculative"], "tier0", "{v}");
    assert_eq!(v["prints"], json!([]), "{v}");
    // with no probe the check's own interpreter answers the same, and says so
    let (code, v) = raced_with(spec, cfg, &[("WARPSPEC_TIER0", "off")]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (6, 7, 6), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert!(v.get("speculative").is_none(), "{v}");
}

/// Startup and Next each print once, across the cold limit. TLC finds 51 distinct
/// states, 52 generated, depth 51
const PRINTS: &str = "---- MODULE RacePrint ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT(\"startup\")
Init == x = 0
Next == \\/ x < 50 /\\ x' = x + 1 /\\ (x = 30 => PrintT(\"thirty\"))
        \\/ x = 50 /\\ UNCHANGED x
====
";

#[test]
fn tier0_reports_a_print_from_the_race_once() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (s, c) = write_spec(dir.path(), "RacePrint", PRINTS, "INIT Init\nNEXT Next\n");
    let (code, v) = raced(arg(&s), arg(&c));
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (51, 52, 51), "{v}");
    assert_eq!(v["prints"], json!(["\"startup\"", "\"thirty\""]), "{v}");
    // the probe refused the startup print and the compiled pipeline declines the print in
    // Next, so the check's own interpreter printed both lines
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert!(v.get("speculative").is_none(), "{v}");
}

/// A 500 by 500 grid either counter steps around: TLC finds 250,000 distinct states,
/// 500,001 generated, depth 999
const GRID: &str = "---- MODULE RaceGrid ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x' = (x + 1) % 500 /\\ UNCHANGED y
        \\/ y' = (y + 1) % 500 /\\ UNCHANGED x
Inv == x < 500 /\\ y < 500
====
";

#[test]
fn either_side_of_the_race_gives_tlcs_counts() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (s, c) = write_spec(
        dir.path(),
        "RaceGrid",
        GRID,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let (code, v) = raced(arg(&s), arg(&c));
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (250_000, 500_001, 999), "{v}");
    // the probe answers if it finishes before the native code is built, else the JIT does
    assert!(
        v["cpu_backend"] == "interp" || v["cpu_backend"] == "jit",
        "{v}"
    );
    // only the probe's answer is the interpreter's here, as nothing declines the spec
    assert_eq!(
        v.get("speculative").and_then(Value::as_str),
        (v["cpu_backend"] == "interp").then_some("tier0"),
        "{v}"
    );
    assert!(v["trace"].is_null(), "{v}");
}
