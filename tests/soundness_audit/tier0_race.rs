//! Past its cold limits, tier 0 races the CPU's generation: a generator that ran for minutes
//! or took gigabytes on a spec the interpreter checks in seconds once held the default check
//! up. Whichever side answers, the verdict, counts and prints are TLC's

use serde_json::{Value, json};

use crate::harness::{counts, json, tier0};
use crate::support::{arg, write_spec};

/// A cold default check of `spec` and `cfg`, promoted after one state, with the race on
fn raced(spec: &str, cfg: &str) -> (Option<i32>, Value) {
    let out = tier0(&["check", spec, cfg, "--cpu", "--no-cache", "--json"])
        .env("WARPSPEC_TIER0_MAX_STATES", "1")
        .env("WARPSPEC_TIER0_RACE", "on")
        .output()
        .expect("run warpspec");
    (out.status.code(), json(&out))
}

#[test]
fn tier0_answers_the_race_when_the_generator_refuses_the_spec() {
    // Seq(Int) and Nat, which the generator refuses: TLC finds 6 distinct states, 7
    // generated, depth 6, and tier 0 answers from the race rather than as a fallback
    let (code, v) = raced(
        "tests/specs/tier0/Unbounded.tla",
        "tests/specs/tier0/Unbounded.cfg",
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (6, 7, 6), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["tier0"]["outcome"], "checked", "{v}");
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
    // tier 0 answers as a cold check does, or hands the spec on once the generation is ready
    let answered = (v["tier0"]["outcome"].clone(), v["cpu_backend"].clone());
    assert!(
        answered == (json!("checked"), json!("interp"))
            || answered == (json!("promoted"), json!("jit")),
        "{v}"
    );
}
