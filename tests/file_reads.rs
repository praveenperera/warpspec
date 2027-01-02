//! Files the search reads: a path the check knows, in a file that holds the same at every use.
//! TLC computes a constant definition before the ASSUMEs, so it keeps no value read from a file
//! an ASSUME writes, and reads the file at each use. TLC was run on each spec

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{counts, json, run};
use serde_json::Value;

const READ: &str = "S == JsonDeserialize(\"v.json\")\n";
const WRITTEN: &str = "ASSUME JsonSerialize(\"v.json\", <<10>>)\n";

/// Runs the check on `backend` in a directory of its own, where the spec writes its files
fn answer(dir: &Path, defs: &str, checks: &str, backend: &str, flags: &[&str]) -> Value {
    let dir = dir.join(format!("{backend}{}", flags.len()));
    std::fs::create_dir_all(dir.join("runs")).unwrap();
    let file = |name: &str| dir.join(name).to_str().unwrap().to_owned();
    let defs = defs.replace("v.json", &file("v.json"));
    let body = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC, Json\nVARIABLE x\n{defs}\n\
         Init == x = 0\nNext == x' = (x + 1) % 3\n====\n"
    );
    std::fs::write(dir.join("M.tla"), body).unwrap();
    std::fs::write(
        dir.join("M.cfg"),
        format!("INIT Init\nNEXT Next\n{checks}\n"),
    )
    .unwrap();
    let (spec, runs) = (file("M.tla"), file("runs"));
    let args = ["check", &spec, "--cpu", "--json", "--cpu-backend", backend];
    let spill = flags.contains(&"--spill").then_some(runs.as_str());
    let args: Vec<_> = (args.iter().copied())
        .chain(flags.iter().copied())
        .chain(spill)
        .collect();
    json(&run(&args))
}

/// Checks that every engine and storage gives TLC's exit code, totals and trace length
fn check(defs: &str, checks: &str, code: i64, totals: (u64, u64, u64), trace: usize) {
    let tmp = tempfile::tempdir().unwrap();
    let compact = ["--compact", "65536", "--spill"];
    for (backend, flags) in [
        ("interp", &[][..]),
        ("auto", &[]),
        ("jit", &[]),
        (
            "jit",
            if checks.contains("VIEW") {
                &[]
            } else {
                &compact
            },
        ),
    ] {
        let v = answer(tmp.path(), defs, checks, backend, flags);
        let at = format!("{defs} {backend} {flags:?}: {v}");
        assert_eq!(v["exit_code"], code, "{at}");
        assert_eq!(counts(&v), totals, "{at}");
        let states = v["trace"].as_array().map_or(0, Vec::len);
        assert_eq!(states, trace, "{at}");
    }
}

#[test]
fn a_file_an_assume_wrote_is_read_wherever_its_reader_stands() {
    let defs = format!("{READ}{WRITTEN}");
    for (more, checks) in [
        ("Inv == x + S[1] < 12", "INVARIANT Inv"),
        // the value is asked for only after other states passed
        ("Inv == x < 2 \\/ S[1] = 11", "INVARIANT Inv"),
        // the file is read in place, where startup has no definition to keep
        (
            "Inv == x + JsonDeserialize(\"v.json\")[1] < 12",
            "INVARIANT Inv",
        ),
        (
            "W(k) == JsonDeserialize(\"v.json\")[1] + k\nInv == W(x) < 12",
            "INVARIANT Inv",
        ),
        (
            "F == \"v.json\"\nInv == <<[a |-> JsonDeserialize(F)]>> # <<[a |-> <<x + 8>>]>>",
            "INVARIANT Inv",
        ),
        ("Inv == x < 2\nV == x + S[1]", "INVARIANT Inv\nVIEW V"),
    ] {
        check(&format!("{defs}{more}"), checks, 12, (3, 3, 3), 3);
    }
}

#[test]
fn a_constraint_and_a_property_read_the_file() {
    let defs = format!("{READ}{WRITTEN}");
    for (more, checks, code, totals) in [
        (
            "Act == x' # S[1] - 8",
            "ACTION_CONSTRAINT Act",
            0,
            (2, 3, 2),
        ),
        ("Con == x < S[1] - 9", "CONSTRAINT Con", 0, (1, 2, 1)),
        ("Lv == <>(x = S[1] - 8)", "PROPERTY Lv", 13, (3, 4, 3)),
    ] {
        check(&format!("{defs}{more}"), checks, code, totals, 0);
    }
}

/// TLC reads a missing file at each use too, and fails at the first
#[test]
fn a_missing_file_fails_where_it_is_read() {
    for (more, checks, code, totals, trace) in [
        (
            "Inv == x < 2 \\/ S[1] = 3",
            "INVARIANT Inv",
            76,
            (3, 3, 3),
            3,
        ),
        (
            "Inv == x < 1 \\/ S[1] = 3",
            "INVARIANT Inv",
            76,
            (2, 2, 2),
            2,
        ),
    ] {
        check(&format!("{READ}{more}"), checks, code, totals, trace);
    }
}

/// An invariant that writes the file decides what the next read gives, so no value is kept
#[test]
fn a_file_the_search_writes_is_not_kept() {
    let defs = format!("{READ}{WRITTEN}Inv == JsonSerialize(\"v.json\", <<x>>) /\\ S[1] < 2");
    let tmp = tempfile::tempdir().unwrap();
    let v = answer(tmp.path(), &defs, "INVARIANT Inv", "jit", &[]);
    assert_eq!(v["exit_code"], 1, "{v}");
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
}
