//! Interval-initialized set variables mutated in Next (`forks = 1..N`, `forks' = forks \ {p}`)
//! and guards that stage an encoding/representation overflow before folding to `FALSE` or
//! before a later guard.
//!
//! 1. `stored_set_rep` once classified `Sym::Interval(..)` as `VarSetRep::ConstLazy` instead of
//!    `VarSetRep::Interval`, and `cfg_set_rep` returned `None` for `VarSetRep::EnumOrInterval`,
//!    collapsing `forks` to `TaggedSet::Unknown`.
//! 2. `Kind::Overflow(Why::Value)` checks in guards (such as `mem_tagged` on `TaggedSet::Unknown`)
//!    were not recorded in `Cx::err_at`, so `guard()` silently dropped dead branches and later
//!    disjuncts/guards could hide the stop, turning a violated invariant into a false pass or
//!    false deadlock.

use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

const INTERVAL_SET: &str = "\
---- MODULE IntervalSet ----
EXTENDS Naturals
VARIABLE f
TypeOK == f \\in SUBSET (1..3)
Init == f = 1..3
Take(i) == i \\in f /\\ f' = f \\ {i}
Put(i) == i \\notin f /\\ f' = f \\cup {i}
Next == \\E i \\in 1..3 : Take(i) \\/ Put(i)
NoDeadlock == ENABLED Next
====
";

const INTERVAL_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK NoDeadlock\n";

const NESTED_INTERVAL: &str = "\
---- MODULE NestedInterval ----
EXTENDS Naturals
VARIABLE f
TypeOK == f \\in [1..2 -> SUBSET (1..2)]
Init == f = [i \\in 1..2 |-> 1..2]
Next == \\E i \\in 1..2 : \\E x \\in 1..2 :
  \\/ (x \\in f[i] /\\ f' = [f EXCEPT ![i] = f[i] \\ {x}])
  \\/ (x \\notin f[i] /\\ f' = [f EXCEPT ![i] = f[i] \\cup {x}])
NoDeadlock == ENABLED Next
====
";

const UNKNOWN_GUARD: &str = "\
---- MODULE UnknownGuard ----
EXTENDS Naturals
VARIABLE f, y
TypeOK == f \\in SUBSET ({1} \\X {2}) /\\ y \\in {0, 1}
Inv == f # {}
Init == f = ({1} \\X {2}) /\\ y = 0
Next == <<1, 2>> \\in f /\\ f' = {} /\\ y' = y
NextOr == (<<1, 2>> \\in f \\/ y = 1) /\\ f' = {} /\\ y' = y
NoDeadlock == ENABLED Next
====
";

// TLC 2.19: 8 distinct, 25 generated, depth 4, exit 0
#[test]
fn interval_initialized_set_mutated_in_next_matches_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, c) = write_spec(dir.path(), "IntervalSet", INTERVAL_SET, INTERVAL_CFG);
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 8, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 25, "{backend}: {v}");
        assert_eq!(v["stats"]["depth"], 4, "{backend}: {v}");
    }
    let spill_dir = dir.path().join("spill");
    let (code, v) = check(
        &p,
        &c,
        "jit",
        &[
            "--no-cache".into(),
            "--compact".into(),
            "64".into(),
            "--spill".into(),
            spill_dir.display().to_string(),
            "--spill-ram".into(),
            "0".into(),
        ],
    );
    assert_eq!(code, Some(0), "jit compact+spill: {v}");
    assert_eq!(v["stats"]["distinct"], 8, "jit compact+spill: {v}");
    assert_eq!(v["stats"]["generated"], 25, "jit compact+spill: {v}");
}

// TLC 2.19: 16 distinct, 65 generated, depth 5, exit 0
#[test]
fn nested_interval_initialized_set_mutated_in_next_matches_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, c) = write_spec(dir.path(), "NestedInterval", NESTED_INTERVAL, INTERVAL_CFG);
    for backend in ["interp", AUTO_COLD, "jit", "rustc"] {
        let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 16, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 65, "{backend}: {v}");
        assert_eq!(v["stats"]["depth"], 5, "{backend}: {v}");
    }
}

// TLC 2.19: Inv violated at depth 2 (exit 12) for Next and NextOr; NoDeadlock violated at depth 2
// (exit 12) for UnknownGuardEnabled. Compiled backends that cannot track the set representation
// must stop with exit 1 (encoding_overflow), never drop the branch into a false pass or wrong
// state-1 violation.
#[test]
fn unknown_set_rep_in_guard_never_drops_branch_into_false_verdict() {
    let cases = [
        (
            "direct_guard",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n",
            "Inv",
        ),
        (
            "disjunct_guard",
            "INIT Init\nNEXT NextOr\nINVARIANT TypeOK Inv\n",
            "Inv",
        ),
        (
            "enabled_guard",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK NoDeadlock\n",
            "NoDeadlock",
        ),
    ];
    for (name, cfg, inv) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let (p, c) = write_spec(dir.path(), "UnknownGuard", UNKNOWN_GUARD, cfg);
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            assert_eq!(code, Some(12), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "violation", "{name} on {backend}: {v}");
            assert_eq!(v["violation"]["property"], inv, "{name} on {backend}: {v}");
            assert_eq!(
                v["trace"].as_array().map(|a| a.len()),
                Some(2),
                "{name} on {backend}: {v}"
            );
        }
        for backend in ["jit", "rustc"] {
            let (code, v) = check(&p, &c, backend, &["--no-cache".into()]);
            assert_eq!(code, Some(1), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "encoding_overflow",
                "{name} on {backend}: {v}"
            );
        }
    }
}
