//! `[D -> R]` with an empty side: no function maps a member of a nonempty domain, `Nat` too,
//! into an empty range, so `[Nat -> {}]` is `{}`, and one function maps the empty domain, so
//! `[{} -> Nat]` is `{<<>>}`. Tier 0 once listed `[Nat -> {}]` and overflowed its stack
//! printing why it could not; the interpreter finds both without listing them (TLC 2026.11.28:
//! exit 12 at x = 1)

use serde_json::json;

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_declined};
use crate::gen_error_class::{check_every_mode, forced_run};
use crate::harness::AUTO_COLD;
use crate::support::{
    BACKENDS, Tlc, Verdict, assert_report, assert_run, check_fixture, check_modes_with_args,
    stop_totals,
};

#[test]
fn a_function_set_with_an_empty_side_is_known_without_listing() {
    let step = [json!({ "x": "0" }), json!({ "x": "1" })];
    let want = Answer::violated("Safe", (2, 2, 2), &step);
    let dir = tempfile::tempdir().unwrap();
    for (name, tla, cfg, why) in [
        (
            "FuncSubset",
            include_str!("../../crates/interp/tests/specs/FuncSubset.tla"),
            include_str!("../../crates/interp/tests/specs/FuncSubset.cfg"),
            Decline::Runner("unsupported builtin in compiled model"),
        ),
        (
            "FuncSubsetMore",
            include_str!("../../crates/interp/tests/specs/FuncSubsetMore.tla"),
            include_str!("../../crates/interp/tests/specs/FuncSubsetMore.cfg"),
            Decline::InfiniteSet,
        ),
    ] {
        check_every_mode(dir.path(), name, tla, cfg, |at, code, v| {
            if forced_run(at) {
                assert_declined(at, code, v, why);
            } else {
                assert_answer(at, code, v, &want);
            }
        });
        let (code, v) = check_fixture(name, "auto");
        assert_answer(name, code, &v, &want);
    }
}

/// TLC lists the set a CHOOSE draws from and stops past `-maxSetSize` (exit 10), before it
/// looks for a member: 2^80 functions are past the default and 2^11 past 1024. A set that
/// prints is evaluated once
#[test]
fn a_choice_from_too_many_functions_stops_as_tlc_does() {
    let spec = |assume: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nASSUME {assume}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\n";
    let huge = spec("(CHOOSE f \\in [1..80 -> BOOLEAN] : FALSE)[1]");
    let first = spec("(CHOOSE f \\in [1..11 -> BOOLEAN] : TRUE)[1] \\in BOOLEAN");
    let prints = spec("(CHOOSE v \\in Print(\"domain\", {1}) : TRUE) = 1");
    for backend in BACKENDS {
        for (tla, flags, limit) in [
            (&huge, &[][..], 1_000_000),
            (&first, &["--max-set-size", "1024"], 1024),
        ] {
            for (at, (code, v)) in check_modes_with_args(tla, cfg, &[], backend, flags) {
                assert_run(&at, code, &v, Verdict::Error(10));
                let message = v["error"]["message"].as_str().unwrap_or_default();
                let want =
                    format!("Attempted to construct a set with too many elements (>{limit}).");
                assert!(message.contains(&want), "{at}: {v}");
            }
        }
        for (at, (code, v)) in check_modes_with_args(&first, cfg, &[], backend, &[]) {
            assert_run(&at, code, &v, Verdict::Ok(1, 2));
        }
        for (at, (code, v)) in check_modes_with_args(&prints, cfg, &[], backend, &[]) {
            assert_run(&at, code, &v, Verdict::Ok(1, 2));
            assert_eq!(v["prints"], json!(["\"domain\"  {1}"]), "{at}: {v}");
        }
    }
}

/// TLC deadlocks at a state whose `b` is empty while `a` is not, the first of 1,024
/// initial states (1,088 generated). The functions from `a` to `b` are as many as 5^5, so a compiled search that cannot list them
/// refuses with no part of an answer
#[test]
fn functions_between_sets_of_the_state_are_listed_or_refused() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nNodes == 1..5\nVARIABLES a, b\nInit == a \\in SUBSET Nodes /\\ b \\in SUBSET Nodes\nNext == \\E f \\in {g \\in [a -> b] : \\A v \\in a : g[v] \\in b} :\n          \\/ (a' = a /\\ b' = {f[v] : v \\in a})\n          \\/ (a' = b /\\ b' = a)\nTypeOK == a \\subseteq Nodes /\\ b \\subseteq Nodes\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let want = Tlc::Deadlock(&[json!({"a": [1], "b": []})]);
    for backend in BACKENDS {
        for (at, (code, v)) in check_modes_with_args(tla, cfg, &[], backend, &[]) {
            if code == Some(1) && backend != AUTO_COLD {
                assert_report(&at, code, v, &Tlc::Unsupported);
                continue;
            }
            let v = assert_report(&at, code, v, &want);
            let totals = stop_totals(&v);
            assert_eq!(totals["distinct"], 1024, "{at}: {v}");
            assert_eq!(totals["generated"], 1088, "{at}: {v}");
        }
    }
}
