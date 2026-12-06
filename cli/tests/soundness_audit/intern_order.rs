//! TLC orders strings, model values and record fields by when it interned each name
//! (`UniqueString.compareTo`): the cfg's model values in their cfg order, then the spec's
//! names as they appear, not by their text. That order decides which member of a SYMMETRY
//! orbit TLC keeps, the state a search meets first, `CHOOSE`, and how TLC prints sets and
//! records in a trace, `ToString` and `ToJson`. Each case holds TLC 2026.11.28's answer
//! (`-workers 1`) on both CPU backends under exact, `--compact` and `--spill` storage

use serde_json::Value;

use crate::harness::counts;
use crate::support::check_all_modes;

/// The cfg lists `zb, ya, xc`, an order neither their text nor the spec's `{xc, zb, ya}`
/// follows
const SYM: &str = "---- MODULE SymCfgOrder ----
EXTENDS TLC
CONSTANTS zb, ya, xc, None
Procs == {xc, zb, ya}
VARIABLE x
Init == x = None
Next == x = None /\\ \\E p \\in Procs : x' = p
Perms == Permutations(Procs)
NotYa == x # ya
NotXc == x # xc
NotZb == x # zb
====
";

fn sym_cfg(inv: &str) -> String {
    format!(
        "CONSTANTS zb = zb ya = ya xc = xc None = None\nINIT Init\nNEXT Next\nINVARIANT {inv}\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n"
    )
}

/// The values variable `var` takes along the trace, as TLC prints them
fn trace_of(v: &Value, var: &str) -> Vec<String> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| {
            s["tla"][var]
                .as_str()
                .unwrap_or_else(|| panic!("{var} in {s}"))
                .to_string()
        })
        .collect()
}

/// TLC ranges over `Procs` in the cfg's order, so `x = zb` is the orbit's member it keeps:
/// NotYa and NotXc hold (2 distinct of 4 generated states, depth 2), and NotZb fails on
/// `<<None, zb>>` (2 generated). Ordered by text, `x = xc` came first and NotXc failed
#[test]
fn symmetry_keeps_the_orbit_member_the_cfg_order_reaches_first() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for inv in ["NotYa", "NotXc"] {
        check_all_modes(
            dir.path(),
            "SymCfgOrder",
            SYM,
            &sym_cfg(inv),
            |at, code, v| {
                assert_eq!(code, Some(0), "{inv} {at}: {v}");
                assert_eq!(counts(v), (2, 4, 2), "{inv} {at}: {v}");
            },
        );
    }
    check_all_modes(
        dir.path(),
        "SymCfgOrder",
        SYM,
        &sym_cfg("NotZb"),
        |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "NotZb", "{at}: {v}");
            assert_eq!(trace_of(v, "x"), ["None", "zb"], "{at}: {v}");
        },
    );
}

/// A record's fields, a set's strings and `CHOOSE` all follow when TLC interned each name:
/// `zed` before `abc` and `"zz1"` before `"aa1"`, as the spec first writes them. Each ASSUME
/// holds in TLC (`ToString` and `ToJson` of a constant definition, which TLC normalizes, and
/// `SetToSeq`), and Inv fails on the second state, which TLC prints as
/// `r = [zed |-> 2, abc |-> 0]`, `s = {"zz1", "aa1"}` and `m = zb` (3 states generated)
const NAMES: &str = "---- MODULE NameOrder ----
EXTENDS TLC, Json, SequencesExt
CONSTANTS zb, ya
VARIABLES r, s, m
R == [zed |-> 1, abc |-> 2]
ASSUME ToString(R) = \"[zed |-> 1, abc |-> 2]\"
ASSUME ToJson(R) = \"{\\\"zed\\\":1,\\\"abc\\\":2}\"
ASSUME ToJson({\"zz1\", \"aa1\"}) = \"[\\\"zz1\\\",\\\"aa1\\\"]\"
ASSUME (CHOOSE p \\in {\"aa1\", \"zz1\"} : TRUE) = \"zz1\"
ASSUME (CHOOSE p \\in {ya, zb} : TRUE) = zb
ASSUME SetToSeq({\"aa1\", \"zz1\"}) = <<\"zz1\", \"aa1\">>
Init == r = [zed |-> 0, abc |-> 0] /\\ s = {\"aa1\"} /\\ m = ya
Next == /\\ r.zed = 0
        /\\ \\E z \\in {0, 1}, a \\in {0, 1} : r' = [abc |-> a, zed |-> z + 1]
        /\\ s' = s \\cup {\"zz1\"}
        /\\ m' = CHOOSE p \\in {ya, zb} : TRUE
Inv == r.zed < 2
====
";

#[test]
fn strings_fields_and_choose_follow_tlcs_intern_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg =
        "CONSTANTS zb = zb ya = ya\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), "NameOrder", NAMES, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        assert_eq!(
            trace_of(v, "r"),
            ["[zed |-> 0, abc |-> 0]", "[zed |-> 2, abc |-> 0]"],
            "{at}: {v}"
        );
        assert_eq!(
            trace_of(v, "s"),
            ["{\"aa1\"}", "{\"zz1\", \"aa1\"}"],
            "{at}: {v}"
        );
        assert_eq!(trace_of(v, "m"), ["ya", "zb"], "{at}: {v}");
    });
}

/// TLC lists `[zed : {1, 2}, abc : {1, 2}]` comparing `zed` first, as it interned it first,
/// so the second record it ranges over is `[zed |-> 1, abc |-> 2]` and NoAbc2 is the
/// invariant it names (3 states generated); comparing `abc` first reaches `zed |-> 2` and
/// names NoZed2
#[test]
fn record_fields_decide_which_invariant_breaks_first() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE RecFieldOrder ----
VARIABLES x, y
Init == x = 0 /\\ y = [zed |-> 1, abc |-> 1]
Next == x = 0 /\\ x' = 1 /\\ \\E r \\in [zed : {1, 2}, abc : {1, 2}] : y' = r
NoAbc2 == y.abc # 2
NoZed2 == y.zed # 2
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT NoZed2 NoAbc2\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), "RecFieldOrder", tla, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "NoAbc2", "{at}: {v}");
        assert_eq!(
            trace_of(v, "y"),
            ["[zed |-> 1, abc |-> 1]", "[zed |-> 1, abc |-> 2]"],
            "{at}: {v}"
        );
    });
}
