//! TLC checks a `_POSSIBLE` predicate at each initial state before its search starts, so an
//! error there leaves `-dump`'s file with no state. warpspec's labeled search wrote the whole
//! graph to the dump before the generator replayed the predicate's checks; the dump is now
//! staged and written to its path only once those checks settle
//!
//! The check runs its `_POSSIBLE` predicates on the machine that ran startup and searched, so
//! their counts, prints and verdict land where TLC's do around the POSTCONDITIONs and the
//! ALIAS. A compiled backend that cannot reproduce them stops with no verdict

use serde_json::{Value, json};

use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, check, tlc, write_spec};

/// TLC (2026.11.28) `-dump result` exits 75 on P's Assert at x = 0 and leaves a 0-byte
/// result.dump; `-dump dot result` leaves only the graph's frame
const SPEC: &str = "---- MODULE PossibleDumpInit ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x+1) % 3
P == IF x = 0 THEN Assert(FALSE, \"POSSIBLE-INIT\") ELSE TRUE
====
";

#[test]
fn an_init_possible_error_dumps_no_state() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "PossibleDumpInit",
        SPEC,
        "INIT Init\nNEXT Next\n_POSSIBLE P\n",
    );
    // `warpspec tlc` picks its own backend, so the default check alone runs it
    let b = AUTO_COLD;
    let plain = d.join(format!("plain-{b}"));
    let (code, text) = tlc(
        d,
        b,
        &["-dump", plain.to_str().expect("a path"), "PossibleDumpInit"],
    );
    assert_eq!(code, Some(75), "{b}: {text}");
    assert!(text.contains("Assert evaluated to FALSE"), "{b}: {text}");
    let dump = std::fs::read(plain.with_extension("dump")).expect("the dump file");
    assert!(dump.is_empty(), "{b}: {}", String::from_utf8_lossy(&dump));

    let dot = d.join(format!("graph-{b}"));
    let (code, text) = tlc(
        d,
        b,
        &[
            "-dump",
            "dot",
            dot.to_str().expect("a path"),
            "PossibleDumpInit",
        ],
    );
    assert_eq!(code, Some(75), "{b}: {text}");
    let graph = std::fs::read_to_string(dot.with_extension("dot")).expect("the DOT file");
    assert!(
        graph.starts_with("strict digraph DiskGraph {")
            && !graph.contains("x = ")
            && !graph.contains("->"),
        "{b}: {graph}"
    );
}

/// A compiled backend that declines the spec stops with exit 1 and no verdict, keeping only
/// what startup printed
fn declined(code: Option<i32>, v: &Value, startup: &Value) -> bool {
    code == Some(1) && v["result"] == "stopped" && v["prints"] == *startup
}

/// TLC (2026.11.28, 1 worker, `-fp 0`) exits 75 on P's Assert at the initial state, before
/// any state is distinct, with no print
#[test]
fn an_init_possible_error_stops_the_check() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "PossibleDumpInit",
        SPEC,
        "INIT Init\nNEXT Next\n_POSSIBLE P\n",
    );
    for b in BACKENDS.iter().copied().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, b, &[]);
        if b != AUTO_COLD && b != "interp" && declined(code, &v, &json!([])) {
            continue;
        }
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["result"], "error", "{b}: {v}");
        assert_eq!(v["prints"], json!([]), "{b}: {v}");
    }
}

/// TLC (2026.11.28, 1 worker, `-fp 0`) searches the 3 states of `x' = (x+1) % 3`, prints the
/// record of witness counts `[P |-> 1, Q |-> 0]` once its search is done, and exits 10 on Q,
/// the predicate no state met
#[test]
fn an_unwitnessed_possible_is_tlcs_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "PossibleCounts",
        "---- MODULE PossibleCounts ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x+1) % 3\nP == x = 2\nQ == x = 7\n====\n",
        "INIT Init\nNEXT Next\n_POSSIBLE P\n_POSSIBLE Q\n",
    );
    for b in BACKENDS.iter().copied().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, b, &[]);
        if b != AUTO_COLD && b != "interp" && declined(code, &v, &json!([])) {
            continue;
        }
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(
            v["violation"],
            json!({"kind": "possible", "property": "Q"}),
            "{b}: {v}"
        );
        assert_eq!(v["prints"], json!(["[P |-> 1, Q |-> 0]"]), "{b}: {v}");
        let outcomes: Vec<_> = v["postcondition"]["checked"]
            .as_array()
            .expect("the checks")
            .iter()
            .map(|c| (c["name"].clone(), c["kind"].clone(), c["outcome"].clone()))
            .collect();
        assert_eq!(
            outcomes,
            [
                (json!("P"), json!("possible"), json!("true")),
                (json!("Q"), json!("possible"), json!("false")),
            ],
            "{b}: {v}"
        );
    }
}

/// TLC (2026.11.28, 1 worker, `-fp 0`) evaluates the POSTCONDITION once at startup as a
/// constant ("post"), tracks P on each of the 3 states, stops on Inv at `x = 2` (exit 12),
/// then evaluates the ALIAS on the printed trace and again for its trace explorer, and never
/// reaches the POSTCONDITION it refuses as a constant
#[test]
fn possible_prints_land_between_startup_and_the_alias() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "PossibleAlias",
        "---- MODULE PossibleAlias ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x+1) % 3\nP == PrintT(<<\"p\", x>>) /\\ x = 2\nPost == PrintT(\"post\")\n\
         Alias == [x |-> x, y |-> PrintT(<<\"alias\", x>>)]\nInv == x < 2\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE P\nPOSTCONDITION Post\nALIAS Alias\n",
    );
    let alias = (0..3).map(|x| format!("<<\"alias\", {x}>>"));
    let want: Vec<String> = ["\"post\"".to_owned()]
        .into_iter()
        .chain((0..3).map(|x| format!("<<\"p\", {x}>>")))
        .chain(alias.clone())
        .chain(alias)
        .collect();
    for b in BACKENDS.iter().copied().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, b, &[]);
        if b != AUTO_COLD && b != "interp" && declined(code, &v, &json!(["\"post\""])) {
            continue;
        }
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"], json!({"property": "Inv"}), "{b}: {v}");
        assert_eq!(v["prints"], json!(want), "{b}: {v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(3), "{b}: {v}");
    }
}

/// TLC (2026.11.28, 1 worker, `-fp 0`) evaluates the predicate again as it expands the state a
/// liveness check raised on a second time, which only adds to the predicate's count. It exits
/// 14 on the Assert and 255 on the division, at the third state and after the trace to the
/// second. Where the spec writes a register itself, warpspec cannot tell the count from it
#[test]
fn a_liveness_error_beside_a_possible_is_tlcs() {
    let text = "---- MODULE PossibleRaise ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n\
                Next == x < 3 /\\ x' = x + 1\nSeen == x = 2\nStep == x = 1 /\\ x' = 2\n\
                Asserts == <>(Assert(x # 2, \"bad\"))\nDivides == <>(1 \\div (x - 2) = 7)\n\
                Writes == TLCSet(1, x)\n====\n";
    let (asserts, divides) = (
        Some((14, "liveness_assert")),
        Some((255, "liveness_evaluation")),
    );
    for (names, want) in [
        ("_POSSIBLE Seen\nPROPERTY Asserts", asserts),
        ("_POSSIBLE Step\nPROPERTY Asserts", asserts),
        ("_POSSIBLE Seen\n_POSSIBLE Step\nPROPERTY Divides", divides),
        ("_POSSIBLE Seen\nCONSTRAINT Writes\nPROPERTY Asserts", None),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = write_spec(
            dir.path(),
            "PossibleRaise",
            text,
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{names}\n"),
        );
        for b in BACKENDS.iter().copied().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, b, &[]);
            let Some((exit, kind)) = want else {
                assert!(declined(code, &v, &json!([])), "{names} {b}: {v}");
                continue;
            };
            if b != AUTO_COLD && b != "interp" && declined(code, &v, &json!([])) {
                continue;
            }
            assert_eq!(code, Some(exit), "{names} {b}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{names} {b}: {v}");
            let totals = ["generated", "distinct", "depth"].map(|n| v["stopped_bfs"][n].as_u64());
            assert_eq!(totals, [Some(3); 3], "{names} {b}: {v}");
            let trace = v["trace"].as_array().expect("the trace").iter();
            let xs: Vec<_> = trace.map(|s| s["vars"]["x"].clone()).collect();
            assert_eq!(xs, [0, 1], "{names} {b}: {v}");
            assert_eq!(v["prints"], json!([]), "{names} {b}: {v}");
        }
    }
}
