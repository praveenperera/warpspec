//! A sequence update decodes an arena handle into a packed enum and a packed set

use serde_json::json;

use crate::support::check_all_modes;

#[test]
fn packed_sequence_updates_decode_interned_members() {
    let dir = tempfile::tempdir().unwrap();
    let tla = r"
---- MODULE Unlift ----
EXTENDS Naturals, Sequences
CONSTANTS A, B
VARIABLES q, r, colors, sets
Init == /\ q = << >>
        /\ r = << >>
        /\ colors = <<A, B>>
        /\ sets = <<{A}, {B}>>
Next == /\ Len(q) < 2
        /\ q' = Append(q, [i \in 1..(Len(q) + 1) |-> B])
        /\ r' = Append(r, [i \in 1..(Len(q) + 1) |-> {A,B}])
        /\ colors' = IF Len(q) = 0 THEN colors ELSE [colors EXCEPT ![1] = q[1][1]]
        /\ sets' = IF Len(q) = 0 THEN sets ELSE [sets EXCEPT ![1] = r[1][1]]
TypeOK == /\ q \in Seq(Seq({A,B}))
          /\ r \in Seq(Seq(SUBSET {A,B}))
          /\ colors \in Seq({A,B})
          /\ sets \in Seq(SUBSET {A,B})
Inv == colors[1] = A \/ sets[1] # {A,B}
====
";
    let cfg =
        "CONSTANTS A = A B = B\nINIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    let trace = json!([
        {"colors":"<<A, B>>", "q":"<<>>", "r":"<<>>", "sets":"<<{A}, {B}>>"},
        {"colors":"<<A, B>>", "q":"<<<<B>>>>", "r":"<<<<{A, B}>>>>", "sets":"<<{A}, {B}>>"},
        {"colors":"<<B, B>>", "q":"<<<<B>>, <<B, B>>>>", "r":"<<<<{A, B}>>, <<{A, B}, {A, B}>>>>", "sets":"<<{A, B}, {B}>>"}
    ]);
    check_all_modes(dir.path(), "Unlift", tla, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        if at.contains(" jit ") {
            assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
        }
        let totals = [&v["stopped_bfs"], &v["compiled_bfs"]]
            .into_iter()
            .find(|s| !s.is_null())
            .unwrap_or_else(|| panic!("{at}: {v}"));
        for k in ["generated", "distinct", "depth"] {
            assert_eq!(totals[k], 3, "{at}: {v}");
        }
        let actual: Vec<_> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| &s["tla"])
            .collect();
        assert_eq!(json!(actual), trace, "{at}");
    });
}
