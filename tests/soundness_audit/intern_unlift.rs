//! Packed values cross the interned arena boundary in both directions

use serde_json::json;

use crate::support::check_all_modes;

#[test]
fn packed_sequence_updates_decode_interned_members() {
    let tla = include_str!("../../specs/regress/Unlift.tla");
    let cfg = include_str!("../../specs/regress/Unlift.cfg");
    let trace = json!([
        {"colors":"<<A, B>>", "q":"<<>>", "r":"<<>>", "sets":"<<{A}, {B}>>"},
        {"colors":"<<A, B>>", "q":"<<<<B>>>>", "r":"<<<<{A, B}>>>>", "sets":"<<{A}, {B}>>"},
        {"colors":"<<B, B>>", "q":"<<<<B>>, <<B, B>>>>", "r":"<<<<{A, B}>>, <<{A, B}, {A, B}>>>>", "sets":"<<{A, B}, {B}>>"}
    ]);
    check_trace("Unlift", tla, cfg, trace);
}

fn check_trace(name: &str, tla: &str, cfg: &str, trace: serde_json::Value) {
    let dir = tempfile::tempdir().unwrap();
    check_all_modes(dir.path(), name, tla, cfg, |at, code, v| {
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

#[test]
fn interned_sequence_preserves_set_members_across_word_boundaries() {
    let tla = include_str!("../../specs/regress/Lift.tla");
    let trace = json!([
        {"q":"<<>>", "s":"{1, 64, 65}"},
        {"q":"<<<<{1, 64, 65}>>>>", "s":"{65}"},
        {"q":"<<<<{1, 64, 65}>>, <<{65}>>>>", "s":"{65}"}
    ]);
    check_trace(
        "Lift",
        tla,
        include_str!("../../specs/regress/Lift.cfg"),
        trace,
    );
}
