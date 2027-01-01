//! Init branches before the last assignment, then tests remaining predicates as Booleans

#[path = "support/harness.rs"]
mod harness;
use harness::{AUTO_COLD, json, run};
use serde_json::json;

const DISJUNCTION_FIRST: &str = r"(TLCSet(1, 3) \/ TLCSet(1, 4)) /\ x = 0";
const ASSIGNMENT_FIRST: &str = r"x = 0 /\ (TLCSet(1, 3) \/ TLCSet(1, 4))";
const ORDERS: [(&str, u64, i64); 2] = [(DISJUNCTION_FIRST, 2, 4), (ASSIGNMENT_FIRST, 1, 3)];

#[test]
fn register_writes_follow_the_order_of_initial_emissions() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("DuplicateInit.tla");
    std::fs::write(spec.with_extension("cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for (init, emitted, last) in ORDERS {
        std::fs::write(
            &spec,
            format!(
                r"---- MODULE DuplicateInit ----
EXTENDS TLC
VARIABLE x
Init == {init}
Next == PrintT(TLCGet(1)) /\ UNCHANGED x
====
"
            ),
        )
        .unwrap();
        for backend in [AUTO_COLD, "interp"] {
            let out = run(&[
                "check",
                spec.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let report = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {report}");
            assert_eq!(report["result"], "ok");
            assert_eq!(report["stats"]["init_generated"], emitted);
            assert_eq!(report["stats"]["init"], 1);
            assert_eq!(report["stats"]["generated"], emitted + 1);
            assert_eq!(report["stats"]["distinct"], 1);
            assert_eq!(report["stats"]["depth"], 1);
            assert_eq!(report["prints"], json!([last.to_string()]));
            assert!(report["trace"].is_null());
        }
    }
}
