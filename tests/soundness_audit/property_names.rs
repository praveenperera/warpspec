//! The name a violated `[]P` PROPERTY reports: TLC checks each boxed state predicate as an
//! invariant named after the definition written directly inside the property where `[]P` is
//! that definition's whole body, a LET definition's included, and after the PROPERTY itself
//! otherwise

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// `Inner` and `Mid` define boxed state predicates the PROPERTY reaches, x = 0 fails at the
/// second state
const DEFS: &str = r"Inner == [](x = 0)
Mid == (x < 5) /\ Inner";

/// Each PROPERTY body and the name TLC 2.19 reports for it (exit 12, 2 generated, 2
/// distinct, trace x = 0 -> 1)
const CASES: [(&str, &str); 5] = [
    (r"(x = 0) /\ Inner", "Inner"),
    ("Inner", "Inner"),
    (r"[](x < 5) /\ Inner", "Inner"),
    (r"(x = 0) /\ Mid", "Inner"),
    (r"LET L == [](x = 0) IN (x < 5) /\ L", "L"),
];

#[test]
fn a_nested_boxed_state_predicate_is_named_as_tlc_names_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (i, (prop, want)) in CASES.iter().enumerate() {
        let name = format!("PropName{i}");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1\n{DEFS}\nProp == {prop}\n====\n"
        );
        let (p, f) = write_spec(
            dir.path(),
            &name,
            &tla,
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        );
        for b in BACKENDS {
            let out = run(&[
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("Prop == {prop} on {b}: {v}");
            assert_eq!(out.status.code(), Some(12), "{at}");
            assert_eq!(v["violation"]["property"], *want, "{at}");
            let s = crate::support::stop_totals(&v);
            assert_eq!(s["generated"], 2, "{at}");
            assert_eq!(s["distinct"], 2, "{at}");
            let xs: Vec<_> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {at}"))
                .iter()
                .map(|s| s["vars"]["x"].clone())
                .collect();
            assert_eq!(xs, [0, 1], "{at}");
        }
    }
}
