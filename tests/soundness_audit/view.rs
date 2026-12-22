//! A cfg VIEW changes identity, not the variables of a counterexample. The separate
//! TLC display flag must not print a guessed projection or fall back to the raw state

use crate::harness::{AUTO_COLD, counts};
use crate::support::{BACKENDS, check, tlc, write_module};
use serde_json::{Value, json};
use std::path::Path;

fn view(dir: &Path, name: &str, body: &str, cfg: &str, rows: [Value; 2]) {
    write_module(dir, name, body);
    let config = dir.join(format!("{name}.cfg"));
    std::fs::write(
        &config,
        format!("INIT Init\nNEXT Next\nINVARIANT I\nVIEW V\n{cfg}"),
    )
    .unwrap();
    let (code, text) = tlc(dir, AUTO_COLD, &["-view", name]);
    assert_eq!(code, Some(1), "{text}");
    assert!(text.contains("the TLC option -view is not supported"));
    assert!(!text.contains("<Initial predicate>"));
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, report) = check(&dir.join(format!("{name}.tla")), &config, b, &[]);
        assert_eq!(code, Some(12), "{b} {name}: {report}");
        assert_eq!(counts(&report), (2, 2, 2));
        assert_eq!(report["violation"]["property"], "I");
        if b != AUTO_COLD {
            assert_eq!(report["cpu_backend"], b);
        }
        let trace = report["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 2);
        for (row, vars) in trace.iter().zip(&rows) {
            assert_eq!(&row["vars"], vars, "{b} {name}: {report}");
        }
    }
}

/// TLC exits with 12 on all three. Its display order can depend on a helper's source,
/// a tuple's representation, or the order SANY assigned to constants
#[test]
fn a_view_prints_as_tlc_or_stops() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_module(d, "Ops", "Rec(x) == [b |-> x, a |-> 0]");
    view(
        d,
        "ViewExternalRec",
        "EXTENDS Naturals, Ops\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nI == x = 0\nV == Rec(x)",
        "",
        [json!({"x":0}), json!({"x":1})],
    );
    view(
        d,
        "ViewTupleVar",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = <<0>>\nNext == x' = <<1>>\nI == x = <<0>>\nV == x",
        "",
        [json!({"x":[0]}), json!({"x":[1]})],
    );
    view(
        d,
        "ViewOrder",
        "EXTENDS Naturals\nVARIABLE a, b\nCONSTANT C, D, E, F\nInit == a = 0 /\\ b = 0\n\
         Next == a' = 1 /\\ b' = 1\nI == a = 0\nV == <<a, b, C, D, E, F>>",
        "CONSTANTS C = 2 D = 3 E = 4 F = 5\n",
        [json!({"a":0,"b":0}), json!({"a":1,"b":1})],
    );
}
