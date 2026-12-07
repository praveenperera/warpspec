//! An encoding overflow outside a successor: an invariant, a temporal PROPERTY's atom or a
//! fairness condition's `ENABLED` evaluates an action's successors, which no state holds and
//! TLC never raises an error on. warpspec once widened only an overflow computing a
//! successor, so such a check stopped with exit 76 or 255 where TLC passes (the corpus's
//! SDP_Attack_New_Solution_Spec, whose `WF_v(A)` built a successor past `--int-bits 5`)

use crate::harness::{AUTO_COLD, counts};
use crate::support::{BACKENDS, Verdict, assert_verdict, check, write_spec};

/// A spec whose Next counts `c` to 3 while `B`, an action outside Next, appends a record
/// holding `c + 40`, past the integers a default layout holds, with `spec` its SPECIFICATION
/// and `extra` more definitions
fn spec(spec: &str, extra: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, Sequences\nVARIABLES x, c\nvars == <<x, c>>\nInit == x = <<>> /\\ c = 0\nA == c < 3 /\\ c' = c + 1 /\\ UNCHANGED x\nB == Len(x) < 3 /\\ x' = Append(x, [v |-> c + 40]) /\\ UNCHANGED c\nSpec == {spec}\n{extra}\n====\n"
    )
}

/// TLC 2026.12.01 passes each with 4 distinct and 4 generated states on both CPU backends
/// under exact, `--compact` and `--spill`
#[test]
fn an_overflow_in_enabled_widens_as_one_in_a_successor_does() {
    let cases = [
        // an invariant: once exit 76
        (
            "invariant",
            spec(
                "Init /\\ [][A]_vars /\\ WF_vars(A)",
                "Inv == ENABLED <<B>>_vars",
            ),
            "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        // a temporal PROPERTY's atom: once exit 255, with a hint that TLC raises it too
        (
            "property atom",
            spec(
                "Init /\\ [][A]_vars /\\ WF_vars(A)",
                "Live == []<>(ENABLED <<B>>_vars)",
            ),
            "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
        ),
        // a fairness condition's ENABLED, as SDP's: once exit 255
        (
            "fairness",
            spec(
                "Init /\\ [][A]_vars /\\ WF_vars(A) /\\ WF_vars(B)",
                "Live == <>(c = 3)",
            ),
            "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (what, tla, cfg) in &cases {
        assert_verdict(what, tla, cfg, &[], Verdict::Ok(4, 4));
    }
}

/// Without widening the run stops on the overflow it met, naming where, with no hint that
/// TLC raises it too; tier 0, which has no encoding to outgrow, gives TLC's verdict
#[test]
fn an_unwidened_enabled_overflow_names_its_atom() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = spec(
        "Init /\\ [][A]_vars /\\ WF_vars(A) /\\ WF_vars(B)",
        "Live == <>(c = 3)",
    );
    let (p, c) = write_spec(
        dir.path(),
        "M",
        &tla,
        "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    );
    for b in BACKENDS {
        let (code, v) = check(&p, &c, b, &["--no-auto-widen".to_string()]);
        if b == AUTO_COLD {
            assert_eq!(code, Some(0), "{b}: {v}");
            assert_eq!((counts(&v).0, counts(&v).1), (4, 4), "{b}: {v}");
            assert_eq!(v["cpu_backend"], "interp", "{b}: {v}");
            continue;
        }
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{b}: {v}");
        assert_eq!(v["error"]["cause"]["kind"], "unknown", "{b}: {v}");
        let atom = v["error"]["atom"].as_str().unwrap_or_default();
        assert!(atom.contains("ENABLED"), "{b}: {v}");
        let hint = v["error"]["hint"].as_str().unwrap_or_default();
        assert!(hint.contains("outgrew the state encoding"), "{b}: {v}");

        let (code, v) = check(&p, &c, b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("one widening");
        assert_eq!(steps.len(), 1, "{b}: {v}");
        assert_eq!(steps[0]["cause"]["kind"], "unknown", "{b}: {v}");
        assert_eq!(steps[0]["action"], serde_json::Value::Null, "{b}: {v}");
    }
}
