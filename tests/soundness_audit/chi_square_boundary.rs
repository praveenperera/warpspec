//! Statistics' ChiSquare rejects as Apache Commons Math's `ChiSquareTest` decides, whose
//! log-gamma and FastMath round otherwise than warpspec's computation of the p-value. Away
//! from the significance both give TLC's answer; at it, as on `<<1, 1>>` against `<<0, 2>>`
//! (p-value 0.1572992070502849), every engine refuses the spec rather than decide it either
//! way

use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

/// TLC with CommunityModules (`-workers 1`) on a constant invariant of the
/// test at `alpha`, negated or not: TRUE passes (exit 0), FALSE is refused as an invariant
/// that is constantly FALSE (exit 151). At the boundary TLC holds the test TRUE (exit 0, and
/// 151 negated), where warpspec refuses (exit 1)
const CASES: &[(&str, &str, i32)] = &[
    ("", "0.15", 0),
    ("", "0.16", 151),
    ("~", "0.15", 151),
    ("~", "0.16", 0),
    ("", "0.1572992070502849", 1),
    ("~", "0.1572992070502849", 1),
];

#[test]
fn a_p_value_at_the_significance_is_refused_on_every_engine() {
    for &(neg, alpha, want) in CASES {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, Statistics\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {neg}ChiSquare(<<1, 1>>, <<0, 2>>, \"{alpha}\")\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        for backend in BACKENDS {
            let dir = tempfile::tempdir().expect("temp dir");
            let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
            let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
            let at = format!("{neg}ChiSquare at {alpha} on {backend}");
            assert_eq!(code, Some(want), "{at}: {v}");
            match want {
                0 => assert_eq!(v["stats"]["distinct"], 1, "{at}: {v}"),
                151 => assert_eq!(v["error"]["kind"], "config", "{at}: {v}"),
                _ => {
                    let message = v["error"]["message"].as_str().unwrap_or("");
                    assert!(
                        message.contains("lies within the rounding error of the significance"),
                        "{at}: {v}"
                    );
                }
            }
        }
    }
}
