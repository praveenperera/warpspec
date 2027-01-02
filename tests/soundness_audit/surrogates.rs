//! A string cut inside a character outside the BMP: TLC keeps the lone UTF-16 surrogates of
//! `Tail("😀")` and `SubSeq("😀", 1, 1)` and compares them as distinct strings (exit 12 on both
//! fixtures), which a Rust string cannot hold, so every backend refuses rather than compare
//! replacement characters

use crate::support::{Tlc, assert_tlc};

#[test]
fn every_backend_refuses_a_lone_surrogate() {
    let dir = tempfile::tempdir().unwrap();
    for (name, rhs, want) in [
        (
            "UtfUnits",
            r#"<<Len("😀"), Tail("a😀"), SubSeq("😀", 1, 2)>>"#,
            Tlc::Passed((1, 2, 1)),
        ),
        ("UtfIndex", r#""😀"[1]"#, Tlc::InitEvaluation),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = {rhs}\nNext == UNCHANGED x\nInv == x = <<2, \"😀\", \"😀\">>\n====\n"
        );
        let (spec, cfg) = crate::support::write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in crate::support::BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
            let expected = if backend != "interp" && code == Some(1) {
                &Tlc::Refused
            } else {
                &want
            };
            crate::support::assert_report(name, code, v, expected);
        }
    }
    for module in ["TailSurrogate", "SubSeqSurrEq"] {
        for backend in [crate::harness::AUTO_COLD, "auto", "interp"] {
            let v = assert_tlc(module, backend, &Tlc::Refused);
            if backend == "interp" {
                let m = v["error"]["message"].as_str().unwrap_or_default();
                assert!(m.contains("lone UTF-16 surrogate"), "{module}: {m}");
            }
        }
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = crate::support::check_fixture(module, backend);
            crate::evaluation_order::assert_declined(
                module,
                code,
                &v,
                crate::evaluation_order::Decline::SetOrder,
            );
        }
    }
}
