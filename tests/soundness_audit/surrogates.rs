//! A string cut inside a character outside the BMP: TLC keeps the lone UTF-16 surrogates of
//! `Tail("😀")` and `SubSeq("😀", 1, 1)` and compares them as distinct strings (exit 12 on both
//! fixtures), which a Rust string cannot hold, so every backend refuses rather than compare
//! replacement characters

use crate::support::{Tlc, assert_tlc};

#[test]
fn every_backend_refuses_a_lone_surrogate() {
    for module in ["TailSurrogate", "SubSeqSurrEq"] {
        for backend in ["auto", "interp", "jit"] {
            let v = assert_tlc(module, backend, &Tlc::Refused);
            if backend == "interp" {
                let m = v["error"]["message"].as_str().unwrap_or_default();
                assert!(m.contains("lone UTF-16 surrogate"), "{module}: {m}");
            }
        }
    }
}
