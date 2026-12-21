//! TLC's simulator checks each successor as Next generates it and stops at the first that
//! fails, so effects Next runs building a later successor never happen. warpspec's walk ran
//! the whole expansion first and printed a later successor's effects before it reported the
//! failure; it now halts the runtime's effects at the first failed check

use crate::support::{BACKENDS, tlc, write_spec};

/// TLC (2026.11.28) `-simulate num=1 -depth 2 -seed 1` exits 12 on Inv at x = 1 with 2
/// states generated, and never prints LATER-NEXT, whatever the seed: Next generates x = 1
/// first
const SPEC: &str = "---- MODULE SimEffectOne ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\\ x' \\in 1..2
        /\\ IF x' = 2 THEN PrintT(\"LATER-NEXT\") ELSE TRUE
Inv == x # 1
====
";

#[test]
fn a_failed_check_stops_the_expansion_s_effects() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "SimEffectOne",
        SPEC,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in ["interp"].into_iter().chain(BACKENDS) {
        let (code, text) = tlc(d, b, &["-simulate", "num=1", "-depth", "2", "SimEffectOne"]);
        if matches!(b, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{b}: {text}");
            assert!(
                text.contains("requires the interpreter") && !text.contains("LATER-NEXT"),
                "{text}"
            );
            continue;
        }
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("Invariant Inv is violated")
                && text.contains("The number of states generated: 2")
                && !text.contains("LATER-NEXT"),
            "{b}: {text}"
        );
    }
}
