//! What TLC computes once and what anew: a definition the cfg substitutes for a constant
//! (`C <- G`) is computed at startup, where TLC refuses the cfg if that fails or reads the
//! state, and then anew at each use of `C`, and a definition of a module an INSTANCE
//! instantiates with parameters anew at each use. A filter one use lists, as fingerprinting a
//! state holding it does, is so not the filter another use tests, and a member TLC cannot
//! compare against the unlisted filter stops TLC. Tier 0 once shared one value between the
//! uses and passed; it now gives each use its own, which it never takes for listed: a use
//! that is the filter itself it tests unlisted, as TLC does, member against the set and then
//! the predicate

use crate::evaluation_order::{Answer, assert_answer};
use crate::harness::run;
use crate::support::{BACKENDS, Verdict, arg, assert_verdict, check_modes, write_spec};

/// `G`, a filter TLC lists only when it must, over pairs of integers
const G: &str = "G == {p \\in (1..2) \\X (1..2) : p[1] = 2}";

/// The step from `y = 0` to `y = 1` holding `x`, with `Inv` testing `<<1, "a">>` against `s`
fn steps(s: &str) -> String {
    format!(
        "Init == x = {s} /\\ y = 0\nNext == y < 1 /\\ y' = y + 1 /\\ x' = x\nInv == y = 1 => <<1, \"a\">> \\notin {s}"
    )
}

/// The exit code of `--cpu-backend interp` on module `M`, `tla` and `cfg` beside `others`
fn interp(tla: &str, cfg: &str, others: &[(&str, &str)]) -> Option<i32> {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, text) in others {
        std::fs::write(dir.path().join(format!("{name}.tla")), text).expect("write a module");
    }
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        "interp",
        "--no-cache",
        "--json",
    ]);
    out.status.code()
}

/// TLC 2026.11.28 (`-workers 1`): `x` holds a use of `C` (or of `G` from `MG`), listed as the
/// initial state is fingerprinted, and `Inv` tests the member against a use of its own, which
/// TLC holds unlisted and stops on: exit 76 on the second state, 2 distinct of 2 generated.
/// `--cpu-backend interp` stops as TLC does on both, whose uses are the filter itself. The
/// compiled searches also test the unlisted filter at each use
#[test]
fn a_use_tlc_computes_anew_is_tested_unlisted() {
    let subst = format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nCONSTANT C\n{G}\n{}\n====\n",
        steps("C")
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT C <- G\nCHECK_DEADLOCK FALSE\n";
    let trace = ["0", "1"].map(|y| serde_json::json!({"x": "{<<2, 1>>, <<2, 2>>}", "y":y}));
    let answer = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
    let check = |tla: &str, cfg: &str, others: &[(&str, &str)]| {
        for backend in BACKENDS {
            for (at, (code, v)) in check_modes(tla, cfg, others, backend) {
                assert_answer(&at, code, &v, &answer);
            }
        }
    };
    check(&subst, cfg, &[]);
    assert_eq!(
        interp(&subst, cfg, &[]),
        Some(76),
        "SubstFreshInv2 on interp"
    );

    let mg = format!("---- MODULE MG ----\nEXTENDS Naturals\nCONSTANT K\n{G}\n====\n");
    let ext_inst = format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC, MG\nVARIABLES x, y\nI == INSTANCE MG WITH K <- 3\n{}\n====\n",
        steps("G")
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT K = 2\nCHECK_DEADLOCK FALSE\n";
    let others = [("MG", mg.as_str())];
    check(&ext_inst, cfg, &others);
    assert_eq!(
        interp(&ext_inst, cfg, &[("MG", &mg)]),
        Some(76),
        "ExtInstInv2 on interp"
    );
}

/// TLC 2026.11.28 refuses the cfg (exit 151, "The configuration file substitutes constant A
/// with non-constant D") where the definition it substitutes reads a variable, a prime or
/// `TLCGet("diameter")`, whether the spec uses `A` or not. Every backend reports it
#[test]
fn a_substitution_tlc_cannot_compute_at_startup_refuses_the_cfg() {
    let head = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nCONSTANT A\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTANT A <- D\n";
    for (what, body) in [
        ("SubstVarUnused", "D == x\nInit == x = 0\nNext == x' = x"),
        (
            "SubstVarUsed",
            "D == x + 1\nInit == x = 0\nNext == x' = IF x < 2 THEN A ELSE x",
        ),
        (
            "SubstDiamUnused",
            "D == TLCGet(\"diameter\")\nInit == x = 0\nNext == x' = x",
        ),
        (
            "SubstDistinctUnused",
            "D == TLCGet(\"distinct\")\nInit == x = 0\nNext == x' = x",
        ),
        (
            "SubstGeneratedUnused",
            "D == TLCGet(\"generated\")\nInit == x = 0\nNext == x' = x",
        ),
        (
            "SubstQueueUnused",
            "D == TLCGet(\"queue\")\nInit == x = 0\nNext == x' = x",
        ),
        (
            "SubstPrimeUnused",
            "D == x' = x\nInit == x = 0\nNext == x' = x",
        ),
    ] {
        let tla = format!("{head}{body}\n====\n");
        assert_verdict(what, &tla, cfg, &[], Verdict::Error(151));
        assert_eq!(interp(&tla, cfg, &[]), Some(151), "{what} on interp");
    }
    // a constant whose computation fails stands where the spec never uses it (exit 0, 1
    // distinct, 2 generated); the interpreter now matches TLC directly as well
    let tla = format!("{head}D == Assert(FALSE, \"no\")\nInit == x = 0\nNext == x' = x\n====\n");
    assert_verdict("SubstAssertFalse", &tla, cfg, &[], Verdict::Ok(1, 2));
    assert_eq!(
        interp(&tla, cfg, &[]),
        Some(0),
        "SubstAssertFalse on interp"
    );
}
