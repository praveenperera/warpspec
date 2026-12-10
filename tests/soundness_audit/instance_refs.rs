//! A copied body reads the declarations its own module saw: SANY points `I!F`'s reference to
//! `G` at the `G` that `F` was written against, so an unscoped cfg override, which sits on
//! the root's declaration, reaches that reference when the root shares the declaration,
//! while the named copy `I!G`, a declaration of its own, keeps its body

use crate::support::{Verdict, assert_verdict};

const HELPER: &str = "---- MODULE Helper ----\nG == 1\nF == G\n====\n";

/// The root extending Helper and naming it `I`, with `Inv` over what `I!G` and `I!F` read
fn root(inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, Helper\nVARIABLE x\nInit == x = 0\nNext == x' = x\nI == INSTANCE Helper\nR == 2\nInv == x = 0 /\\ {inv}\n====\n"
    )
}

/// TLC: `G <- R` sits on Helper's `G`, which `I!F` reads, so `I!F = 2` while `I!G` stays 1:
/// `I!F = 1` fails on the first state (exit 12) and `I!F = 2` holds (exit 0, 1 distinct,
/// 2 generated)
#[test]
fn a_named_copy_reads_the_override_of_the_declaration_it_was_written_against() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT G <- R\n";
    assert_verdict(
        "I!F = 1",
        &root("I!G = 1 /\\ I!F = 1"),
        cfg,
        &[("Helper", HELPER)],
        Verdict::Violated(12, "Inv"),
    );
    assert_verdict(
        "I!F = 2",
        &root("I!G = 1 /\\ I!F = 2"),
        cfg,
        &[("Helper", HELPER)],
        Verdict::Ok(1, 2),
    );
}

/// TLC: a cfg value `G = 2` is read the same way, by `G` and `I!F` but not `I!G` (exit 0,
/// 1 distinct, 2 generated)
#[test]
fn a_named_copy_reads_the_value_of_the_declaration_it_was_written_against() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT G = 2\n";
    assert_verdict(
        "G = 2",
        &root("G = 2 /\\ I!G = 1 /\\ I!F = 2"),
        cfg,
        &[("Helper", HELPER)],
        Verdict::Ok(1, 2),
    );
}

/// TLC: through a substituting named instance `I!G` is the substituted 5 while `I!F` reads
/// the override (exit 0, 1 distinct, 2 generated)
#[test]
fn a_substituting_named_copy_reads_the_override() {
    let helper = "---- MODULE HelperK ----\nCONSTANT K\nG == K\nF == G\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Integers, HelperK\nVARIABLE x\nInit == x = 0\nNext == x' = x\nI == INSTANCE HelperK WITH K <- 5\nR == 2\nInv == x = 0 /\\ I!G = 5 /\\ I!F = 2 /\\ G = 2 /\\ F = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT K = 1\nCONSTANT G <- R\n";
    assert_verdict(
        "WITH K <- 5",
        tla,
        cfg,
        &[("HelperK", helper)],
        Verdict::Ok(1, 2),
    );
}

/// TLC: a substituting bare INSTANCE copies `G` apart from the `G` its copy of `F` reads, so
/// `G <- R` leaves `F` at 1 (exit 0); the generator cannot tell the two apart and refuses
#[test]
fn a_bare_copy_reading_the_declaration_it_wrapped_is_refused() {
    let helper = "---- MODULE Helper ----\nCONSTANT K\nG == 1\nF == G\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nINSTANCE Helper WITH K <- 3\nR == 2\nInv == x = 0 /\\ G = 2 /\\ F = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT G <- R\n";
    assert_verdict(
        "bare WITH",
        tla,
        cfg,
        &[("Helper", helper)],
        Verdict::Refused,
    );
}

/// TLC: an unscoped `Val = 99` or `Init <- MCInit` overrides only the root declaration,
/// leaving a named INSTANCE's own declaration of that name untouched across tier 0, JIT,
/// and rustc (exit 0, 1 distinct, 2 generated).
#[test]
fn unscoped_override_leaves_separate_named_instance_declaration_untouched() {
    let inner_val = "---- MODULE InnerVal ----\nVal == 1\n====\n";
    let main_val = "---- MODULE M ----\nVARIABLE x\nVal == 2\nI == INSTANCE InnerVal\nInit == x = <<Val, I!Val>>\nNext == UNCHANGED x\nInv == x = <<99, 1>>\n====\n";
    let cfg_val = "CONSTANT Val = 99\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    assert_verdict(
        "named separate value",
        main_val,
        cfg_val,
        &[("InnerVal", inner_val)],
        Verdict::Ok(1, 2),
    );

    let inner_init = "---- MODULE InnerInit ----\nVARIABLE x\nInit == x = 1\n====\n";
    let main_init = "---- MODULE M ----\nVARIABLE x\nInit == x = 2\nMCInit == x = 3\nI == INSTANCE InnerInit\nNext == UNCHANGED x\nInv == x = 3 /\\ ~I!Init\n====\n";
    let cfg_init =
        "CONSTANT Init <- MCInit\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    assert_verdict(
        "named separate replace",
        main_init,
        cfg_init,
        &[("InnerInit", inner_init)],
        Verdict::Ok(1, 2),
    );
}
