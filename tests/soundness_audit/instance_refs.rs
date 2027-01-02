//! A copied body reads the declarations its own module saw: SANY points `I!F`'s reference to
//! `G` at the `G` that `F` was written against, so an unscoped cfg override, which sits on
//! the root's declaration, reaches that reference when the root shares the declaration,
//! while the named copy `I!G`, a declaration of its own, keeps its body

use crate::gen_error_class::EVERY_BACKEND;
use crate::startup_checks::{Answer, assert_tlc_or_stop};
use crate::support::{Verdict, assert_startup_verdict, assert_verdict, check_modes};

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
    assert_startup_verdict(
        "I!F = 1",
        &root("I!G = 1 /\\ I!F = 1"),
        cfg,
        &[("Helper", HELPER)],
        Verdict::Violated(12, "Inv"),
    );
    assert_startup_verdict(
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
    assert_startup_verdict(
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
    assert_startup_verdict(
        "WITH K <- 5",
        tla,
        cfg,
        &[("HelperK", helper)],
        Verdict::Ok(1, 2),
    );
}

/// A bare INSTANCE with a substitution gives the root its own `G`. TLC replaces it with
/// `R` but leaves the `G` inside `F` at 1
#[test]
fn a_bare_copy_reads_the_declaration_it_wrapped() {
    let helper = "---- MODULE Helper ----\nCONSTANT K\nG == 1\nF == G\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nINSTANCE Helper WITH K <- 3\nR == 2\nInv == x = 0 /\\ G = 2 /\\ F = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT G <- R\n";
    assert_startup_verdict(
        "bare WITH",
        tla,
        cfg,
        &[("Helper", helper)],
        Verdict::Ok(1, 2),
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
    assert_startup_verdict(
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
    assert_startup_verdict(
        "named separate replace",
        main_init,
        cfg_init,
        &[("InnerInit", inner_init)],
        Verdict::Ok(1, 2),
    );
}

/// Root `M`, extending Naturals and Z with `x = 200`, whose `Inv` asks Z's nested module
/// through `HasInZ` whether 200 is in its Nat, negated with `neg`
fn nat_root(imports: &str, neg: &str) -> String {
    format!(
        "---- MODULE M ----\n{imports}VARIABLE x\nSmall == {{0, 1}}\nInit == x = 200\n\
         Next == UNCHANGED x\nInv == {neg}HasInZ(x)\n====\n"
    )
}

/// Z with `outer` and a nested Inner with `inner`, Inner's Has asking for membership in Nat
fn nat_z(outer: &str, inner: &str) -> String {
    format!(
        "---- MODULE Z ----\n{outer}---- MODULE Inner ----\n{inner}Has(v) == v \\in Nat\n====\n\
         I == INSTANCE Inner\nHasInZ(v) == I!Has(v)\n====\n"
    )
}

/// SANY resolves a nested module's names in its own context first: an EXTENDS there merges
/// the Naturals declaration the root shares, while an INSTANCE keeps the one already in an
/// enclosing scope. TLC 2026.11 with `Nat <- Small`: Inner reads the override, so `Inv ==
/// HasInZ(x)` fails at 200 (exit 12) and its negation holds (exit 0, 1 distinct, 2
/// generated), when Inner extends Naturals under Z's LOCAL INSTANCE or INSTANCE; Inner keeps
/// Z's own Nat with a LOCAL INSTANCE or no import under Z's LOCAL INSTANCE
#[test]
fn a_nested_module_reads_the_nat_its_own_scope_selects() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat <- Small\n";
    let fails = Answer::Violated {
        exit: 12,
        property: "Inv",
        trace: &["200"],
    };
    let root = |neg| nat_root("EXTENDS Naturals, Z\n", neg);
    let cases = [
        ("LOCAL INSTANCE Naturals\n", "EXTENDS Naturals\n", true),
        ("INSTANCE Naturals\n", "EXTENDS Naturals\n", true),
        (
            "LOCAL INSTANCE Naturals\n",
            "LOCAL INSTANCE Naturals\n",
            false,
        ),
        ("LOCAL INSTANCE Naturals\n", "", false),
    ];
    for (outer, inner, overridden) in cases {
        let z = nat_z(outer, inner);
        for neg in ["", "\\lnot "] {
            let fail = overridden == neg.is_empty();
            let want = if fail { fails } else { Answer::Ok(1, 2) };
            let what = format!("Z {outer:?}, Inner {inner:?}, {neg:?}");
            assert_tlc_or_stop(&what, &root(neg), cfg, &[("Z", &z)], want);
        }
    }
}

/// A root that owns Naturals by a LOCAL INSTANCE holds a declaration of Nat apart from the
/// one its nested module's EXTENDS merges, so `Nat <- Small` misses Inner: TLC 2026.11 passes
/// `Inv == I!Has(x)` at 200 (exit 0, 1 distinct, 2 generated) and fails its negation (exit 12)
#[test]
fn a_root_local_instance_owns_a_nat_apart_from_its_nested_module() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat <- Small\n";
    for (neg, want) in [
        ("", Answer::Ok(1, 2)),
        (
            "\\lnot ",
            Answer::Violated {
                exit: 12,
                property: "Inv",
                trace: &["200"],
            },
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nLOCAL INSTANCE Naturals\n---- MODULE Inner ----\n\
             EXTENDS Naturals\nHas(v) == v \\in Nat\n====\nI == INSTANCE Inner\nVARIABLE x\n\
             Small == {{0, 1}}\nInit == x = 200\nNext == UNCHANGED x\nInv == {neg}I!Has(x)\n====\n"
        );
        assert_tlc_or_stop(
            &format!("root LOCAL INSTANCE, {neg:?}"),
            &tla,
            cfg,
            &[],
            want,
        );
    }
}

/// A module whose VARIABLE an INSTANCE must substitute, and which reads it primed and under `WF_`
const COUNTER: &str = "---- MODULE C ----\nEXTENDS Naturals\nVARIABLE ctr\nInit == ctr = 0\nInc == ctr < 2 /\\ ctr' = ctr + 1\nFair == WF_ctr(Inc)\n====\n";

/// What the root EXTENDS, its definitions, the other modules, each with its text, and the words of
/// SANY's error
type RefusedInstance<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str)], &'a str);

/// SANY refuses each INSTANCE before TLC evaluates anything (exit 150), one that nothing uses
/// included. Every run reports SANY's error with no part of an answer
#[test]
fn an_instance_sany_refuses_ends_every_run_at_the_parse() {
    let pair = ("E", "---- MODULE E ----\nVARIABLES c, v\nRead == c\n====\n");
    let bare = ("N", "---- MODULE N ----\nINSTANCE C\n====\n");
    let value = ("A", "---- MODULE A ----\nctr == 0\n====\n");
    let reader = ("B", "---- MODULE B ----\nI == INSTANCE C\n====\n");
    let level = "Level error in instantiating module 'C':";
    let missing = "Substitution missing for symbol ctr declared at";
    let cases: [RefusedInstance<'_>; 15] = [
        (
            "",
            "P(k) == INSTANCE C WITH nope <- k",
            &[],
            "Identifier 'nope' is not a legal target of a substitution.",
        ),
        (
            "",
            "P(k) == INSTANCE C WITH ctr <- 0, ctr <- 1",
            &[],
            "Multiple substitutions for symbol 'ctr' in substitution.",
        ),
        (
            "",
            "P(k) == INSTANCE E WITH c <- k",
            &[pair],
            "Substitution missing for symbol v declared at",
        ),
        ("", "P(k) == INSTANCE N", &[bare], missing),
        // B reads no definition of a module that the root extends beside it
        ("EXTENDS A, B\n", "", &[value, reader], missing),
        (
            "",
            "ctr(k) == k\nP(k) == INSTANCE C",
            &[],
            "Wrong number of arguments (0) given to operator 'ctr'",
        ),
        (
            "",
            "P(k, k) == INSTANCE C WITH ctr <- k",
            &[],
            "Multiply-defined symbol 'k'",
        ),
        (
            "",
            "P(x) == INSTANCE C WITH ctr <- x",
            &[],
            "Multiply-defined symbol 'x'",
        ),
        (
            "",
            "P(k) == INSTANCE C WITH ctr <- k\nP(k, q) == INSTANCE C WITH ctr <- k",
            &[],
            "Multiply-defined symbol 'P!",
        ),
        (
            "",
            "P(k) == INSTANCE C WITH ctr <- k\nP == INSTANCE C WITH ctr <- 0",
            &[],
            "Multiply-defined symbol 'P!",
        ),
        ("", "P(k) == INSTANCE C WITH ctr <- x'", &[], level),
        (
            "",
            "P(k) == INSTANCE C WITH ctr <- (TRUE \\cdot TRUE)",
            &[],
            level,
        ),
        (
            "",
            "Bad == x'\nP(k) == INSTANCE C WITH ctr <- Bad",
            &[],
            level,
        ),
        ("", "ctr == x'\nP(k) == INSTANCE C", &[], level),
        ("", "ctr == x'\nP == INSTANCE C", &[], level),
    ];
    for (extends, defs, others, message) in cases {
        let tla = format!(
            "---- MODULE M ----\n{extends}VARIABLE x\n{defs}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        );
        let modules = [&[("C", COUNTER)], others].concat();
        for backend in EVERY_BACKEND {
            for (at, (code, v)) in check_modes(&tla, "INIT Init\nNEXT Next\n", &modules, backend) {
                let at = format!("{extends}{defs} on {at}: {v}");
                assert_eq!(code, Some(150), "{at}");
                let found = v["error"]["message"].as_str().unwrap_or_default();
                assert!(found.contains(message), "{at}");
                for part in ["stats", "violation", "trace", "simulation"] {
                    assert!(v[part].is_null(), "{part}: {at}");
                }
            }
        }
    }
}

/// TLC takes `= [N]value` for a name that `N` does not define, leaving `I!Get` at 1, for an
/// operator with a parameter, whose every application is then the value, and for `A`'s LOCAL
/// `Val`, which `A`'s own operators read and the `Val` of `B` is not (each exit 0, 1 distinct,
/// 2 generated, and exit 12 where `Inv` wants another value)
#[test]
fn a_value_scoped_to_a_module_reaches_only_that_modules_definition() {
    let plain = [("N", "---- MODULE N ----\nGet == 1\n====\n")];
    let applied = [("N", "---- MODULE N ----\nGet(a) == a\n====\n")];
    let local = [
        (
            "A",
            "---- MODULE A ----\nLOCAL Val == 0\nRead == Val\n====\n",
        ),
        ("B", "---- MODULE B ----\nVal == 0\n====\n"),
    ];
    let named = "CONSTANT V\nI == INSTANCE N";
    let both = "EXTENDS A, B\nCONSTANT V";
    for (head, read, others, scoped, holds, fails) in [
        (named, "I!Get", &plain[..], "Nope = [N]v", "1", "V"),
        (named, "I!Get(1)", &applied, "Get = [N]v", "V", "1"),
        (both, "Read", &local, "Val = [A]1", "1", "0"),
        (both, "Val", &local, "Val = [A]1", "0", "1"),
    ] {
        let what = format!("{read} under {scoped}");
        let cfg =
            format!("CONSTANT V = v\nCONSTANT {scoped}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
        for (want, verdict) in [
            (holds, Verdict::Ok(1, 2)),
            (fails, Verdict::Violated(12, "Inv")),
        ] {
            let tla = format!(
                "---- MODULE M ----\n{head}\nVARIABLE x\nInit == x = {read}\nNext == UNCHANGED x\nInv == x = {want}\n====\n"
            );
            assert_verdict(&what, &tla, &cfg, others, verdict);
        }
    }
}
