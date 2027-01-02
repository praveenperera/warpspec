//! TLC applies Java overrides only to matching declarations

use crate::gen_error_class::{Answer as Whole, assert_answers};
use crate::harness::{AUTO_COLD, counts};
use crate::startup_checks::{
    Answer, NO_LAYOUT, NO_VALUES, Shown, assert_refused_everywhere, assert_tlc_or_stop,
    assert_tlc_or_stop_showing,
};
use crate::support::{
    BACKENDS, Verdict, assert_startup_verdict as assert_verdict, check_modes,
    check_modes_with_args, stopped_counts,
};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn scoped_function_value_survives_unary_java_method() {
    let spec = r#"---- MODULE M ----
EXTENDS Combinatorics
VARIABLE x
Init == x = factorial
Next == UNCHANGED x
Inv == x = 7
====
"#;
    assert_verdict(
        "scoped factorial",
        spec,
        &format!("{CFG}CONSTANT factorial = [Combinatorics] 7\n"),
        &[],
        Verdict::Ok(1, 2),
    );
}

#[test]
fn sequence_string_callbacks() {
    let spec = r#"---- MODULE M ----
EXTENDS SequencesExt
VARIABLE x
Init == x = ReplaceFirstSubSeq("X", "ab", "abab")
Next == UNCHANGED x
Inv == /\ x = "Xab"
       /\ ReplaceAllSubSeqs("X", "ab", "abab") = "XX"
       /\ ReplaceAllSubSeqs("X", "", "ab") = "XaXb"
       /\ ReplaceFirstSubSeq("X", "", "ab") = "Xab"
====
"#;
    assert_tlc_or_stop(
        "string replacements",
        spec,
        CFG,
        &[],
        Answer::ForcedDecline(
            "unsupported feature: SequencesExt!ReplaceFirstSubSeq, a Java method without a proven operand plan",
            &Answer::Ok(1, 2),
        ),
    );
}

#[test]
fn sequence_argument_forces_source_fallback_with_variable_input() {
    let spec = r#"---- MODULE M ----
EXTENDS SequencesExt
VARIABLE x
Empty(s) == {}
Init == x = <<1>>
Next == x' = ReplaceFirstSubSeq(<<9>>, <<1>>, x)
Inv == x = <<1>>
====
"#;
    assert_tlc_or_stop(
        "sequence fallback",
        spec,
        &format!("{CFG}CONSTANT SubSeqs <- Empty\n"),
        &[],
        Answer::ForcedDecline(
            "unsupported feature: SequencesExt!ReplaceFirstSubSeq, a Java method without a proven operand plan",
            &Answer::Ok(1, 2),
        ),
    );
    assert_answers(
        "sequence fallback",
        spec,
        &format!("{CFG}CONSTANT SubSeqs <- Empty\n"),
        &[],
        &Whole::new(0, (1, 2, 1)),
    );

    // the sequence length changes at runtime. Java compares only present
    // elements, stopping at the first mismatch or the first hit
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLE x
Init == x = <<>>
Next == IF Len(x) < 3 THEN x' = Append(x, Len(x)+1) ELSE x' = x
Inv == /\ IsPrefix(x,x)
       /\ IsPrefix(<<1>>,x) = (Len(x)>0)
       /\ IsStrictPrefix(x,<<1,2,3>>) = (Len(x)<3)
       /\ IsSuffix(<<3>>,x) = (Len(x)=3)
       /\ Contains(x,2) = (Len(x)>=2)
       /\ <<>> \in Suffixes(x)
       /\ x \in Suffixes(x)
       /\ Len(RemoveFirst(x,1)) = (IF Len(x) = 0 THEN 0 ELSE Len(x) - 1)
       /\ <<x>> \in AllSubSeqs(<<x,x>>)
       /\ Contains(<<Len(x), "later">>, Len(x))
       /\ ~IsPrefix(<<Len(x),1>>, <<5,"later">>)
====
"#;
    assert_compiled_override_stop(spec);
    let whole = Whole::new(0, (4, 5, 4));
    assert_answers("sequence predicates", spec, CFG, &[], &whole);

    for call in ["IsPrefix(x, <<>>)", "IsPrefix(<<>>, x)", "Contains(x, 1)"] {
        let spec = format!(
            "---- MODULE M ----\nEXTENDS SequencesExt\nVARIABLE x\nInit == x = [a |-> 1]\nNext == x' = x\nInv == {call}\n====\n"
        );
        let backends: &[_] = if call == "Contains(x, 1)" {
            assert_compiled_override_stop(&spec);
            &[AUTO_COLD, "interp"]
        } else {
            &[AUTO_COLD, "interp", "jit", "rustc"]
        };
        for backend in crate::harness::active_backends(backends) {
            for (at, (code, report)) in check_modes(&spec, CFG, &[], backend) {
                let context = format!("{call} on {at}: {report}");
                assert_eq!(code, Some(75), "{context}");
                assert_eq!(report["result"], "error", "{context}");
                assert_eq!(report["error"]["kind"], "evaluation", "{context}");
                assert_eq!(report["error"]["invariant"], "Inv", "{context}");
                assert!(report["violation"].is_null(), "{context}");
                assert!(report["trace"].is_null(), "{context}");
                assert_eq!(report["prints"], serde_json::json!([]), "{context}");
                let totals = if report["stopped_bfs"].is_null() {
                    &report["compiled_bfs"]
                } else {
                    &report["stopped_bfs"]
                };
                for field in ["distinct", "generated", "depth"] {
                    assert_eq!(totals[field], 1, "{context}");
                }
            }
        }
    }
}

fn assert_compiled_override_stop(spec: &str) {
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for (at, (code, report)) in check_modes(spec, CFG, &[], backend) {
            assert_eq!(code, Some(1), "{at}: {report}");
            assert_eq!(report["result"], "stopped", "{at}: {report}");
            assert_eq!(report["error"]["reason"], "unsupported", "{at}: {report}");
            for field in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                assert!(report[field].is_null(), "{at}: {report}");
            }
            assert_eq!(report["prints"], serde_json::json!([]), "{at}: {report}");
        }
    }
}

#[test]
fn register_wrapper_uses_configured_getter() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Get(key, default) == 11
ASSUME TLCGetAndSet(5, +, 1, 0) = 11
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
"#;
    assert_verdict(
        "source wrapper",
        spec,
        &format!("{CFG}CONSTANT TLCGetOrDefault <- Get\n"),
        &[],
        Verdict::Ok(1, 2),
    );
}

#[test]
fn random_wrapper_uses_configured_draw() {
    use crate::evaluation_order::{Answer as Expected, assert_answer};
    use crate::support::{BACKENDS, check_modes};

    let spec = r#"---- MODULE M ----
EXTENDS Naturals, Randomization, Bitwise
VARIABLE x
Draw(k, n, s) == {{}}
Init == x = TestRandomSetOfSubsets(0, 0, {})
Next == UNCHANGED x
Inv == /\ x = <<1, 1, 1, 1, 1>>
       /\ (3 & 2) = 2 /\ (3 | 4) = 7 /\ (3 ^^ 2) = 1
====
"#;
    let cfg = format!("{CFG}CONSTANT RandomSetOfSubsets <- Draw\n");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, report)) in check_modes(spec, &cfg, &[], backend) {
            assert_answer(&at, code, &report, &Expected::passed((1, 2, 1)));
        }
    }
}

#[test]
fn random_wrapper_materializes_only_the_requested_entries() {
    use crate::gen_error_class::transcript;
    use crate::support::{BACKENDS, write_spec};
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, Randomization, TLC, Sequences
VARIABLE x
Draw(k, n, s) == Print(k, {{}})
Init == x = <<(LET t == TestRandomSetOfSubsets(5, 0, {}) IN Len(t)), TestRandomSetOfSubsets(1, 0, {})[1]>>
Next == UNCHANGED x
Inv == x = <<5, 1>>
====
"#;
    let cfg = format!("{CFG}CONSTANT RandomSetOfSubsets <- Draw\n");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", spec, &cfg);
        let Some((code, out)) = transcript(dir.path(), backend, &["M"]) else {
            continue;
        };
        assert_eq!(code, Some(0), "{backend}: {out}");
        assert!(
            out.contains("2 states generated, 1 distinct"),
            "{backend}: {out}"
        );
        let draws: Vec<_> = out
            .lines()
            .filter(|line| line.ends_with("  {{}}"))
            .collect();
        assert_eq!(
            draws,
            [
                "5  {{}}", "5  {{}}", "5  {{}}", "5  {{}}", "5  {{}}", "1  {{}}"
            ],
            "{backend}: {out}"
        );
    }
}

#[test]
fn sequence_callback_and_source_body_each_evaluate_the_argument_once() {
    use crate::gen_error_class::transcript;
    use crate::support::{BACKENDS, write_spec};
    let spec = r#"---- MODULE M ----
EXTENDS SequencesExt, TLC
VARIABLE x
Init == x = ReplaceFirstSubSeq(<<1>>, <<1>>, <<Print(7, 1)>>)
Next == UNCHANGED x
Inv == x = <<1>>
====
"#;
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", spec, CFG);
        let Some((code, out)) = transcript(dir.path(), backend, &["M"]) else {
            continue;
        };
        assert_eq!(code, Some(0), "{backend}: {out}");
        assert!(
            out.contains("2 states generated, 1 distinct"),
            "{backend}: {out}"
        );
        assert_eq!(
            out.lines().filter(|line| *line == "7  1").count(),
            2,
            "{backend}: {out}"
        );
    }
}

#[test]
fn svg_wrapper_writes_an_unused_constant_at_startup() {
    use crate::support::{BACKENDS, tlc, write_spec};
    let spec = r#"---- MODULE M ----
EXTENDS SVG
VARIABLE x
Frame == SVGSerialize(Svg(<<>>, [width |-> "10"]), "f_", 1)
Init == x = 1
Next == UNCHANGED x
Inv == x = 1
====
"#;
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", spec, CFG);
        let (code, out) = tlc(dir.path(), backend, &["M"]);
        assert_eq!(code, Some(0), "{backend}: {out}");
        assert!(
            out.contains("2 states generated, 1 distinct"),
            "{backend}: {out}"
        );
        let svg = std::fs::read_to_string(dir.path().join("f_001.svg"))
            .unwrap_or_else(|e| panic!("{backend}: {e}: {out}"));
        assert_eq!(svg, "<svg width='10'></svg>", "{backend}: {out}");
    }
}

/// TLC sets an unscoped `Nat <- Small` or `Nat = {0, 1}` on the root module's declaration of
/// Nat, which EXTENDS shares and a LOCAL INSTANCE of Naturals does not: with the LOCAL
/// INSTANCE, Z's Pos and InZ keep the built-in Nat and hold (exit 0, 1 distinct and 2
/// generated), while with EXTENDS they read the replacement and the initial state violates
/// Inv (exit 12), the function x printing as TLC prints it, `<<200>>`
#[test]
fn an_unscoped_standard_override_misses_a_local_instance() {
    let spec = |init: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, Z, TLC\nVARIABLE x\nSmall == 0..100\n\
             Init == x = {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        )
    };
    let z = |import: &str| {
        format!(
            "---- MODULE Z ----\n{import} Naturals\nInZ(n) == n \\in Nat\n\
             Pos == [{{1}} -> {{n \\in Nat : n > 0}}]\n====\n"
        )
    };
    let function_set = spec("(1 :> 200)", "x \\in Pos");
    let membership = spec("200", "InZ(x)");
    let cases: [(&str, &str, &'static [&'static str]); 2] = [
        ("function set", &function_set, &["<<200>>"]),
        ("membership", &membership, &["200"]),
    ];
    for (what, spec, trace) in cases {
        for replace in ["Nat <- Small", "Nat = {0, 1}"] {
            let cfg = format!("INIT Init\nNEXT Next\nCONSTANT {replace}\nINVARIANT Inv\n");
            let violated = Answer::Violated {
                exit: 12,
                property: "Inv",
                trace,
            };
            for (import, want) in [("LOCAL INSTANCE", Answer::Ok(1, 2)), ("EXTENDS", violated)] {
                let what = format!("{what}, {replace}, {import}");
                assert_tlc_or_stop(&what, spec, &cfg, &[("Z", &z(import))], want);
            }
        }
    }
}

/// A root module `M` extending Naturals and Z, with one variable `x` set to `init`, the
/// definitions `defs` beside it, and Small == 0..1 for the cfg to replace Nat by
fn small_root(init: &str, defs: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, Z\nVARIABLE x\nSmall == 0..1\nInit == x = {init}\n\
         Next == UNCHANGED x\n{defs}====\n"
    )
}

/// Each reference reads the declaration of Nat in the module that wrote it, wherever a LET
/// INSTANCE copies it: Z, with a LOCAL INSTANCE of Naturals, instantiates A inside InZ, and
/// A's own Nat is the root's when A extends Naturals, so TLC's InZ(200) reads the override and
/// the initial state violates Inv (exit 12), while A's LOCAL INSTANCE keeps the built-in Nat
/// (exit 0, 1 distinct and 2 generated)
#[test]
fn a_let_instance_reads_nat_as_the_instantiated_module_declares_it() {
    let spec = small_root("200", "Inv == InZ(x)\n");
    let z = "---- MODULE Z ----\nLOCAL INSTANCE Naturals\n\
             InZ(n) == LET I == INSTANCE A IN I!Has(n)\n====\n";
    let a = |import: &str| {
        format!("---- MODULE A ----\n{import} Naturals\nHas(n) == n \\in Nat\n====\n")
    };
    for replace in ["Nat <- Small", "Nat = {0, 1}"] {
        let cfg = format!("INIT Init\nNEXT Next\nCONSTANT {replace}\nINVARIANT Inv\n");
        for (import, want) in [
            ("LOCAL INSTANCE", Answer::Ok(1, 2)),
            (
                "EXTENDS",
                Answer::Violated {
                    exit: 12,
                    property: "Inv",
                    trace: &["200"],
                },
            ),
        ] {
            let what = format!("LET INSTANCE, {replace}, A by {import}");
            assert_tlc_or_stop(&what, &spec, &cfg, &[("Z", z), ("A", &a(import))], want);
        }
    }
}

/// An INSTANCE substitution reads Nat as the module that writes it declares it: Z's
/// `S <- Nat` keeps the built-in Nat behind Z's LOCAL INSTANCE (exit 0), and reads the
/// override where Z extends Naturals (exit 12)
#[test]
fn an_instance_substitution_reads_nat_where_it_is_written() {
    let spec = small_root("200", "Inv == InZ(x)\n");
    let z = |import: &str| {
        format!(
            "---- MODULE Z ----\n{import} Naturals\n\
             InZ(n) == LET I == INSTANCE B WITH S <- Nat IN I!Has(n)\n====\n"
        )
    };
    let b = "---- MODULE B ----\nCONSTANT S\nHas(n) == n \\in S\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Nat <- Small\nINVARIANT Inv\n";
    for (import, want) in [
        ("LOCAL INSTANCE", Answer::Ok(1, 2)),
        (
            "EXTENDS",
            Answer::Violated {
                exit: 12,
                property: "Inv",
                trace: &["200"],
            },
        ),
    ] {
        let what = format!("substitution, Z by {import}");
        assert_tlc_or_stop(&what, &spec, cfg, &[("Z", &z(import)), ("B", b)], want);
    }
}

/// A cfg substitution `Alias <- Large` computes Large's body as Large's module reads it:
/// behind Z's LOCAL INSTANCE, 200 \in Nat is TRUE and the constant invariant holds (exit 0),
/// while with EXTENDS it reads the root's Small and TLC refuses the FALSE constant invariant
/// at startup (exit 151)
#[test]
fn a_cfg_substitution_reads_nat_as_the_substituted_definition_does() {
    let spec = small_root("0", "Alias == FALSE\nInv == Alias\n");
    let z = |import: &str| {
        format!("---- MODULE Z ----\n{import} Naturals\nLarge == 200 \\in Nat\n====\n")
    };
    for replace in ["Nat <- Small", "Nat = {0, 1}"] {
        let cfg = format!(
            "INIT Init\nNEXT Next\nCONSTANT {replace}\nCONSTANT Alias <- Large\nINVARIANT Inv\n"
        );
        for (import, want) in [
            ("LOCAL INSTANCE", Answer::Ok(1, 2)),
            (
                "EXTENDS",
                Answer::Error {
                    exit: 151,
                    trace: &[],
                },
            ),
        ] {
            let what = format!("Alias <- Large, {replace}, {import}");
            assert_tlc_or_stop(&what, &spec, &cfg, &[("Z", &z(import))], want);
        }
    }
}

/// A PROPERTY reads Nat as the module that defines it declares it: TLC checks Z's
/// `[](x \in Nat)` against the built-in Nat behind a LOCAL INSTANCE (exit 0), and against the
/// root's Small where Z extends Naturals, which the initial state violates (exit 12)
#[test]
fn a_property_reads_nat_as_its_module_declares_it() {
    let spec = "---- MODULE M ----\nEXTENDS Naturals, Z\nSmall == 0..1\nInit == x = 200\n\
                Next == UNCHANGED x\nSpec == Init /\\ [][Next]_x\n====\n";
    let z = |import: &str| {
        format!("---- MODULE Z ----\n{import} Naturals\nVARIABLE x\nProp == [](x \\in Nat)\n====\n")
    };
    for replace in ["Nat <- Small", "Nat = {0, 1}"] {
        let cfg = format!("SPECIFICATION Spec\nCONSTANT {replace}\nPROPERTY Prop\n");
        for (import, want) in [
            ("LOCAL INSTANCE", Answer::Ok(1, 2)),
            (
                "EXTENDS",
                Answer::Violated {
                    exit: 12,
                    property: "Prop",
                    trace: &["200"],
                },
            ),
        ] {
            let what = format!("PROPERTY, {replace}, {import}");
            assert_tlc_or_stop(&what, spec, &cfg, &[("Z", &z(import))], want);
        }
    }
}

/// An ASSUME reads Nat as its module declares it: Z's `ASSUME 200 \in Nat` holds behind a
/// LOCAL INSTANCE (exit 0) and is false where Z extends Naturals (exit 10)
#[test]
fn an_assume_reads_nat_as_its_module_declares_it() {
    let spec = small_root("0", "");
    let z = |import: &str| {
        format!("---- MODULE Z ----\n{import} Naturals\nASSUME 200 \\in Nat\n====\n")
    };
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Nat <- Small\n";
    for (import, want) in [
        ("LOCAL INSTANCE", Answer::Ok(1, 2)),
        (
            "EXTENDS",
            Answer::Error {
                exit: 10,
                trace: &[],
            },
        ),
    ] {
        let what = format!("ASSUME, {import}");
        assert_tlc_or_stop(&what, &spec, cfg, &[("Z", &z(import))], want);
    }
}

#[path = "../support/module_bindings.rs"]
mod module_bindings;

#[test]
fn copied_references_keep_their_declarations() {
    use module_bindings::Outcome;
    module_bindings::cases(|case, root, cfg, z, b, outcome| {
        let want = match outcome {
            Outcome::Pass => Answer::Ok(1, 2),
            Outcome::InfiniteArgument | Outcome::InitialViolation => Answer::Violated {
                exit: 12,
                property: "Inv",
                trace: &["200"],
            },
            Outcome::ConfigError => Answer::Error {
                exit: 151,
                trace: &[],
            },
        };
        assert_tlc_or_stop(case, root, cfg, &[("Z", z), ("B", b)], want);
    });
}

#[test]
fn scoped_invariants_wait_for_a_state_without_losing_their_written_level() {
    let action = "---- MODULE Z ----\nVARIABLE x\nHelper == x' = x\n====\n";
    // TLC rejects the written action level with exit 76
    assert_verdict(
        "action behind a scoped value",
        "---- MODULE M ----\nEXTENDS Z\nInit == x = 0\nInv == Helper /\\ x = 0\nNext == UNCHANGED x\n====\n",
        &format!("{CFG}CONSTANT Helper = [Z] TRUE\n"),
        &[("Z", action)],
        Verdict::Error(76),
    );
    for binding in ["Inv <- [M] TrueDef", "Inv = [M] TRUE"] {
        for (init, want) in [
            (
                "x = 0",
                Answer::Violated {
                    exit: 12,
                    property: "Inv",
                    trace: &["0"],
                },
            ),
            ("x \\in {}", NO_VALUES),
        ] {
            let spec = format!(
                "---- MODULE M ----\nVARIABLE x\nTrueDef == TRUE\nInv == FALSE\nInit == {init}\nNext == UNCHANGED x\n====\n"
            );
            assert_tlc_or_stop(
                binding,
                &spec,
                &format!("{CFG}CONSTANT {binding}\n"),
                &[],
                want,
            );
        }
    }
}

#[test]
fn a_constant_alias_cannot_use_two_different_folds() {
    // TLC installs the written TRUE on Large and exits 151
    assert_verdict(
        "scoped constant",
        "---- MODULE M ----\nEXTENDS Z\nVARIABLE x\nAlias == 99\nInit == x = 0\nInv == Alias /\\ ~Large\nNext == UNCHANGED x\n====\n",
        &format!("{CFG}CONSTANT Alias <- Large\nCONSTANT Large = [Z] FALSE\n"),
        &[("Z", "---- MODULE Z ----\nLarge == TRUE\n====\n")],
        Verdict::Refused,
    );
}

#[test]
fn a_large_operator_table_returns_the_first_of_two_matching_rows() {
    use std::fmt::Write;
    let mut cfg = format!("{CFG}CONSTANT ");
    for i in 0..40 {
        writeln!(cfg, "F({i}) = {i}").unwrap();
    }
    cfg.push_str("F(16) = 999\n");
    assert_tlc_or_stop(
        "duplicate operator key",
        "---- MODULE M ----\nVARIABLE x\nCONSTANT F(_)\nInit == x = F(16)\nInv == x = 16\nNext == UNCHANGED x\n====\n",
        &cfg,
        &[],
        Answer::Ok(1, 2),
    );
}

/// Root `M` extending Naturals and TLC, with `defs`, `x` set to `init` and `Inv` asking `inv`
fn symbol_root(defs: &str, init: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{defs}Init == x = {init}\n\
         Next == UNCHANGED x\nInv == {inv}\n====\n"
    )
}

/// TLC looks a cfg key up by SANY's canonical name alone (TLC 2026.11): `\leq <- Right`,
/// `\oplus <- Right`, `!! <- Right` and `!! <- [M] Right` replace the operator (exit 0, 1
/// distinct, 2 generated), while `<=`, `=<` and `(+)`, scoped or not, are cfg errors (exit
/// 151). A scoped value sets the body with no check of the key, so `\oplus = [M] 42` takes
/// effect and `(+) = [M] 42` sets nothing
#[test]
fn a_cfg_symbol_is_looked_up_by_its_exact_spelling() {
    let le = symbol_root("Right(a, b) == FALSE\n", "(1 \\leq 2)", "x = FALSE");
    let oplus = |inv| symbol_root("a \\oplus b == a\nRight(a, b) == b\n", "1 \\oplus 2", inv);
    let bang = symbol_root("a !! b == a\nRight(a, b) == b\n", "1 !! 2", "x = 2");
    let config = Answer::Error {
        exit: 151,
        trace: &[],
    };
    let cases = [
        (le.clone(), "\\leq <- Right", Answer::Ok(1, 2)),
        (le.clone(), "<= <- Right", config),
        (le, "=< <- Right", config),
        (oplus("x = 2"), "\\oplus <- Right", Answer::Ok(1, 2)),
        (oplus("x = 2"), "(+) <- Right", config),
        (oplus("x = 2"), "(+) <- [M] Right", config),
        (oplus("x = 42"), "\\oplus = [M] 42", Answer::Ok(1, 2)),
        (oplus("x = 1"), "(+) = [M] 42", Answer::Ok(1, 2)),
        (bang.clone(), "!! <- Right", Answer::Ok(1, 2)),
        (bang, "!! <- [M] Right", Answer::Ok(1, 2)),
    ];
    for (tla, entry, want) in cases {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {entry}\n");
        assert_tlc_or_stop(entry, &tla, &cfg, &[], want);
    }
}

/// `I! !!` is the named copy's own declaration, but its body is N's, which `!! <- [N] Right`
/// sets, so it reads the replacement as `I!Use`'s internal call does: TLC 2026.11 gives
/// `<<2, 2>>` (exit 0 for that invariant, exit 12 for `<<1, 2>>`)
#[test]
fn a_named_copy_of_a_symbol_reads_its_replaced_body() {
    let n = "---- MODULE N ----\na !! b == a\nUse(a, b) == a !! b\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT !! <- [N] Right\n";
    for (inv, want) in [
        ("<<2, 2>>", Answer::Ok(1, 2)),
        (
            "<<1, 2>>",
            Answer::Violated {
                exit: 12,
                property: "Inv",
                trace: &["<<2, 2>>"],
            },
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nRight(a, b) == b\nI == INSTANCE N\n\
             Init == x = <<I! !!(1, 2), I!Use(1, 2)>>\nNext == UNCHANGED x\nInv == x = {inv}\n====\n"
        );
        assert_tlc_or_stop(inv, &tla, cfg, &[("N", n)], want);
    }
}

/// TLC's error applying the Java method `method` that a `<-` put where another number of
/// arguments is applied, as it reports it after evaluating them
fn java_arity_error(method: &str, detail: &str) -> String {
    format!(
        "Attempted to apply the operator overridden by the Java method\npublic static {method},\nbut it produced the following error:\n{detail}"
    )
}

/// TLC takes a Java method of any arity on the right of a `<-` and meets the mismatch only
/// where it applies it (TLC 2026.11): `+ <- [Z] EmptyBag`, `Len` or `STRING` evaluates the
/// arguments of Z's Add where it is applied, printing "a" and "b", then stops Init with the
/// method handle's error (exit 75, no state), printing both again as it locates the error, and
/// passes where Add is not applied (exit 0, 1 distinct, 2 generated); a value in place of `+` skips the arguments, printing nothing
#[test]
fn a_java_method_of_another_arity_fails_where_it_is_applied() {
    let z = "---- MODULE Z ----\nEXTENDS Naturals\nAdd(a, b) == a + b\n====\n";
    let root = |init: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, Bags, Sequences, TLC, Z\nVARIABLE x\n\
             Init == x = {init}\nNext == UNCHANGED x\nInv == TRUE\n====\n"
        )
    };
    let cfg = |entry: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {entry}\n");
    let printing = root("Add(PrintT(\"a\"), PrintT(\"b\"))");
    let none = "cannot convert MethodHandle()Value to (Value[])Value";
    for (by, method, detail) in [
        (
            "EmptyBag",
            "tlc2.value.impl.Value tlc2.module.Bags.EmptyBag()",
            none,
        ),
        (
            "Len",
            "tlc2.value.impl.IntValue tlc2.module.Sequences.Len(tlc2.value.impl.Value)",
            "array is not of length 1",
        ),
        (
            "STRING",
            "tlc2.value.impl.Value tlc2.module.Strings.STRING()",
            none,
        ),
    ] {
        let entry = format!("+ <- [Z] {by}");
        let applied = Answer::ForcedDecline(
            NO_LAYOUT,
            &Answer::Error {
                exit: 75,
                trace: &[],
            },
        );
        let message = java_arity_error(method, detail);
        let shown = Shown {
            prints: &["\"a\"", "\"b\"", "\"a\"", "\"b\""],
            message: Some(&message),
        };
        assert_tlc_or_stop_showing(&entry, &printing, &cfg(&entry), &[("Z", z)], applied, shown);
        assert_tlc_or_stop(
            &entry,
            &root("0"),
            &cfg(&entry),
            &[("Z", z)],
            Answer::Ok(1, 2),
        );
    }
    assert_tlc_or_stop_showing(
        "+ <- [Z] TRUE",
        &printing,
        &cfg("+ <- [Z] TRUE"),
        &[("Z", z)],
        Answer::ForcedDecline(
            "unsupported effect: an argument with effects, which TLC evaluates at each use",
            &Answer::Ok(1, 2),
        ),
        Shown::default(),
    );
}

/// TLC holds `STRING` as the Java method `Strings.STRING()`, not as a value (TLC 2026.11): a
/// `<-` of it on an operator of no arguments reads the set of strings (`"a" \in F`, exit 0, 1
/// distinct, 2 generated), and on `F(a)`, scoped or not, or on a constant `C(_)`, a use
/// evaluates its argument, printing "arg", then stops Init (exit 75, no state), printing "arg"
/// again as it locates the error; an unused
/// `F(a)` passes
#[test]
fn string_replaces_an_operator_as_a_java_method() {
    let cfg = |entry: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {entry}\n");
    let spec = |decl: &str, init: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS TLC\n{decl}\nVARIABLE x\nInit == x = {init}\n\
             Next == UNCHANGED x\nInv == {inv}\n====\n"
        )
    };
    let message = java_arity_error(
        "tlc2.value.impl.Value tlc2.module.Strings.STRING()",
        "cannot convert MethodHandle()Value to (Value[])Value",
    );
    let applied = Shown {
        prints: &["\"arg\"", "\"arg\""],
        message: Some(&message),
    };
    let error = Answer::ForcedDecline(
        NO_LAYOUT,
        &Answer::Error {
            exit: 75,
            trace: &[],
        },
    );
    for scope in ["", "[M] "] {
        let entry = format!("F <- {scope}STRING");
        let valued = spec("F == 1", "0", "\"a\" \\in F");
        assert_tlc_or_stop(&entry, &valued, &cfg(&entry), &[], Answer::Ok(1, 2));
        let used = spec("F(a) == a", "F(PrintT(\"arg\"))", "TRUE");
        assert_tlc_or_stop_showing(&entry, &used, &cfg(&entry), &[], error, applied);
        let unused = spec("F(a) == a", "0", "TRUE");
        assert_tlc_or_stop(&entry, &unused, &cfg(&entry), &[], Answer::Ok(1, 2));
    }
    let constant = spec("CONSTANT C(_)", "C(PrintT(\"arg\"))", "TRUE");
    let entry = "C <- STRING";
    assert_tlc_or_stop_showing(entry, &constant, &cfg(entry), &[], error, applied);
}

/// TLC sets a table `F(a) = v` on a root definition as on a constant (TLC 2026.11): with
/// `F(a) == 0` and `F(1) = 99`, `Init == x = F(1)` gives 99 (exit 0 for `Inv == x = 99`, 1
/// distinct, 2 generated), as it does for `F(a, b)` and `F(1, 2) = 99`, and a use at an
/// argument the table lacks fails (exit 75, no state). TLC applies a table of another arity
/// than the definition's to each use's arguments and fails there (exit 75, no state)
#[test]
fn a_table_sets_a_root_definition() {
    let spec = |def: &str, init: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\n{def}\nInit == x = {init}\nNext == UNCHANGED x\n\
             Inv == x = 99\n====\n"
        )
    };
    let cfg = |entry: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {entry}\n");
    for (def, init, entry) in [
        ("F(a) == 0", "F(1)", "F(1) = 99"),
        ("F(a, b) == 0", "F(1, 2)", "F(1, 2) = 99"),
    ] {
        assert_tlc_or_stop(entry, &spec(def, init), &cfg(entry), &[], Answer::Ok(1, 2));
    }
    let missing = Answer::Error {
        exit: 75,
        trace: &[],
    };
    let entry = "F(1) = 99";
    assert_tlc_or_stop(entry, &spec("F(a) == 0", "F(2)"), &cfg(entry), &[], missing);
    let applied = Shown {
        prints: &[],
        message: Some(
            "Attempted to apply the operator { <1, 99>}\nwith wrong number of arguments.",
        ),
    };
    for def in ["F == 0", "F(a, b) == 0"] {
        let init = if def == "F == 0" { "F" } else { "F(1, 2)" };
        assert_tlc_or_stop_showing(def, &spec(def, init), &cfg(entry), &[], missing, applied);
    }
}

/// TLC's table holds a loaded Java method by its bare name, which a variable of that name
/// reads in its place: with `LOCAL INSTANCE Naturals` in `Z`, `M` extending `Z` and declaring
/// `VARIABLE Nat`, TLC 2026.11 stops in Init ("In evaluation, the identifier Nat is either
/// undefined or not an operator.", exit 75) whether or not `Nat <- [Z] Small` replaces Z's
/// `Nat`, where reading Z's `Nat` as the variable would falsely violate `Inv == InZ` (exit
/// 12), and likewise for `VARIABLE Len` beside Z's `LOCAL INSTANCE Sequences`, so each is
/// refused
#[test]
fn a_variable_named_like_a_loaded_java_method_is_refused() {
    let z = "---- MODULE Z ----\nLOCAL INSTANCE Naturals\nInZ == 0 \\in Nat\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Z\nVARIABLE Nat\nSmall == {0}\nInit == Nat \\in {{}}\n\
               Next == UNCHANGED Nat\nInv == InZ\n====\n";
    for entry in ["CONSTANT Nat <- [Z] Small\n", ""] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{entry}");
        assert_refused_everywhere(entry, tla, &cfg, &[("Z", z)]);
    }
    let z = "---- MODULE Z ----\nLOCAL INSTANCE Sequences\nInZ == Len(<<>>) = 0\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Z\nVARIABLE Len\nInit == Len \\in {{}}\n\
               Next == UNCHANGED Len\nInv == InZ\n====\n";
    assert_refused_everywhere("Len", tla, CFG, &[("Z", z)]);
}

/// A `<-` of a Java method on a root name puts the method value in TLC's table, which a cfg
/// field naming it finds in place of a definition (TLC 2026.11, exit 151): an INVARIANT,
/// PROPERTY, CONSTRAINT or ACTION_CONSTRAINT is reported equal to the method value, an INIT or
/// NEXT is a constant, and a SPECIFICATION's value is equal to the method value; a scoped `Inv <- [M] EmptyBag` sets only the body, which TLC's check of the
/// invariant reads past (exit 0, 1 distinct, 2 generated)
#[test]
fn a_cfg_field_replaced_by_a_java_method_is_a_method_value() {
    let tla = "---- MODULE M ----\nEXTENDS Bags, Sequences, Naturals\nVARIABLE x\nInit == x = 0\n\
               Next == UNCHANGED x\nInv == x = 0\nSpec == Init /\\ [][Next]_x\nProp == []Inv\n\
               C == TRUE\n====\n";
    let bag = "<Java Method: public static tlc2.value.impl.Value tlc2.module.Bags.EmptyBag()>";
    let config = Answer::Error {
        exit: 151,
        trace: &[],
    };
    let cases = [
        ("INVARIANT Inv", "Inv <- EmptyBag", format!("The invariant of Inv is equal to {bag}")),
        ("PROPERTY Prop", "Prop <- EmptyBag", format!("The property of Prop is equal to {bag}")),
        ("CONSTRAINT C", "C <- EmptyBag", format!("The constraint of C is equal to {bag}")),
        (
            "ACTION_CONSTRAINT C",
            "C <- EmptyBag",
            format!("The action constraint of C is equal to {bag}"),
        ),
        (
            "INVARIANT Inv",
            "Inv <- Len",
            "The invariant of Inv is equal to <Java Method: public static tlc2.value.impl.IntValue tlc2.module.Sequences.Len(tlc2.value.impl.Value)>".to_string(),
        ),
        (
            "INVARIANT Inv",
            "Inv <- STRING",
            "The invariant of Inv is equal to <Java Method: public static tlc2.value.impl.Value tlc2.module.Strings.STRING()>".to_string(),
        ),
        ("", "Init <- EmptyBag", "The initial predicate Init cannot be a constant.".to_string()),
        ("", "Next <- EmptyBag", "The next state action Next cannot be a constant.".to_string()),
    ];
    for (field, entry, message) in &cases {
        let cfg = format!("INIT Init\nNEXT Next\n{field}\nCONSTANT {entry}\n");
        let shown = Shown {
            prints: &[],
            message: Some(message),
        };
        assert_tlc_or_stop_showing(entry, tla, &cfg, &[], config, shown);
    }
    let spec = "SPECIFICATION Spec\nCONSTANT Spec <- EmptyBag\n";
    let message = format!("The value of Spec is equal to {bag}");
    let shown = Shown {
        prints: &[],
        message: Some(&message),
    };
    assert_tlc_or_stop_showing("Spec <- EmptyBag", tla, spec, &[], config, shown);
    let scoped = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Inv <- [M] EmptyBag\n";
    assert_tlc_or_stop("Inv <- [M] EmptyBag", tla, scoped, &[], Answer::Ok(1, 2));
}

/// TLC checks each replacement against the arity of the definition it names, after the
/// replacements chain: `G <- R` with `F <- [M] G` is a cfg error (exit 151) for a binary F
/// even where F is never used, and passes when every arity matches (exit 0, 1 distinct, 2
/// generated)
#[test]
fn a_chained_replacement_checks_the_arity_it_reaches() {
    let cfg = "INIT Init\nNEXT Next\nCONSTANT G <- R\nCONSTANT F <- [M] G\n";
    for (f, want) in [
        (
            "F(a, b) == 0",
            Answer::Error {
                exit: 151,
                trace: &[],
            },
        ),
        ("F == 0", Answer::Ok(1, 2)),
    ] {
        let tla = format!(
            "---- MODULE M ----\nVARIABLE x\nR == 1\nG == 2\n{f}\nInit == x = G\n\
             Next == UNCHANGED x\n====\n"
        );
        assert_tlc_or_stop(f, &tla, cfg, &[], want);
    }
}

/// A SPECIFICATION conjunct a `<-` replaced by a Java method reads the method value TLC's
/// table holds, on the root declaration or through a module-scoped `<-` on its body, which
/// cannot be a spec (TLC 2026.11, exit 151) even where Init is empty or comes first; warpspec
/// once read it as a state predicate and passed with no state (exit 0) or failed in Init
/// (exit 75)
#[test]
fn a_specification_conjunct_replaced_by_a_java_method_is_its_method_value() {
    let tla = |spec: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\nFoo == TRUE\n\
             Init == x = 0\nNext == x' = x\nSpec == {spec} /\\ Foo /\\ [][Next]_x\n====\n"
        )
    };
    let method = |m: &str| format!("<Java Method: public static tlc2.value.impl.Value {m}()>");
    let nat = method("tlc2.module.Integers.Nat");
    let string = method("tlc2.module.Strings.STRING");
    let fp = TLCFP.to_owned();
    let config = Answer::Error {
        exit: 151,
        trace: &[],
    };
    for spec in ["(x \\in {})", "Init"] {
        let tla = tla(spec);
        for (entry, value) in [
            ("Foo <- Nat", &nat),
            ("Foo <- STRING", &string),
            ("Foo <- [M] Nat", &nat),
            ("Foo <- TLCFP", &fp),
            ("Foo <- [M] TLCFP", &fp),
        ] {
            let cfg = format!("SPECIFICATION Spec\nCONSTANT {entry}\n");
            let message =
                format!("The operator Foo, which equals {value},\ncannot be used as a spec");
            let shown = Shown {
                prints: &[],
                message: Some(&message),
            };
            assert_tlc_or_stop_showing(entry, &tla, &cfg, &[], config, shown);
        }
    }
}

/// TLC reads a SPECIFICATION conjunct a `<-` replaced by a definition, on its declaration or
/// through a module-scoped `<-` on its body, as the definition's body rather than the value
/// its startup gave the conjunct's own definition: `Foo == FALSE` replaced by `Bar == 1` passes
/// with an empty Init (TLC 2026.11, exit 0) and is an initial predicate that is not a Boolean
/// otherwise (exit 75). warpspec once checked the scoped one as the literal, a cfg error (exit
/// 151); it now refuses both as it refuses the unscoped one
#[test]
fn a_specification_conjunct_replaced_by_a_literal_definition_is_not_its_value() {
    for spec in ["(x \\in {}) /\\ Foo", "Foo"] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nFoo == FALSE\nBar == 1\n\
             Next == x' = x\nSpec == {spec} /\\ [][Next]_x\n====\n"
        );
        for entry in ["Foo <- [M] Bar", "Foo <- Bar"] {
            let cfg = format!("SPECIFICATION Spec\nCONSTANT {entry}\n");
            assert_refused_everywhere(&format!("{spec} with {entry}"), &tla, &cfg, &[]);
        }
    }
}

/// `Foo <- TLCGet` binds the Java method, whose least level is state, so `Foo("level")` makes
/// Init and Next read the checker's state rather than a constant TLC checks at startup: Init
/// finds no state at level 0 (TLC 2026.11, exit 0, none), and Next's step at level 1 holds
/// (exit 0, 1 distinct, 2 generated); warpspec once took the use for a constant by its own
/// name and reported a FALSE constant (exit 151)
#[test]
fn a_use_bound_to_tlcget_is_read_at_tlcgets_level() {
    let tla = |init: &str, next: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nFoo(a) == 7\nInit == {init}\n\
             Next == {next}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Foo <- TLCGet\n";
    let register = r#"unsupported effect: the named TLC register "level""#;
    for (init, next, want, why) in [
        ("Foo(\"level\") = 1", "x' = x", Answer::Ok(0, 0), NO_LAYOUT),
        (
            "x = 0 /\\ Foo(\"level\") = 1",
            "x' = x",
            Answer::Ok(0, 0),
            register,
        ),
        (
            "x = 0",
            "Foo(\"level\") = 1 /\\ x' = x",
            Answer::Ok(1, 2),
            register,
        ),
    ] {
        let want = Answer::ForcedDecline(why, &want);
        assert_tlc_or_stop(init, &tla(init, next), cfg, &[], want);
    }
}

/// A module-scoped `TLCFP <- [TLCExt] MyFP` binds TLCFP's uses to MyFP, while TLC's root table
/// still holds the Java method, which `Other <- TLCFP` reads: `TLCFP(1)` is 999 and `Other(1)`
/// the fingerprint (TLC 2026.11, exit 0, 1 distinct, 2 generated); warpspec once dropped the
/// method with the scoped `<-` and refused `Other`
#[test]
fn a_scoped_replacement_of_a_java_method_keeps_the_method_for_another_name() {
    let tla = "---- MODULE M ----\nEXTENDS Integers, TLCExt\nVARIABLE x\nMyFP(a) == 999\n\
               Other(a) == 0\nInit == x = 0\nNext == x' = x\n\
               Inv == x = 0 /\\ TLCFP(1) = 999 /\\ Other(1) # 999 /\\ Other(1) \\in Int\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT TLCFP <- [TLCExt] MyFP\n\
               CONSTANT Other <- TLCFP\n";
    assert_tlc_or_stop(
        "Other <- TLCFP",
        tla,
        cfg,
        &[],
        Answer::ForcedDecline(
            "unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan",
            &Answer::Ok(1, 2),
        ),
    );
    let whole = Whole::new(0, (1, 2, 1));
    assert_answers("Other <- TLCFP", tla, cfg, &[], &whole);
}

/// TLC's cfg reader adds a row `F(1) = 99` to the value an earlier `F = 7` gave and stops on
/// it (TLC 2026.11, exit 255, ClassCastException), for a declared operator constant and a
/// definition alike, where warpspec once read the value and passed; a value after every row
/// wins (exit 12, `x = 7`)
#[test]
fn a_table_row_after_a_value_of_the_same_name_is_refused() {
    let declared = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nCONSTANT F(_)\n\
                    Init == x = F(1)\nNext == x' = x\nInv == x = 99\n====\n";
    let defined = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nF(a) == 0\n\
                   Init == x = F(1)\nNext == x' = x\nInv == x = 99\n====\n";
    for tla in [declared, defined] {
        for entries in [
            "CONSTANT F = 7\nCONSTANT F(1) = 99\n",
            "CONSTANT F(1) = 99\nCONSTANT F = 7\nCONSTANT F(2) = 5\n",
        ] {
            let cfg = format!("{CFG}{entries}");
            assert_refused_everywhere(entries, tla, &cfg, &[]);
        }
    }
    let cfg = format!("{CFG}CONSTANT F(1) = 99\nCONSTANT F = 7\n");
    let want = Answer::Violated {
        exit: 12,
        property: "Inv",
        trace: &["7"],
    };
    assert_tlc_or_stop("F = 7 last", defined, &cfg, &[], want);
}

/// `G <- F` with a table `F(1) = 99` binds G to the same table, installed once: `G(1) + F(1)`
/// is 198 (TLC 2026.11, exit 12)
#[test]
fn a_chained_table_replacement_reads_the_table() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nF(a) == 0\nG(a) == 1\n\
               Init == x = G(1) + F(1)\nNext == x' = x\nInv == x = 0\n====\n";
    let cfg = format!("{CFG}CONSTANT F(1) = 99\nCONSTANT G <- F\n");
    let want = Answer::Violated {
        exit: 12,
        property: "Inv",
        trace: &["198"],
    };
    assert_tlc_or_stop("G <- F", tla, &cfg, &[], want);
}

/// How TLC prints the method value of `Bags!EmptyBag` and `TLCExt!Trace`
const EMPTY_BAG: &str =
    "<Java Method: public static tlc2.value.impl.Value tlc2.module.Bags.EmptyBag()>";
const TLCFP: &str = "<Java Method: public static synchronized tlc2.value.impl.IntValue tlc2.module.TLCExt.tlcFingerprint(tlc2.value.impl.Value)>";
const TRACE: &str = "<Java Method: public static tlc2.value.impl.TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel) throws java.io.IOException>";

/// A spec importing `import`, whose SPECIFICATION conjoins `conjunct` between Init and the
/// box, with an Init of `init` and an invariant `x = 1`
fn value_root(import: &str, defs: &str, init: &str, conjunct: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, {import}\nVARIABLE x\n{defs}Init == {init}\n\
         Next == x' = x\nInv == x = 1\nSpec == Init /\\ {conjunct} /\\ [][Next]_x\n====\n"
    )
}

/// Asserts each `(cfg, message)` case of `tla` stops as TLC does, a cfg error (exit 151) with
/// its message, before any state
fn assert_config_errors(tla: &str, cases: &[(String, String)]) {
    let config = Answer::Error {
        exit: 151,
        trace: &[],
    };
    for (cfg, message) in cases {
        let shown = Shown {
            prints: &[],
            message: Some(message),
        };
        assert_tlc_or_stop_showing(cfg, tla, cfg, &[], config, shown);
    }
}

/// TLC's table holds a standard module's Java method by its name over the value the cfg gave
/// that name, so `CONSTANT EmptyBag = TRUE` leaves an INVARIANT, PROPERTY, CONSTRAINT or
/// ACTION_CONSTRAINT naming EmptyBag equal to the method value (TLC 2026.11, exit 151), while a
/// SPECIFICATION conjunct EmptyBag reads the cfg's TRUE (exit 0, 1 distinct, 2 generated) and,
/// with no value, the method value, which cannot be a spec (exit 151); warpspec once read the
/// value for each field and passed. TLCFP's method value shows that TLC's method is
/// synchronized
#[test]
fn a_cfg_field_reads_the_java_method_over_a_value_the_cfg_gave() {
    let tla = value_root("Bags", "", "x = 0", "EmptyBag");
    let valued = "CONSTANT EmptyBag = TRUE\n";
    let cases: Vec<(String, String)> = [
        ("INVARIANT", "invariant"),
        ("PROPERTY", "property"),
        ("CONSTRAINT", "constraint"),
        ("ACTION_CONSTRAINT", "action constraint"),
    ]
    .into_iter()
    .map(|(field, word)| {
        (
            format!("INIT Init\nNEXT Next\n{field} EmptyBag\n{valued}"),
            format!("The {word} of EmptyBag is equal to {EMPTY_BAG}"),
        )
    })
    .chain([(
        "SPECIFICATION Spec\n".to_owned(),
        format!("The operator EmptyBag, which equals {EMPTY_BAG},\ncannot be used as a spec"),
    )])
    .collect();
    assert_config_errors(&tla, &cases);
    let spec = format!("SPECIFICATION Spec\n{valued}");
    assert_tlc_or_stop(
        "EmptyBag = TRUE conjunct",
        &tla,
        &spec,
        &[],
        Answer::Ok(1, 2),
    );
    let empty = value_root("Bags", "", "x \\in {}", "EmptyBag");
    assert_tlc_or_stop("EmptyBag = TRUE, no state", &empty, &spec, &[], NO_VALUES);
    let fp = value_root("TLCExt", "", "x = 0", "TRUE");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TLCFP\nCONSTANT TLCFP = TRUE\n";
    assert_config_errors(
        &fp,
        &[(
            cfg.to_owned(),
            format!("The invariant of TLCFP is equal to {TLCFP}"),
        )],
    );
}

/// A cfg field naming a bundled module's Java method no `<-` replaced, such as `TLCExt!Trace`,
/// finds the method value TLC's table holds rather than the definition: an INVARIANT or
/// CONSTRAINT is equal to it and a SPECIFICATION conjunct cannot be a spec even with no initial
/// state, and an INIT, NEXT or VIEW is a constant (TLC 2026.11, exit 151); warpspec once read
/// the definition, passing with no state (exit 0). TLC checks the INVARIANT before the INIT.
/// A SPECIFICATION naming it is equal to the method value (exit 151). TLC fails an ALIAS or
/// POSTCONDITION as a constant only as it evaluates it: the ALIAS shows the error in the
/// violating state's `_ALIASEvalError` (exit 12), the POSTCONDITION stops after the search
/// (exit 255). A SYMMETRY stops on a Java exception; _POSSIBLE is a cfg error
#[test]
fn a_cfg_field_naming_an_unreplaced_java_method_reads_its_method_value() {
    let tla = value_root("TLCExt", "", "x = 0", "TRUE");
    let empty = value_root("TLCExt", "", "x \\in {}", "TRUE");
    let fields = |init: &str, extra: &str| format!("INIT {init}\nNEXT Next\n{extra}");
    let constant = |what: &str| format!("The {what} Trace cannot be a constant.");
    assert_config_errors(
        &tla,
        &[
            (fields("Init", "VIEW Trace\n"), constant("view function")),
            (fields("Trace", ""), constant("initial predicate")),
            (
                "INIT Init\nNEXT Trace\n".to_owned(),
                constant("next state action"),
            ),
            (
                fields("Trace", "INVARIANT Trace\n"),
                format!("The invariant of Trace is equal to {TRACE}"),
            ),
        ],
    );
    assert_config_errors(
        &empty,
        &[
            (
                fields("Init", "INVARIANT Trace\n"),
                format!("The invariant of Trace is equal to {TRACE}"),
            ),
            (
                fields("Init", "CONSTRAINT Trace\n"),
                format!("The constraint of Trace is equal to {TRACE}"),
            ),
        ],
    );
    let conjunct = value_root("TLCExt", "", "x \\in {}", "Trace");
    assert_config_errors(
        &conjunct,
        &[(
            "SPECIFICATION Spec\n".to_owned(),
            format!("The operator Trace, which equals {TRACE},\ncannot be used as a spec"),
        )],
    );
    assert_config_errors(
        &tla,
        &[(
            "SPECIFICATION Trace\n".to_owned(),
            format!("The value of Trace is equal to {TRACE}"),
        )],
    );
    assert_constant_finalizers(&tla, ("Trace", ""), ("Trace", ""));
    let cfg = fields("Init", "SYMMETRY Trace\n");
    assert_refused_everywhere(&cfg, &tla, &cfg, &[]);
    assert_config_errors(
        &tla,
        &[(fields("Init", "_POSSIBLE Trace\n"), constant("possible"))],
    );
}

/// TLC holds a cfg table `F(1) = 99` as a value, which a cfg field naming it, directly or
/// through `H <- F` or `H <- [M] F`, finds in place of a definition (TLC 2026.11): an INVARIANT
/// or PROPERTY is equal to the table, every row as written, an INIT or VIEW is a constant, and
/// a SPECIFICATION conjunct cannot be a spec, with or without an initial state (exit 151);
/// warpspec once read the table's one-argument helper, passing the conjunct with no error (exit
/// 0) and reporting the fields undefined. TLC fails an ALIAS or POSTCONDITION as a constant
/// only as it evaluates it (exit 12 with `_ALIASEvalError`, exit 255 after the search), and a
/// SYMMETRY with a Java exception (exit 255), which is refused
#[test]
fn a_cfg_field_or_conjunct_naming_a_table_reads_the_table() {
    let defs = "F(a) == 0\nH == TRUE\nS == {}\nP == TRUE\nA == x\n";
    let table = "CONSTANT F(1) = 99\n";
    let shown = "{ <1, 99>}";
    for init in ["x = 0", "x \\in {}"] {
        let tla = value_root("TLC", defs, init, "H");
        let cases: Vec<(String, String)> = ["CONSTANT H <- F\n", "CONSTANT H <- [M] F\n"]
            .into_iter()
            .map(|bind| {
                (
                    format!("SPECIFICATION Spec\n{table}{bind}"),
                    format!("The operator H, which equals {shown},\ncannot be used as a spec"),
                )
            })
            .collect();
        assert_config_errors(&tla, &cases);
    }
    let tla = value_root("TLC", defs, "x = 0", "TRUE");
    let fields = |extra: &str| format!("INIT Init\nNEXT Next\n{extra}{table}");
    assert_config_errors(
        &tla,
        &[
            (
                fields("INVARIANT F\n"),
                format!("The invariant of F is equal to {shown}"),
            ),
            (
                fields("PROPERTY H\nCONSTANT H <- F\n"),
                format!("The property of H is equal to {shown}"),
            ),
            (
                format!("INIT F\nNEXT Next\n{table}"),
                "The initial predicate F cannot be a constant.".to_owned(),
            ),
            (
                fields("VIEW H\nCONSTANT H <- F\n"),
                "The view function H cannot be a constant.".to_owned(),
            ),
            (
                "INIT Init\nNEXT Next\nINVARIANT F\nCONSTANT F(1) = 99\nCONSTANT F(2) = 5\n\
                 CONSTANT F(1) = 7\n"
                    .to_owned(),
                "The invariant of F is equal to { <1, 99>, <2, 5>, <1, 7>}".to_owned(),
            ),
        ],
    );
    assert_constant_finalizers(
        &tla,
        ("A", &format!("CONSTANT A <- F\n{table}")),
        ("P", &format!("CONSTANT P <- F\n{table}")),
    );
    for cfg in [
        fields("SYMMETRY S\nCONSTANT S <- F\n"),
        fields("SYMMETRY F\n"),
    ] {
        assert_refused_everywhere(&cfg, &tla, &cfg, &[]);
    }
}

/// An ALIAS and a POSTCONDITION, each a name with the cfg entries that bind it, naming what
/// TLC's table holds as a value: TLC evaluates each only as a finalizer, so the ALIAS shows its error in the
/// state violating `Inv == x = 1` (exit 12) and the POSTCONDITION stops after the search (exit
/// 255), with the message TLC gives
fn assert_constant_finalizers(
    tla: &str,
    (alias, aliased): (&str, &str),
    (post, posted): (&str, &str),
) {
    let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS {alias}\n{aliased}");
    assert_tlc_or_stop(
        &cfg,
        tla,
        &cfg,
        &[],
        Answer::Violated {
            exit: 12,
            property: "Inv",
            trace: &["0"],
        },
    );
    let cfg = format!("INIT Init\nNEXT Next\nPOSTCONDITION {post}\n{posted}");
    let message = format!("The post condition {post} cannot be a constant.");
    assert_tlc_or_stop_showing(
        &cfg,
        tla,
        &cfg,
        &[],
        Answer::Error {
            exit: 255,
            trace: &[],
        },
        Shown {
            prints: &[],
            message: Some(&message),
        },
    );
}

/// One model whose answer `tools/tla2tools.jar` gave (`-workers 1 -fp 0`), checked through the
/// one lookup the binding plan owns: the root table for a cfg field, the occurrence lookup for
/// a name written in a module
struct Looked {
    what: &'static str,
    tla: &'static str,
    cfg: &'static str,
    want: Answer<'static>,
    message: Option<&'static str>,
}

/// Asserts every case gives TLC's answer and message, or a stop with no answer
fn assert_looked(cases: &[Looked]) {
    for c in cases {
        assert_tlc_or_stop_showing(
            c.what,
            c.tla,
            c.cfg,
            &[],
            c.want,
            Shown {
                prints: &[],
                message: c.message,
            },
        );
    }
}

/// TLC's root table holds no theorem, so an INVARIANT naming one is undefined; it holds TLC's
/// predefined TRUE and a Java method's value, which a `<-` may put over a standard operator,
/// so an INVARIANT naming TRUE checks nothing
#[test]
fn cfg_fields_read_tlcs_root_table() {
    assert_looked(&[
        Looked {
            what: "an INVARIANT naming a theorem",
            tla: "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nTHEOREM Thm == TRUE\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Thm\n",
            want: Answer::Error {
                exit: 151,
                trace: &[],
            },
            message: Some(
                "The invariant Thm specified in the configuration file\nis not defined in the specification.",
            ),
        },
        Looked {
            what: "an INVARIANT naming a definition beside a theorem",
            tla: "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nTHEOREM Thm == TRUE\nInv == x = 0\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            want: Answer::Ok(1, 2),
            message: None,
        },
        Looked {
            what: "an INVARIANT naming TRUE",
            tla: "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT TRUE\n",
            want: Answer::Ok(1, 2),
            message: None,
        },
        Looked {
            what: "an INVARIANT naming a standard operator a <- makes TRUE",
            tla: "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            cfg: "INIT Init\nNEXT Next\nCONSTANT Nat <- TRUE\nINVARIANT Nat\n",
            want: Answer::Ok(1, 2),
            message: None,
        },
    ]);
}

/// TLC loads `_TLCTrace` and the modules it extends to write a trace, and puts their Java
/// methods in its root table by name, over the root's own definitions: a `<-` may name `Nat`
/// with no module imported, and an INVARIANT naming the root's `Head` reads the method
#[test]
fn cfg_fields_read_the_methods_of_tlcs_trace_modules() {
    assert_looked(&[
        Looked {
            what: "a <- naming Nat, which only TLC's trace modules import",
            tla: "---- MODULE M ----\nCONSTANT K\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == K = K\n====\n",
            cfg: "INIT Init\nNEXT Next\nCONSTANT K <- Nat\nINVARIANT Inv\n",
            want: Answer::Ok(1, 2),
            message: None,
        },
        Looked {
            what: "a <- naming the root's Len, whose name TLC's trace modules bind to a method",
            tla: "---- MODULE M ----\nCONSTANT K\nVARIABLE x\nLen(s) == 0\nInit == x = 0\nNext == x' = x\nInv == TRUE\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT K <- Len\n",
            want: Answer::Ok(1, 2),
            message: None,
        },
        Looked {
            what: "an INVARIANT naming the root's Head",
            tla: "---- MODULE M ----\nVARIABLE x\nHead == TRUE\nInit == x = 0\nNext == x' = x\n====\n",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Head\n",
            want: Answer::Error {
                exit: 151,
                trace: &[],
            },
            message: Some(
                "The invariant of Head is equal to <Java Method: public static tlc2.value.impl.Value tlc2.module.Sequences.Head(tlc2.value.impl.Value)>",
            ),
        },
    ]);
}

/// TLC refuses an INIT whose root table entry startup folded to a value, but evaluates a
/// replacement's written definition and a bare numeral, which startup never folds
#[test]
fn init_reads_the_root_table_after_startup_folds() {
    assert_looked(&[
        Looked {
            what: "INIT naming a definition startup folds to FALSE",
            tla: "---- MODULE M ----\nVARIABLE x\nD == FALSE\nNext == x' = x\n====\n",
            cfg: "INIT D\nNEXT Next\n",
            want: Answer::Error {
                exit: 151,
                trace: &[],
            },
            message: Some("The initial predicate D cannot be a constant."),
        },
        Looked {
            what: "INIT naming a constant replaced by a definition of FALSE",
            tla: "---- MODULE M ----\nCONSTANT K\nVARIABLE x\nD == FALSE\nNext == x' = x\n====\n",
            cfg: "INIT K\nNEXT Next\nCONSTANT K <- D\n",
            want: NO_VALUES,
            message: None,
        },
        Looked {
            what: "INIT naming a bare numeral",
            tla: "---- MODULE M ----\nVARIABLE x\nU == 1\nNext == x' = x\n====\n",
            cfg: "INIT U\nNEXT Next\n",
            want: Answer::Error {
                exit: 75,
                trace: &[],
            },
            message: Some("The init state relation is not a boolean expression.\n1"),
        },
    ]);
}

/// A SPECIFICATION conjunct TLC's lookup finds a variable, a built-in value or a Java method
/// for is no spec, as TLC reports at startup
#[test]
fn spec_conjuncts_read_the_occurrence_lookup() {
    let spec = |conjunct: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\nInit == x \\in {{}}\nNext == x' = x\nSpec == Init /\\ {conjunct} /\\ [][Next]_x\n====\n"
        )
    };
    let cases = [
        (
            "x",
            "The operator x, which equals line 2, col 10 to line 2, col 10 of module M,\ncannot be used as a spec",
        ),
        (
            "BOOLEAN",
            "The operator BOOLEAN, which equals {FALSE, TRUE},\ncannot be used as a spec",
        ),
        (
            "STRING",
            "The operator STRING, which equals <Java Method: public static tlc2.value.impl.Value tlc2.module.Strings.STRING()>,\ncannot be used as a spec",
        ),
    ];
    for (conjunct, message) in cases {
        let tla = spec(conjunct);
        assert_tlc_or_stop_showing(
            &format!("a SPECIFICATION conjoining {conjunct}"),
            &tla,
            "SPECIFICATION Spec\n",
            &[],
            Answer::Error {
                exit: 151,
                trace: &[],
            },
            Shown {
                prints: &[],
                message: Some(message),
            },
        );
    }
    // the neighbor: a state predicate conjunct is part of the initial predicate
    assert_tlc_or_stop(
        "a SPECIFICATION conjoining a state predicate",
        &spec("x = 0"),
        "SPECIFICATION Spec\n",
        &[],
        NO_VALUES,
    );
}

/// TLC takes a table of any arity and fails only where it applies it to another number of
/// arguments, once they are evaluated; a value on an operator constant replaces each of its
/// applications whole
#[test]
fn tables_and_values_check_arity_where_applied() {
    let tla = |inv: &str| {
        format!(
            "---- MODULE M ----\nCONSTANT F(_)\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
        )
    };
    let cfg = |binding: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {binding}\n");
    assert_tlc_or_stop(
        "an unused table of another arity",
        &tla("TRUE"),
        &cfg("F(1,2) = 3"),
        &[],
        Answer::Ok(1, 2),
    );
    assert_tlc_or_stop_showing(
        "a table applied to another number of arguments",
        &tla("F(1) = 3"),
        &cfg("F(1,2) = 3"),
        &[],
        crate::startup_checks::DEFERRED_ERROR,
        Shown {
            prints: &[],
            message: Some(
                "Attempted to apply the operator { <1, 2, 3>}\nwith wrong number of arguments.",
            ),
        },
    );
    for binding in ["F = TRUE", "F <- TRUE"] {
        assert_tlc_or_stop(
            &format!("an operator constant applied under {binding}"),
            &tla("F(1)"),
            &cfg(binding),
            &[],
            Answer::Ok(1, 2),
        );
    }
}

/// TLC's processing of a CONSTRAINT or ACTION_CONSTRAINT stores it on the named definition's
/// node in the place of a module-scoped binding on its body, which every other reference then
/// misses, so that case is refused; a constraint over a binding nothing else reads is checked
#[test]
fn a_constraint_over_a_scoped_binding_another_reference_reads_is_refused() {
    let tla =
        "---- MODULE M ----\nVARIABLE x\nP == x = 0\nK == x = 0 /\\ P\nNext == x' = x\n====\n";
    for field in ["CONSTRAINT", "ACTION_CONSTRAINT"] {
        let cfg = format!("INIT K\nNEXT Next\nCONSTANT P <-[M] FALSE\n{field} P\n");
        assert_refused_everywhere(&format!("a {field} over P <-[M] FALSE"), tla, &cfg, &[]);
    }
    // a `_POSSIBLE` naming the constraint reads the binding as an occurrence does, where TLC
    // answers 1 distinct, 2 generated having discarded it
    let possible = "---- MODULE M ----\nVARIABLE x\nF == FALSE\nC == x = 0\nInit == x = 0\nNext == x' = x\n====\n";
    for field in ["CONSTRAINT", "ACTION_CONSTRAINT"] {
        for binding in ["C = [M] FALSE", "C <- [M] F"] {
            let cfg = format!("INIT Init\nNEXT Next\n{field} C\n_POSSIBLE C\nCONSTANT {binding}\n");
            let what = format!("a {field} over {binding} that a _POSSIBLE reads");
            assert_refused_everywhere(&what, possible, &cfg, &[]);
        }
    }
    // without the constraint, Init reads the scoped FALSE and finds no state
    assert_tlc_or_stop(
        "Init reading P <-[M] FALSE",
        tla,
        "INIT K\nNEXT Next\nCONSTANT P <-[M] FALSE\n",
        &[],
        NO_VALUES,
    );
    // a constraint over a scoped binding no other reference reads keeps P as written
    assert_tlc_or_stop(
        "a CONSTRAINT over a scoped binding nothing else reads",
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nP == x = 0\nK == x = 0\nNext == x' = (x + 1) % 3\n====\n",
        "INIT K\nNEXT Next\nCONSTANT P <-[M] FALSE\nCONSTRAINT P\n",
        &[],
        Answer::Ok(1, 2),
    );
}

/// A declared constant named like a Java method TLC loads (`Head`, `Len`, `Nat`, `Print`, by
/// its trace modules or by a `LOCAL INSTANCE Sequences`) takes its cfg value or table where
/// the spec reads it, though the method sits over it in TLC's root table: TLC 2026.11.28
/// passes each with 1 distinct and 2 generated states, and stops on an INVARIANT naming it,
/// which reads the root table's method (exit 151). A definition of such a name is read alike:
/// expressions of its module take it, those of the module with the INSTANCE take the method,
/// and a cfg entry naming it takes the method too, whatever the definition holds
#[test]
fn a_constant_named_like_a_loaded_java_method_takes_its_cfg_value() {
    let module = |decl: &str, init: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nCONSTANT {decl}\nVARIABLE x\nInit == x {init}\n\
             Next == x' = x\nInv == x = {inv}\n====\n"
        )
    };
    let extending = |text: &str| text.replace("CONSTANT", "EXTENDS A\nCONSTANT");
    let a = [("A", "---- MODULE A ----\nLOCAL INSTANCE Sequences\n====\n")];
    let cfg = |entry: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {entry}\n");
    let cases = [
        (module("Head", "= Head", "1"), "Head = 1"),
        (module("Head(_)", "= Head(1)", "2"), "Head(1) = 2"),
        (module("Len", "= Len", "1"), "Len = 1"),
        (module("Nat", "\\in Nat", "1"), "Nat = {1}"),
        (module("Print", "= Print", "1"), "Print = 1"),
    ];
    for (tla, entry) in &cases {
        assert_tlc_or_stop(entry, tla, &cfg(entry), &[], Answer::Ok(1, 2));
        let what = format!("{entry} beside a LOCAL INSTANCE Sequences");
        assert_tlc_or_stop(&what, &extending(tla), &cfg(entry), &a, Answer::Ok(1, 2));
    }
    let head =
        "---- MODULE M ----\nCONSTANT Head\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
    let invariant = "INIT Init\nNEXT Next\nINVARIANT Head\nCONSTANT Head = TRUE\n";
    let method = Shown {
        prints: &[],
        message: Some(
            "The invariant of Head is equal to <Java Method: public static tlc2.value.impl.Value tlc2.module.Sequences.Head(tlc2.value.impl.Value)>",
        ),
    };
    let stopped = Answer::Error {
        exit: 151,
        trace: &[],
    };
    assert_tlc_or_stop_showing("INVARIANT Head", head, invariant, &[], stopped, method);
    let what = "INVARIANT Head beside a LOCAL INSTANCE Sequences";
    assert_tlc_or_stop_showing(what, &extending(head), invariant, &a, stopped, method);

    let using = [(
        "A",
        "---- MODULE A ----\nLOCAL INSTANCE Sequences\nUse == Head(<<9>>)\n====\n",
    )];
    let defining = |head: &str, value: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS A\nVARIABLE x\n{head}\nInit == x = {value}\n\
             Next == x' = x\nIsOne == x = 1\nIsNine == x = 9\nIsBoth == x = <<1, 9>>\n====\n"
        )
    };
    for (head, value, inv, others) in [
        ("Head == 1", "Head", "IsOne", &a),
        ("Head == 1", "Use", "IsNine", &using),
        ("Head == 1", "<<Head, Use>>", "IsBoth", &using),
        ("Head(s) == 1", "<<Head(<<9>>), Use>>", "IsBoth", &using),
    ] {
        assert_tlc_or_stop(
            &format!("{head} read as {value} beside a LOCAL INSTANCE Sequences"),
            &defining(head, value),
            &format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n"),
            others,
            Answer::Ok(1, 2),
        );
    }
    for head in ["Head == TRUE", "Head == FALSE", "Head == x = 0"] {
        assert_tlc_or_stop_showing(
            &format!("INVARIANT Head with {head} beside a LOCAL INSTANCE Sequences"),
            &defining(head, "0"),
            "INIT Init\nNEXT Next\nINVARIANT Head\n",
            &a,
            stopped,
            method,
        );
    }
}

/// TLC sorts a declared constant's cfg value, dropping its repeats, before the search. It keeps
/// the repeats a cfg value for a definition writes until something reads the set's order, and
/// `\cup` copies them until then, so ten entries of one member pass a limit of ten with one
/// member more. What sorts it first decides the answer, so a forced compiler stops on either.
/// Exits and counts are those of TLC 2026.11.28 with `-maxSetSize 10`
#[test]
fn a_definition_keeps_the_repeats_its_cfg_value_writes() {
    const TEN: &str = "{1, 1, 1, 1, 1, 1, 1, 1, 1, 1}";
    const LOW: &str = "---- MODULE Low ----\nD == {5}\nLowCup == D \\cup {2, 3}\n====\n";

    enum Repeats {
        /// Dropped before the search, by every backend
        Dropped,
        /// Dropped by the first definition TLC computes at startup
        DroppedByAReader,
        /// Counted
        Kept,
    }
    use Repeats::{Dropped, DroppedByAReader, Kept};

    let nested = format!("C = {{{TEN}}}");
    let kept_nested = format!("D = {{{TEN}}}");
    let cases = [
        ("declared", "CONSTANT C", "C", format!("C = {TEN}"), Dropped),
        (
            "declared, nested",
            "CONSTANT C",
            r"(CHOOSE s \in C : TRUE)",
            nested,
            Dropped,
        ),
        (
            "declared table",
            "CONSTANT F(_)",
            "F(1)",
            format!("F(1) = {TEN}"),
            Dropped,
        ),
        (
            "declared, shared with a definition",
            "CONSTANT C\nD == {5}",
            "D",
            format!("C = {TEN}\nCONSTANT D <- C"),
            Dropped,
        ),
        ("definition", "D == {5}", "D", format!("D = {TEN}"), Kept),
        (
            "definition, nested",
            "D == {5}",
            r"(CHOOSE s \in D : TRUE)",
            kept_nested,
            Kept,
        ),
        (
            "definition table",
            "F(x) == {5}",
            "F(1)",
            format!("F(1) = {TEN}"),
            Kept,
        ),
        ("Nat", "", "Nat", format!("Nat = {TEN}"), Kept),
        (
            "definition of one module",
            "INSTANCE Low",
            "LowCup",
            format!("D = [Low] {TEN}"),
            Kept,
        ),
        (
            "definition an unused definition reads",
            "D == {5}\nE == D",
            "D",
            format!("D = {TEN}"),
            DroppedByAReader,
        ),
        (
            "definition an unused tuple reads",
            "D == {5}\nE == <<D, 1>>",
            "D",
            format!("D = {TEN}"),
            DroppedByAReader,
        ),
    ];
    for (name, defs, set, value, repeats) in cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\n{defs}\nVARIABLE t\nInit == t = {{}}\n\
             Next == t = {{}} /\\ t' = {set} \\cup {{2, 3}}\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT {value}\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let compiler = matches!(backend, "jit" | "rustc");
            for (mode, (code, v)) in check_modes_with_args(
                &tla,
                &cfg,
                &[("Low", LOW)],
                backend,
                &["--max-set-size", "10"],
            ) {
                let at = format!("{name} on {mode}: {v}");
                match repeats {
                    Kept | DroppedByAReader if compiler => {
                        assert_eq!(code, Some(1), "{at}");
                        assert_eq!(v["result"], "stopped", "{at}");
                        let kind = match repeats {
                            DroppedByAReader => "runner",
                            Dropped | Kept => "generation",
                        };
                        assert_eq!(v["error"]["kind"], kind, "{at}");
                        assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
                    }
                    Dropped | DroppedByAReader => {
                        assert_eq!(code, Some(0), "{at}");
                        assert_eq!(counts(&v), (2, 2, 2), "{at}");
                    }
                    Kept => {
                        assert_eq!(code, Some(75), "{at}");
                        assert_eq!(stopped_counts(&v), (1, 1, 1), "{at}");
                    }
                }
            }
        }
    }
}

/// Asserts TLC, where its jar is at hand, exits `exit` on the spec `name` in `dir` and prints
/// `shown`
fn live_tlc_gives(dir: &std::path::Path, name: &str, flags: &[&str], exit: i32, shown: &str) {
    let Some(classpath) = crate::support::live_tlc::with_community() else {
        return;
    };
    let meta = tempfile::tempdir().expect("temp dir");
    let out = std::process::Command::new("java")
        .current_dir(dir)
        .arg("-cp")
        .arg(classpath)
        .args(["tlc2.TLC", "-workers", "1", "-metadir"])
        .arg(meta.path())
        .args(flags)
        .arg(name)
        .output()
        .expect("run TLC");
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(exit), "{name} {flags:?}: {text}");
    assert!(text.contains(shown), "{name} {flags:?}: {text}");
}

/// Asserts every backend gives `want` on module `name`, with the message `message` where one
/// is given
fn assert_checked_as(
    dir: &std::path::Path,
    name: &str,
    body: &str,
    cfg: &str,
    flags: &[&str],
    want: Verdict,
    message: Option<&str>,
) {
    let tla = format!("---- MODULE {name} ----\n{body}\n====\n");
    let (spec, conf) = crate::support::write_spec(dir, name, &tla, cfg);
    let flags: Vec<String> = flags.iter().map(|f| (*f).to_owned()).collect();
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, v) = crate::support::check(&spec, &conf, backend, &flags);
        let at = format!("{name} {flags:?} on {backend}: {cfg}");
        crate::support::assert_run(&at, code, &v, want);
        if let Some(message) = message {
            assert_eq!(v["error"]["message"], message, "{at}: {v}");
        }
    }
}

/// TLC loads no `_TLCTrace` under `-continue`, `-noGenerateSpecTE` or for a `*_TTrace*` spec,
/// so a cfg field naming the spec's own `Any` or `JavaTime` reads that definition (TLC
/// 2026.11, exit 0, 2 distinct, 4 generated) and a `<-` naming `Nat` is undefined (exit 151).
/// By default, and wherever the spec extends `TLC`, the field reads the Java method (exit
/// 151). `warpspec check` once loaded `_TLCTrace` under `--continue` and for such a spec too
#[test]
fn a_check_without_tlcs_trace_modules_reads_the_specs_own_definition() {
    const STATES: &str = "VARIABLE x\nInit == x \\in 0..1\nNext == x' = 1 - x";
    const COUNTS: &str = "4 states generated, 2 distinct states found";
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    for name in ["Any", "JavaTime"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {name}\n");
        let own = format!("EXTENDS Naturals\n{STATES}\n{name} == x < 30");
        let imported = format!("EXTENDS Naturals, TLC\n{STATES}");
        let method = format!(
            "The invariant of {name} is equal to <Java Method: public static tlc2.value.impl.Value tlc2.module.TLC.{name}()>"
        );
        for (root, tlc, check) in [
            ("M", &["-continue"][..], &["--continue"][..]),
            ("M_TTrace_1", &[][..], &[][..]),
        ] {
            assert_checked_as(dir, root, &own, &cfg, check, Verdict::Ok(2, 4), None);
            live_tlc_gives(dir, root, tlc, 0, COUNTS);
            let refused = Verdict::Error(151);
            assert_checked_as(dir, root, &imported, &cfg, check, refused, Some(&method));
            live_tlc_gives(dir, root, tlc, 151, &method);
        }
        let refused = Verdict::Error(151);
        assert_checked_as(dir, "M", &own, &cfg, &[], refused, Some(&method));
        live_tlc_gives(dir, "M", &[], 151, &method);
        for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
            let (code, text) = crate::support::tlc(dir, backend, &["-noGenerateSpecTE", "M"]);
            assert_eq!(code, Some(0), "{name} on {backend}: {text}");
            assert!(text.contains(COUNTS), "{name} on {backend}: {text}");
        }
        live_tlc_gives(dir, "M", &["-noGenerateSpecTE"], 0, COUNTS);
    }

    let failing = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nAny == x = 0";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Any\n";
    let violated = Verdict::Violated(12, "Any");
    assert_checked_as(dir, "M_TTrace_1", failing, cfg, &[], violated, None);
    let (spec, conf) = (dir.join("M_TTrace_1.tla"), dir.join("M_TTrace_1.cfg"));
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (_, v) = crate::support::check(&spec, &conf, backend, &[]);
        let (distinct, generated, _) = counts(&v);
        assert_eq!((distinct, generated), (2, 2), "{backend}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        let xs: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
        assert_eq!(xs, ["0", "1"], "{backend}: {v}");
    }
    live_tlc_gives(dir, "M_TTrace_1", &[], 12, "Invariant Any is violated.");
    live_tlc_gives(
        dir,
        "M_TTrace_1",
        &[],
        12,
        "2 states generated, 2 distinct states found",
    );

    let one = "VARIABLE x\nInit == x = 0\nNext == x' = x";
    let replaced = format!("{one}\nCONSTANT K(_)\nLen(s) == 7\nInv == x = 0 /\\ K(1) = 7");
    let cfg = format!("{CFG}CONSTANT K <- Len\n");
    let passed = Verdict::Ok(1, 2);
    assert_checked_as(dir, "M", &replaced, &cfg, &["--continue"], passed, None);
    live_tlc_gives(
        dir,
        "M",
        &["-continue"],
        0,
        "2 states generated, 1 distinct states found",
    );

    let undefined = format!("{one}\nCONSTANT K\nInv == K = K");
    let cfg = format!("{CFG}CONSTANT K <- Nat\n");
    let message = "The configuration file substitutes for K with the undefined identifier Nat.";
    let refused = Verdict::Error(151);
    assert_checked_as(
        dir,
        "M_TTrace_1",
        &undefined,
        &cfg,
        &[],
        refused,
        Some(message),
    );
    live_tlc_gives(dir, "M_TTrace_1", &[], 151, message);
}

/// TLC installs the annotated Java methods in the order of the override index, whatever order
/// the spec loads their modules in, so the root table's `AreConnectedIn` is
/// `UndirectedGraphs`' beside `Graphs`' either way (TLC 2026.11: exit 0, 1 distinct, 2
/// generated; negated, exit 12). warpspec once kept the method of the module loaded last
#[test]
fn the_override_index_decides_between_two_methods_of_one_name() {
    let dir = tempfile::tempdir().expect("temp dir");
    let dir = dir.path();
    let graph = "[node |-> {1,2}, edge |-> {{1,2}}]";
    let cfg = format!("{CFG}CONSTANT F <- AreConnectedIn\n");
    let method = "The constraint of SimplePath is equal to <Java Method: public static tlc2.value.impl.Value tlc2.overrides.UndirectedGraphs.simplePath(tlc2.value.impl.Value)>";
    for (first, second) in [
        ("UndirectedGraphs", "Graphs"),
        ("Graphs", "UndirectedGraphs"),
    ] {
        let root = |f: &str, inv: &str| {
            format!(
                "B == INSTANCE {first}\nA == INSTANCE {second}\nVARIABLE x\nInit == x = 0\n\
                 Next == x' = x\nF(a,b,c) == {f}\nInv == x = 0 /\\ {inv}F(2,1,{graph})"
            )
        };
        let holds = root("FALSE", "");
        assert_checked_as(dir, "M", &holds, &cfg, &[], Verdict::Ok(1, 2), None);
        live_tlc_gives(
            dir,
            "M",
            &[],
            0,
            "2 states generated, 1 distinct states found",
        );
        let fails = root("TRUE", "~");
        let violated = Verdict::Violated(12, "Inv");
        assert_checked_as(dir, "M", &fails, &cfg, &[], violated, None);
        live_tlc_gives(dir, "M", &[], 12, "Invariant Inv is violated");
        let named = "INIT Init\nNEXT Next\nCONSTRAINT SimplePath\n";
        let refused = Verdict::Error(151);
        assert_checked_as(dir, "M", &holds, named, &[], refused, Some(method));
        live_tlc_gives(dir, "M", &[], 151, method);
    }
}

/// A user module that repeats the text of a definition TLC computes in Java keeps its own
/// text: `G` of `U` beside `TLCExt` enumerates `Int` (TLC 2026.11, exit 75, 1 generated).
/// warpspec once ran `TLCExt`'s method for it and passed; it now refuses the two as distinct
/// declarations. The same text in two user modules, one module reached twice, and a repeat
/// nothing reads still answer
#[test]
fn a_repeated_text_beside_a_java_method_is_another_declaration() {
    let module = |name: &str, body: &str| format!("---- MODULE {name} ----\n{body}\n====\n");
    let root = |extends: &str, inv: &str| {
        module(
            "M",
            &format!("EXTENDS {extends}\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == {inv}"),
        )
    };
    let twin = module(
        "U",
        "EXTENDS Integers\nTLCFP(var) == CHOOSE i \\in Int: TRUE\nG(a) == TLCFP(a)",
    );
    let dir = tempfile::tempdir().expect("temp dir");
    let read = root("TLCExt, U", "G(x) = G(x)");
    std::fs::write(dir.path().join("U.tla"), &twin).expect("write a module");
    crate::support::write_spec(dir.path(), "M", &read, CFG);
    live_tlc_gives(
        dir.path(),
        "M",
        &[],
        75,
        "1 states generated, 1 distinct states found",
    );
    let others = [("U", twin.as_str())];
    assert_refused_everywhere("a read twin of TLCFP", &read, CFG, &others);
    const COUNTS: &str = "2 states generated, 1 distinct states found";
    let passes = |what: &str, spec: &str, others: &[(&str, &str)]| {
        let dir = tempfile::tempdir().expect("temp dir");
        for (name, text) in others {
            std::fs::write(dir.path().join(format!("{name}.tla")), text).expect("write a module");
        }
        crate::support::write_spec(dir.path(), "M", spec, CFG);
        live_tlc_gives(dir.path(), "M", &[], 0, COUNTS);
        assert_tlc_or_stop(what, spec, CFG, others, Answer::Ok(1, 2));
    };
    passes(
        "an unread twin of TLCFP",
        &root("TLCExt, U", "x = 0"),
        &others,
    );

    let text = "IsInjective(f) == \\A a,b \\in DOMAIN f : f[a] = f[b] => a = b\n\
                G(a) == IsInjective(a)";
    let (u, v) = (module("U", text), module("V", text));
    passes(
        "one text in two user modules",
        &root("U, V", "x = 0 /\\ G(<<1, 2>>)"),
        &[("U", &u), ("V", &v)],
    );
    let again = module("V", "EXTENDS Functions\nG(a) == IsInjective(a)");
    passes(
        "Functions reached twice",
        &root(
            "Functions, V",
            "x = 0 /\\ G(<<1, 2>>) /\\ IsInjective(<<1>>)",
        ),
        &[("V", &again)],
    );
}

/// A cfg field naming an annotated Java method reports the signature TLC prints (TLC
/// 2026.11, exit 151)
#[test]
fn an_annotated_java_method_is_shown_by_its_signature() {
    for (module, name, method) in [
        (
            "SequencesExt",
            "SetToSeq",
            "tlc2.value.impl.Value tlc2.overrides.SequencesExt.SetToSeq(tlc2.value.impl.Value)",
        ),
        (
            "TLCExt",
            "TLCNoOp",
            "tlc2.value.impl.Value tlc2.module.TLCExt.tlcNoOp(tlc2.value.impl.Value)",
        ),
        (
            "Functions",
            "IsInjective",
            "tlc2.value.impl.BoolValue tlc2.overrides.Functions.IsInjective(tlc2.value.impl.Value)",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {name}\n");
        let message =
            format!("The invariant of {name} is equal to <Java Method: public static {method}>");
        let dir = tempfile::tempdir().expect("temp dir");
        crate::support::write_spec(dir.path(), "M", &tla, &cfg);
        live_tlc_gives(dir.path(), "M", &[], 151, &message);
        assert_config_errors(&tla, &[(cfg, message)]);
    }
}
