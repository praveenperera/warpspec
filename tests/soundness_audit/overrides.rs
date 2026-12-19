//! TLC applies Java overrides only to matching declarations

use crate::startup_checks::{Answer, assert_tlc_or_stop};
use crate::support::{Verdict, assert_verdict};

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
    assert_verdict("string replacements", spec, CFG, &[], Verdict::Ok(1, 2));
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
    assert_verdict(
        "sequence fallback",
        spec,
        &format!("{CFG}CONSTANT SubSeqs <- Empty\n"),
        &[],
        Verdict::Ok(1, 2),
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
    assert_verdict("sequence predicates", spec, CFG, &[], Verdict::Ok(4, 5));

    for call in ["IsPrefix(x, <<>>)", "IsPrefix(<<>>, x)", "Contains(x, 1)"] {
        let spec = format!(
            "---- MODULE M ----\nEXTENDS SequencesExt\nVARIABLE x\nInit == x = [a |-> 1]\nNext == x' = x\nInv == {call}\n====\n"
        );
        assert_verdict(call, &spec, CFG, &[], Verdict::Error(75));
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
    assert_verdict(
        "source wrapper",
        spec,
        &format!("{CFG}CONSTANT RandomSetOfSubsets <- Draw\n"),
        &[],
        Verdict::Ok(1, 2),
    );
}

#[test]
fn random_wrapper_materializes_only_the_requested_entries() {
    use crate::support::{BACKENDS, tlc, write_spec};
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
        let (code, out) = tlc(dir.path(), backend, &["M"]);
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
    use crate::support::{BACKENDS, tlc, write_spec};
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
        let (code, out) = tlc(dir.path(), backend, &["M"]);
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
/// Inv (exit 12)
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
        ("function set", &function_set, &["(1 :> 200)"]),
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
