//! TLC applies Java overrides only to matching declarations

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
