//! Soundness regressions for lazy set emptiness (`SetCupValue`/`SetCapValue`/`SetDiffValue`/
//! `UnionValue`) across the interpreter, cold automatic selection, JIT and rustc

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_declined, forces_compiled};
use crate::harness::{AUTO_COLD, counts};
use crate::support::{check, modes, write_spec};

const ALL_BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

fn assert_clean_refusal(code: Option<i32>, v: &serde_json::Value, at: &str) {
    assert_eq!(code, Some(1), "{at}");
    assert_eq!(v["result"], "stopped", "{at}");
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
}

fn check_inv_across_backends(
    dir: &std::path::Path,
    name: &str,
    ext: &str,
    inv: &str,
    want_code: i32,
) {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS {ext}\nVARIABLE x\nInit == x = 0\nNext == x' = 0\nInv == {inv}\n====\n"
    );
    let (tla, cfg) = write_spec(
        dir,
        name,
        &tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    for backend in ALL_BACKENDS {
        for mode in modes(dir, name) {
            if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, &mode);
            let at = format!("{name} {backend} {mode:?}: {v}");
            if matches!(backend, "jit" | "rustc") && code == Some(1) {
                assert_clean_refusal(code, &v, &at);
                continue;
            }
            assert_eq!(code, Some(want_code), "{at}");
            if want_code == 0 {
                assert_eq!(v["result"], "ok", "{at}");
                let (d, g, _) = counts(&v);
                assert_eq!((d, g), (1, 2), "{at}");
            } else {
                assert_eq!(v["result"], "error", "{at}");
            }
        }
    }
}

/// `SetCupValue.isEmpty()` opens both enumerators before pulling from the left side, raising
/// `SUBSET {x, "a"}` normalization errors while short-circuiting a right-hand `SetDiffValue`
/// when the left side is non-empty
#[test]
fn lazy_cup_cap_diff_and_union_emptiness_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, inv) in [
        (
            "CupSubProdErr",
            r#"(((SUBSET {x, "a"}) \cup {{1}}) \X {}) = {}"#,
        ),
        (
            "CupSubRecSetErr",
            r#"[a : ((SUBSET {x, "a"}) \cup {{1}}), b : {}] = {}"#,
        ),
        (
            "CupSubFunSetErr",
            r#"[((SUBSET {x, "a"}) \cup {{1}}) -> {}] = {}"#,
        ),
        (
            "CupSubCardErr",
            r#"Cardinality((((SUBSET {x, "a"}) \cup {{1}}) \X {})) = 0"#,
        ),
        (
            "CupSubSubseteqErr",
            r#"(((SUBSET {x, "a"}) \cup {{1}}) \X {}) \subseteq {}"#,
        ),
        (
            "CupDiffLeftErr",
            r#"((((SUBSET {x}) \ (SUBSET {"a"})) \cup (SUBSET {1})) \X {}) = {}"#,
        ),
        (
            "UnionBadMemberErr",
            r#"((UNION {SUBSET {x, "a"}}) \X {}) = {}"#,
        ),
        (
            "CapBadLeftErr",
            r#"(((SUBSET {x, "a"}) \cap (SUBSET {})) \X {}) = {}"#,
        ),
    ] {
        check_inv_across_backends(dir.path(), name, "Naturals, FiniteSets", inv, 75);
    }

    for (name, inv) in [
        (
            "CupDiffRightOk",
            r#"(({{1}} \cup ((SUBSET {x}) \ (SUBSET {"a"}))) \X {}) = {}"#,
        ),
        (
            "CupEmptyFunSetOk",
            r#"(([Nat -> {}] \cup {{1}}) \X {}) = {}"#,
        ),
        (
            "CapOkLeft",
            r#"(((SUBSET {}) \cap (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
        (
            "DiffEmptyLeftOk",
            r#"(({} \ (SUBSET {x, "a"})) \X {}) = {}"#,
        ),
    ] {
        check_inv_across_backends(dir.path(), name, "Naturals, FiniteSets", inv, 0);
    }
}

/// A lazy read-ahead can either fault or succeed in TLC. Neither outcome is safe to
/// assume when the walk depends on whether an earlier operation listed a component
#[test]
fn uncertain_enumerator_read_ahead_stops_without_an_answer() {
    let dir = tempfile::tempdir().expect("temp dir");
    let check_stop = |name: &str, defs: &str| {
        let tla = format!(
            r#"---- MODULE {name} ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
F == {{s \in SUBSET {{x}} : IF s = {{}} THEN TRUE ELSE 1 \div 0 = 0}}
{defs}
====
"#
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ALL_BACKENDS {
            for mode in modes(dir.path(), name) {
                if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                    continue;
                }
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let at = format!("{name} {backend} {mode:?}: {v}");
                assert_clean_refusal(code, &v, &at);
                assert!(
                    v["stopped_bfs"].is_null() && v["compiled_bfs"].is_null(),
                    "{at}"
                );
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                if matches!(backend, "interp" | AUTO_COLD) {
                    assert_eq!(v["error"]["reason"], "unsettled", "{at}");
                }
            }
        }
    };
    for (name, set) in [
        ("ProductFilter", r"{0} \X F"),
        ("RecordFilter", "[a : F]"),
        ("FunctionFilter", "[{0} -> F]"),
    ] {
        check_stop(
            name,
            &format!(r"Next == x' \in ((({set}) \cup (SUBSET {{1}})) \X {{}})"),
        );
    }
    for (name, guard) in [
        ("SizedUnion", "Cardinality(U) = 2"),
        (
            "ComparedUnion",
            r"({{x, x + 1}} \X {x}) \subseteq {<<U, x>>}",
        ),
        (
            "NestedUnion",
            r"IsFiniteSet((({0} \X ({0} \X ((SUBSET {}) \cup (UNION SUBSET {U})))) \cup (SUBSET {1})) \X {})",
        ),
    ] {
        check_stop(
            name,
            &format!(
                r#"Check(U) == /\ {guard}
               /\ x' \in ((({{2}} \X (F \X U)) \cup (SUBSET {{1}})) \X {{}})
Next == Check(UNION SUBSET {{x, x + 1}})"#
            ),
        );
    }
}

/// Where a spec tests its predicate `T`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tested {
    Init,
    Next,
    Constraint,
    Invariant,
}

/// Checks `test`, whose `W` and the variable `w` are the model value `None` where `x` is 0 and a
/// set elsewhere, and `N` the integer 5 or a set. A forced compiled backend refuses for
/// `compiled` where it has no answer
fn check_operand(
    name: &str,
    test: &str,
    tested: &[Tested],
    inv: &str,
    compiled: Option<Decline>,
    want: Answer,
) {
    let dir = tempfile::tempdir().expect("temp dir");
    let at = |place| match tested.contains(&place) {
        true => "T",
        false => "TRUE",
    };
    let (init, next, constraint) = (at(Tested::Init), at(Tested::Next), at(Tested::Constraint));
    let tla = format!(
        r"---- MODULE {name} ----
EXTENDS Integers, Sequences, FiniteSets, TLC, FiniteSetsExt
CONSTANT None
VARIABLES x, k, w
C == {{2}}
Set(i) == CASE i = 0 -> None [] i = 1 -> {{1, 2}} [] OTHER -> {{3}}
W == Set(x)
N == IF x = 0 THEN 5 ELSE {{x}}
T == {test}
Init == x \in 0..2 /\ k = 0 /\ w = Set(x) /\ {init}
Next == {next} /\ k < 2 /\ k' = k + 1 /\ x' \in 0..2 /\ w' = Set(x')
Con == {constraint}
Inv == {inv}
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nCONSTANT None = None\nINVARIANT Inv\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n";
    let (tla, cfg) = write_spec(dir.path(), name, &tla, cfg);
    for backend in ALL_BACKENDS {
        for mode in modes(dir.path(), name) {
            if backend == "interp" && !mode.is_empty() {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, &mode);
            let at = format!("{name} {backend} {mode:?}");
            let forced = forces_compiled(backend) || !mode.is_empty();
            match compiled.filter(|_| forced) {
                Some(why) => assert_declined(&at, code, &v, why),
                None => assert_answer(&at, code, &v, &want),
            }
        }
    }
}

fn state(x: u32, k: u32, w: &str) -> serde_json::Value {
    serde_json::json!({"x": x.to_string(), "k": k.to_string(), "w": w})
}

/// `\cup`, `\cap` and `\` are computed at once only where an operand is `Reducible`
/// (`SetEnumValue`, `IntervalValue`). A model value or an integer is not, so `None \cup {2}` is
/// a `SetCupValue` that tests `{2}` first and never asks `None`
#[test]
fn a_member_found_first_never_asks_an_operand_that_is_no_set() {
    let test = r"
  /\ 2 \in (W \cup C)
  /\ 2 \in (C \cup W)
  /\ 2 \in (w \cup C)
  /\ 2 \in (N \cup C)
  /\ 2 \in ([a |-> W].a \cup C)
  /\ 2 \in ((W \cup C) \cup {7})
  /\ 2 \in (C \cup (W \cup {7}))
  /\ 2 \in (C \cup (w \cap W))
  /\ 2 \in (C \cup (W \ C))
  /\ 2 \in ((C \cup W) \cap ({2, 7} \cup W))
  /\ 1 \notin (({1} \cup W) \ ({1, 7} \cup W))
  /\ LET S == W \cup C IN 2 \in S";
    let trace = [0, 1, 2].map(|k| state(0, k, "None"));
    check_operand(
        "NonSetSkipped",
        test,
        &[Tested::Init, Tested::Next, Tested::Constraint],
        "k # 2",
        None,
        Answer::violated("Inv", (7, 13, 3), &trace),
    );
}

/// A test that reaches the operand fails there in every position, `{2}` of `None \cup {2}` and
/// `SUBSET {2}` of `(SUBSET {2}) \cup {1, 2}` having been asked first or last as TLC orders them
#[test]
fn a_member_asked_of_an_operand_that_is_no_set_is_tlcs_error() {
    let none = [state(0, 0, "None")];
    let pair = [state(1, 0, "{1, 2}")];
    for (name, test) in [
        ("CupLeft", r"1 \in (W \cup C)"),
        ("CupRight", r"1 \in (C \cup W)"),
        ("Cap", r"2 \in (W \cap w)"),
        ("Minus", r"2 \in (W \ C)"),
        ("EmptyCup", r"2 \in ((C \ C) \cup W)"),
    ] {
        for (at, inv, want) in [
            (
                Tested::Init,
                "TRUE",
                Answer::error(75, "init_evaluation", (0, 0, 0), &[]),
            ),
            (
                Tested::Next,
                "TRUE",
                Answer::error(75, "next_evaluation", (3, 3, 1), &none),
            ),
            (
                Tested::Constraint,
                "TRUE",
                Answer::error(75, "init_evaluation", (0, 3, 1), &none),
            ),
            (
                Tested::Invariant,
                "T => k # 1",
                Answer::invariant_error(75, "Inv", (1, 3, 1), &none),
            ),
        ] {
            let name = format!("{name}{at:?}");
            check_operand(&name, test, &[at], inv, None, want);
        }
    }
    let test = r"{2} \in ((SUBSET C) \cup w)";
    check_operand(
        "PowerInvariant",
        test,
        &[Tested::Invariant],
        "T => k # 1",
        None,
        Answer::invariant_error(75, "Inv", (2, 3, 1), &pair),
    );
    check_operand(
        "PowerNext",
        test,
        &[Tested::Next],
        "TRUE",
        None,
        Answer::error(75, "next_evaluation", (6, 6, 2), &pair),
    );
}

/// TLC never lists a set no test asks for, and a compiled search that would list it stops
/// without an answer rather than reporting the error of doing so. Operations that test
/// membership without listing the non-set operand are answered on every backend
#[test]
fn an_unlisted_set_of_an_operand_that_is_no_set_raises_nothing() {
    let trace = [0, 1].map(|k| state(0, k, "None"));
    let violation = Answer::violated("Inv", (4, 4, 2), &trace);
    for (name, test, compiled) in [
        (
            "InTuple",
            r"Len(<<W \cup C>>) = 1",
            Some(Decline::Runner("unsupported")),
        ),
        ("InUnion", r"2 \in (C \cup UNION {W, C})", None),
        ("InSubset", r"C \subseteq (W \cup C)", None),
        ("InEmptySubset", r"{} \subseteq (W \cup C)", None),
        (
            "FiltTuple",
            r"Len(<<{e \in W : TRUE}>>) = 1",
            Some(Decline::Runner("unsupported")),
        ),
        ("FiltUnion", r"2 \in (C \cup {e \in W : e > 0})", None),
        ("PowerTuple", r"Len(<<SUBSET W>>) = 1", None),
        ("FuncSetTuple", r"Len(<<[C -> W]>>) = 1", None),
        ("RecSetTuple", r"Len(<<[a : W]>>) = 1", None),
        ("ProdTuple", r"Len(<<W \X C>>) = 1", None),
        ("DomCup", r"2 \in DOMAIN [e \in (W \cup C) |-> 1]", None),
    ] {
        check_operand(
            name,
            test,
            &[Tested::Invariant],
            "T => k # 1",
            compiled,
            violation,
        );
    }
}

/// Listing a lazy set over a non-set raises TLC's evaluation error across `DOMAIN`, `TLCEval`,
/// lazy `\cap` enumeration (`SetCapValue$Enumerator`), and `FoldSet`, and a function body whose
/// domain reduces only when `W` is a set still runs its errors there
#[test]
fn listing_or_domain_of_lazy_non_set_matches_tlc_errors() {
    let none = [state(0, 0, "None")];
    for (name, test, want, compiled) in [
        (
            "DomCap",
            r"2 \in DOMAIN [e \in (W \cap w) |-> 1]",
            Answer::invariant_error(75, "Inv", (1, 3, 1), &none),
            None,
        ),
        (
            "DomMinus",
            r"2 \in DOMAIN [e \in (W \ C) |-> 1]",
            Answer::invariant_error(75, "Inv", (1, 3, 1), &none),
            None,
        ),
        (
            "DomDivZero",
            r"2 \in DOMAIN [e \in (W \cup C) |-> 1 \div 0]",
            Answer::invariant_error(75, "Inv", (2, 3, 1), &[]),
            None,
        ),
        (
            "TlcEvalCup",
            r"TLCEval(W \cup C) \subseteq 1..9",
            Answer::invariant_error(75, "Inv", (1, 1, 1), &none),
            None,
        ),
        (
            "BothCap",
            r"((W \cup C) \cap (W \cup C)) \subseteq 1..9",
            Answer::invariant_error(75, "Inv", (1, 3, 1), &none),
            None,
        ),
        (
            "IfBothCap",
            r"((IF x = 9 THEN {1} ELSE W \cup C) \cap (W \cup C)) \subseteq 1..9",
            Answer::invariant_error(75, "Inv", (1, 3, 1), &none),
            None,
        ),
        (
            "FiltBothCap",
            r"({e \in W : e < 9} \cap (W \cup C)) \subseteq 1..9",
            Answer::invariant_error(75, "Inv", (1, 3, 1), &none),
            None,
        ),
        (
            "FoldFilt",
            r"FoldSet(LAMBDA a, b : a + b, 0, {e \in W : e < 9}) < 99",
            Answer::invariant_error(75, "Inv", (1, 1, 1), &none),
            None,
        ),
    ] {
        check_operand(
            name,
            test,
            &[Tested::Invariant],
            "T => k # 1",
            compiled,
            want,
        );
    }
}

/// Checks `inv` and, from the second state on, `guard`, where the configuration binds the model
/// value `V` to itself: `V` is no set, and TLC only says so where it lists or tests it
fn check_model_value(name: &str, inv: &str, guard: &str, want: Answer) {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!(
        r"---- MODULE {name} ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {{a, b}}
W == {{1, a}}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 0 \/ {guard})
Inv == {inv}
====
"
    );
    let cfg = "CONSTANTS a = a\nb = b\nV = V\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (tla, cfg) = write_spec(dir.path(), name, &tla, cfg);
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_answer(&format!("{name} {backend}: {inv}"), code, &v, &want);
    }
}

fn steps(n: u32) -> Vec<serde_json::Value> {
    (0..n)
        .map(|x| serde_json::json!({"x": x.to_string()}))
        .collect()
}

/// Whole models a compiled search stopped on where TLC reports its evaluation error, the first
/// on every engine. TLC lists or tests the operand that is no set in each but the last, whose
/// product is no function and holds no model value at all
#[test]
fn a_model_value_listed_or_tested_as_a_set_is_tlcs_error() {
    let first = steps(1);
    for (name, inv, guard) in [
        (
            "ComparedFilters",
            r"[{e \in V : e = a} -> {e \in {} : e \in S}] = (V \ {<<e>> : e \in {a,1}})",
            r"(CHOOSE e \in S : TRUE) # {}",
        ),
        (
            "FunctionsInFilter",
            r"[(W \X {}) -> BOOLEAN] \subseteq {e \in {e \in V : e \in S} : TRUE}",
            r"(1..3) = ((IF x = 0 THEN (1..3) ELSE {}) \cup DOMAIN [e \in {a,1} |-> 1])",
        ),
        (
            "ChosenFromDomain",
            r"(CHOOSE e \in DOMAIN [e \in V |-> 1] : TRUE) # b",
            r"V \subseteq (UNION {{<<e>> : e \in {}}, (SUBSET W)})",
        ),
        (
            "PowersetMinusFilter",
            r"x \notin ((SUBSET {a,b}) \ {e \in V : e \in S})",
            r"TLCEval({e \in {a,1} : e # 1}) # {}",
        ),
        (
            "ProductOfDomain",
            r"Cardinality((DOMAIN [e \in S |-> 1] \X (V \X W))) < 9",
            r"IsFiniteSet(V)",
        ),
        ("EmptyProduct", r"{} = (V \X {})", "TRUE"),
        (
            "ProductOrFilter",
            r"(IF x = 0 THEN (S \X V) ELSE {e \in {} : e # 1}) = {e \in W : e # 1}",
            "TRUE",
        ),
        (
            "ProductOfEmptyDomain",
            r"(DOMAIN [e \in {} |-> 1] \X (W \ S)) \subseteq {<<e>> : e \in ({1,2} \X {})}",
            r"({<<e>> : e \in {}} \ DOMAIN [e \in W |-> 1]) \subseteq ({1,2} \cup (V \cap {a,b}))",
        ),
    ] {
        let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &first);
        check_model_value(name, inv, guard, want);
    }
}

/// A walk that fails on whichever member it reaches first fails in every order, so TLC's error
/// does not depend on how it holds the set. The order of sets of different sizes, and that of a
/// set's members once it is sorted, are TLC's own
#[test]
fn a_set_walk_that_fails_in_every_order_is_tlcs_error() {
    let first = steps(1);
    for (name, inv) in [
        (
            "PowersetInUnion",
            r"x \in UNION {{e \in {1,2} : e # 1}, SUBSET {a,1}}",
        ),
        ("MixedInUnion", r"{} \notin UNION {{a,1}, S}"),
        (
            "UnionCapPowerset",
            r"2 \in ((UNION {(1..3), {a,b}}) \cap (SUBSET {a,1}))",
        ),
        (
            "ChosenSubset",
            r"(IF x = 0 THEN S \X {a,1} ELSE {a,b} \ {a,1}) \subseteq DOMAIN [e \in V |-> 1]",
        ),
        (
            "SetsInFunctions",
            r"(SUBSET W) \subseteq {e \in [S -> {1}] : e \in S}",
        ),
        (
            "ListedMixedUnion",
            r"(UNION {UNION {(1..3), {1,2}}, SUBSET (1..3)}) = {a,1}",
        ),
        (
            "UnionMinusProduct",
            r"((UNION {(1..3), {1,2}}) \ ({} \X W)) \subseteq {a,1}",
        ),
        (
            "UnionOfModelValue",
            r"({1} \X UNION {{1}, V}) = ({2} \X {3})",
        ),
        ("FiniteCup", r"IsFiniteSet(V \cup {1})"),
        ("FiniteCap", r"IsFiniteSet((1..3) \cap V)"),
        ("InfiniteCap", r"IsFiniteSet(Nat \cap Nat)"),
    ] {
        let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &first);
        check_model_value(name, inv, "TRUE", want);
    }
}

/// The neighbors of those that TLC answers: a walk that ends at the member it looks for, a set
/// only compared with a model value, and a lazy set asked whether it is finite, which it asks of
/// its operands and lists nothing
#[test]
fn a_set_walk_that_ends_before_a_failing_member_is_answered() {
    for (name, inv) in [
        ("IntegerInUnion", r"x + 1 \in UNION {SUBSET {a,1}, {1,2,3}}"),
        ("FirstOutside", r#"~({a,1} \subseteq {"s"})"#),
        (
            "FunctionsOutside",
            r"~([(1..3) -> BOOLEAN] \subseteq UNION {[{a,1} -> {1}], {<<e>> : e \in {}}})",
        ),
        (
            "ChosenFunction",
            r"(CHOOSE e \in [{1,2} -> UNION {(1..3), {1,2}}] : TRUE) # <<1, a>>",
        ),
        (
            "FiniteUnion",
            r"IsFiniteSet([{1,2} -> BOOLEAN] \cup UNION {(1..3), {1,2}})",
        ),
        ("InfiniteCup", r"~IsFiniteSet(Nat \cup V)"),
        (
            "ComparedModelValue",
            r"TLCEval(IF x = 0 THEN [W -> {1}] ELSE DOMAIN [e \in V |-> 1]) # {}",
        ),
        (
            "ChosenFunctionSet",
            r"Cardinality([(IF x = 0 THEN 1..3 ELSE S) -> (IF x = 0 THEN W ELSE 1..3)]) < 10",
        ),
    ] {
        check_model_value(name, inv, "TRUE", Answer::passed((3, 3, 3)));
    }
}

/// TLC compares the sizes of two sets it lists before their members, so sets of different sizes
/// are unequal whatever kinds they hold. Sets of one size fail on the first members they do not
/// share, and two powersets are compared by what they are powersets of
#[test]
fn sets_of_different_sizes_are_unequal_whatever_they_hold() {
    for (name, inv) in [
        (
            "ChosenSizes",
            r"(IF x = 0 THEN {1,2} ELSE {a}) # SUBSET {a,1}",
        ),
        ("FixedSizes", r"{1,2} # {{}, {a}, {1}}"),
        (
            "UnionSizes",
            r"(UNION {SUBSET {a,1}, SUBSET S}) # (IF x = 0 THEN W ELSE {1,2})",
        ),
        (
            "FunctionSizes",
            r"(SUBSET [1..2 -> BOOLEAN]) # {<<e>> : e \in {a,1}}",
        ),
    ] {
        check_model_value(name, inv, "TRUE", Answer::passed((3, 3, 3)));
    }
    let first = steps(1);
    for (name, inv) in [
        ("EqualSizes", r"(IF x = 0 THEN {1,2} ELSE {a}) # {{}, {1}}"),
        (
            "ListedNonSet",
            r"(IF x = 0 THEN 1..3 ELSE W) = UNION {V \ V, {1,2} \cup V}",
        ),
        ("PowersetBases", r"(SUBSET {1}) # SUBSET {{}}"),
    ] {
        let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &first);
        check_model_value(name, inv, "TRUE", want);
    }
}

/// Checks formulas that hold in every state, and those whose evaluation is TLC's error, each as
/// an invariant of the first state and as a guard of the second, which no engine but the one
/// asked for evaluates
fn check_formulas(hold: &[(&str, &str)], fail: &[(&str, &str)]) {
    for (name, formula) in hold {
        check_model_value(name, formula, formula, Answer::passed((3, 3, 3)));
    }
    let (first, both) = (steps(1), steps(2));
    for (name, formula) in fail {
        let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &first);
        check_model_value(name, formula, "TRUE", want);
        let want = Answer::error(75, "next_evaluation", (2, 2, 2), &both);
        check_model_value(name, "TRUE", formula, want);
    }
}

/// `UnionValue` keeps a `UNION` with a member that is no set lazy and asks its parts one by one,
/// in the order its sorted set of sets gives them, and the model value comes first
#[test]
fn a_union_with_a_member_that_is_no_set_fails_where_tlc_asks_it() {
    check_formulas(
        &[
            ("UnionKept", r"Len(<<UNION {V, {1,2}}>>) = 1"),
            ("UnionOfNothing", r"{} \subseteq UNION {V, {1,2}}"),
            (
                "UnionUnasked",
                r"(IF x < 3 THEN {} ELSE {a}) \subseteq UNION {W \X S, SUBSET V}",
            ),
        ],
        &[
            ("UnionMember", r"1 \in UNION {{<<e>> : e \in {}}, V}"),
            ("UnionSubset", r"{1} \subseteq UNION {V, {1,2}}"),
            ("UnionPowerset", r"{a} \in SUBSET (UNION {V, S})"),
            (
                "UnionOfLazySets",
                r"a \notin UNION {V \cap {1,2}, {e \in V : e \in S}}",
            ),
        ],
    );
    let both = steps(2);
    let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &both);
    let inv = r"(IF x = 0 THEN {} ELSE {a}) \subseteq UNION {W \X S, SUBSET V}";
    check_model_value("UnionAskedLater", inv, "TRUE", want);
}

/// TLC sorts the domain of a quantifier, a `CHOOSE` and a set map before it takes a member, which
/// fails on two kinds whatever the body does. A filter takes the members as the set gives them, and
/// a subset test does too, so it ends at the first member outside
#[test]
fn a_sorted_domain_of_two_kinds_fails_and_an_unsorted_walk_does_not() {
    check_formulas(
        &[
            (
                "FilteredKinds",
                r"{} = {e \in (1..2) \cup SUBSET {a} : FALSE}",
            ),
            (
                "CountedFilter",
                r"Cardinality({5} \cup {e \in (1..2) \cup SUBSET {a} : FALSE}) = 1",
            ),
            (
                "QuantifiedFilter",
                r"\A e \in {e \in (1..2) \cup SUBSET {a} : FALSE} : FALSE",
            ),
            (
                "SubsetOutsideFirst",
                r"~((UNION {W \ S, {a,1} \X {a,1}}) \subseteq S)",
            ),
        ],
        &[
            ("QuantifiedKinds", r"\A e \in (1..2) \cup SUBSET {a} : TRUE"),
            (
                "QuantifiedFunctions",
                r"\A e \in S \cup [{a} -> {1}] \cup {1} : TRUE",
            ),
            ("MappedKinds", r"{1 : e \in (1..2) \cup SUBSET {a}} = {1}"),
            (
                "QuantifiedTuples",
                r"\A e \in ({<<e>> : e \in {a,b}} \cup [{a,1} -> BOOLEAN]) : e # {a}",
            ),
            ("PowersetKinds", r"{1} # SUBSET ((1..2) \cup SUBSET {a})"),
            (
                "FilterFails",
                r"Cardinality({e \in (1..2) \cup SUBSET {a} : e = 1}) = 1",
            ),
            ("LiteralSubset", r"~({1, {a}} \subseteq W)"),
            (
                "SubsetFailsFirst",
                r"~((UNION {1..2, SUBSET {a}}) \subseteq S)",
            ),
        ],
    );
}

/// `TupleValue.equals` compares the sizes, then walks the keys of the function: one that is no
/// integer is TLC's error and one that is another index settles it
#[test]
fn a_tuple_and_a_function_are_compared_by_size_then_by_key() {
    check_formulas(
        &[
            ("OtherSize", r"<<1>> # [e \in S |-> 1]"),
            ("OtherIndex", r"<<1,a>> # [e \in {1,3} |-> 1]"),
        ],
        &[
            ("ModelKey", r"<<1,a>> # [e \in S |-> 1]"),
            ("ModelKeyInSet", r"[S -> {1}] # {<<1,a>>}"),
        ],
    );
}

/// The first members two listed sets of one size do not share settle whether they are equal
#[test]
fn sets_of_one_size_differ_at_their_first_unshared_member() {
    check_formulas(
        &[
            ("ModelAgainstTuple", r"{<<1>>, a} # {2, b}"),
            (
                "ModelAgainstPowersetTuple",
                r"{<<e>> : e \in SUBSET S} # ((W \cup 1..3) \cup {e \in {1,2} : e # 1})",
            ),
            (
                "ComputedSides",
                r"DOMAIN [e \in {<<e>> : e \in W} |-> 1] # (IF x = 0 THEN 1..3 ELSE {a,1})",
            ),
        ],
        &[("SetAgainstInteger", r"{<<e>> : e \in {1}} # {2}")],
    );
}

/// `SetOfTuplesValue` asks each factor whether it is empty before it lists any. A powerset
/// answers that without its base, and a model value cannot
#[test]
fn a_product_asks_each_factor_whether_it_is_empty_first() {
    check_formulas(
        &[
            ("EmptyAfterPowerset", r"(SUBSET V) \X {} = {}"),
            ("EmptyBeforePowerset", r"{} \X (SUBSET V) = {}"),
        ],
        &[
            ("PowersetListed", r"(SUBSET V) \X {1} = {}"),
            ("ModelValueAsked", r"(V \X {}) = {}"),
        ],
    );
    let both = steps(2);
    let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &both);
    let inv = r"(SUBSET V) \X (IF x = 0 THEN {} ELSE {1}) = {}";
    check_model_value("PowersetListedLater", inv, "TRUE", want);
}

/// A set TLC lists is tested as it is, whatever order the members on the left come in, and the
/// empty set refuses no kind of member
#[test]
fn a_subset_test_against_a_listed_set_does_not_doubt_it() {
    check_formulas(
        &[
            ("OutsideEmpty", r"~(({1,2} \X {1,2}) \subseteq {})"),
            (
                "OutsideEmptyCap",
                r"~(({1,2} \X {1,2}) \subseteq ({a,1} \cap {}))",
            ),
        ],
        &[("PowersetAgainstInteger", r"(SUBSET {1,2}) \subseteq {1}")],
    );
}

/// An `IF` between two sets TLC holds in different forms tests a member as the form it chose does
#[test]
fn a_member_is_tested_in_the_form_an_if_chose() {
    check_formulas(
        &[
            (
                "FunctionSets",
                r"b \notin (IF x = 0 THEN [{a,b} -> {1}] ELSE [V -> BOOLEAN])",
            ),
            (
                "FunctionSetOrUnion",
                r"~({1,2} \subseteq (IF x = 9 THEN [(1..3) -> BOOLEAN] ELSE ({a,1} \cup W)))",
            ),
            ("FoundFirst", r"2 \in (IF x = 9 THEN 1..3 ELSE {2} \cup V)"),
        ],
        &[
            ("AskedLast", r"1 \in (IF x = 9 THEN 1..3 ELSE {2} \cup V)"),
            ("OneNoSet", r"1 \in (IF x < 9 THEN V ELSE {2} \cup V)"),
        ],
    );
}

/// `DOMAIN` of a function constructor is the set it is written over, so TLC's error for a
/// `UNION` with a member that is no set comes only once it lists or asks that domain
#[test]
fn the_domain_over_a_union_with_no_set_fails_once_asked() {
    check_formulas(
        &[(
            "DomainKept",
            r"Len(<<DOMAIN [e \in (UNION {S,V}) |-> 1 \div 0]>>) = 1",
        )],
        &[
            ("DomainMember", r"a \in DOMAIN [e \in (UNION {S,V}) |-> 1]"),
            (
                "DomainQuantified",
                r"\A e \in DOMAIN [e \in (UNION {S,V}) |-> 1] : TRUE",
            ),
            (
                "DomainChosen",
                r"(CHOOSE e \in DOMAIN [e \in (UNION {S,V}) |-> 1] : TRUE) # 1",
            ),
        ],
    );
}

/// TLC sorts the domain of a set of functions to list it. It asks whether the domain and the
/// range are empty first, and `Cardinality` lists neither where the range has one member
#[test]
fn a_function_set_over_two_kinds_fails_only_where_tlc_lists_it() {
    check_formulas(
        &[
            (
                "OneFunction",
                r"Cardinality([((1..2) \cup SUBSET {a}) -> {1}]) = 1",
            ),
            ("OneOverLiteral", r"Cardinality([{1, {}} -> {1}]) = 1"),
            (
                "NoFunction",
                r"Cardinality([((1..2) \cup SUBSET {a}) -> {}]) = 0",
            ),
            (
                "NoFunctionBound",
                r"\A e \in [((1..2) \cup SUBSET {a}) -> {}] : FALSE",
            ),
        ],
        &[
            (
                "Counted",
                r"Cardinality([((1..2) \cup SUBSET {a}) -> {1,2}]) > 0",
            ),
            (
                "SortedUnion",
                r"Cardinality([({1,2} \cup {{}}) -> {1}]) = 1",
            ),
            (
                "Compared",
                r"{<<1,2,3,4>>} # [((1..2) \cup SUBSET {a}) -> {1}]",
            ),
            (
                "Bound",
                r"\A e \in [((1..2) \cup SUBSET {a}) -> {1}] : TRUE",
            ),
            (
                "RangeNoSet",
                r"Cardinality([((1..2) \cup SUBSET {a}) -> V]) > 0",
            ),
        ],
    );
}

/// Sorting compares each two members that end up next to each other. TLC fails on any order
/// where two of them hold different kinds at their first difference, and passes where that comes
/// only after an earlier difference
#[test]
fn a_clash_inside_the_members_of_a_domain_fails_only_where_sorting_reaches_it() {
    check_formulas(
        &[
            ("TupleApart", r"\A e \in {<<1,2>>, <<2,{}>>} : TRUE"),
            (
                "RecordApart",
                r"\A e \in {[a |-> 1, b |-> {}], [a |-> 2, b |-> 1]} : TRUE",
            ),
            ("LengthApart", r"\A e \in {<<>>, <<{}>>, <<1,2>>} : TRUE"),
            ("ModelApart", r"\A e \in {<<a,2>>, <<b,{}>>} : TRUE"),
        ],
        &[
            ("TupleClash", r"\A e \in {<<1>>, <<{}>>} : TRUE"),
            (
                "TupleClashBetween",
                r"\A e \in {<<1,2>>, <<2,{}>>, <<1,{}>>} : TRUE",
            ),
            ("RecordClash", r"\E e \in {[a |-> 1], [a |-> {}]} : TRUE"),
            ("SetClash", r"\A e \in {{1}, {{}}, {1,2}} : TRUE"),
            ("Chosen", r"(CHOOSE e \in {<<1>>, <<{}>>} : TRUE) # 1"),
            ("Mapped", r"{e[1] : e \in {<<1>>, <<{}>>}} # {}"),
            ("Compared", r"{<<1>>, <<{}>>} # {}"),
            (
                "Product",
                r"\A e \in ({1} \X ((1..2) \cup SUBSET {a})) : TRUE",
            ),
        ],
    );
}

/// TLC sorts an enumerated set as it opens it, before it tests a member, so a filter that keeps
/// none still fails on a base it cannot sort, as does a set TLC keeps around such a base. Its
/// size alone tells whether the base is empty
#[test]
fn a_base_is_sorted_before_a_filter_tests_its_members() {
    check_formulas(
        &[
            ("EmptyBySize", r"({<<1>>, <<{}>>} \X {}) = {}"),
            ("FactorsBySize", r"(({<<1>>, <<{}>>} \X {1}) \X {}) = {}"),
            (
                "CountedBySize",
                r"Cardinality([{<<1>>, <<{}>>} -> {1}]) = 1",
            ),
        ],
        &[
            ("KeepsNone", r"{e \in {<<1>>, <<{}>>} : FALSE} = {}"),
            (
                "KeepsNoRecord",
                r"{e \in {<<a>>, [a |-> {}], a} : FALSE} = {}",
            ),
            (
                "KeptFactor",
                r"({e \in {<<1>>, <<{}>>} : FALSE} \X {1}) = {}",
            ),
            (
                "KeptUnion",
                r"{e \in ((SUBSET {1}) \cup {<<1>>, <<{}>>}) : FALSE} = {}",
            ),
            (
                "OpenedUnion",
                r"(((SUBSET {1}) \cup {<<1>>, <<{}>>}) \X {}) = {}",
            ),
            (
                "ProductBase",
                r"{e \in ({<<1>>, <<{}>>} \X {1}) : FALSE} = {}",
            ),
            ("Subset", r"{<<1>>, <<{}>>} \subseteq {}"),
            (
                "Counted",
                r"Cardinality([({<<1>>, <<{}>>} \cup SUBSET {1}) -> {1}]) = 1",
            ),
        ],
    );
}

/// A product asks each factor for a first member before it lists any, and a `\cup` TLC keeps
/// opens its right operand without a test of its members while the left one has some
#[test]
fn a_factor_is_listed_only_once_no_factor_is_empty() {
    check_formulas(
        &[
            ("TwoKindsByNone", r"(((1..2) \cup SUBSET {a}) \X {}) = {}"),
            (
                "NestedByNone",
                r"(({1} \X ((1..2) \cup SUBSET {a})) \X {}) = {}",
            ),
            (
                "RecordByNone",
                r"[a : ((1..2) \cup SUBSET {a}), b : {}] = {}",
            ),
            ("PowersetOpened", r"(({1} \cup (SUBSET S)) \X {}) = {}"),
        ],
        &[
            ("TwoKindsByOne", r"(((1..2) \cup SUBSET {a}) \X {1}) # {}"),
            ("FilterOfNoSet", r"(({1} \cup {e \in V : TRUE}) \X {}) = {}"),
            ("UnionOfNoSet", r"(({1} \cup (S \cup V)) \X {}) = {}"),
        ],
    );
}

/// TLC evaluates every operand before it lists one, so an error in a later operand comes before
/// that of an earlier one that is no set
#[test]
fn an_operand_is_evaluated_before_an_earlier_one_is_listed() {
    for (name, formula) in [
        ("Union", r"((S \cup V) \cup {1 \div 0}) = {}"),
        ("Product", r"((S \cup V) \X {1 \div 0}) = {}"),
        ("Functions", r"[(S \cup V) -> {1 \div 0}] = {}"),
        ("Records", r"[a : (S \cup V), b : {1 \div 0}] = {}"),
        (
            "TwoKinds",
            r"(((1..2) \cup SUBSET {a}) \cup {1 \div 0}) = {}",
        ),
    ] {
        let both = steps(2);
        check_model_value(
            name,
            "TRUE",
            formula,
            Answer::error(255, "next_evaluation", (2, 2, 2), &both),
        );
    }
}

/// A part of a set TLC keeps gives no error and keeps no run from its answer until something tests
/// or lists it, whatever its members. Making a `UNION` of enumerations compares theirs at once
#[test]
fn a_part_no_value_holds_matters_only_once_it_is_tested() {
    check_formulas(
        &[
            ("LiteralFirst", r"V \in ((V \ {1}) \cup {<<1, {}>>, 1, V})"),
            ("WrittenOrder", r"2 \in ((V \ {1}) \cup {2, <<1, {}>>, V})"),
            ("UnionOfSets", r"[{} -> UNION {{1}, {2}}] # {}"),
        ],
        &[
            ("TwoOfNoSet", r"([a : (1..2) \X V, b : V]) \subseteq {1}"),
            ("ErrorFirst", r"2 \in ((V \ {1}) \cup {<<1, {}>>, 2})"),
            ("UnionMadeAtOnce", r"[{} -> UNION {{1}, {{}}}] = {}"),
            ("FunctionsUnlike", r"[V -> 1..2] # {1 \div 2}"),
            (
                "AfterChosen",
                r"\A e \in ((IF x = 0 THEN 1..2 ELSE BOOLEAN) \X (BOOLEAN \cup V)) : TRUE",
            ),
        ],
    );
}

/// `IsFiniteSet` asks each part and lists none, so members TLC could not sort do not matter to
/// it. A product ends at its first empty factor
#[test]
fn asking_whether_a_set_is_finite_sorts_nothing() {
    check_formulas(
        &[
            ("TwoKinds", r"IsFiniteSet({1, {}})"),
            ("Powerset", r"IsFiniteSet(SUBSET {1, {}})"),
            ("Product", r"IsFiniteSet({1, {}} \X {1})"),
            ("EndsAtEmpty", r"IsFiniteSet({} \X V)"),
            ("NoArguments", r"IsFiniteSet([{} -> V])"),
        ],
        &[
            ("NestedUnion", r"IsFiniteSet(S \cup (BOOLEAN \cup V))"),
            ("PowersetOfNoSet", r"IsFiniteSet(SUBSET (SUBSET V))"),
            ("AskedBeforeEmpty", r"IsFiniteSet(V \X {})"),
            ("Functions", r"IsFiniteSet([1..2 -> V])"),
            ("FilterSorts", r"IsFiniteSet({e \in {1, {}} : TRUE})"),
            ("UnionOfOne", r"IsFiniteSet(UNION {{1, {}}})"),
        ],
    );
}

/// `IsFiniteSet` asks the set that TLC has: the one an `IF` or a `CASE` chose, each operand of an
/// operation it keeps lazily, each set of a `UNION` once it has sorted them, and the elements of
/// `Seq`, which is finite only over no elements at all
#[test]
fn asking_whether_a_set_is_finite_asks_the_sets_it_is_made_of() {
    check_formulas(
        &[
            ("OtherBranch", r"IsFiniteSet(IF x = 9 THEN V ELSE {1})"),
            (
                "OtherGuard",
                r"IsFiniteSet(CASE x = 9 -> V [] OTHER -> {1})",
            ),
            (
                "ChosenOperand",
                r"IsFiniteSet({2} \cup (IF x = 9 THEN V ELSE {1}))",
            ),
            (
                "ComputedAtOnce",
                r"IsFiniteSet({2} \cap (IF x = 9 THEN V ELSE {1}))",
            ),
            ("SequencesOfOne", r"~IsFiniteSet(Seq({1}))"),
            ("SequencesOfNone", r"IsFiniteSet(Seq({}))"),
            ("SequencesOfAll", r"~IsFiniteSet(Seq(Nat))"),
            ("InfiniteFactor", r"~IsFiniteSet(Nat \X (UNION {{1}}))"),
            ("UnionOfInfinite", r"~IsFiniteSet(UNION {Nat})"),
        ],
        &[
            ("SequencesOfNoSet", r"IsFiniteSet(Seq(V))"),
            (
                "SequencesOfChoice",
                r"IsFiniteSet(Seq(IF x < 9 THEN V ELSE {1}))",
            ),
            ("ThisBranch", r"IsFiniteSet(IF x < 9 THEN V ELSE {1})"),
            (
                "FunctionsOverNoSet",
                r"IsFiniteSet(IF x = 9 THEN UNION {{a, b}, W} ELSE [V -> BOOLEAN])",
            ),
            (
                "LeftChoice",
                r"IsFiniteSet((IF x < 9 THEN V ELSE {1}) \cup {2})",
            ),
            (
                "RightChoice",
                r"IsFiniteSet({2} \cup (CASE x = 9 -> {1} [] x < 9 -> V))",
            ),
            (
                "FilteredChoice",
                r"IsFiniteSet({e \in (IF x < 9 THEN V ELSE {1}) : e = 1})",
            ),
            (
                "FilteredOperation",
                r"IsFiniteSet({e \in ({a, b} \cup V) : e = a})",
            ),
            (
                "TestedAtOnce",
                r"IsFiniteSet({2} \cap (IF x < 9 THEN V ELSE {1}))",
            ),
            ("UnionOfNoSet", r"IsFiniteSet(UNION {V})"),
            (
                "UnionOfOperations",
                r"IsFiniteSet(UNION {({a, b} \cup W), (V \ V)})",
            ),
            ("UnionSortsNat", r"IsFiniteSet(UNION {Nat, {1}})"),
        ],
    );
}

/// A product over a chosen factor that is no set, and a set tested against a filter an `IF` chose
#[test]
fn a_chosen_operand_that_is_no_set_fails_where_tlc_lists_it() {
    check_formulas(
        &[
            (
                "OtherFactor",
                r"((IF x = 9 THEN V ELSE (1..3)) \X {1, 2}) # {e \in ((1..3) \cap (1..3)) : e \in S}",
            ),
            (
                "OtherFilter",
                r"~({1, 2} \subseteq (IF x = 9 THEN {e \in V : TRUE} ELSE {1}))",
            ),
        ],
        &[
            (
                "ChosenFilter",
                r"(UNION {(1..3), W}) \subseteq (IF x = 9 THEN ({a, 1} \cup {}) ELSE {e \in V : e \in S})",
            ),
            (
                "ThisFilter",
                r"{1, 2} \subseteq (IF x < 9 THEN {e \in V : TRUE} ELSE {1})",
            ),
        ],
    );
    let first = steps(1);
    for (name, inv) in [
        (
            "ListedFactor",
            r"((IF x = 0 THEN V ELSE (1..3)) \X {1, 2}) = {e \in ((1..3) \cap (1..3)) : e \in S}",
        ),
        (
            "WalkedFactor",
            r"((IF x = 0 THEN V ELSE W) \X (IF x = 0 THEN {a, 1} ELSE S)) \subseteq [((1..3) \ {1, 2}) -> BOOLEAN]",
        ),
    ] {
        let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &first);
        check_model_value(name, inv, "TRUE", want);
    }
}

/// TLC keeps a function over no set as it was written and converts it only to compare it, apply
/// it past its domain test or hand it to a sequence operator, which is when it lists the domain
#[test]
fn a_function_over_no_set_fails_where_tlc_converts_it() {
    check_formulas(
        &[
            ("AgainstModelValue", r"V # [k \in V |-> 0]"),
            ("DomainOnly", r"DOMAIN [k \in V |-> 0] # {}"),
            ("AskedFirst", r"[k \in {1} \cup V |-> 2][1] = 2"),
            ("HeldItem", r"<<[k \in V |-> 0], 1>>[2] = 1"),
            (
                "ChosenBranch",
                r"[k \in IF x = 7 THEN V ELSE {1} |-> 0] = <<0>>",
            ),
        ],
        &[
            ("AgainstTuple", r"[k \in V |-> 0] # <<0>>"),
            ("TupleAgainst", r"<<0>> # [k \in V |-> 0]"),
            ("AgainstItself", r"[k \in V |-> 0] = [k \in V |-> 0]"),
            ("Applied", r"[k \in V |-> 0][1] = 0"),
            (
                "AppliedChoice",
                r"(IF x < 9 THEN [k \in V |-> 0] ELSE <<>>)[1] = 0",
            ),
            ("Updated", r"[[k \in V |-> 0] EXCEPT ![1] = 2][1] = 2"),
            ("SequenceOf", r"Len([k \in V |-> 0]) = 0"),
            ("InSequences", r"[k \in V |-> 0] \in Seq({0})"),
            ("InLiteral", r"<<0>> \in {[k \in V |-> 0]}"),
            ("InSortedSet", r"[k \in V |-> 0] \in S"),
            (
                "Entries",
                r"[j \in S |-> [k \in V |-> 0]] = [j \in S |-> [k \in V |-> 0]]",
            ),
            ("Field", r"[a |-> [k \in V |-> 0]].a # <<0>>"),
            ("Item", r"<<[k \in V |-> 0], 1>>[1] = <<1>>"),
            ("Member", r"\A f \in {[k \in V |-> 0]} : f # <<0>>"),
        ],
    );
}

/// A function over no set that a tuple or a record written out holds is the one TLC selects, and
/// it lists the domain only once it compares it with anything but a model value
#[test]
fn a_selected_function_over_no_set_fails_where_tlc_converts_it() {
    check_formulas(
        &[
            (
                "DroppedUnbuilt",
                r"Len(<<[i \in (IF x = 9 THEN {} ELSE V), j \in {1} |-> 1 \div 0]>>) = 1",
            ),
            (
                "DroppedRange",
                r"Len(<<[i \in (IF x < 9 THEN 1..x ELSE V) |-> i]>>) = 1",
            ),
            ("EarlierItems", r"<<a, [k \in V |-> 0]>> # <<b, 1>>"),
            (
                "AgainstModelValue",
                r"V # [i \in (IF x < 9 THEN {1} ELSE V), j \in {1} |-> i]",
            ),
        ],
        &[
            ("SelectedItem", r"<<[k \in V |-> 0]>>[1] = 1"),
            ("MemberOfItem", r"a \in {<<[k \in V |-> 0]>>[1]}"),
            ("LastItem", r"<<1, [k \in V |-> 0]>>[2] \in {1}"),
            (
                "SelectedField",
                r"[a |-> [k \in V |-> 0], b |-> 1].a = [b |-> 1]",
            ),
            ("Updated", r"[[k \in V |-> 0] EXCEPT ![1] = 2] = <<1>>"),
            ("Named", r"\E f \in {<<[k \in V |-> 0]>>[1]} : f = a"),
            ("SortedTogether", r"{<<[k \in V |-> 0]>>[1], 1} # {}"),
            ("FirstItems", r"<<[k \in V |-> 0], a>> = <<a, 1>>"),
            ("TupleAgainstNumber", r"<<[k \in V |-> 0]>> = 1"),
            ("SetAgainstTuple", r"{1} = <<[k \in V |-> 0]>>"),
            (
                "SetAgainstEntries",
                r"{} = [k \in 1..2 |-> [j \in V |-> 0]]",
            ),
        ],
    );
    // the error of an entry TLC builds, which it reports with no trace for an initial state
    let (name, entry) = (
        "DroppedEntry",
        r"Len(<<[i \in (IF x < 9 THEN {1} ELSE V) |-> 1 \div 0]>>) = 1",
    );
    let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &[]);
    check_model_value(name, entry, "TRUE", want);
    let both = steps(2);
    let want = Answer::error(75, "next_evaluation", (2, 2, 2), &both);
    check_model_value(name, "TRUE", entry, want);
}

/// The message of a comparison with a function TLC cannot list shows the function as it was
/// written. It is no reason to stop
#[test]
fn a_module_set_compared_with_a_function_over_no_set_is_tlcs_error() {
    check_formulas(
        &[],
        &[
            ("NumbersLeft", r"Nat = [k \in V |-> 0]"),
            ("StringsLeft", r"STRING # [k \in V |-> 0]"),
            ("NumbersRight", r"[k \in V |-> 0] = Nat"),
        ],
    );
}

/// A set a state variable, one of its parts or a bound name holds is a set TLC has listed, so a
/// function over it is built as one over a literal is
#[test]
fn a_function_over_a_set_the_state_holds_is_built() {
    let dir = tempfile::tempdir().expect("temp dir");
    let name = "HeldDomains";
    let first = [serde_json::json!({
        "x": "0",
        "d": "{}",
        "f": "<<{}, {}>>",
        "r": "[a |-> {}, b |-> 1]",
        "q": "<<{}, {1}>>",
    })];
    for (test, holds) in [
        (r"[k \in d |-> 0] # [k \in d |-> 1] \/ d = {}", true),
        (r"([k \in d |-> 0] = <<0>>) = (d = {1})", true),
        (r"([k \in f[1] |-> 0] = <<0>>) = (f[2] = {1})", true),
        (r"([k \in r.a |-> 0] = <<0>>) = (r.a = {1})", true),
        (r"([k \in Head(q) |-> 0] = <<0>>) = (q[1] = {1})", true),
        (r"([k \in d' |-> 0] = <<0>>) = (d' = {1})", true),
        (
            r"\A s \in {d, {1}} : ([k \in s |-> 0] = <<0>>) = (s = {1})",
            true,
        ),
        (
            r"LET s == CHOOSE s \in {d} : TRUE IN ([k \in s |-> 0] = <<0>>) = (s = {1})",
            true,
        ),
        (
            r"LET P(s) == [k \in s |-> 0] = <<0>> IN P(d) = (d = {1})",
            true,
        ),
        (r"[k \in d |-> 0] # [k \in V |-> 0]", false),
        (r"[k \in V \cup d |-> 0] # <<0>>", false),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, Sequences
CONSTANTS V
VARIABLES d, f, r, q, x
Init == /\ x = 0
        /\ d \in {{{{1}}, {{1, 2}}, {{}}}}
        /\ f = [i \in {{1, 2}} |-> d]
        /\ r = [a |-> d, b |-> 1]
        /\ q = <<d, {{1}}>>
Next == /\ x < 1
        /\ x' = x + 1
        /\ d' \in {{{{1}}, {{1, 2}}}}
        /\ UNCHANGED <<f, r, q>>
        /\ {test}
====
"
        );
        let cfg = "CONSTANTS V = V\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let (tla, cfg) = write_spec(dir.path(), name, &tla, cfg);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let want = match holds {
                true => Answer::passed((9, 9, 2)),
                false => Answer::error(75, "next_evaluation", (3, 3, 1), &first),
            };
            assert_answer(&format!("{backend}: {test}"), code, &v, &want);
        }
    }
}
