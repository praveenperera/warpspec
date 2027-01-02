//! Checks where TLC may have built a value already or still hold what it was written as: a set by
//! its parts or by its members, a function by its bound or by its graph. A compiled check
//! answers where both give TLC's answer, or where the spec tells which of the two TLC holds.
//! Each expected answer is TLC's, from the pinned jar

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::Value;

/// The exit code, then distinct states, generated states and depth
type Answer = (i32, (u64, u64, u64));

/// Checks `spec` with `cfg` on forced `jit` in each storage, on `interp` and on the cold default,
/// which have to agree on the property violated and its trace too
fn every_engine(spec: &str, cfg: &str, (exit, totals): Answer) {
    let spill = tempfile::tempdir().unwrap();
    let spill = spill.path().to_str().unwrap();
    let engines: [(&str, &[&str]); 5] = [
        ("jit", &[]),
        ("jit", &["--compact", "4096"]),
        ("jit", &["--spill", spill]),
        ("interp", &[]),
        (AUTO_COLD, &[]),
    ];
    let mut shown: Option<(Value, Value)> = None;
    for (backend, storage) in engines {
        // `--compact` refuses a VIEW, since it may check states TLC never reaches
        if storage.contains(&"--compact") && std::fs::read_to_string(cfg).unwrap().contains("VIEW")
        {
            continue;
        }
        let args = [
            "check",
            spec,
            cfg,
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
        ];
        let out = run(&[&args[..], storage].concat());
        let v = json(&out);
        let at = format!("{spec} {cfg} on {backend} {storage:?}: {v}");
        assert_eq!(out.status.code(), Some(exit), "{at}");
        assert_eq!(counts(&v), totals, "{at}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{at}");
        }
        let found = (v["violation"]["property"].clone(), v["trace"].clone());
        let first = shown.get_or_insert_with(|| found.clone());
        assert_eq!(&found, first, "{at}");
    }
}

/// A model whose `n` alternates between 1 and 2 and whose `r` keeps what `test` last gave
struct Model {
    name: &'static str,
    defs: &'static str,
    init: &'static str,
    next: &'static str,
    test: &'static str,
    inv: &'static str,
    cfg: &'static str,
    want: Answer,
}

fn models(models: &[Model]) {
    for m in models {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join(format!("{}.tla", m.name));
        let cfg = dir.path().join(format!("{}.cfg", m.name));
        // a leading \E takes the whole step, so that TLC splits it into actions at startup
        let step = match m.next.starts_with(r"\E") {
            true => format!(r"{} /\ n' = 3 - n /\ r' = ({})", m.next, m.test),
            false => format!(r"n' = 3 - n /\ {} /\ r' = ({})", m.next, m.test),
        };
        let text = format!(
            "---- MODULE {} ----\n\
             EXTENDS Integers, Sequences, FiniteSets, TLC\n\
             CONSTANTS a, b\n\
             VARIABLES s, n, r\n\
             {}\n\
             Init == n \\in 1..2 /\\ r = FALSE /\\ {}\n\
             Next == {}\n\
             Inv == {}\n\
             ====\n",
            m.name, m.defs, m.init, step, m.inv
        );
        std::fs::write(&spec, text).unwrap();
        let config = format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS a = a b = b\n{}",
            m.cfg
        );
        std::fs::write(&cfg, config).unwrap();
        every_engine(spec.to_str().unwrap(), cfg.to_str().unwrap(), m.want);
    }
}

/// The rows of the corpus that test a member of such a set
#[test]
fn listed_and_built_sets_are_tested_as_tlc_tests_them() {
    for (spec, cfg, want) in [
        ("specs/regress/GuardedCase", "", (0, (48, 303, 6))),
        ("specs/regress/InternSym", "", (0, (31, 86, 3))),
        ("specs/regress/InternSym", "Trace", (12, (7, 17, 3))),
        ("specs/regress/MemFilter", "", (0, (7, 8, 3))),
        ("specs/regress/RecAccumLoop", "", (0, (32768, 245761, 16))),
        ("tests/specs/ListedSeqOps", "", (0, (1802, 3213, 13))),
        ("tests/specs/ListedSubSeqAlwaysError", "", (255, (1, 1, 1))),
        ("tests/specs/ListedSubSeqEdgeCases", "", (0, (10, 44, 4))),
        ("tests/specs/ListedSubSeqError", "", (255, (6, 7, 3))),
        ("specs/regress/MapExceptKey", "Holds", (0, (2, 4, 1))),
        ("specs/regress/EmptyExcept", "", (0, (3, 3, 3))),
        ("specs/regress/EnumExceptKinds", "", (0, (3, 7, 2))),
        ("specs/regress/MapExceptKey", "Inner", (75, (2, 2, 1))),
        ("specs/regress/VariantMsgs", "", (0, (78, 109, 13))),
        ("specs/regress/VariantMsgs", "Trace", (12, (9, 9, 4))),
        ("specs/regress/SubstScope", "", (0, (18, 76, 5))),
        ("specs/regress/SubsetFilterForms", "", (0, (1, 2, 1))),
        ("tests/specs/tier0/StandardReplace", "", (0, (13, 22, 3))),
        ("tests/specs/tlc/LazyTupCupFiltMem", "", (11, (2, 2, 2))),
    ] {
        every_engine(&format!("{spec}.tla"), &format!("{spec}{cfg}.cfg"), want);
    }
}

/// A set the spec does not tell the form of is tested by its members where no part of the member
/// tested can fail a comparison in either form
#[test]
fn a_member_of_the_sets_own_kind_is_tested_in_either_form() {
    models(&[
        Model {
            name: "Ints",
            defs: "",
            init: r"(s = {1, 2} \/ s = UNION {1..n, 3..4})",
            next: r"(s' = s \/ s' = UNION {1..n, 3..4})",
            test: r"3 \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (10, 24, 3)),
        },
        Model {
            name: "Pairs",
            defs: "",
            init: r"(s = {<<1, 2>>} \/ s = {1, 2} \X {n, 2})",
            next: r"(s' = s \/ s' = {1, 2} \X {n, 2})",
            test: r"<<n, 1>> \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (9, 22, 3)),
        },
        Model {
            name: "Rows",
            defs: "",
            init: r"(s = {[p |-> 1, q |-> 2]} \/ s = [p : {1, n}, q : {1, 2}])",
            next: r"(s' = s \/ s' = [p : {1, n}, q : {1, 2}])",
            test: r"[q |-> 1, p |-> n] \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (9, 22, 3)),
        },
        Model {
            name: "Graphs",
            defs: "",
            init: r"(s = {[i \in 1..2 |-> 1]} \/ s = [1..2 -> {1, n}])",
            next: r"(s' = s \/ s' = [1..2 -> {1, n}])",
            test: r"<<1, n>> \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (7, 18, 3)),
        },
        Model {
            name: "Powers",
            defs: "",
            init: r"(s = {{1}} \/ s = SUBSET {1, n})",
            next: r"(s' = s \/ s' = SUBSET {1, n})",
            test: r"{n, 1} \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (9, 22, 3)),
        },
        Model {
            name: "Models",
            defs: "",
            init: r"(s = {a} \/ s = {x \in {a, b} \cup {y \in {b} : n = 1} : x # a})",
            next: r"(s' = s \/ s' = {x \in {a, b} \cup {y \in {b} : n = 1} : x # a})",
            test: r"b \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (6, 16, 2)),
        },
        Model {
            name: "InTuple",
            defs: "",
            init: r"(s = <<{1, 2}, 0>> \/ s = <<{i \in 1..4 : i > n}, 0>>)",
            next: "s' = s",
            test: r"3 \in s[1]",
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 12, 3)),
        },
        Model {
            name: "InRecord",
            defs: "",
            init: r"(s = [k |-> {<<1, 2>>}] \/ s = [k |-> {1, 2} \X {n, 2}])",
            next: "s' = s",
            test: r"<<n, 1>> \in s.k",
            inv: "n > 0",
            cfg: "",
            want: (0, (7, 11, 3)),
        },
        Model {
            name: "InSet",
            defs: "",
            init: r"(s = {{<<1, 2>>}} \/ s = {{1, 2} \X {n, 2}})",
            next: "s' = s",
            test: r"\E t \in s : <<n, 1>> \in t",
            inv: "n > 0",
            cfg: "",
            want: (0, (7, 11, 3)),
        },
        Model {
            name: "InFunction",
            defs: "",
            init: r#"(s = [k \in {"u"} |-> {1, 2}] \/ s = [k \in {"u"} |-> {i \in 1..4 : i > n}])"#,
            next: "s' = s",
            test: r#"3 \in s["u"]"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 12, 3)),
        },
        Model {
            name: "Viewed",
            defs: "View == <<n, r, s = s>>",
            init: r"(s = {1, 2} \/ s = {i \in 1..4 : i > n})",
            next: "s' = s",
            test: r"3 \in s",
            inv: "n > 0",
            cfg: "VIEW View\n",
            want: (0, (2, 6, 1)),
        },
        Model {
            name: "Permuted",
            defs: "Swaps == Permutations({a, b})",
            init: r"(s = {{a}, {b}} \/ s = SUBSET {a, b})",
            next: "s' = s",
            test: r"{a} \in s",
            inv: "n > 0",
            cfg: "SYMMETRY Swaps\n",
            want: (0, (8, 12, 2)),
        },
    ]);
}

/// A filter's name stands for the member tested, whose own members are known from where it came
#[test]
fn a_filters_name_keeps_what_is_known_of_the_member_tested() {
    models(&[
        Model {
            name: "Joined",
            defs: "",
            init: "s = {1..n}",
            next: "s' = {1..n'}",
            test: r"s \in {d \in SUBSET SUBSET (1..2) : UNION d = 1..n}",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "Nested",
            defs: "",
            init: "s = {{1}, 1..n}",
            next: "s' = {{1}, 1..n'}",
            test: r"s \in {d \in {e \in SUBSET SUBSET (1..3) : UNION e # {}} : Cardinality(UNION d) = n}",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "Members",
            defs: "",
            init: "s = {{{1}}, {1..n}}",
            next: "s' = {{{1}}, {1..n'}}",
            test: r"s \subseteq {d \in SUBSET SUBSET (1..2) : UNION d \subseteq 1..n}",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "Paired",
            defs: "",
            init: "s = {{1}, 1..n}",
            next: "s' = {{1}, 1..n'}",
            test: r"<<s, 1>> \in {d \in (SUBSET SUBSET (1..2)) \X {1} : UNION d[1] = 1..n}",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
    ]);
}

/// A variable passed to an operator takes only the values the operator gives that parameter
#[test]
fn a_variable_passed_to_an_operator_is_assigned_only_what_its_parameter_is() {
    models(&[
        Model {
            name: "Ordered",
            defs: r"RECURSIVE Sorted(_)
Sorted(S) == IF S = {} THEN <<>> ELSE
    LET e == CHOOSE e \in S : TRUE IN Append(Sorted(S \ {e}), e)",
            init: "s = {}",
            next: r"s' = s \cup {n}",
            test: "Len(Sorted(s')) = 1",
            inv: "Len(Sorted(s)) < 2",
            cfg: "",
            want: (12, (5, 5, 3)),
        },
        Model {
            name: "Assigned",
            defs: r"Set(v, w) == v = w
Via(v, w) == Set(v, w)
Later(v, w) == v' = w",
            init: "s = {1}",
            next: "Set(s', 1..n)",
            test: "n = 1",
            inv: "Cardinality(s) < 2",
            cfg: "",
            want: (12, (4, 4, 2)),
        },
        Model {
            name: "Primed",
            defs: r"Set(v, w) == v = w
Via(v, w) == Set(v, w)
Later(v, w) == v' = w",
            init: "Set(s, {1})",
            next: "Later(s, 1..n)",
            test: "n = 1",
            inv: "Cardinality(s) < 2",
            cfg: "",
            want: (12, (4, 4, 2)),
        },
    ]);
}

/// TLC lists a filter to fingerprint the state that holds it, so a later state tests its members
/// and never the product it filters, whose parts `"a"` cannot be compared with
#[test]
fn a_filter_in_a_state_is_tested_by_its_members_once_fingerprinted() {
    models(&[
        Model {
            name: "Stored",
            defs: "",
            init: r"s = {p \in (1..2) \X (1..2) : p[1] = n + 4}",
            next: r"s' = {p \in (1..2) \X (1..2) : p[1] = n + 4}",
            test: r#"<<1, "a">> \in s"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "Kept",
            defs: "",
            init: r"s = {p \in (1..2) \X (1..2) : p[1] = 5}",
            next: "s' = s",
            test: r#"<<1, "a">> \in s"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "Held",
            defs: "",
            init: r"s = [k |-> <<{p \in (1..2) \X (1..2) : p[1] = n + 4}>>]",
            next: r"s' = [k |-> <<{p \in (1..2) \X (1..2) : p[1] = n + 4}>>]",
            test: r#"<<1, "a">> \in s.k[1]"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "Partly",
            defs: "",
            init: r"s = {p \in (1..2) \X (1..2) : p[1] = n}",
            next: r"s' = {p \in (1..2) \X (1..2) : p[1] = n}",
            test: r"<<n, 1>> \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (6, 8, 3)),
        },
    ]);
}

/// A function with a key fails in every form TLC may hold it in on a key of another kind, and is
/// searched alike for one of its own. Only the empty function takes a key in one form and fails in
/// another
#[test]
fn an_except_key_fails_in_every_form_or_is_looked_up() {
    models(&[
        Model {
            name: "NameInListed",
            defs: "",
            init: r"s \in {[i \in {n + 4} |-> 1], <<>>}",
            next: "s' = s",
            test: r"s = <<>> \/ [s EXCEPT ![n + 4] = 1] = s",
            inv: "n > 0",
            cfg: "",
            want: (0, (10, 14, 3)),
        },
        Model {
            name: "NameInTuple",
            defs: "",
            init: r"(s = <<1, 2>> \/ s = [i \in {n + 4, 9} |-> 1])",
            next: "s' = s",
            test: r#"n < 3 \/ [s EXCEPT !["a"] = 1] = s"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (10, 14, 3)),
        },
        Model {
            name: "NameInTupleFails",
            defs: "",
            init: r"(s = <<1, 2>> \/ s = [i \in {n + 4, 9} |-> 1])",
            next: "s' = s",
            test: r#"[s EXCEPT !["a"] = 1] = s"#,
            inv: "n > 0",
            cfg: "",
            want: (75, (4, 4, 1)),
        },
        Model {
            name: "NameInRecord",
            defs: "",
            init: r#"(s = [p |-> 1] \/ s = [k \in {"p", "q"} |-> n])"#,
            next: "s' = s",
            test: r#"[s EXCEPT !["p"] = 1].p = 1"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (10, 14, 3)),
        },
        Model {
            name: "NameInShapes",
            defs: "",
            init: r"(s = [p |-> 1, q |-> {1}] \/ s = [p |-> {2}, z |-> 1])",
            next: "s' = s",
            test: r#"[s EXCEPT !["q"] = 1] = s"#,
            inv: "n > 0",
            cfg: "",
            want: (75, (4, 4, 1)),
        },
        Model {
            name: "NumberInRecordFails",
            defs: "",
            init: r#"(s = [p |-> 1] \/ s = [k \in {"p", "q"} |-> n])"#,
            next: "s' = s",
            test: "[s EXCEPT ![1] = 1] = s",
            inv: "n > 0",
            cfg: "",
            want: (75, (4, 4, 1)),
        },
        Model {
            name: "NumberInEmpty",
            defs: "",
            init: r"(s = <<>> \/ s = [k \in {} |-> n])",
            next: "s' = s",
            test: "[s EXCEPT ![1] = 1] = s",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 8, 2)),
        },
        Model {
            name: "TupleKeys",
            defs: "",
            init: r"s \in {<<>>, [i \in {<<0>>} |-> 4]}",
            next: "s' = s",
            test: r#"DOMAIN s # {} => [s EXCEPT ![<<"a", 1>>] = 5] = s"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 12, 2)),
        },
        Model {
            name: "TupleKeyFound",
            defs: "",
            init: r"s \in {<<>>, [i \in {<<1>>, <<2>>} |-> 4]}",
            next: "s' = s",
            test: "DOMAIN s # {} => [s EXCEPT ![<<n>>] = 5][<<n>>] = 5",
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 12, 2)),
        },
        Model {
            name: "TupleKeyInNumbers",
            defs: "",
            init: r"s \in {<<>>, [i \in {n + 4} |-> 4]}",
            next: "s' = s",
            test: "DOMAIN s # {} => [s EXCEPT ![<<n>>] = 5] = s",
            inv: "n > 0",
            cfg: "",
            want: (75, (5, 5, 2)),
        },
        Model {
            name: "SetKeys",
            defs: "",
            init: r"s \in {<<>>, [i \in {{n}, {}} |-> 4]}",
            next: "s' = s",
            test: "DOMAIN s # {} => [s EXCEPT ![{1}] = 5] # s",
            inv: "n > 0",
            cfg: "",
            want: (0, (9, 13, 3)),
        },
        Model {
            name: "RecordKeys",
            defs: "",
            init: r"s \in {<<>>, [i \in {[p |-> n], [p |-> 3]} |-> 4]}",
            next: "s' = s",
            test: "DOMAIN s # {} => [s EXCEPT ![[p |-> 1]] = 5] # s",
            inv: "n > 0",
            cfg: "",
            want: (0, (9, 13, 3)),
        },
        Model {
            name: "NestedName",
            defs: "",
            init: r"(s = [k |-> [p |-> 1, q |-> {1}]] \/ s = [k |-> [p |-> {2}, z |-> 1]])",
            next: "s' = s",
            test: "[s EXCEPT !.k.q = 1] = s",
            inv: "n > 0",
            cfg: "",
            want: (75, (4, 4, 1)),
        },
        Model {
            name: "NestedInTuple",
            defs: "",
            init: r"(s = <<a, 0>> \/ s = <<[p |-> n], 0>>)",
            next: "s' = s",
            test: r"s[1] # a /\ [s EXCEPT ![1].p = 1] = s",
            inv: "n > 0",
            cfg: "",
            want: (0, (7, 11, 3)),
        },
        Model {
            name: "Joined2",
            defs: "",
            init: r"s = [k \in {a, b} |-> a]",
            next: r"s' = [s EXCEPT ![a] = IF @ = a THEN [w |-> {n}, g |-> <<>>] ELSE [@ EXCEPT !.w = @ \cup {n}]]",
            test: "s[a] # a",
            inv: "n > 0",
            cfg: "",
            want: (0, (6, 8, 3)),
        },
        Model {
            name: "NoKeys",
            defs: "",
            init: r"s = [k \in {m \in {3} : m < 1} |-> 0]",
            next: r#"s' = [s EXCEPT ![IF n = 1 THEN "z" ELSE "y"] = 7]"#,
            test: "s = <<>>",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
    ]);
}

/// The corpus models that apply such a function
#[test]
fn a_function_with_a_failing_entry_is_applied_elsewhere() {
    for (spec, cfg, want) in [
        ("specs/regress/LazyAlias", "", (0, (1, 2, 1))),
        ("specs/regress/LazyApply", "", (0, (4, 10, 2))),
        ("specs/regress/MapLazy", "Holds", (0, (4, 8, 1))),
    ] {
        every_engine(&format!("{spec}.tla"), &format!("{spec}{cfg}.cfg"), want);
    }
}

/// Startup keeps an empty function without saying whether it is one over an interval, which fails
/// where the empty tuple does not once it meets a record. It is answered wherever it meets none
#[test]
fn an_empty_function_kept_from_startup_has_either_form() {
    models(&[
        Model {
            name: "Captured",
            defs: r"E == [i \in 1..0 |-> i]
T == <<>>
Fs == UNION {[1..k -> {5}] : k \in 0..1}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Fs : s' = f",
            test: "s = <<>>",
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 18, 3)),
        },
        Model {
            name: "CapturedLength",
            defs: r"E == [i \in 1..0 |-> i]
T == <<>>
Fs == UNION {[1..k -> {5}] : k \in 0..1}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Fs : s' = Append(f, n) /\ Len(f) < n",
            test: "Len(s) = n",
            inv: "n > 0",
            cfg: "",
            want: (0, (6, 11, 3)),
        },
        Model {
            name: "CapturedPair",
            defs: r"E == [i \in 1..0 |-> i]
T == <<>>
Fs == UNION {[1..k -> {5}] : k \in 0..1}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in {<<g, 1>> : g \in Fs} : s' = f[1]",
            test: "s = <<>>",
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 18, 3)),
        },
        Model {
            name: "Defined",
            defs: r"E == [i \in 1..0 |-> i]
T == <<>>
Fs == UNION {[1..k -> {5}] : k \in 0..1}
R == [p |-> 1]",
            init: "s = E",
            next: "s' = s",
            test: "s = <<>>",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "DefinedRecordSwapped",
            defs: r"E == [i \in 1..0 |-> i]
T == <<>>
Fs == UNION {[1..k -> {5}] : k \in 0..1}
R == [p |-> 1]",
            init: "s = E",
            next: "s' = s",
            test: "R = E",
            inv: "n > 0",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "StateSequences",
            defs: r"E == [i \in 1..0 |-> i]
T == <<>>
Fs == UNION {[1..k -> {5}] : k \in 0..1}
R == [p |-> 1]",
            init: "s = E",
            next: "s' = s",
            test: r"s \in Seq({1}) /\ DOMAIN s = {}",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
    ]);
}

/// TLC keeps a filter over a union of lazy sets unlisted, unless the union has no set at all, and then
/// no member is in either
#[test]
fn a_filter_over_a_union_of_lazy_sets_is_tested_by_parts() {
    models(&[
        Model {
            name: "OverUnion",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"s' \in {t \in Sh(1..3) : Len(t) <= n}",
            inv: "n > 0",
            cfg: "",
            want: (0, (16, 114, 2)),
        },
        Model {
            name: "OverUnionState",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"s \in {t \in Sh(1..3) : Len(t) < 2}",
            inv: r"s \in {t \in Sh(1..3) : Len(t) < 3}",
            cfg: "",
            want: (0, (28, 198, 3)),
        },
        Model {
            name: "PredicateFails",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"s \in {t \in Sh(1..3) : t[1] = 1}",
            inv: "n > 0",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "PredicateAfterUnion",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"<<5>> \in {t \in Sh(1..3) : t[2] = 1}",
            inv: "n > 0",
            cfg: "",
            want: (0, (14, 100, 2)),
        },
        Model {
            name: "InTuple",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"<<s, n>> \in {t \in Sh(1..3) : Len(t) < 2} \X {1}",
            inv: "n > 0",
            cfg: "",
            want: (0, (21, 149, 3)),
        },
        Model {
            name: "InPower",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"{s} \in SUBSET {t \in Sh(1..3) : Len(t) < 2}",
            inv: "n > 0",
            cfg: "",
            want: (0, (28, 198, 3)),
        },
        Model {
            name: "OfListed",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"s \in {t \in UNION {{<<k>>, <<>>} : k \in 1..2} : Len(t) < 2}",
            inv: "n > 0",
            cfg: "",
            want: (0, (28, 198, 3)),
        },
        Model {
            name: "Twice",
            defs: r"Sh(S) == UNION {[1..k -> S] : k \in 0..2}
None(S) == UNION {[1..k -> S] : k \in {} \cap S}
R == [p |-> 1]",
            init: "s = <<>>",
            next: r"\E f \in Sh(1..2) : s' = f",
            test: r"s \in {t \in {x \in Sh(1..3) : Len(x) < 2} : Len(t) > 0}",
            inv: "n > 0",
            cfg: "",
            want: (0, (28, 198, 3)),
        },
    ]);
}

/// TLC builds the one entry an application reads, through the operators, LETs, IFs and CASEs that
/// return the function. Entry 3 divides by zero, and only building the function meets it
#[test]
fn an_application_builds_only_the_entry_it_reads() {
    models(&[
        Model {
            name: "ThroughOperator",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = {2, 3, n}",
            test: "F(s)[2] = G(s)[2]",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "KeyThatFails",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "F(s)[n + 1] = 0",
            inv: "n > 0",
            cfg: "",
            want: (255, (2, 3, 1)),
        },
        Model {
            name: "KeyOutside",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "G(s)[n + 3] = 0",
            inv: "n > 0",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "ChosenByIf",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "(IF n = 1 THEN F(s) ELSE G(s))[2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "ChosenThenBuilt",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "(IF n = 1 THEN F(s) ELSE <<5, 6>>)[2] = 6",
            inv: "n > 0",
            cfg: "",
            want: (0, (3, 5, 2)),
        },
        Model {
            name: "ChosenInside",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "Pick(n, s)[2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "ChosenInLet",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "LET H(t) == IF n = 1 THEN F(t) ELSE <<5, 6>> IN H(s)[2] = 6",
            inv: "n > 0",
            cfg: "",
            want: (0, (3, 5, 2)),
        },
        Model {
            name: "ChosenByCase",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "(CASE n = 1 -> F(s) [] n = 2 -> G(s))[2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "ChosenInDefinition",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)
C == CASE n = 1 -> F(s) [] n = 2 -> G(s)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: r"C[2] = 0 - n /\ C[1] < 1",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "ChosenByNone",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "(CASE n = 1 -> F(s) [] n = 3 -> G(s))[2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (75, (3, 3, 2)),
        },
        Model {
            name: "ChosenThenFails",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "(IF n = 1 THEN F(s) ELSE G(s))[n + 1] = 0 - 1",
            inv: "n > 0",
            cfg: "",
            want: (255, (3, 3, 2)),
        },
        Model {
            name: "ChosenKeyOutside",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "Pick(n, s)[n + 2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (255, (2, 2, 1)),
        },
        Model {
            name: "InLet",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: r"LET H(t) == [i \in t |-> n \div (i - 3)] IN H(s)[2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "InLetTwice",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: r"LET H(t) == [i \in t |-> n \div (i - 3)] K(t) == H(t) IN K(s)[2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "AsArgument",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "At(F(s)) = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "InRecord",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "[p |-> F(s)].p[2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "InTuple",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "<<1, F(s)>>[2][2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "TwoKeys",
            defs: r"P(t) == [i \in t, j \in t |-> n \div (i - j)]",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "P(s)[2, 1] = n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "EntryOfEntry",
            defs: r"D(t) == [i \in t |-> [j \in t |-> n \div (i - j)]]",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "D(s)[2][1] = n",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "EntryOfEntryOutside",
            defs: r"D(t) == [i \in t |-> [j \in t |-> n \div (i - j)]]",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "D(s)[2][n + 2] = 0 - n",
            inv: "n > 0",
            cfg: "",
            want: (75, (3, 3, 2)),
        },
        Model {
            name: "DomainBuilds",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "DOMAIN F(s) = s",
            inv: "n > 0",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "ComparedBuilds",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: "s' = s",
            test: "F(s) = F(s)",
            inv: "n > 0",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "InGuard",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: "s = {1, 2, 3}",
            next: r"G(s)[2] < 0 /\ s' = s",
            test: r"2 \in s",
            inv: "G(s)[1] < 1",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "InInit",
            defs: r"F(t) == [i \in t |-> n \div (i - 3)]
G(t) == F(t)
At(f) == f[2]
Pick(x, t) == IF x = 1 THEN F(t) ELSE G(t)",
            init: r"s = {1, 2, 3} /\ F(s)[1] = 0 - 1",
            next: "s' = s",
            test: r"2 \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
    ]);
}

/// Startup keeps one filter for every use, which tests its predicate until a use lists it and the
/// members after that. It is answered wherever the two agree
#[test]
fn a_filter_startup_keeps_is_tested_where_both_forms_agree() {
    models(&[
        Model {
            name: "Walked",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"\E q \in F : s' = q",
            test: r"s' \in F",
            inv: r"s \in F",
            cfg: "",
            want: (0, (8, 26, 2)),
        },
        Model {
            name: "WalkedFails",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"\E q \in F : s' = q",
            test: r"s' \in F",
            inv: r"3 \notin s",
            cfg: "",
            want: (12, (4, 4, 2)),
        },
        Model {
            name: "WalkedListed",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"\E q \in L : s' = q",
            test: "F = L",
            inv: r"s \in F",
            cfg: "",
            want: (0, (8, 26, 2)),
        },
        Model {
            name: "NotWalked",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: "s' = {n, 3}",
            test: r"s' \in F",
            inv: r"3 \notin s \/ 1 \notin s",
            cfg: "",
            want: (12, (3, 3, 2)),
        },
        Model {
            name: "SameSet",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"\E q \in F : s' = q",
            test: r"F = L /\ L = F",
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 26, 2)),
        },
        Model {
            name: "SameSetFirst",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: "s' = s",
            test: r"F = F /\ {n, 3} \in F",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "Counted",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: "s' = s",
            test: r"Cardinality(F) = 3 /\ {n} \in F",
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "InSetOfSets",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: "s' = s",
            test: r"F \in {L, {{1}}} /\ F \in SUBSET SUBSET (1..3)",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "Included",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: "s' = s",
            test: r"F \subseteq L /\ L \subseteq F /\ {{1, n}} \subseteq F",
            inv: "n > 0",
            cfg: "",
            want: (0, (3, 5, 2)),
        },
        Model {
            name: "PredicateFails",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: "s' = s",
            test: r"{n} \in B",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "PredicateFailsAt",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: "s' = s",
            test: r"{n + 1} \in B",
            inv: "n > 0",
            cfg: "",
            want: (75, (3, 3, 2)),
        },
        Model {
            name: "FunctionsLonger",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = <<1, 2>>",
            next: r"\E f \in G : s' = f",
            test: r"<<n, 1, 1>> \in G",
            inv: "n > 0",
            cfg: "",
            want: (0, (12, 74, 2)),
        },
        Model {
            name: "Records",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = [p |-> 1, q |-> 2]",
            next: r"\E x \in Rs : s' = x",
            test: r"s' \in Rs /\ [p |-> n, q |-> 1] \in Rs",
            inv: r"s \in Rs",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "RecordsOther",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = [p |-> 1, q |-> 2]",
            next: r"\E x \in Rs : s' = x",
            test: r"[p |-> n] \in Rs",
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "InRecord",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = [v |-> {1, 2}]",
            next: r"\E q \in F : s' = [v |-> q]",
            test: r"s' \in In",
            inv: r"s \in In",
            cfg: "",
            want: (0, (8, 26, 2)),
        },
        Model {
            name: "InTuple",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"\E q \in F : s' = q",
            test: r"<<s, n>> \in F \X {1}",
            inv: "n > 0",
            cfg: "",
            want: (0, (7, 23, 2)),
        },
        Model {
            name: "InPower",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"\E q \in F : s' = q",
            test: r"{s} \in SUBSET F",
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 26, 2)),
        },
        Model {
            name: "InFunctions",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = <<{1, 2}>>",
            next: r"\E q \in F : s' = <<q>>",
            test: r"s' \in [1..1 -> F]",
            inv: "n > 0",
            cfg: "",
            want: (0, (8, 26, 2)),
        },
        Model {
            name: "OfNumbers",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = 0",
            next: r"\E k \in 0..1 : s' = k",
            test: r"s' \in N /\ n \in N",
            inv: r"s \in N",
            cfg: "",
            want: (0, (5, 12, 2)),
        },
        Model {
            name: "ChosenMember",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"s' = CHOOSE q \in F : n \in q",
            test: r"s' \in F",
            inv: r"2 \in s",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "ChosenNone",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {1, 2}",
            next: r"s' = CHOOSE q \in F : 4 \in q",
            test: r"s' \in F",
            inv: "n > 0",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "Stored",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = F",
            next: r"s' = F \ {{1, n}}",
            test: r"{1, 3} \in s'",
            inv: r"{2, 3} \in s",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "StoredKept",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}",
            init: "s = {F}",
            next: "s' = s",
            test: "{L} = s",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "Viewed",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}
V == <<s, F>>",
            init: "s = {1, 2}",
            next: r"\E q \in F : s' = q",
            test: r"s' \in F",
            inv: r"s \in F",
            cfg: "VIEW V\n",
            want: (0, (3, 11, 2)),
        },
        Model {
            name: "Constrained",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}
Co == s \in F",
            init: "s = {1, 2}",
            next: r"\E q \in F : s' = q",
            test: r"s' \in F",
            inv: r"s \in F",
            cfg: "CONSTRAINT Co\n",
            want: (0, (8, 26, 2)),
        },
        Model {
            name: "UnderSymmetry",
            defs: r"F == {q \in SUBSET (1..3) : Cardinality(q) = 2}
L == {{1, 2}, {1, 3}, {2, 3}}
B == {q \in SUBSET (1..3) : \A e \in q : 6 \div (3 - e) > 2}
G == {f \in [1..2 -> 1..3] : f[1] # f[2]}
Rs == {x \in [p : 1..2, q : 1..2] : x.p < x.q}
In == [v : F]
N == {k \in Nat : k < 2}
Sy == {q \in SUBSET {a, b} : q # {a, b}}
Perms == Permutations({a, b})",
            init: "s = {a}",
            next: r"\E q \in Sy : s' = q",
            test: r"s' \in Sy",
            inv: r"s \in Sy \/ s = {a}",
            cfg: "SYMMETRY Perms\n",
            want: (0, (6, 20, 2)),
        },
    ]);
}

/// TLC tests `{q \in SUBSET S : \A e \in q : P(e)}` subset by subset. The members of S that satisfy P
/// decide it, so a base whose subsets are too many to list still compiles
#[test]
fn the_subsets_of_a_large_set_are_kept_by_their_members() {
    models(&[
        Model {
            name: "LargeEqual",
            defs: r"B == {q \in SUBSET (1..21) : \A e \in q : e < 3}
None == {q \in SUBSET (1..21) : \A e \in q : e > 21}
Bad == {q \in SUBSET (1..21) : \A e \in q : 6 \div (21 - e) > 5}",
            init: "s = {1}",
            next: "s' = s",
            test: r"B = SUBSET {1, 2} /\ {{}, {1}, {2}, {1, 2}} = B",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "LargeOther",
            defs: r"B == {q \in SUBSET (1..21) : \A e \in q : e < 3}
None == {q \in SUBSET (1..21) : \A e \in q : e > 21}
Bad == {q \in SUBSET (1..21) : \A e \in q : 6 \div (21 - e) > 5}",
            init: "s = {1}",
            next: "s' = s",
            test: "B = {{}, {1}, {2}, {1, 3}}",
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "LargeWalked",
            defs: r"B == {q \in SUBSET (1..21) : \A e \in q : e < 3}
None == {q \in SUBSET (1..21) : \A e \in q : e > 21}
Bad == {q \in SUBSET (1..21) : \A e \in q : 6 \div (21 - e) > 5}",
            init: "s = {1}",
            next: r"\E q \in B : s' = q",
            test: r"s' \in B",
            inv: r"s \in B",
            cfg: "",
            want: (0, (10, 42, 2)),
        },
        Model {
            name: "LargeNone",
            defs: r"B == {q \in SUBSET (1..21) : \A e \in q : e < 3}
None == {q \in SUBSET (1..21) : \A e \in q : e > 21}
Bad == {q \in SUBSET (1..21) : \A e \in q : 6 \div (21 - e) > 5}",
            init: "s = {1}",
            next: "s' = s",
            test: r"None = {{}} /\ None # {}",
            inv: "n > 0",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "LargeInner",
            defs: r"B == {q \in SUBSET (1..21) : \A e \in q : e < 3}
None == {q \in SUBSET (1..21) : \A e \in q : e > 21}
Bad == {q \in SUBSET (1..21) : \A e \in q : 6 \div (21 - e) > 5}",
            init: "s = {1}",
            next: "s' = s",
            test: "[v |-> <<B, n>>] = [v |-> <<SUBSET {1, 2}, 1>>]",
            inv: "n > 0",
            cfg: "",
            want: (0, (3, 5, 2)),
        },
    ]);
}

/// No stored form bounds the sequence a record beside a model value holds, so what a definition
/// makes of it by taking one member off per call is unfolded as far as there is room
#[test]
fn a_recursion_over_a_sequence_of_unknown_length_is_unfolded() {
    let cases = [
        (
            "SeqSum",
            4,
            "n",
            r"RECURSIVE Sum(_)
Sum(q) == IF q = <<>> THEN 0 ELSE Head(q) + Sum(Tail(q))",
            r"Ready => Sum(r.got) <= 7",
            (0, (5, 5, 5)),
        ),
        (
            "SeqSumPasses",
            4,
            "n",
            r"RECURSIVE Sum(_)
Sum(q) == IF q = <<>> THEN 0 ELSE Head(q) + Sum(Tail(q))",
            r"Ready => Sum(r.got) <= 6",
            (12, (5, 5, 5)),
        ),
        (
            "SeqSumLong",
            15,
            "1",
            r"RECURSIVE Sum(_)
Sum(q) == IF q = <<>> THEN 0 ELSE Head(q) + Sum(Tail(q))",
            r"Ready => Sum(r.got) = n",
            (0, (16, 16, 16)),
        ),
        (
            "SetCount",
            5,
            "n + 1",
            r"RECURSIVE Cnt(_)
Cnt(s) == IF s = {} THEN 0 ELSE LET x == CHOOSE x \in s : TRUE IN 1 + Cnt(s \ {x})",
            r"Ready => Cnt({r.got[i] : i \in DOMAIN r.got}) = n",
            (0, (6, 6, 6)),
        ),
        (
            "FailsInside",
            4,
            "n",
            r"RECURSIVE Div(_)
Div(q) == IF q = <<>> THEN 0 ELSE (6 \div (3 - Head(q))) + Div(Tail(q))",
            r"Ready => Div(r.got) >= 0",
            (76, (5, 5, 5)),
        ),
        (
            "Tailed",
            4,
            "n",
            r"RECURSIVE Long(_, _)
Long(q, k) == IF q = <<>> THEN k ELSE Long(Tail(q), k + 1)",
            r"Ready => Long(r.got, 0) = n",
            (0, (5, 5, 5)),
        ),
    ];
    for (name, last, added, defs, inv, want) in cases {
        let (_dir, spec, cfg) = growing(name, last, added, defs, inv);
        every_engine(&spec, &cfg, want);
    }
    let spec = "specs/regress/SnapshotFold.tla";
    every_engine(spec, "specs/regress/SnapshotFold.cfg", (0, (860, 1763, 9)));
    every_engine(
        spec,
        "specs/regress/SnapshotFoldUnfair.cfg",
        (13, (860, 1763, 9)),
    );
}

/// The run stops, with no part of an answer, at the first state that needs more levels than
/// there is room for
#[test]
fn a_recursion_past_the_room_for_it_stops() {
    let defs = r"RECURSIVE Sum(_)
Sum(q) == IF q = <<>> THEN 0 ELSE Head(q) + Sum(Tail(q))";
    let (_dir, spec, cfg) = growing("SeqSumTooLong", 18, "1", defs, "Ready => Sum(r.got) = n");
    let args = ["check", &spec, &cfg, "--cpu", "--json", "--cpu-backend"];
    let out = run(&[&args[..], &["jit"]].concat());
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["compile"]["reason"], "recursion_depth", "{v}");
    assert!(v["stats"].is_null() && v["violation"].is_null(), "{v}");
    let out = run(&[&args[..], &["interp"]].concat());
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (19, 19, 19), "{v}");
}

/// A model whose record `r`, a model value at first, holds a sequence that grows by `added` until
/// `n` is `last`
fn growing(
    name: &str,
    last: u32,
    added: &str,
    defs: &str,
    inv: &str,
) -> (tempfile::TempDir, String, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = |ext: &str| dir.path().join(format!("{name}.{ext}"));
    let text = format!(
        r"---- MODULE {name} ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANT None
VARIABLES n, r
Init == n = 0 /\ r = None
Next ==
    /\ n < {last}
    /\ n' = n + 1
    /\ r' = IF r = None THEN [got |-> <<1>>] ELSE [r EXCEPT !.got = Append(@, {added})]
Ready == r # None
{defs}
Inv == {inv}
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT None = None\n";
    std::fs::write(path("tla"), text).unwrap();
    std::fs::write(path("cfg"), cfg).unwrap();
    let [spec, cfg] = ["tla", "cfg"].map(|ext| path(ext).to_str().unwrap().to_string());
    (dir, spec, cfg)
}

/// TLC keeps what an EXCEPT changes beside a function it has not built: each update evaluates the
/// one entry it replaces, and an application none but the entry its key reaches
#[test]
fn an_updated_function_is_applied_at_one_entry() {
    models(&[
        Model {
            name: "UpdKey",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![0] = 1][0] = 1",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdOther",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![0] = 1][1] = n",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdFailing",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![2] = 1][2] = 1",
            inv: "TRUE",
            cfg: "",
            want: (255, (2, 2, 1)),
        },
        Model {
            name: "UpdReadsFailing",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![0] = 1][2] = 1",
            inv: "TRUE",
            cfg: "",
            want: (255, (2, 2, 1)),
        },
        Model {
            name: "UpdOutside",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![5] = 1][0] = n",
            inv: "TRUE",
            cfg: "",
            want: (0, (6, 8, 3)),
        },
        Model {
            name: "UpdOutsideRead",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![5] = 1][5] = 1",
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdAt",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![1] = @ + 1][1] = n + 1",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdAtZero",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![0] = @ * 10, ![1] = @ + 5][1] = n + 5",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdTwice",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![0] = 4, ![0] = @ + 1][0] = 5",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdLater",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![0] = 4, ![1] = 6][0] = 4",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdNamed",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "H(n)[0] = 9",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdNamedOther",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "H(n)[1] = n",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdOver",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[H(n) EXCEPT ![1] = @ + 1][1] = n + 1",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdOverFirst",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[H(n) EXCEPT ![1] = @ + 1][0] = 9",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdListed",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[L(n) EXCEPT ![0] = 1][0] = 1",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdListedModel",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[L(n) EXCEPT ![a] = 1][1] = n",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdModel",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![a] = 1][1] = n",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdModelRead",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[L(n) EXCEPT ![1] = 1][a] = 1",
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdString",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r#"[F(n) EXCEPT !["p"] = 1][1] = n"#,
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdStringRead",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r#"[F(n) EXCEPT ![1] = 1]["p"] = 1"#,
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdField",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[R(n) EXCEPT !.p = 5].p = 5",
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdFieldKey",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r#"[R(n) EXCEPT !.p = 5]["p"] = 5"#,
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdFieldFails",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[R(n) EXCEPT !.q = 5].p = n",
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdNested",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[N(n) EXCEPT ![1] = [i \in 0..2 |-> 3 \div (1 - i)]][1][0] = 3",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdNestedOther",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[N(n) EXCEPT ![1] = [i \in 0..2 |-> 3 \div (1 - i)]][2][1] = n + 2",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdNestedAt",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[N(n) EXCEPT ![1] = [i \in 0..1 |-> @[i] * 2]][1][1] = 2 * (n + 1)",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdNestedKeep",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[N(n) EXCEPT ![1] = @][1][1] = n + 1",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdNestedUnread",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[N(n) EXCEPT ![1] = [i \in 1..n |-> 3 \div 0]][2][0] = (n + 2) \div 2",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdState",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![s] = 7][1] = (IF s = 1 THEN 7 ELSE n)",
            inv: "TRUE",
            cfg: "",
            want: (255, (6, 6, 3)),
        },
        Model {
            name: "UpdStateRead",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![1] = 7][s] >= 0",
            inv: "TRUE",
            cfg: "",
            want: (255, (6, 6, 3)),
        },
        Model {
            name: "UpdStateBoth",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![s] = 7][s] = 7",
            inv: "TRUE",
            cfg: "",
            want: (255, (6, 6, 3)),
        },
        Model {
            name: "UpdIf",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "(IF n = 1 THEN [F(n) EXCEPT ![0] = 3] ELSE F(n))[0] >= 1",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdLet",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "LET g == [F(n) EXCEPT ![0] = 3] IN g[0] = 3",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdLetTwice",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "LET g == [F(n) EXCEPT ![0] = 3] IN g[0] + g[1] = 3 + n",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdTuple",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[T(n) EXCEPT ![<<0, 1>>] = 4][0, 1] = 4",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdKeyFails",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[F(n) EXCEPT ![1 \div 0] = 4][0] = 4",
            inv: "TRUE",
            cfg: "",
            want: (255, (2, 2, 1)),
        },
        Model {
            name: "UpdValueFails",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[F(n) EXCEPT ![0] = 1 \div 0][1] = 4",
            inv: "TRUE",
            cfg: "",
            want: (255, (2, 2, 1)),
        },
        Model {
            name: "UpdValueUnmade",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[F(n) EXCEPT ![7] = 1 \div 0][1] = n",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
        Model {
            name: "UpdEqual",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "[F(n) EXCEPT ![0] = 1] = F(n)",
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdDomain",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: "DOMAIN [F(n) EXCEPT ![0] = 1] = 0..2",
            inv: "TRUE",
            cfg: "",
            want: (75, (2, 2, 1)),
        },
        Model {
            name: "UpdRange",
            defs: r#"F(d) == [i \in 0..2 |-> d \div (2 - i)]
H(d) == [F(d) EXCEPT ![0] = 9]
L(d) == [i \in {0, 1, 2} |-> d \div (2 - i)]
N(d) == [j \in 1..2 |-> [i \in 0..2 |-> (d + j) \div (2 - i)]]
R(d) == [x \in {"p", "q"} |-> IF x = "p" THEN d ELSE d \div 0]
T(d) == [<<i, j>> \in (0..1) \X {1} |-> d \div (1 - i)]"#,
            init: "s = 0",
            next: "s' = (s + 1) % 3",
            test: r"[i \in 0..1 |-> n] = [[i \in 0..1 |-> 2] EXCEPT ![0] = n, ![1] = n]",
            inv: "TRUE",
            cfg: "",
            want: (0, (8, 10, 4)),
        },
    ]);
}

/// A LET that names a parameter assigns the variable the call passes, and no other
#[test]
fn an_operator_assigns_through_a_name_of_its_parameter() {
    models(&[
        Model {
            name: "AliasAssigns",
            defs: "Keep(v, S) == LET u == v IN u' = S",
            init: r"s = {x \in {1, 2} : x = 1}",
            next: r"Keep(s, {x \in {1, a} : x = a})",
            test: r"(n = 1 /\ s = {1}) \/ a \in s",
            inv: "TRUE",
            cfg: "",
            want: (0, (5, 7, 3)),
        },
        Model {
            name: "AliasOfAlias",
            defs: "Keep(v, S) == LET u == v IN LET w == u IN w' = S",
            init: r"s = {x \in {1, 2} : x = 1}",
            next: r"Keep(s, {x \in {1, a} : x = a})",
            test: r"1 \in s \/ a \in s",
            inv: "TRUE",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "AliasCompares",
            defs: "Same(v) == LET u == v IN u = {1}",
            init: r"s = {x \in {1, 2} : x = 1}",
            next: r"s' = {x \in {1, 2} : x = n}",
            test: r"Same(s) \/ 2 \in s",
            inv: "TRUE",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
        Model {
            name: "AliasPrimed",
            defs: "Keep(v, S) == LET u == v IN u = S",
            init: r"s = {x \in {1, 2} : x = 1}",
            next: r"Keep(s', {x \in {1, a} : x = a})",
            test: r"1 \in s \/ a \in s",
            inv: "TRUE",
            cfg: "",
            want: (0, (4, 6, 2)),
        },
    ]);
}
