//! Set sizes as TLC observes them (TLC 2026.11.28). TLC's `Cardinality` is its `size()`, which
//! asks each part of a set of functions or tuples its size or emptiness first, failing on an
//! interval of more than 2^31 - 1 members although the set it counts has one member, as
//! `[0..2147483647 -> {0}]` does. The interpreter and the generator once counted such a set
//! mathematically, returning 1 where TLC stops

use crate::support::{
    Ends, Expect, Tlc, assert_every_run, assert_report, check, check_fixture_env, every_run_ends,
    write_spec,
};

#[test]
fn a_part_whose_size_overflows_is_tlcs_error_before_any_shortcut() {
    for module in [
        "FunSetDomainOverflow",
        "FunSetDomainOverflowWide",
        "FunSetRangeOverflow",
        "ProductOverflowFirst",
    ] {
        assert_every_run(
            module,
            &["--tlc-ints"],
            &Expect::everywhere(Tlc::Evaluation),
        );
        let args = ["--cpu-backend", crate::harness::AUTO_COLD, "--tlc-ints"].map(String::from);
        let (code, v) = check_fixture_env(module, &args, &[("WARPSPEC_TIER0_MAX_STATES", "0")]);
        assert_report(module, code, v, &Tlc::Evaluation);
    }
    // TLC stops at an empty factor or domain before it asks the interval its size
    assert_every_run(
        "ProductEmptyFirst",
        &["--tlc-ints"],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}

/// TLC counts an interval, a powerset and a set of functions, records or tuples from the sizes of
/// its parts and lists none of them, so their size is no limit of its own
#[test]
fn a_set_larger_than_any_listed_is_counted_from_its_parts() {
    let counts = r"/\ Cardinality(D) = 65536 + x
        /\ Cardinality(D \X (1..3)) = 196608
        /\ Cardinality([a : D, b : {7, 8}]) = 131072
        /\ Cardinality([1..20 -> {0, 1}]) = 1048576
        /\ Cardinality(SUBSET (1..30)) = 1073741824
        /\ Cardinality([D -> {3}]) = 1
        /\ Cardinality([{} -> D \X D]) = 1
        /\ Cardinality(D \X {} \X D) = 0
        /\ Cardinality(LET s == D \X {1} IN s) = 65536";
    for integers in [&[][..], &["--tlc-ints"]] {
        every_run_ends(
            &format!("counts {integers:?}"),
            (&sized("D == 1..65536", "x' = x", counts), CFG, integers),
            Ends::Passes(1, 2, 1),
            None,
        );
    }
}

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";

fn sized(defs: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n{defs}\nInit == x = 0\n\
         Next == {next}\nInv == {inv}\n====\n"
    )
}

/// A count past 2^31 - 1 is TLC's error only where the integers are TLC's. With 64-bit integers
/// the count is the number of members, which a compiled 32-bit integer cannot hold, and a count
/// past those gives no answer
#[test]
fn a_count_past_32_bits_follows_the_integer_policy() {
    let d = "D == 1..65536";
    let many = [
        (r"D \X D", "4294967296"),
        ("[a : D, b : D]", "4294967296"),
        ("[1..40 -> {0, 1}]", "1099511627776"),
        ("SUBSET (1..40)", "1099511627776"),
        ("(-2147483647)..3", "2147483651"),
    ];
    for (set, size) in many {
        let wrong = format!("Cardinality({set}) = 0");
        every_run_ends(
            &format!("{set} with 32-bit integers"),
            (&sized(d, "x' = x", &wrong), CFG, &["--tlc-ints"]),
            Ends::Raises(1, 1, 1),
            None,
        );
        let right = format!("Cardinality({set}) = {size}");
        for (inv, want) in [(right, Ends::Passes(1, 2, 1)), (wrong, Ends::Violates)] {
            every_run_ends(
                &format!("{inv} with 64-bit integers"),
                (&sized(d, "x' = x", &inv), CFG, &[]),
                want,
                Some("generation"),
            );
        }
    }
    let past = [
        r"(1..3) \X (1..5) \X (1..17) \X (1..257) \X (1..641) \X (1..65537) \X (1..6700417)",
        r"D \X D \X D \X (1..32768)",
        "[1..63 -> {0, 1}]",
        "SUBSET (1..63)",
    ];
    for set in past {
        let inv = format!("Cardinality({set}) = -1");
        let tla = sized(d, "x' = x", &inv);
        let tlc = Ends::Raises(1, 1, 1);
        let at = format!("{set} with 32-bit integers");
        every_run_ends(&at, (&tla, CFG, &["--tlc-ints"]), tlc, None);
        let at = format!("{set} with 64-bit integers");
        every_run_ends(&at, (&tla, CFG, &[]), Ends::Stops, None);
    }
}

/// The error keeps TLC's exit and counts wherever the count is taken
#[test]
fn a_count_past_32_bits_fails_where_tlc_reaches_it() {
    let later = |code, kind, counts| Ends::Fails { code, kind, counts };
    let cases = [
        (
            r"x < 2 /\ x' = x + 1",
            r"x = 1 => Cardinality(D \X D) # 7",
            later(76, "evaluation", (2, 2, 2)),
        ),
        (
            r"x < 2 /\ x' = IF x = 1 THEN Cardinality(D \X D) ELSE x + 1",
            "x >= 0",
            later(75, "next_evaluation", (2, 2, 2)),
        ),
        (
            r"x < 2 /\ x' = x + 1",
            r"x = 1 => Cardinality(D \X 3) # 7",
            later(76, "evaluation", (2, 2, 2)),
        ),
    ];
    for (next, inv, want) in cases {
        every_run_ends(
            &format!("{next} {inv}"),
            (&sized("D == 1..65536", next, inv), CFG, &["--tlc-ints"]),
            want,
            None,
        );
    }
}

/// `@@` lists the keys of both functions and `SelectSeq` what it keeps, each in a vector that
/// grows an entry at a time up to `-maxSetSize`. A key both functions have is listed once, so
/// a merge past the limit can follow one that fit
#[test]
fn a_vector_grown_past_the_limit_stops_the_run() {
    let fits = Ends::Passes(4, 4, 4);
    let grows = |n: u64| Ends::Fails {
        code: 75,
        kind: "next_evaluation",
        counts: (n, n, n),
    };
    let shifted = r"[i \in 1..10 |-> i + n]";
    for (what, guard, want, refused) in [
        (
            "a key the first function comes to lack",
            format!(r"({shifted} @@ ((10 + n) :> 0)) # <<>>"),
            grows(2),
            Some("runner"),
        ),
        (
            "a key the first function always has",
            format!(r"({shifted} @@ ((1 + n) :> 0)) # <<>>"),
            fits,
            None,
        ),
        (
            "equal domains",
            format!(r"DOMAIN ({shifted} @@ [i \in 1..10 |-> n]) # {{}}"),
            fits,
            None,
        ),
        (
            "a constant merge past the limit",
            r"DOMAIN ([i \in 1..10 |-> i] @@ (11 :> 0)) = 1..11".into(),
            grows(1),
            Some("runner"),
        ),
        (
            "a merge applied to a key",
            r"([i \in 1..10 |-> 1 + n] @@ (11 :> 1))[11] = 1".into(),
            grows(1),
            Some("runner"),
        ),
        (
            "ten entries kept",
            r"Len(SelectSeq([i \in 1..12 |-> i + n], LAMBDA a: a > n + 2)) = 10".into(),
            fits,
            None,
        ),
        (
            "an eleventh entry kept",
            r"Len(SelectSeq([i \in 1..12 |-> i + n], LAMBDA a: a > 5 - n)) < 12".into(),
            grows(3),
            Some("runner"),
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, Sequences, TLC\nVARIABLE n\nInit == n = 0\n\
             Next == n < 3 /\\ ({guard}) /\\ n' = n + 1\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        every_run_ends(what, (&tla, cfg, &["--max-set-size", "10"]), want, refused);
    }
}

/// `UNION` lists the members of each set it holds, a lazy `\cup` giving the ones both sides
/// have twice, in one vector that grows up to `-maxSetSize`. The four subsets of `{1, 2}`, each
/// listed twice, and three more members pass a limit of 10 and fit one of 11, although the
/// union has 7 members
#[test]
fn a_flattened_lazy_union_counts_each_copy_toward_the_limit() {
    let tla = r"---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE s
Init == s = 1..2
Next == s' = s
Inv == Cardinality(UNION {((SUBSET s) \cup (SUBSET s)), {{5}, {6}, {7}}}) = 7
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (limit, want, refused) in [
        ("10", Ends::Raises(1, 1, 1), None),
        ("11", Ends::Passes(1, 2, 1), Some("generation")),
    ] {
        let extra = ["--max-set-size", limit];
        every_run_ends(limit, (tla, cfg, &extra), want, refused);
    }
}

/// TLC keeps `s \cup s` lazily for a set `s` of sets, so a product, a set of records or a set
/// of functions over it lists each copy. The eight subsets of `1..3`, each listed twice, give
/// 32 pairs with `{0, 1}` and 256 functions on it, though only 16 and 64 differ. The generator
/// once charged the products only their distinct members and passed a check TLC stops
#[test]
fn a_product_over_a_lazy_union_counts_each_copy_toward_the_limit() {
    let twice = r"(SUBSET s) \cup (SUBSET s)";
    for (what, inv, listed) in [
        (
            "a product",
            format!(r"Cardinality(TLCEval(({twice}) \X {{0, 1}})) = 16"),
            32,
        ),
        (
            "a product of a product",
            format!(r"Cardinality(TLCEval((({twice}) \X {{0}}) \X {{0, 1}})) = 16"),
            32,
        ),
        (
            "a set of records",
            format!("Cardinality(TLCEval([a : {twice}, b : {{0, 1}}])) = 16"),
            32,
        ),
        (
            "a set of functions",
            format!("Cardinality(TLCEval([{{0, 1}} -> {twice}])) = 64"),
            256,
        ),
        (
            "a map over a product",
            format!(r"Cardinality({{p[1] : p \in ({twice}) \X {{0, 1}}}}) = 8"),
            32,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE s\n\
             Init == s = 1..3\nNext == s' = s\nInv == {inv}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        for (limit, want) in [
            (listed - 1, Ends::Raises(1, 1, 1)),
            (listed, Ends::Passes(1, 2, 1)),
        ] {
            let extra = ["--max-set-size", &limit.to_string()];
            every_run_ends(
                &format!("{what} at {limit}"),
                (&tla, cfg, &extra),
                want,
                None,
            );
        }
    }
}

/// What TLC gives for an `ASSUME` over a set too large to list
#[derive(Clone, Copy, Debug)]
enum Assumed {
    Holds,
    /// Exit 10, as the list TLC grows passes `-maxSetSize`
    TooMany,
    /// Exit 10, as TLC's 32-bit `size()` fails or a part raises its own error first
    Fails,
}

/// `CHOOSE`, a quantifier and a set map walk `elements(NORMALIZED)`: `SUBSET S` gives its
/// members one by one and an interval is listed by its size, while every other set grows a
/// list bounded by `-maxSetSize`, after opening its parts. The interpreter once stopped on a
/// set of more than 2^64 members instead of giving TLC's error (TLC 2026.11.28)
#[test]
fn a_bound_too_large_to_list_is_tlcs_error_for_each_kind_of_set() {
    use Assumed::{Fails, Holds, TooMany};
    let wide = [r"(1..10000)"; 10].join(r" \X ");
    let wide = format!(r"(CHOOSE t \in {wide} : TRUE)[1] = 1");
    let ints: &[&str] = &["--tlc-ints"];
    let cases: &[(&str, &[&str], Assumed)] = &[
        (
            r"(CHOOSE f \in [1..80 -> BOOLEAN] : TRUE)[1] = TRUE",
            &[],
            TooMany,
        ),
        (r"(CHOOSE f \in [1..80 -> {1}] : TRUE)[1] = 1", &[], Holds),
        (r"(CHOOSE f \in [{} -> Nat] : TRUE) = <<>>", &[], Holds),
        (r"\A f \in [1..80 -> BOOLEAN] : TRUE", &[], TooMany),
        (r"\E f \in [1..80 -> BOOLEAN] : TRUE", &[], TooMany),
        (r"{f[1] : f \in [1..80 -> BOOLEAN]} = BOOLEAN", &[], TooMany),
        (
            r"(CHOOSE r \in [a : 1..10000, b : 1..10000, c : 1..10000, d : 1..10000, e : 1..10000] : TRUE).a = 1",
            &[],
            TooMany,
        ),
        (&wide, &[], TooMany),
        (r"(CHOOSE s \in SUBSET (1..80) : TRUE) = {}", &[], Holds),
        (r"(CHOOSE x \in 1..2000000 : TRUE) = 1", &[], Holds),
        (
            r"(CHOOSE s \in (SUBSET (1..30)) \cup {{}} : TRUE) = {}",
            &[],
            TooMany,
        ),
        (
            r"(CHOOSE f \in [1..80 -> BOOLEAN] \cup {<<>>} : TRUE) = <<>>",
            &[],
            TooMany,
        ),
        (
            r"(CHOOSE f \in UNION {[1..80 -> BOOLEAN]} : TRUE)[1] = TRUE",
            &[],
            TooMany,
        ),
        (
            r"(CHOOSE s \in UNION {SUBSET (1..30)} : TRUE) = {}",
            &[],
            TooMany,
        ),
        (
            r"(CHOOSE x \in UNION (SUBSET (1..25)) : TRUE) = 1",
            &[],
            TooMany,
        ),
        // opening the enumerator fails before the list grows
        (
            r#"(CHOOSE f \in [1..80 -> {1, "a"}] : TRUE)[1] = 1"#,
            &[],
            Fails,
        ),
        (
            r"(CHOOSE f \in [1..80 -> BOOLEAN] \cup Nat : TRUE) = 1",
            &[],
            Fails,
        ),
        (
            r"(CHOOSE f \in [SUBSET (1..31) -> BOOLEAN] : TRUE)[{}] = TRUE",
            &[],
            Fails,
        ),
        (
            r"(CHOOSE f \in [0..2147483647 -> BOOLEAN] : TRUE)[0] = TRUE",
            ints,
            Fails,
        ),
        (r"(CHOOSE x \in 0..2147483647 : TRUE) = 0", ints, Fails),
        // 64-bit checks walk an interval of any size
        (r"(CHOOSE x \in 0..2147483647 : TRUE) = 0", &[], Holds),
        // a function's domain and a comparison ask a size too
        (r"[f \in [1..80 -> BOOLEAN] |-> 0] # <<>>", &[], Fails),
        (
            r"DOMAIN [f \in [1..80 -> BOOLEAN] |-> 0] # {}",
            &[],
            TooMany,
        ),
        (r"SUBSET (1..32) # {{}}", &[], Fails),
        (r"(0..2147483647) # {1}", &[], Fails),
    ];
    let dir = tempfile::tempdir().expect("temp dir");
    for &(expr, flags, want) in cases {
        let tla = format!("---- MODULE M ----\nEXTENDS Integers\nASSUME {expr}\n====\n");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, "");
        let flags: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
        // no search starts, so the storage modes add nothing
        for backend in ["interp", "jit", crate::harness::AUTO_COLD] {
            let (code, v) = check(&spec, &conf, backend, &flags);
            let at = format!("{expr} {flags:?} on {backend}: {v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{at}");
            if matches!(want, Holds) {
                assert_eq!((code, &v["result"]), (Some(0), &"ok".into()), "{at}");
                continue;
            }
            assert_eq!((code, &v["result"]), (Some(10), &"error".into()), "{at}");
            assert_eq!(v["error"]["kind"], "assumption", "{at}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
            let grown = v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("too many elements (>1000000)"));
            assert_eq!(grown, matches!(want, TooMany), "{at}");
        }
    }
}
