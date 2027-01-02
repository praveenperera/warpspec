//! Set sizes as TLC observes them (TLC 2026.11.28). TLC's `Cardinality` is its `size()`, which
//! asks each part of a set of functions or tuples its size or emptiness first, failing on an
//! interval of more than 2^31 - 1 members although the set it counts has one member, as
//! `[0..2147483647 -> {0}]` does. The interpreter and the generator once counted such a set
//! mathematically, returning 1 where TLC stops

use crate::support::{
    Ends, Expect, Tlc, assert_every_run, assert_report, check_fixture_env, every_run_ends,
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
            &Expect {
                tier0: Tlc::Evaluation,
                ..Expect::everywhere(Tlc::TooLarge)
            },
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

/// TLC's `CHOOSE x \in S : P` calls `((Enumerable)S).elements(Ordering.NORMALIZED)`.
/// `SubsetValue` overrides it lazily and `IntervalValue` pre-allocates without `ValueVec`;
/// every other enumerable set (`[D -> R]`, `[f: S]`, `S \X T`, `A \cup B`, `UNION S`) calls
/// `toSetEnum()` into a `-maxSetSize`-bounded `ValueVec` and fails with exit 10 in `ASSUME`
/// even when the set's cardinality exceeds `u64::MAX` or `u128::MAX`
#[test]
fn choose_over_oversized_sets_follows_tlc_per_set_form() {
    use crate::harness::{BACKENDS, check};

    let cases: &[(&str, &str, &[&str], i32, &str)] = &[
        (
            "funset_over_u64",
            "(CHOOSE f \\in [1..80 -> BOOLEAN] : TRUE)[1] = TRUE",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "funset_singleton_range",
            "(CHOOSE f \\in [1..80 -> {1}] : TRUE)[1] = 1",
            &[],
            0,
            "",
        ),
        (
            "funset_empty_domain",
            "(CHOOSE f \\in [{} -> Nat] : TRUE) = <<>>",
            &[],
            0,
            "",
        ),
        (
            "recset_over_u64",
            "(CHOOSE r \\in [a: 1..10000, b: 1..10000, c: 1..10000, d: 1..10000, e: 1..10000] : TRUE).a = 1",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "product_over_u128",
            "(CHOOSE t \\in (1..10000) \\X (1..10000) \\X (1..10000) \\X (1..10000) \\X (1..10000) \\X (1..10000) \\X (1..10000) \\X (1..10000) \\X (1..10000) \\X (1..10000) : TRUE)[1] = 1",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "subset_lazy_normalized",
            "(CHOOSE s \\in SUBSET (1..80) : TRUE) = {}",
            &[],
            0,
            "",
        ),
        (
            "interval_past_max_set_size",
            "(CHOOSE x \\in 1..2000000 : TRUE) = 1",
            &[],
            0,
            "",
        ),
        (
            "interval_32bit_overflow_tlc_ints",
            "(CHOOSE x \\in 0..2147483647 : TRUE) = 0",
            &["--tlc-ints"],
            10,
            "32bits",
        ),
        (
            "interval_32bit_ok_math",
            "(CHOOSE x \\in 0..2147483647 : TRUE) = 0",
            &[],
            0,
            "",
        ),
        (
            "cup_subset_over_max_set_size",
            "(CHOOSE s \\in (SUBSET (1..30)) \\cup {{}} : TRUE) = {}",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "cup_funset_over_u64",
            "(CHOOSE f \\in ([1..80 -> BOOLEAN]) \\cup {1} : TRUE) = 1",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "union_funset_over_u64",
            "(CHOOSE f \\in UNION {[1..80 -> BOOLEAN]} : TRUE) = 1",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "union_subset_over_max_set_size",
            "(CHOOSE s \\in UNION {SUBSET (1..30)} : TRUE) = {}",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "union_powerset_raw_over_max_set_size",
            "(CHOOSE x \\in UNION (SUBSET (1..25)) : TRUE) = 1",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "funset_bad_range_before_max_set_size",
            "(CHOOSE f \\in [1..80 -> {1, \"a\"}] : TRUE)[1] = 1",
            &[],
            10,
            "compare",
        ),
        (
            "funset_huge_dom_tlc_ints",
            "(CHOOSE f \\in [0..2147483647 -> BOOLEAN] : TRUE)[0] = TRUE",
            &["--tlc-ints"],
            10,
            "32bits",
        ),
        (
            "forall_funset_over_u64",
            "\\A f \\in [1..80 -> BOOLEAN] : TRUE",
            &[],
            10,
            "too many elements (>1000000)",
        ),
        (
            "exists_funset_over_u64",
            "\\E f \\in [1..80 -> BOOLEAN] : TRUE",
            &[],
            10,
            "too many elements (>1000000)",
        ),
    ];

    let cfg = "";
    for &(name, expr, extra, want_code, want_msg) in cases {
        let tla = format!("---- MODULE M ----\nEXTENDS Integers, Naturals\nASSUME {expr}\n====\n");
        for backend in BACKENDS {
            let mut args = vec!["--cpu-backend", backend];
            args.extend_from_slice(extra);
            let (code, v) = check(&tla, cfg, &args);
            assert_eq!(code, want_code, "{name} on {backend}: {v}");
            if want_code == 0 {
                assert_eq!(v["outcome"], "passed", "{name} on {backend}: {v}");
            } else {
                assert_eq!(v["outcome"], "violation", "{name} on {backend}: {v}");
                let err = v["error"].as_str().unwrap_or("");
                assert!(
                    err.to_lowercase().contains(&want_msg.to_lowercase()),
                    "{name} on {backend}: expected {want_msg:?} in {err:?} ({v})"
                );
            }
        }
    }
}
