//! Checks of the built `warpspec` under `--max-set-size 10`, on the interpreter, a cold default
//! check and the forced CPU compilers. `Bags!BagCup` grows a plain `tlc2.util.Vect`, which the
//! limit never bounds, while `BagUnion`, `BagOfAll` and `TLC!@@` grow a `ValueVec`, which it
//! does. `SetToBag` builds no lambda: it lists its operand. Every exit, count and trace is TLC 2026.11.28.004411's with `-workers 1 -maxSetSize 10`

#[path = "support/harness.rs"]
mod harness;

use serde_json::{Value, json};

use harness::{AUTO_COLD, counts, json, run};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

const DYNAMIC: &[&str] = &["interp", AUTO_COLD];
const JIT: &[&str] = &["jit"];
const COMPILERS: &[&str] = &["jit", "rustc"];
const ALL: &[&str] = &["interp", AUTO_COLD, "jit", "rustc"];

/// The last key of a bag that grows with `n`, which counts from 0 to 3, up to ten keys
const TEN: &str = "(IF n > 2 THEN 10 ELSE 8 + n)";

/// The last key of a bag that takes its eleventh key at `n = 2`
const ELEVEN: &str = "(9 + n)";

/// Where a spec reads the bag
#[derive(Clone, Copy, Debug)]
enum Site {
    Guard,
    Invariant,
}

#[derive(Clone, Copy, Debug)]
enum Want {
    Passed,
    /// The set limit stops the check on the state `n = 2`
    Limited,
    /// Exit 1 with this error kind and reason, and no part of an answer
    Declined(&'static str, &'static str),
}

const NO_PLAN: Want = Want::Declined("generation", "unsupported");
const NO_BUILTIN: Want = Want::Declined("runner", "unsupported");
/// The compiled search reached a bag whose size it cannot settle against the limit
const UNSETTLED: Want = Want::Declined("runner", "unsettled");

fn check(next: &str, inv: &str, engine: &str) -> (Option<i32>, Value) {
    check_from("n = 0", next, inv, engine)
}

fn check_from(init: &str, next: &str, inv: &str, engine: &str) -> (Option<i32>, Value) {
    let body = format!("VARIABLE n\n\nInit == {init}\nNext == {next}\nInv == {inv}\n");
    check_module(&body, engine)
}

/// Checks with a second variable `k`, always 2, which keeps startup from folding a bag
fn check_with_two(init: &str, next: &str, inv: &str, engine: &str) -> (Option<i32>, Value) {
    let body = format!(
        "VARIABLES n, k\n\nInit == n = {init} /\\ k = 2\nNext == {next} /\\ k' = k\nInv == {inv}\n"
    );
    check_module(&body, engine)
}

fn check_module(body: &str, engine: &str) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
    let text = format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences, Bags, TLC\n{body}====\n"
    );
    std::fs::write(&tla, text).expect("write the module");
    std::fs::write(&cfg, CFG).expect("write the cfg");
    let (tla, cfg) = (tla.to_str().expect("UTF-8"), cfg.to_str().expect("UTF-8"));
    let flags = ["--cpu", "--cpu-backend", engine, "--json"];
    let limit = ["--max-set-size", "10"];
    let out = run(&[&["check", tla, cfg][..], &flags, &limit].concat());
    (out.status.code(), json(&out))
}

/// Asserts the whole answer: its exit, verdict, counts, error and trace
fn assert_limited(at: &str, (code, v): &(Option<i32>, Value), exit: i32, states: u64) {
    assert_eq!(*code, Some(exit), "{at}: {v}");
    assert_eq!(v["result"], "error", "{at}: {v}");
    assert_eq!(counts(v), (states, states, states), "{at}: {v}");
    let said = v["error"]["message"].as_str().expect("an error message");
    let limit = "Attempted to construct a set with too many elements (>10).";
    assert!(said.contains(limit), "{at}: {v}");
    let trace: Vec<_> = (v["trace"].as_array().into_iter().flatten())
        .map(|state| state["tla"].clone())
        .collect();
    let expected: Vec<_> = (0..states).map(|n| json!({"n": n.to_string()})).collect();
    assert_eq!(trace, expected, "{at}: {v}");
}

fn assert_passed(at: &str, (code, v): &(Option<i32>, Value), totals: (u64, u64, u64)) {
    assert_eq!(*code, Some(0), "{at}: {v}");
    assert_eq!(v["result"], "ok", "{at}: {v}");
    assert_eq!(counts(v), totals, "{at}: {v}");
    assert!(v["error"].is_null() && v["trace"].is_null(), "{at}: {v}");
}

/// Asserts a stop that carries no part of an answer
fn assert_declined(at: &str, (code, v): &(Option<i32>, Value), kind: &str, reason: &str) {
    assert_eq!(*code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
    assert_eq!(v["error"]["reason"], reason, "{at}: {v}");
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}: {v}");
}

/// Checks `predicate`, true wherever it has a value, on each engine
fn verify(predicate: &str, site: Site, engines: &[&str], want: Want) {
    let count = r"n < 3 /\ n' = n + 1";
    let (next, inv) = match site {
        Site::Guard => (format!(r"{count} /\ {predicate}"), "n < 5"),
        Site::Invariant => (count.to_owned(), predicate),
    };
    for engine in crate::harness::active_backends(engines) {
        let at = format!("{predicate} as {site:?} on {engine}");
        let answer = check(&next, inv, engine);
        match want {
            Want::Passed => assert_passed(&at, &answer, (4, 4, 4)),
            Want::Limited => {
                let exit = match site {
                    Site::Guard => 75,
                    Site::Invariant => 76,
                };
                assert_limited(&at, &answer, exit, 3);
            }
            Want::Declined(kind, reason) => assert_declined(&at, &answer, kind, reason),
        }
    }
}

#[test]
fn bag_addition_grows_past_the_limit_in_a_guard() {
    for last in [TEN, ELEVEN] {
        let sum = format!("(SetToBag(1..6) (+) SetToBag(7..{last})) # <<>>");
        verify(&sum, Site::Guard, DYNAMIC, Want::Passed);
        verify(&sum, Site::Guard, COMPILERS, UNSETTLED);
    }
}

#[test]
fn bag_addition_grows_past_the_limit_in_an_invariant() {
    for last in [TEN, ELEVEN] {
        let sum = format!("(SetToBag(1..6) (+) SetToBag(7..{last})) # <<>>");
        verify(&sum, Site::Invariant, DYNAMIC, Want::Passed);
        verify(&sum, Site::Invariant, COMPILERS, NO_PLAN);
    }
    let copies = r"CopiesIn(11, [i \in 1..10 |-> 1 + n] (+) (11 :> 1)) = 1";
    verify(copies, Site::Invariant, DYNAMIC, Want::Passed);
    verify(copies, Site::Invariant, COMPILERS, NO_PLAN);
}

/// Startup folds a constant bag, so the compilers hold only its value
#[test]
fn a_constant_bag_keeps_its_operators_limit() {
    for sum in [
        "(SetToBag(1..6) (+) SetToBag(7..12)) # <<>>",
        r"CopiesIn(11, [i \in 1..10 |-> 1] (+) (11 :> 1)) = 1",
    ] {
        for engine in crate::harness::active_backends(ALL) {
            let at = format!("{sum} on {engine}");
            assert_passed(&at, &check("n' = n", sum, engine), (1, 2, 1));
        }
    }
    for (limited, planned) in [
        ("BagUnion({SetToBag(1..6), SetToBag(7..12)}) # <<>>", false),
        ("BagOfAll(LAMBDA e : e, SetToBag(1..11)) # <<>>", false),
        (r"([i \in 1..10 |-> 1] @@ (11 :> 1)) # <<>>", true),
    ] {
        for engine in crate::harness::active_backends(ALL) {
            let at = format!("{limited} on {engine}");
            let answer = check("n' = n", limited, engine);
            if planned || DYNAMIC.contains(&engine) {
                assert_limited(&at, &answer, 75, 1);
            } else {
                assert_declined(&at, &answer, "generation", "unsupported");
            }
        }
    }
}

/// Only a new key counts toward the limit, wherever the union meets it
#[test]
fn bag_union_stops_at_its_eleventh_key() {
    for first in [7, 1] {
        for (last, want) in [(TEN, Want::Passed), (ELEVEN, Want::Limited)] {
            let union = format!("BagUnion({{SetToBag(1..6), SetToBag({first}..{last})}}) # <<>>");
            for (site, declined) in [(Site::Guard, NO_BUILTIN), (Site::Invariant, NO_PLAN)] {
                verify(&union, site, DYNAMIC, want);
                verify(&union, site, JIT, declined);
            }
        }
    }
}

#[test]
fn bag_of_all_stops_at_its_eleventh_image() {
    for (image, last, want) in [
        ("e", TEN, Want::Passed),
        ("e", ELEVEN, Want::Limited),
        ("e % 2", ELEVEN, Want::Passed),
    ] {
        let bag = format!("BagOfAll(LAMBDA e : {image}, SetToBag(1..{last})) # <<>>");
        for (site, declined) in [(Site::Guard, NO_BUILTIN), (Site::Invariant, NO_PLAN)] {
            verify(&bag, site, DYNAMIC, want);
            verify(&bag, site, JIT, declined);
        }
    }
}

/// TLC lists and normalizes the operand of `SetToBag`, so `BagOfAll` meets its keys in order,
/// whether the bag is new or a state holds it. The last image tells which key came last
#[test]
fn bag_of_all_reads_a_listed_bag_in_order() {
    let image = "LAMBDA e : IF TLCSet(1, e) THEN 0 ELSE 0";
    for (bag, size, last) in [
        ("SetToBag(1..k + 1)", 3, "3"),
        ("SetToBag({k + 3, k, k + 1})", 3, "5"),
        ("SetToBag(SUBSET {k})", 2, "{2}"),
        (r#"SetToBag({"later", "early"})"#, 2, r#""early""#),
        ("[e \\in {k + 1, 1, k} |-> 1]", 3, "3"),
    ] {
        for engine in DYNAMIC {
            let folded = |bag: &str| {
                format!(r"BagOfAll({image}, {bag}) = (0 :> {size}) /\ TLCGet(1) = {last}")
            };
            let direct = check_with_two("0", "n' = n", &folded(bag), engine);
            assert_passed(&format!("{bag} on {engine}"), &direct, (1, 2, 1));
            let held = format!(
                "VARIABLES b, k\n\nInit == k = 2 /\\ b = {bag}\n\
                 Next == {} /\\ UNCHANGED <<b, k>>\nInv == TRUE\n",
                folded("b")
            );
            let held = check_module(&held, engine);
            assert_passed(&format!("{bag} held on {engine}"), &held, (1, 2, 1));
        }
    }
}

/// `BagsExt!FoldBag` walks the bag's keys in the same order, which `Append` shows
#[test]
fn fold_bag_walks_a_listed_bag_in_order() {
    for (bag, folded) in [
        ("SetToBag(1..k + 1)", "<<1, 2, 3>>"),
        ("SetToBag({k + 3, k, k + 1})", "<<2, 3, 5>>"),
        ("[e \\in {k + 1, k} |-> e]", "<<2, 2, 3, 3, 3>>"),
    ] {
        let body = format!(
            "LOCAL INSTANCE BagsExt\nVARIABLES b, k\n\nInit == k = 2 /\\ b = {bag}\n\
             Next == UNCHANGED <<b, k>>\n\
             Fold(bag) == FoldBag(LAMBDA a, e : Append(a, e), <<>>, bag)\n\
             Inv == Fold({bag}) = {folded} /\\ Fold(b) = {folded}\n"
        );
        for engine in DYNAMIC {
            let at = format!("{bag} on {engine}");
            assert_passed(&at, &check_module(&body, engine), (1, 2, 1));
        }
    }
}

/// `@@` grows the same bounded vector, while `(-)` and `\sqsubseteq` grow none
#[test]
fn neighboring_function_operators_keep_their_limits() {
    for (site, declined) in [(Site::Guard, NO_BUILTIN), (Site::Invariant, NO_PLAN)] {
        let merge = |last| format!("(SetToBag(1..6) @@ SetToBag(7..{last})) # <<>>");
        verify(&merge(TEN), site, ALL, Want::Passed);
        verify(&merge(ELEVEN), site, DYNAMIC, Want::Limited);
        verify(&merge(ELEVEN), site, COMPILERS, UNSETTLED);

        let difference = format!("(SetToBag(1..{ELEVEN}) (-) SetToBag(1..1)) # <<>>");
        verify(&difference, site, ALL, Want::Passed);
        let subset = format!(r"~(SetToBag(1..{ELEVEN}) \sqsubseteq SetToBag(1..2))");
        verify(&subset, site, DYNAMIC, Want::Passed);
        verify(&subset, site, JIT, declined);
    }
}

/// TLC's Java method lists `S` and normalizes it, where `[e \in S |-> 1]` keeps an interval or a
/// `SUBSET` as its unlisted domain. That domain prints, evaluates and repeats differently
#[test]
fn set_to_bag_lists_its_operand() {
    let text = r#"ToString(DOMAIN SetToBag(1..n)) # "1..2""#;
    let subsets = r"DOMAIN SetToBag(SUBSET {1})";
    let twice = format!(r"n \in {subsets} \cup {subsets}");
    let members = r#"n' = ToString(BagToSet(SetToBag(0..1)))"#;
    let limited_by_n = r"n < 2 /\ n' = n + 1";
    // no compiler takes `ToString`
    for (init, next, inv, totals, engines) in [
        ("n = 0", limited_by_n, text, (3, 3, 3), DYNAMIC),
        (&twice, "n' = n", "TRUE", (2, 4, 1), ALL),
        (
            r#"n \in {"", "{0, 1}"}"#,
            members,
            "TRUE",
            (2, 4, 1),
            DYNAMIC,
        ),
    ] {
        for engine in crate::harness::active_backends(engines) {
            let at = format!("{init}, {next}, {inv} on {engine}");
            assert_passed(&at, &check_from(init, next, inv, engine), totals);
        }
    }
}

/// The bytecode of `SetToBag` lists its operand, and that of `BagToSet` returns the domain its
/// function conversion made: an interval stays one, and a `SUBSET` is listed
#[test]
fn bag_domains_take_the_form_tlc_builds() {
    let lambda = r"BagToSet([y \in SUBSET {k} |-> 1])";
    let listed = "DOMAIN SetToBag(SUBSET {k})";
    for set in [lambda, listed] {
        let next = format!(r"n' \in ({set}) \cup ({set})");
        for engine in crate::harness::active_backends(ALL) {
            let at = format!("{next} on {engine}");
            assert_passed(&at, &check_with_two("{}", &next, "TRUE", engine), (2, 5, 2));
        }
    }
    for inv in [
        format!(r#"ToString({lambda}) = "{{{{}}, {{2}}}}""#),
        r#"ToString(BagToSet([y \in 1..k |-> 1])) = "1..2""#.to_owned(),
        r#"ToString(BagToSet(SetToBag(1..k))) = "{1, 2}""#.to_owned(),
    ] {
        for engine in DYNAMIC {
            let at = format!("{inv} on {engine}");
            assert_passed(&at, &check_with_two("0", "n' = n", &inv, engine), (1, 2, 1));
        }
    }
}

/// An empty listed domain holds no key of any kind, while an empty interval still refuses a
/// string
#[test]
fn an_empty_bag_ignores_an_update_at_any_key() {
    let update = |f: &str| format!(r#"[{f} EXCEPT !["a"] = 1] = <<>>"#);
    for (bag, planned) in [
        ("SetToBag(1..0)", true),
        ("SetToBag(3..k)", true),
        ("(SetToBag(3..k) (+) EmptyBag)", false),
        ("(SetToBag({k}) (-) SetToBag({k}))", false),
        ("BagUnion({})", true),
    ] {
        let inv = update(bag);
        for engine in crate::harness::active_backends(ALL) {
            let at = format!("{inv} on {engine}");
            let answer = check_with_two("0", "n' = n", &inv, engine);
            if planned || DYNAMIC.contains(&engine) {
                assert_passed(&at, &answer, (1, 2, 1));
            } else {
                assert_declined(&at, &answer, "generation", "unsupported");
            }
        }
    }
    let inv = update(r"[e \in 3..k |-> 1]");
    for engine in crate::harness::active_backends(ALL) {
        let answer = check_with_two("0", "n' = n", &inv, engine);
        let reason = "Attempted to apply function with integer domain to the non-integer argument";
        assert_fails_at_start(&format!("{inv} on {engine}"), &answer, reason);
    }
}

/// Asserts an evaluation error on the initial state that says `reason`
fn assert_fails_at_start(at: &str, (code, v): &(Option<i32>, Value), reason: &str) {
    assert_eq!(*code, Some(75), "{at}: {v}");
    assert_eq!(v["result"], "error", "{at}: {v}");
    assert_eq!(counts(v), (1, 1, 1), "{at}: {v}");
    let said = v["error"]["message"].as_str().expect("an error message");
    assert!(said.contains(reason), "{at}: {v}");
}

/// TLC builds a function on a listed domain at once, so its failing entry ends the check.
/// On `SUBSET {n}` itself nothing reads the failing entry, and the check passes
#[test]
fn a_failing_function_on_a_bag_domain_ends_the_check() {
    let next = r"n < 1 /\ n' = n + 1";
    let zero = r"The second argument of \div is 0.";
    let over = |set: &str| format!(r"DOMAIN [z \in {set} |-> 1 \div Cardinality(z)] # {{}}");
    let sized = |set: &str| format!(r"n' = Cardinality(DOMAIN [z \in {set} |-> 1 \div 0])");
    for (set, planned) in [("SUBSET {n}", false), ("SUBSET {1}", true)] {
        let inv = over(&format!("DOMAIN SetToBag({set})"));
        for engine in crate::harness::active_backends(ALL) {
            let at = format!("{inv} on {engine}");
            let answer = check(next, &inv, engine);
            if planned || DYNAMIC.contains(&engine) {
                assert_fails_at_start(&at, &answer, zero);
            } else {
                assert_declined(&at, &answer, "runner", "unsupported");
            }
        }
    }
    let unread = over("SUBSET {n}");
    for engine in crate::harness::active_backends(ALL) {
        let at = format!("{unread} on {engine}");
        assert_passed(&at, &check(next, &unread, engine), (2, 2, 2));
    }
    for domain in [
        "DOMAIN SetToBag(SUBSET {k})",
        r"BagToSet([y \in SUBSET {k} |-> 1])",
        r"BagToSet([y \in 1..k |-> 1])",
        r"BagToSet([y \in (1..2) \X {k} |-> 1])",
    ] {
        let step = sized(domain);
        for engine in crate::harness::active_backends(ALL) {
            let at = format!("{step} on {engine}");
            assert_fails_at_start(&at, &check_with_two("0", &step, "TRUE", engine), zero);
        }
    }
}
