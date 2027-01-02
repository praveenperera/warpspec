//! Where and how TLC raises an error a filter's predicate raises. TLC keeps `{x \in S : P}`
//! over a set `S` that is not `Reducible` as a lazy `SetPredValue`, which evaluates `P` only
//! where something lists the set or tests a member: later in the step, as the successor is
//! fingerprinted, or never, under a VIEW that leaves the set unread or in a step a later
//! conjunct disables or leaves incomplete. Its exit there depends on what lists the set: its
//! breadth-first replay gives each value it builds its source but copies a `SetPredValue`
//! without one, and a sourced `\cup`, `\cap`, tuple or set of sets wraps the error in a
//! `FingerprintException` (exit 75), where listing the filter itself keeps the error's own
//! exit (255 for `\div` by zero). `SetPredValue.member` raises a standard module's error or a
//! false Assert it meets as its own core error (exit 75, "Cannot decide if element").
//!
//! The compiled checks stage `P` on every member as they build the set, and raised its error
//! there with its own exit, so they gave 255 where TLC 2026.11.28 gives 75, and an error where
//! TLC never lists the set and passes. An error staged there now stops the run without an
//! answer, as does a predicate that prints, and tier 0 declines such a filter, while a walk
//! that tests membership in a lazy filter raises TLC's core error where TLC does

use serde_json::Value;

use crate::gen_error_class::{forced, transcript};
use crate::harness::counts;
use crate::support::{
    BACKENDS, Verdict, assert_verdict, assert_verdict_past, check, modes, stopped_counts, tlc,
    write_spec,
};

/// Module `M` with variables `s`, `n` and `t`, `s` starting as the unbuilt union TLC keeps
/// lazy, and the conjuncts `next` after `n = 0`
fn module(next: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLES s, n, t\n\
         View == <<n, t>>\n\
         Init == s = {{<<0, 0>>}} \\cup ({{1}} \\X (0..1)) /\\ n = 0 /\\ t = 0\n\
         Next == n = 0 /\\ {next}\n====\n"
    )
}

/// The cfg, with `VIEW View` where `view`, which leaves `s` unfingerprinted
fn cfg(view: bool) -> String {
    format!(
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{}",
        if view { "VIEW View\n" } else { "" }
    )
}

/// The filter over `s` whose predicate divides by zero on `<<1, 0>>` and `<<1, 1>>`
const DIV: &str = "{p \\in s : 6 \\div (p[1] - 1) > 0}";

/// The filter over `s` whose predicate applies `<<1>>` outside its domain on `<<1, 1>>`
const CORE: &str = "{p \\in s : <<1>>[p[2] + 1] = 1}";

/// The interpreter's exit code on `tla` and `cfg`
fn interp_exit(tla: &str, cfg: &str) -> Option<i32> {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "M", tla, cfg);
    check(&tla, &cfg, "interp", &[]).0
}

/// Every run of a lazy filter whose predicate raises, or prints, where only the run would
/// tell whether and how TLC raises it, stops without an answer: TLC 2026.11.28's verdict for
/// each case is in its comment, and the compiled checks gave 255 or an error before
#[test]
fn an_error_in_a_lazy_filter_never_answers_otherwise_than_tlc() {
    let cases: Vec<(&str, String, String)> = vec![
        // the issue's spec: `Cardinality` lists the `\cap` holding the filter, whose
        // FingerprintException exits 75 (TLC: 75, 1 distinct, 1 generated)
        (
            "CountedThroughCap",
            module(&format!(
                "n' = 1 /\\ s' = ({DIV} \\cup {{<<n, n>>}}) \\cap ((0..4) \\X (0..1)) \
                 /\\ t' = Cardinality(s') % 5"
            )),
            cfg(true),
        ),
        // the minimized spec: TLC reports `n` and `t` unassigned before it lists `s'`
        // (TLC: 75, "Successor state is not completely specified")
        (
            "Incomplete",
            module(&format!(
                "s' = ({DIV} \\cup {{<<n, n>>}}) \\cap ((0..4) \\X (0..1))"
            )),
            cfg(true),
        ),
        // the VIEW never reads `s`, so TLC never lists the filter (TLC: passes, 2 distinct,
        // 2 generated)
        (
            "NeverListed",
            module(&format!(
                "n' = 1 /\\ s' = ({DIV} \\cup {{<<n, n>>}}) \\cap ((0..4) \\X (0..1)) /\\ t' = 0"
            )),
            cfg(true),
        ),
        // a core error the VIEW leaves unraised too (TLC: passes, 2 distinct, 2 generated)
        (
            "CoreNeverListed",
            module(&format!(
                "n' = 1 /\\ s' = ({CORE} \\cup {{<<n, n>>}}) \\cap ((0..4) \\X (0..1)) /\\ t' = 0"
            )),
            cfg(true),
        ),
        // a later conjunct disables the step first (TLC: passes, 1 distinct, 1 generated)
        (
            "Disabled",
            module(&format!(
                "n' = 1 /\\ s' = {DIV} \\cup {{<<9, 9>>}} /\\ t' = 0 /\\ n > 5"
            )),
            cfg(true),
        ),
        // `Cardinality` of the filter itself keeps `\div`'s own exit (TLC: 255)
        (
            "CountedAlone",
            module(&format!("n' = 1 /\\ s' = {DIV} /\\ t' = Cardinality(s')")),
            cfg(true),
        ),
        // TLC prints nothing, as it never lists the filter (TLC: passes, 2 distinct, 2
        // generated, no output)
        (
            "PrintsNeverListed",
            module(
                "n' = 1 /\\ s' = ({p \\in s : PrintT(<<\"SIDE\", p>>) /\\ p[1] < 5} \
                 \\cup {<<n, n>>}) \\cap ((0..4) \\X (0..1)) /\\ t' = 0",
            ),
            cfg(true),
        ),
    ];
    // Cases that tier 0 evaluates directly to TLC's exact verdict (via `Lazy::FailedFilter` +
    // fingerprint-time normalization) while the compiled backends (`jit`, `rustc`) still refuse
    let tier0_verdict = |name: &str| match name {
        "Disabled" => Some((0, Some((1, 1, 1)))),
        "CountedAlone" => Some((255, None)),
        "PrintsNeverListed" => Some((0, Some((2, 2, 2)))),
        _ => None,
    };
    for (name, tla, cfg) in &cases {
        let dir = tempfile::tempdir().expect("a temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
        for b in BACKENDS {
            for mode in modes(dir.path(), name) {
                let (code, v) = check(&spec, &conf, b, &mode);
                let at = format!("{name} on {b} {mode:?}: {v}");
                if b == "auto-cold"
                    && mode.is_empty()
                    && let Some((want_code, want_counts)) = tier0_verdict(name)
                {
                    assert_eq!(code, Some(want_code), "{at}");
                    assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                    if let Some(want_counts) = want_counts {
                        assert_eq!(v["result"], "ok", "{at}");
                        assert_eq!(counts(&v), want_counts, "{at}");
                    }
                } else {
                    assert_eq!(code, Some(1), "{at}");
                }
            }
        }
        let want_interp = tier0_verdict(name).map_or(1, |(c, _)| c);
        assert_eq!(interp_exit(tla, cfg), Some(want_interp), "{name} on interp");
        // a stop without an answer prints nothing first
        for b in BACKENDS.iter().copied().chain(["interp"]) {
            // the filter could print, though none does: a compiled search asked for by name
            // leaves TLC's output to the interpreter
            let never_listed = *name == "PrintsNeverListed";
            let args = ["-config", "M.cfg", "M.tla"];
            let answer = if never_listed {
                transcript(dir.path(), b, &args)
            } else {
                Some(tlc(dir.path(), b, &args))
            };
            let Some((code, text)) = answer else {
                continue;
            };
            let expected = if never_listed || !forced(b) {
                want_interp
            } else {
                1
            };
            assert_eq!(code, Some(expected), "{name} on {b}:\n{text}");
            if never_listed {
                for line in [
                    "2 states generated, 2 distinct states found, 0 states left on queue.",
                    "The depth of the complete state graph search is 2.",
                ] {
                    assert!(text.contains(line), "{name} on {b}:\n{text}");
                }
            }
            assert!(!text.contains("SIDE"), "{name} on {b} printed:\n{text}");
        }
    }
}

/// Filters whose predicate's errors the compiled checks raised where TLC does not, or did not
/// raise where TLC does: TLC 2026.11.28's exit for each is in its comment. Each backend gives
/// TLC's exit where the generator knows where TLC raises the error, and stops without an
/// answer where it does not
#[test]
fn a_filter_raises_its_predicate_errors_where_tlc_does() {
    let cfg = cfg(false);
    let view = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW View\n";
    let cases: Vec<(&str, &str, &str, Verdict)> = vec![
        // `Q` skipped inside the filter, which TLC tests a member of, divides by zero in the
        // later conjunct, where it keeps `\div`'s own exit (TLC: 255)
        (
            "ReusedOutsideTheFilter",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES n, t\nQ == 6 \\div n > 0\n\
             Init == n = 0 /\\ t = <<0, 0>>\n\
             Next == /\\ n' = n + 1\n\
             \x20       /\\ t' \\in ((0..4) \\X (0..1)) \\cap {p \\in ({0, 1} \\X (0..1)) : (n # 1 \\/ Q)}\n\
             \x20       /\\ IF n = 0 THEN Q ELSE TRUE\n====\n",
            &cfg,
            Verdict::Error(255),
        ),
        // `Q` itself tests a member of a lazy filter over `Nat`, whose failure is
        // `SetPredValue.member`'s core error wherever the test runs (TLC: 75)
        (
            "NestedMemberReusedOutsideTheFilter",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES n, t\n\
             Q == 0 \\in {x \\in Nat : 6 \\div n > 0}\n\
             Init == n = 0 /\\ t = <<0, 0>>\n\
             Next == /\\ n' = n + 1\n\
             \x20       /\\ t' \\in ((0..4) \\X (0..1)) \\cap {p \\in ({0, 1} \\X (0..1)) : (n # 1 \\/ Q)}\n\
             \x20       /\\ IF n = 0 THEN Q ELSE TRUE\n====\n",
            &cfg,
            Verdict::Error(75),
        ),
        // membership in a filter over `Nat`, which TLC cannot list, is
        // `SetPredValue.member`'s core error (TLC: 75)
        (
            "MemberOfALazyFilter",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\n\
             Next == n = 0 /\\ n' = IF n \\in {x \\in Nat : 6 \\div x > 0} THEN 1 ELSE 2\n====\n",
            &cfg,
            Verdict::Error(75),
        ),
        // a predicate whose value is no Boolean is TLC's core error (TLC: 75)
        (
            "NotABoolean",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\n\
             Next == n = 0 /\\ n' \\in {p \\in {1, 2} : 0}\n====\n",
            &cfg,
            Verdict::Error(75),
        ),
        // a filter over a set a call returns, which TLC keeps lazy, under a VIEW that never
        // lists it (TLC: passes, 2 distinct, 2 generated)
        (
            "OverACallTheViewSkips",
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLES n, s\nView == n\n\
             Init == n = 0 /\\ s = {}\nBase(k) == (1..k+2) \\cup UNION {1..1}\n\
             Next == n = 0 /\\ s' = {i \\in Base(n) : Assert(i < 2, \"boom\")} /\\ n' = 1\n====\n",
            view,
            Verdict::Refused,
        ),
        // a filter over interned values the VIEW never lists (TLC: passes, 2 distinct, 2
        // generated)
        (
            "InternedTheViewSkips",
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES q, n, s\n\
             View == n\nInit == q = << <<0>>, <<0>> >> /\\ n = 0 /\\ s = [f |-> {}]\n\
             TypeOK == q \\in Seq(Seq(Nat))\n\
             Next == n = 0 /\\ s' = [f |-> {i \\in (DOMAIN q) \\cup UNION {1..1} : \
             Assert(i < 2, \"boom\")}] /\\ q' = q /\\ n' = 1\n====\n",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW View\nINVARIANT TypeOK\n",
            Verdict::Refused,
        ),
        // a tuple bound that cannot take a member apart, in a filter the VIEW never lists
        // (TLC: passes, 2 distinct, 2 generated)
        (
            "BoundTheViewSkips",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES s, n\nView == n\n\
             Init == s = {} /\\ n = 0\n\
             Next == n = 0 /\\ s' = {<<p, q, r>> \\in ({1} \\X {1}) : TRUE} /\\ n' = 1\n====\n",
            view,
            Verdict::Refused,
        ),
        // a filter over an `IF`-wrapped lazy base set: `held_as_written` cannot tell how TLC
        // holds the base (`SetBuild::Unknown`), so compiled checks must not raise 255 where
        // TLC's `SetPredValue.member` exits 75 ("Cannot decide if element")
        (
            "IfWrappedBase",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\n\
             Next == n = 0 /\\ n' = IF <<1, 0>> \\in {p \\in (IF n = 0 THEN {0, 1} \\X (0..1) \
             ELSE {}) : 6 \\div (p[1] - 1) > 0} THEN 1 ELSE 2\n====\n",
            &cfg,
            Verdict::Refused,
        ),
        // same for a `CASE`-wrapped lazy base set (TLC: 75, "Cannot decide if element")
        (
            "CaseWrappedBase",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE n\nInit == n = 0\n\
             Next == n = 0 /\\ n' = IF <<1, 0>> \\in {p \\in (CASE n = 0 -> {0, 1} \\X (0..1) \
             [] OTHER -> {}) : 6 \\div (p[1] - 1) > 0} THEN 1 ELSE 2\n====\n",
            &cfg,
            Verdict::Refused,
        ),
        // a filter over a `Reducible` base (`Permutations(1..9)`, size 362,880 <= maxSetSize)
        // that the generator cannot list: TLC evaluates the predicate eagerly as it builds the
        // filter and exits 255 ("The second argument of \\div is 0"); compiled checks must not
        // fall through to `SetPredValue.member` (exit 75)
        (
            "UnbuiltListedBaseMember",
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE n\nInit == n = 0\n\
             Next == n = 0 /\\ n' = IF [i \\in 1..9 |-> i] \\in {f \\in Permutations(1..9) : \
             6 \\div n > 0} THEN 1 ELSE 2\n====\n",
            &cfg,
            Verdict::Refused,
        ),
        // same filter tested with an element outside `Permutations(1..9)`: TLC still builds
        // the filter eagerly and exits 255, so compiled checks must not skip P and pass (0)
        (
            "UnbuiltListedBaseOutside",
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE n\nInit == n = 0\n\
             Next == n = 0 /\\ n' = IF 0 \\in {f \\in Permutations(1..9) : 6 \\div n > 0} \
             THEN 1 ELSE 2\n====\n",
            &cfg,
            Verdict::Refused,
        ),
    ];
    for (name, tla, cfg, want) in &cases {
        let dir = tempfile::tempdir().expect("a temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
        let tier0_passes = matches!(
            *name,
            "OverACallTheViewSkips" | "InternedTheViewSkips" | "BoundTheViewSkips"
        );
        let tier0_div0 = matches!(
            *name,
            "UnbuiltListedBaseMember" | "UnbuiltListedBaseOutside"
        );
        // the interpreter builds the base, so it knows TLC keeps the filter lazy
        let wrapped_base = matches!(*name, "IfWrappedBase" | "CaseWrappedBase");
        if tier0_passes || tier0_div0 {
            for b in BACKENDS {
                for mode in modes(dir.path(), name) {
                    let (code, v) = check(&spec, &conf, b, &mode);
                    let at = format!("{name} on {b} {mode:?}: {v}");
                    // `--compact` refuses a VIEW
                    if b == "auto-cold" && (mode.is_empty() || tier0_div0) {
                        if tier0_passes {
                            assert_eq!(code, Some(0), "{at}");
                            assert_eq!(v["result"], "ok", "{at}");
                            assert_eq!(
                                (
                                    v["stats"]["distinct"].as_u64(),
                                    v["stats"]["generated"].as_u64()
                                ),
                                (Some(2), Some(2)),
                                "{at}"
                            );
                        } else if mode.iter().any(|flag| flag == "--spill-ram") {
                            // the permutations take more than the 64 MiB `--spill-ram 0` allows
                            assert_eq!(code, Some(1), "{at}");
                            assert_eq!(v["error"]["kind"], "capacity", "{at}");
                            assert!(v["trace"].is_null(), "{at}");
                        } else {
                            assert_eq!(code, Some(255), "{at}");
                            assert_eq!(v["violation"], Value::Null, "{at}");
                            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
                            let trace: Vec<&str> = v["trace"]
                                .as_array()
                                .unwrap_or_else(|| panic!("{at}: no trace"))
                                .iter()
                                .map(|s| s["tla"]["n"].as_str().unwrap_or_default())
                                .collect();
                            assert_eq!(trace, ["0"], "{at}");
                            let (d, g, _) = stopped_counts(&v);
                            assert_eq!((d, g), (1, 1), "{at}");
                        }
                    } else {
                        assert_eq!(code, Some(1), "{at}");
                    }
                }
            }
        } else if wrapped_base {
            assert_verdict_past(name, tla, cfg, &[], *want, Verdict::Error(75));
        } else {
            assert_verdict(name, tla, cfg, &[], *want);
        }
        let interp = match *name {
            "ReusedOutsideTheFilter" => 255,
            "NestedMemberReusedOutsideTheFilter" | "MemberOfALazyFilter" | "NotABoolean" => 75,
            _ if wrapped_base => 75,
            _ if tier0_passes => 0,
            _ if tier0_div0 => 255,
            _ => 1,
        };
        assert_eq!(interp_exit(tla, cfg), Some(interp), "{name} on interp");
    }
}

/// Walking a lazy filter whose predicate raises an error (`A \cap F`, `F`, or `F \cup S`)
/// interleaves state emission with lazy predicate evaluation in TLC. Compiled backends (`jit`,
/// `rustc`) stop cleanly with `unsettled` (exit 1) rather than forcing the filter eagerly or
/// producing wrong counts, while `auto` falls back to the interpreter, which
/// answers TLC's exact exit 255 and `(distinct, generated)` counts for `WalkedAlone` and
/// `WalkedInUnion` and stops cleanly on `A \cap F`
#[test]
fn a_walk_tests_a_lazy_filter_as_tlc_does() {
    hidden_members_never_pass();
    let filter = |pred: &str| format!("{{p \\in ({{0, 1}} \\X (0..1)) : {pred}}}");
    let div = filter("6 \\div (p[1] - 1) > 0");
    let assert = filter("Assert(p[1] # 1, \"boom\")");
    let cases = [
        (
            "TestedDiv",
            format!("((0..4) \\X (0..1)) \\cap {div}"),
            None,
        ),
        (
            "TestedAssert",
            format!("((0..4) \\X (0..1)) \\cap {assert}"),
            None,
        ),
        ("WalkedAlone", div.clone(), Some((255, (1, 1)))),
        (
            "WalkedInUnion",
            format!("{div} \\cup {{<<9, 9>>}}"),
            Some((255, (2, 2))),
        ),
    ];
    for (name, rhs, interp_answer) in &cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLES t\n\
             Init == t = <<0, 0>>\nNext == t = <<0, 0>> /\\ t' \\in {rhs}\n====\n"
        );
        let cfg = cfg(false);
        for b in BACKENDS {
            let dir = tempfile::tempdir().expect("a temp dir");
            let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
            for mode in modes(dir.path(), name) {
                let (code, v) = check(&spec, &conf, b, &mode);
                let at = format!("{name} on {b} {mode:?}: {v}");
                if b == "auto-cold"
                    && let Some((exit, (distinct, generated))) = interp_answer
                {
                    assert_eq!(code, Some(*exit), "{at}");
                    assert_eq!(v["violation"], Value::Null, "{at}");
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
                    let trace: Vec<&str> = v["trace"]
                        .as_array()
                        .unwrap_or_else(|| panic!("{at}: no trace"))
                        .iter()
                        .map(|s| s["tla"]["t"].as_str().unwrap_or_default())
                        .collect();
                    assert_eq!(trace, ["<<0, 0>>"], "{at}");
                    let (d, g, _) = stopped_counts(&v);
                    assert_eq!((d, g), (*distinct, *generated), "{at}");
                } else {
                    assert_eq!(code, Some(1), "{at}");
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert_eq!(v["error"]["reason"], "unsettled", "{at}");
                    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
                }
            }
        }
        let want_interp = interp_answer.map_or(1, |(exit, _)| exit);
        assert_eq!(
            interp_exit(&tla, &cfg),
            Some(want_interp),
            "{name} on interp"
        );
    }
}

/// A stored lazy set compares a tested value with members its listing hides. TLC 2026.11.28
/// exits 76 on each unsafe case, 2 distinct and 2 generated, where the compiled checks passed
/// after comparing with the listed members alone. Compiled backends refuse opaque stored lazy
/// filters and differences cleanly rather than guessing from materialized members, while `auto`
/// falls back to the interpreter where it can answer TLC's verdict
fn hidden_members_never_pass() {
    let cases = [
        // (set, test, compiled_exit, interp_exit)
        (
            "{p \\in {m, \"a\"} \\X {1} : p[1] = m}",
            "<<1, 1>> \\notin s",
            1,
            1,
        ),
        (
            "{p \\in {1} \\X {1} : p[1] = 2}",
            "~({<<\"a\", 1>>} \\subseteq s)",
            1,
            1,
        ),
        (
            "({m, \"a\"} \\X {1}) \\ {<<\"a\", 1>>}",
            "<<1, 1>> \\notin s",
            1,
            76,
        ),
        ("{1} \\X {}", "<<\"a\", 1>> \\notin s", 76, 76),
        (
            "{p \\in {m, \"a\"} \\X {1} : p[1] = m}",
            "<<m, 1>> \\in s",
            1,
            0,
        ),
        (
            "{p \\in {1, 2} \\X {1, 2} : FALSE}",
            "<<1, 2>> \\notin s",
            1,
            0,
        ),
    ];
    for (i, (set, test, compiled, interp)) in cases.into_iter().enumerate() {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers\nCONSTANT m\nVARIABLES n, s\nView == n\n\
             Init == n = 0 /\\ s = {set}\nNext == n = 0 /\\ n' = 1 /\\ s' = s\n\
             Inv == n = 0 \\/ {test}\n====\n"
        );
        let cfg = format!("{}INVARIANT Inv\nCONSTANT m = m\n", cfg(true));
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().expect("a temp dir");
            let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
            // compact and spill require a compiled search
            let used = if b == "interp" { 1 } else { 3 };
            for (j, mode) in modes(dir.path(), &i.to_string())
                .iter()
                .take(used)
                .enumerate()
            {
                let (code, v) = check(&spec, &conf, b, mode);
                let at = format!("{set}, {test} on {b} {mode:?}: {v}");
                let want = match b {
                    // `--compact` (and `--spill`) refuse specs with `VIEW` and an invariant
                    _ if j > 0 => 1,
                    "jit" | "rustc" => compiled,
                    _ => interp,
                };
                assert_eq!(code, Some(want), "{at}");
                if want == 1 {
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
                } else {
                    let (d, g, _) = stopped_counts(&v);
                    assert_eq!((d, g), (2, 2), "{at}");
                }
            }
        }
    }
}

/// TLC constructs the right side even for an empty left set. Only a
/// Reducible base makes it run the predicate before a membership test
#[test]
fn empty_subset_evaluates_the_base_but_not_a_lazy_predicate() {
    let cases = [
        (r#"{n \in SUBSET {1} : 1 \div 0 = 1}"#, 0),
        (r#"{n \in SUBSET {1 \div 0} : TRUE}"#, 10),
        (r#"{n \in (1 \div 0) : TRUE}"#, 10),
        (r#"{n \in {1} : 1 \div (n - 1) = 1}"#, 10),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (filter, exit) in cases {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Integers\nASSUME {{}} \\subseteq {filter}\n====\n"
        );
        let (tla, cfg) = write_spec(dir.path(), "M", &module, "");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(exit), "{filter} {backend}: {v}");
            if exit == 0 {
                assert_eq!(counts(&v), (0, 0, 0));
            } else {
                assert_eq!(v["error"]["kind"], "assumption", "{v}");
                assert!(v["stats"].is_null(), "{v}");
            }
        }
    }
    // startup evaluates the base (printing `1  1`) and never runs the lazy filter's predicate
    let (tla, cfg) = write_spec(
        dir.path(),
        "M",
        r#"---- MODULE M ----
EXTENDS Integers, TLC
Unused == 1 \div 0
ASSUME {} \subseteq {n \in SUBSET {Print(1, 1)} : PrintT("wrong")}
====
"#,
        "",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(counts(&v), (0, 0, 0), "{backend}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["1  1"]), "{backend}: {v}");
    }
}

#[test]
fn normalized_union_enumeration_keeps_the_division_error() {
    let tla = r"---- MODULE M ----
EXTENDS TLC, Integers, FiniteSets
VARIABLES s, n, t
Init == s = {<<0, 0>>} \cup ({1} \X (0..1)) /\ n = 0 /\ t = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ s' = (IF n % 2 = 0 THEN {p \in s : 6 \div (p[1] - 1) > 0} ELSE s) \cup {<<n, 1>>}
        /\ \E q \in s' : t' = q[1]
TypeOK == s \subseteq (0..4) \X (0..4) /\ n \in 0..4 /\ t \in 0..4
====
";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], backend) {
            // only the interpreter knows whether the state holds a lazy filter at run time
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert!(
                    matches!(v["error"]["kind"].as_str(), Some("generation" | "runner")),
                    "{at}: {v}"
                );
                assert_eq!(v["trace"], Value::Null, "{at}: {v}");
                assert_eq!(v["stats"], Value::Null, "{at}: {v}");
                continue;
            }
            assert_eq!(code, Some(255), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            assert_eq!(stopped_counts(&v), (1, 1, 1), "{at}: {v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}: {v}");
            assert_eq!(
                v["trace"][0]["tla"],
                serde_json::json!({
                    "n": "0", "s": "{<<0, 0>>, <<1, 0>>, <<1, 1>>}", "t": "0"
                }),
                "{at}: {v}"
            );
        }
    }
}

#[test]
fn filter_errors_follow_the_enumerating_operation() {
    let union = format!(r"{DIV} \cup {{<<n, 1>>}}");
    let outer = format!(r"UNION {{{DIV}, {{<<n, 1>>}}}}");
    let later = DIV.replace("> 0", "< 0");
    let later_union = format!(r"{later} \cup {{<<n, 1>>}}");
    for (set, op, exit) in [
        (DIV, r"\E q \in SUBSET s' : t' = 0", 75),
        (DIV, r"t' = Cardinality(s')", 255),
        // with t' left to assign, TLC tests s' in a `SubsetValue` it builds, whose handler
        // wraps the error; once every variable is assigned it evaluates the test itself
        (DIV, r"s' \subseteq s' /\ t' = 0", 75),
        (DIV, r"t' = 0 /\ s' \subseteq s'", 255),
        (DIV, r"(s' \subseteq s') = TRUE /\ t' = 0", 255),
        (DIV, r"~(s' \subseteq s') /\ t' = 0", 255),
        (DIV, r"\E q \in s' : t' = 0", 255),
        (DIV, r"(\A q \in s' : TRUE) /\ t' = 0", 255),
        (DIV, r"t' = CHOOSE q \in s' : TRUE", 255),
        // the singleton gives TLC a first tuple before the predicate fails
        (DIV, r"\E q \in s' \X {1} : t' = 0", 75),
        (&union, r"\E q \in s' \X {1} : t' = 0", 255),
        (&later, r"\E q \in s' \X {1} : t' = 0", 255),
        (&later_union, r"\E q \in s' \X {1} : t' = 0", 255),
        (&union, r"t' = Cardinality(s')", 75),
        (&union, r"\E q \in s' : t' = 0", 255),
        (&union, r"(\A q \in s' : TRUE) /\ t' = 0", 255),
        (&union, r"t' = CHOOSE q \in s' : TRUE", 255),
        (&union, r"\E q \in SUBSET s' : t' = 0", 75),
        (&union, r"s' \subseteq s' /\ t' = 0", 75),
        (&outer, r"\E q \in s' : t' = 0", 75),
        (&union, r"s' \in SUBSET ((0..4) \X (0..4)) /\ t' = 0", 75),
    ] {
        let tla = module(&format!(r"n' = 1 /\ s' = {set} /\ {op}"));
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, &cfg(true), &[], backend) {
                if matches!(backend, "jit" | "rustc") {
                    assert_eq!(code, Some(1), "{op} {at}: {v}");
                    assert_eq!(v["result"], "stopped", "{op} {at}: {v}");
                    assert_eq!(v["stats"], Value::Null, "{op} {at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{op} {at}: {v}");
                    continue;
                }
                assert_eq!(code, Some(exit), "{op} {at}: {v}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{op} {at}: {v}");
                assert_eq!(stopped_counts(&v), (1, 1, 1), "{op} {at}: {v}");
                assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{op} {at}: {v}");
                assert_eq!(
                    v["trace"][0]["tla"],
                    serde_json::json!({
                        "n": "0", "s": "{<<0, 0>>, <<1, 0>>, <<1, 1>>}", "t": "0"
                    }),
                    "{op} {at}: {v}"
                );
            }
        }
    }
}

/// TLC reuses the objects built before the failing action, including a set
/// that VIEW left unlisted. Their operations rethrow the predicate exception
#[test]
fn constants_and_predecessor_sets_have_no_replay_source() {
    for (set, op) in [
        ("SUBSET F", r"\E q \in @ : TRUE"),
        ("F", r"@ \subseteq @"),
        (r"F \X {1}", r"\E q \in @ : TRUE"),
        (r"F \X {1}", r"@ \subseteq @"),
        ("SUBSET F", r"@ \subseteq @"),
        (r"F \cup {<<0,1>>}", "Cardinality(@) = 1"),
        (r"SUBSET ((0..4) \X (0..4))", r"(F \cup {<<0,1>>}) \in @"),
    ] {
        for carried in [false, true] {
            let body = if carried {
                let op = op.replace('@', "s");
                format!(
                    r"VARIABLES n, s
View == n
Init == n = 0 /\ s = {set}
Next == n = 0 /\ n' = 1 /\ s' = s /\ {op}"
                )
            } else {
                let op = op.replace('@', "C");
                format!(
                    r"VARIABLE n
C == {set}
Init == n = 0
Next == n = 0 /\ n' = 1 /\ {op}"
                )
            };
            let tla = format!(
                r"---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
F == {{p \in (0..1) \X (0..1) : 6 \div p[1] > 0}}
{body}
====
"
            );
            for backend in BACKENDS.into_iter().chain(["interp"]) {
                for (mode, (code, v)) in
                    crate::support::check_modes(&tla, &cfg(carried), &[], backend)
                {
                    let at = format!("{tla} {mode}: {v}");
                    if matches!(backend, "jit" | "rustc") {
                        assert_eq!(code, Some(1), "{at}");
                        assert_eq!(v["result"], "stopped", "{at}");
                        assert_eq!(v["stats"], Value::Null, "{at}");
                        assert_eq!(v["violation"], Value::Null, "{at}");
                    } else {
                        assert_eq!(code, Some(255), "{at}");
                        assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
                        assert_eq!(stopped_counts(&v), (1, 1, 1), "{at}");
                        assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}");
                        assert_eq!(v["trace"][0]["tla"]["n"], "0", "{at}");
                        assert_eq!(v["trace"][0]["tla"]["s"].is_string(), carried, "{at}");
                    }
                }
            }
        }
    }
}

/// TLC cannot cache an outer enumeration whose normalization compares the
/// failing filter. A state variable is normalized even when VIEW omits it
#[test]
fn sorting_an_outer_union_fails_where_tlc_builds_it() {
    for (carried, body) in [
        (
            false,
            r"VARIABLE n
C == UNION {F, {<<0,1>>}}
Init == n = 0
Next == n = 0 /\ n' = 1 /\ \E q \in C : TRUE",
        ),
        (
            true,
            r"VARIABLES n, s
View == n
Init == n = 0 /\ s = UNION {F, {<<0,1>>}}
Next == n = 0 /\ n' = 1 /\ s' = s /\ \E q \in s : TRUE",
        ),
    ] {
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
F == {{p \in (0..1) \X (0..1) : 6 \div p[1] > 0}}
{body}
====
"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, &cfg(carried), &[], backend) {
                if matches!(backend, "jit" | "rustc") {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["stats"], Value::Null, "{at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                    continue;
                }
                assert_eq!(code, Some(75), "{at}: {v}");
                if carried {
                    assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                    assert_eq!(v["stopped_bfs"]["generated"], 1, "{at}: {v}");
                    assert_eq!(v["stopped_bfs"]["distinct"], 0, "{at}: {v}");
                    assert_eq!(v["trace"], Value::Null, "{at}: {v}");
                } else {
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
                    assert_eq!(stopped_counts(&v), (1, 1, 1), "{at}: {v}");
                    assert_eq!(
                        v["trace"][0]["tla"],
                        serde_json::json!({"n":"0"}),
                        "{at}: {v}"
                    );
                }
            }
        }
    }
}

/// A nested Nat test throws the same EvalException as a predicate that divides by zero
#[test]
fn only_a_new_composite_wraps_a_module_membership_error() {
    for (set, candidate) in [
        (r"Nat \X {1}", "<<TRUE,1>>"),
        (r"Nat \cup Int", "TRUE"),
        ("UNION {Nat}", "TRUE"),
        ("SUBSET Nat", "{TRUE}"),
        ("[{1} -> Nat]", "<<TRUE>>"),
        ("[a : Nat]", "[a |-> TRUE]"),
    ] {
        let defs = format!("C == {set}");
        replay_error(&defs, &format!(r"{candidate} \in C"), 255);
        check_replay(&defs, &format!(r"{candidate} \in ({set})"), 75, true);
    }
}

/// TLC replays the same failing membership or listing through different receivers
fn replay_error(defs: &str, op: &str, exit: i32) {
    check_replay(defs, op, exit, false);
}

fn check_replay(defs: &str, op: &str, exit: i32, require_compiled: bool) {
    let tla = format!(
        r"---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE n
{defs}
Init == n = 0
Next == n = 0 /\ n' = 1 /\ {op}
====
"
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in crate::support::check_modes(&tla, &cfg(false), &[], backend) {
            let at = format!("{tla} {backend} {mode}: {v}");
            if !require_compiled && matches!(backend, "jit" | "rustc") && code == Some(1) {
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["stats"], Value::Null, "{at}");
                assert_eq!(v["violation"], Value::Null, "{at}");
                assert!(
                    matches!(v["error"]["kind"].as_str(), Some("generation" | "runner")),
                    "{at}"
                );
                assert_eq!(v["trace"], Value::Null, "{at}");
                continue;
            }
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
            let counts = if v["compiled_bfs"].is_object() {
                &v["compiled_bfs"]
            } else {
                &v["stopped_bfs"]
            };
            assert_eq!(counts["generated"], 1, "{at}");
            assert_eq!(counts["distinct"], 1, "{at}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}");
            assert_eq!(v["trace"][0]["tla"], serde_json::json!({"n":"0"}), "{at}");
        }
    }
}

#[test]
fn filters_keep_the_source_of_their_captured_base() {
    for (set, op, exit) in [
        (r"{x \in SUBSET F : TRUE}", r"\E q \in C : TRUE", 255),
        (r"{x \in SUBSET F : TRUE}", "Cardinality(C) = 1", 255),
        (r"{x \in F \X {1} : TRUE}", r"C \subseteq C", 255),
        (
            r"{x \in {z \in SUBSET F : TRUE} : TRUE}",
            "Cardinality(C) = 1",
            255,
        ),
        (
            r"{x \in SUBSET F : TRUE}",
            r"\E q \in {y \in SUBSET F : TRUE} : TRUE",
            75,
        ),
        ("SUBSET F", r"\E q \in (C \cup {}) : TRUE", 75),
        (r"F \cup {<<0,1>>}", r"Cardinality({} \cup C) = 1", 75),
        (
            "SUBSET F\ng == [x \\in C |-> 0]",
            r"\E q \in DOMAIN g : TRUE",
            75,
        ),
    ] {
        let defs = format!(
            r"F == {{p \in (0..1) \X (0..1) : 6 \div p[1] > 0}}
C == {set}"
        );
        replay_error(&defs, op, exit);
    }
}

#[test]
fn set_operators_attach_a_source_even_when_they_return_an_operand() {
    for rhs in [
        r"(C \cup {})",
        r"({} \cup C)",
        r"(C \cap C)",
        r"(C \ C)",
        "UNION {C}",
        "DOMAIN f",
    ] {
        replay_error(
            r"C == Nat \X {1}
f == [x \in C |-> 0]",
            &format!(r"<<TRUE,1>> \in {rhs}"),
            75,
        );
    }
    replay_error("", r"TRUE \in (Nat \cup {})", 75);
    replay_error("", r"LET D == Nat \X {1} IN <<TRUE,1>> \in D", 75);
}

#[test]
fn indirect_membership_does_not_give_a_cached_set_a_source() {
    for op in [
        r"LET D == C IN <<TRUE,1>> \in D",
        r"<<TRUE,1>> \in Wrap(C)",
        r"<<TRUE,1>> \in <<C>>[1]",
        r"<<TRUE,1>> \in [a |-> C].a",
        r"Mem(<<TRUE,1>>, C)",
        r"\E S \in {C} : <<TRUE,1>> \in S",
        r"LET G == E1 IN [a |-> TRUE] \in G",
        r"<<TRUE>> \in <<E2>>[1]",
        r"<<TRUE,1>> \notin [a |-> C].a",
        r"<<TRUE,1>> \in (IF n=0 THEN C ELSE Nat \X {2})",
    ] {
        replay_error(
            r"C == Nat \X {1}
E1 == [a : Nat]
E2 == [{1} -> Nat]
Wrap(S) == S
Mem(x, S) == x \in S",
            op,
            255,
        );
    }
}

#[test]
fn successful_indirect_membership_still_compiles() {
    let tla = r"---- MODULE M ----
EXTENDS Integers
VARIABLE n
C == Nat \X {1}
Mem(x,S) == x \in S
Init == n = 0
Next == n = 0 /\ n' = 1 /\ Mem(<<n,1>>, C)
====
";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in crate::support::check_modes(tla, &cfg(false), &[], backend) {
            assert_eq!(code, Some(0), "{mode}: {v}");
            assert_eq!(v["stats"]["generated"], 2, "{mode}: {v}");
            assert_eq!(v["stats"]["distinct"], 2, "{mode}: {v}");
            assert_eq!(v["trace"], Value::Null, "{mode}: {v}");
        }
    }
}

/// A sibling field update must preserve the delayed error on the projected field
#[test]
fn projected_filter_survives_calls_and_except() {
    let dir = tempfile::tempdir().unwrap();
    for (predicate, exit) in [
        (r"{} \subseteq Wrap(Pass(Bad))", 0),
        ("Cardinality(Wrap(Pass(Bad))) = 0", 10),
    ] {
        let module = format!(
            r"---- MODULE M ----
EXTENDS Integers, FiniteSets
Pass(x) == x
Wrap(x) == LET r == [keep |-> x, n |-> 0] IN [r EXCEPT !.n = @ + 1].keep
Bad == {{p \in SUBSET {{1}} : 1 \div Cardinality(p) = 0}}
ASSUME {predicate}
====
"
        );
        let (tla, cfg) = write_spec(dir.path(), "M", &module, "");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, report) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(exit), "{predicate} {backend}: {report}");
            if exit == 0 {
                assert_eq!(counts(&report), (0, 0, 0));
            } else {
                assert_eq!(report["error"]["kind"], "assumption");
                assert!(report["stats"].is_null());
            }
        }
    }
}

/// Lazy set operations (`\cap`, `\subseteq`, `\cup` over frozen state variables, and empty
/// intersection with `SUBSET` of a non-set) must match TLC across every backend and storage
/// mode rather than passing falsely or raising an internal fault
#[test]
fn lazy_set_ops_and_membership_match_tlc() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases = [
        (
            "CapLazyFilterErr",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
             F(v) == {y \\in SUBSET {1, 2} : 1 \\div (v - v) = 0}\n\
             Init == x = 0\nNext == UNCHANGED x\nInv == ({3} \\cap F(x)) = {}\n====\n",
            Verdict::Error(75),
        ),
        (
            "CapLazyRecordErr",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
             F(v) == [a : {v}]\n\
             Init == x = 1\nNext == UNCHANGED x\nInv == ({3} \\cap F(x)) = {}\n====\n",
            Verdict::Error(75),
        ),
        (
            "CapFuncSetCup",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
             Init == x = 0\nNext == UNCHANGED x\n\
             Inv == ({4} \\cap ([{1} -> {}] \\cup {3})) = {}\n====\n",
            Verdict::Error(75),
        ),
        (
            "SubseteqLazyFilterErr",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
             F(v) == {y \\in SUBSET {1, 2} : 1 \\div (v - v) = 0}\n\
             Init == x = 0\nNext == UNCHANGED x\nInv == ~({3} \\subseteq F(x))\n====\n",
            Verdict::Error(75),
        ),
        (
            "SubseteqLazyRecordErr",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
             F(v) == [a : {v}]\n\
             Init == x = 1\nNext == UNCHANGED x\nInv == ~({3} \\subseteq F(x))\n====\n",
            Verdict::Error(75),
        ),
        (
            "FrozenStateCupRecordSet",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES t, l\n\
             Init == t = {} /\\ l = [a : {}]\nNext == UNCHANGED <<t, l>>\n\
             Inv == ~(1 \\in (t \\cup l))\n====\n",
            Verdict::Error(75),
        ),
        (
            "EmptyCapSubsetNonSet",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
             Init == x = 1\nNext == UNCHANGED x\nInv == ({} \\cap (SUBSET x)) = {}\n====\n",
            Verdict::Ok(1, 2),
        ),
    ];
    for (name, tla, want) in cases {
        assert_verdict(name, tla, cfg, &[], want);
        let want_interp = match want {
            Verdict::Ok(..) => 0,
            Verdict::Violated(code, _) | Verdict::Error(code) | Verdict::ErrorTrace(code, ..) => {
                code
            }
            Verdict::Refused | Verdict::Unsupported => 1,
        };
        assert_eq!(interp_exit(tla, cfg), Some(want_interp), "{name} on interp");
    }
}

/// A membership test in a filter raises TLC's core error in a `VIEW` too, where nothing has a
/// source and listing the same filter keeps the error's own exit (TLC 2026.11.28: 3 generated)
#[test]
fn a_view_tests_a_failing_filter_as_tlc_does() {
    for (key, exit) in [
        (r"1 \in {k \in Nat : 1 \div x = k}", 75),
        (r"{1} \subseteq {k \in Nat : 1 \div x = k}", 75),
        (r"1 \in ({3} \cup {k \in Nat : 1 \div x = k})", 75),
        (r"{k \in 1..2 : 1 \div x = k}", 255),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 2\n\
             Next == x > 0 /\\ x' = x - 1\nView == <<x, {key}>>\n====\n"
        );
        let dir = tempfile::tempdir().expect("a temp dir");
        let (tla, cfg) = write_spec(dir.path(), "M", &tla, &cfg(true));
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(exit), "{key} on {backend}: {v}");
            let (distinct, generated, _) = stopped_counts(&v);
            assert_eq!((distinct, generated), (2, 3), "{key} on {backend}: {v}");
        }
    }
}

/// Nothing a `VIEW` builds holds a source, so an operation there leaves a failing filter's error
/// its own exit, where the same one in an invariant wraps it. An operation on a set the state
/// holds may wrap it, which the check does not track, so it stops (TLC 2026.11.28: 255 for each
/// case answered with 255, 75 for the membership test, and either for the ones refused)
#[test]
fn a_view_wraps_a_filters_error_only_through_the_state() {
    let failing = r"{t \in SUBSET {1, 2} : 1 \div y = Cardinality(t)}";
    for (key, exit) in [
        (r"Cardinality(G \cup {{}})", Some(255)),
        (r"Cardinality(G \ {{}})", Some(255)),
        (r"Cardinality(G \X {1})", Some(255)),
        (r"Cardinality(UNION G)", Some(255)),
        (r"Cardinality(SUBSET G)", Some(255)),
        (r"DOMAIN [t \in G |-> 1]", Some(255)),
        (r"<<s, Cardinality(G)>>", Some(255)),
        (r"<<s, 1 \in {k \in Nat : 1 \div y = k}>>", Some(75)),
        (r"Cardinality(s \cup G)", None),
        (r"Cardinality(s \ G)", None),
        (r"s \subseteq G", None),
        (r"s = G", None),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, FiniteSets\nVARIABLES y, s\nG == {failing}\n\
             Init == y = 1 /\\ s = {{{{1}}, {{2}}}}\nNext == y' = 0 /\\ s' = {{{{1}}, {{3}}}}\n\
             View == <<y, {key}>>\n====\n"
        );
        let dir = tempfile::tempdir().expect("a temp dir");
        let (tla, cfg) = write_spec(dir.path(), "M", &tla, &cfg(true));
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let compiled = matches!(backend, "jit" | "rustc");
            match exit {
                Some(exit) if !(compiled && code == Some(1)) => {
                    assert_eq!(code, Some(exit), "{key} on {backend}: {v}");
                    let (distinct, generated, _) = stopped_counts(&v);
                    assert_eq!((distinct, generated), (1, 2), "{key} on {backend}: {v}");
                }
                _ => {
                    assert_eq!(code, Some(1), "{key} on {backend}: {v}");
                    assert_eq!(v["result"], "stopped", "{key} on {backend}: {v}");
                    assert!(v["stats"].is_null(), "{key} on {backend}: {v}");
                }
            }
        }
    }
}

/// Which engines answer a check rather than stop
#[derive(Clone, Copy, PartialEq, Eq)]
enum Answered {
    Every,
    /// No compiler walks an infinite set
    Interpreter,
    /// Only part of the value the operation works on is the state's, whose source the check does
    /// not track
    Never,
}

/// A test in a `VIEW` that fails on the first of three initial states, with the value of `s` in
/// each and the states TLC counts: one where nothing the operation works on holds a source, and
/// all three where it leaves through a value the state holds
struct ViewCase {
    s: &'static str,
    test: &'static str,
    generated: u64,
    answered: Answered,
}

const fn view_case(s: &'static str, test: &'static str, generated: u64) -> ViewCase {
    ViewCase {
        s,
        test,
        generated,
        answered: Answered::Every,
    }
}

const fn untracked(s: &'static str, test: &'static str, generated: u64) -> ViewCase {
    ViewCase {
        answered: Answered::Never,
        ..view_case(s, test, generated)
    }
}

fn check_view(case: ViewCase) {
    let ViewCase {
        s,
        test,
        generated,
        answered,
    } = case;
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y, s\n\
         Init == x \\in 0..2 /\\ y = 0 /\\ s = {s}\nNext == UNCHANGED <<x, y, s>>\n\
         F == {{k \\in Nat : 1 \\div y = k}}\nView == <<x, s = s, {test}>>\n====\n"
    );
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\nVIEW View\n");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        let at = format!("{test} on {backend}, where TLC counts {generated}: {v}");
        let answers = match answered {
            Answered::Every => true,
            Answered::Interpreter => !matches!(backend, "jit" | "rustc"),
            Answered::Never => false,
        };
        if answers {
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(stopped_counts(&v).1, generated, "{at}");
        } else {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(v["stats"].is_null() && v["stopped_bfs"].is_null(), "{at}");
        }
    }
}

crate::support::case_tests! {
    /// TLC evaluates a `VIEW` with its plain tool, even computing Init again after an error, so
    /// what the `VIEW` builds holds no source and only the failing state is counted. The check
    /// gave such a value one and counted every initial state. A value the state holds keeps its
    /// source, which counts them all. Exits and counts are TLC 2026.11.28's
    a_view_counts_the_states_a_source_it_reads_decides, check_view;
    difference => view_case("{}", r"1 \in (Nat \ F)", 1),
    intersection => view_case("{}", r"1 \in (Nat \cap F)", 1),
    difference_from_filter => view_case("{}", r"1 \in (F \ {2})", 1),
    let_difference => view_case("{}", r"LET H == Nat \ F IN 1 \in H", 1),
    union => view_case("{}", r"1 \in (F \cup {2})", 1),
    product => view_case("{}", r#"<<1, 1>> \in ({"a"} \X {1})"#, 1),
    enumeration => ViewCase {
        answered: Answered::Interpreter,
        ..view_case("{}", r"\E i \in (Nat \cup {1}) : i < 0", 1)
    },
    state_member => view_case("{1}", r#""a" \in s"#, 3),
    state_member_through_let => view_case("{1}", r#"LET t == s IN "a" \in t"#, 3),
    state_subset => view_case("{1}", r#"s \subseteq {"a"}"#, 3),
    tuple_around_state => untracked("{1}", r#"<<s>> = <<{"a"}>>"#, 3),
    set_around_state => untracked("{1}", r#"{s} = {{"a"}}"#, 3),
    union_of_state => untracked("{1}", r#""a" \in UNION {s}"#, 1),
    union_with_state => untracked("{1}", r"\E i \in (Nat \cup s) : i < 0", 1),
    intersection_with_state => untracked("{1}", r#"1 \in (Nat \cap ({"a"} \cup s))"#, 1),
}

/// Testing a member of a filter over another filter or a set operation runs the predicate on
/// every member where TLC lists the base, so an error on a member never asked about still fails
/// the check, with its own exit in a step. The interpreter tested only the member asked about and
/// found no error, and it gave 75 for an error building the inner filter. Exits and counts are
/// TLC 2026.11.28's
#[test]
fn membership_in_a_nested_filter_lists_what_tlc_lists() {
    // the outer filter divides by zero on `x + 5` alone, which no test asks about
    let outer = |base: &str| format!(r"1 \in {{p \in {base} : 1 \div (p - x - 5) < 9}}");
    let mut cases = vec![
        (r"1 \in Bad".to_owned(), Some((255, 75))),
        (r"1 \in {q \in Bad : q > 0}".to_owned(), Some((255, 75))),
        (r"77 \in {p \in Bad : p > 0}".to_owned(), Some((255, 75))),
        (
            r"(Len(SortSeq(<<2, 1>>, LAMBDA a, b : a + b - 2 \in Bad)) > 0)".to_owned(),
            Some((255, 75)),
        ),
        (
            r"(Len(SelectSeq(<<2, 1>>, LAMBDA a : a \in Bad)) > 0)".to_owned(),
            Some((255, 75)),
        ),
        // the same tests where no member fails, or where TLC keeps every filter lazy
        (r"1 \in {p \in Ok : p < 100}".to_owned(), None),
        (outer(r"{t \in Nat : t < 100}"), None),
    ];
    cases.extend(
        [
            r"{t \in S : t < 100}",
            r"{t \in 0..x + 5 : t < 100}",
            r"(S \ {x + 9})",
            r"(S \cap Nat)",
            r"UNION {S, {3}}",
        ]
        .map(|base| (outer(base), Some((255, 75)))),
    );
    let run = |tla: &str, cfg: &str, exit: Option<i32>, generated: u64| {
        let dir = tempfile::tempdir().expect("a temp dir");
        let (spec, cfg) = write_spec(dir.path(), "M", tla, cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let at = format!("{backend}: {v}\n{tla}");
            if matches!(backend, "jit" | "rustc") && code == Some(1) {
                assert_eq!(v["result"], "stopped", "{at}");
                assert!(v["stats"].is_null(), "{at}");
                continue;
            }
            match exit {
                Some(exit) => {
                    assert_eq!(code, Some(exit), "{at}");
                    assert_eq!(stopped_counts(&v).1, generated, "{at}");
                }
                None => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(v["stats"]["generated"], 6, "{at}");
                }
            }
        }
    };
    for (test, exits) in cases {
        let tla = |step: &str| {
            format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\n\
                 S == {{1, x + 5}}\nOk == {{t \\in S : t < 100}}\n\
                 Bad == {{p \\in Ok : 1 \\div (p - x - 5) < 9}}\n\
                 Init == x \\in 0..2\nNext == {step}x' = x\nInv == {test}\n====\n"
            )
        };
        run(
            &tla(&format!("{test} /\\ ")),
            "INIT Init\nNEXT Next\n",
            exits.map(|(step, _)| step),
            3,
        );
        run(
            &tla(""),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exits.map(|(_, state)| state),
            1,
        );
    }
    // a constructed tuple reaches the inner filter's error through a comparator
    run(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\n\
         Pairs == {<<x, x>>, <<x + 1, x>>}\nAccept(i) == 1 \\div (x + 1 - i) >= 0\n\
         Inner == {t \\in Pairs : Accept(t[1])}\nOuter == {p \\in Inner : p[2] = x}\n\
         Test(i) == <<i, x>> \\in Outer\nInit == x = 1\n\
         Next == (Len(SortSeq(<<x + 1, x>>, LAMBDA a, b : Test(a + b - x))) > 0) /\\ UNCHANGED x\n\
         ====\n",
        "INIT Init\nNEXT Next\n",
        Some(255),
        1,
    );
}
