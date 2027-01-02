//! A value TLC computes once that warpspec once computed at each read: the set that the names
//! of `\A x, y \in S` share, and an operator argument an expression call reads more than once
//! (TLC's `LazyValue` caches it at its first read). A set or argument that draws at random
//! told the two apart, so `\A x, y \in RandomSubset(1, S) : x = y` and
//! `Twice(RandomElement(S))[1] = Twice(RandomElement(S))[2]`, both TRUE in TLC 2026.11.28,
//! came out FALSE, failing an ASSUME of TLC's own `ModuleSemanticsAssume` model. TLC also
//! draws from an interval without listing it, so one past -maxSetSize, which warpspec
//! refused, is drawn from

use crate::gen_error_class::{Answer, forced};
use crate::harness::AUTO_COLD;
use crate::support::{
    BACKENDS, Ends, Expect, Tlc, assert_every_redrawn_run, assert_every_run, assert_report, check,
    ends_as, write_spec,
};

#[test]
fn shared_sets_and_call_arguments_draw_once() {
    // the ASSUMEs, the constant definitions computed at startup and the constant-level
    // invariant each read the draw twice; TLC passes them all
    assert_every_redrawn_run("SharedDraw", &Expect::everywhere(Tlc::Passed((1, 2, 1))));
}

#[test]
fn an_interval_past_max_set_size_is_drawn_from_unlisted() {
    assert_every_run(
        "IntervalDraw",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}

/// How `ASSUME` ends where it draws
#[derive(Clone, Copy)]
enum Assumed {
    Holds,
    /// The error `RandomElement` fails with, which its message holds
    Fails(&'static str),
}

/// TLC draws from an interval by its size, a function or tuple part by part, and any other set
/// by listing it (`TLC.RandomElement`). A 64-bit check counts an interval past 32 bits, which
/// the interpreter refused under either policy. TLC fails on a set it cannot list, a set with
/// no member and a value that is no set, which the interpreter refused too
#[test]
fn a_draw_fails_only_on_a_set_tlc_cannot_draw_from() {
    use Assumed::{Fails, Holds};
    const EMPTY: Assumed = Fails("random element of the empty set");
    const GROWN: Assumed = Fails("too many elements (>1000000)");
    const WIDE: Assumed = Fails("exceeds the maximum representable size (32bits)");
    // each ASSUME with its end in 64 bits and under --tlc-ints
    let cases = [
        ("RandomElement(0..2147483647) >= 0", Holds, WIDE),
        ("RandomElement(0..2147483646) >= 0", Holds, Holds),
        (
            r"RandomElement((-2147483647)..2147483647) \in Int",
            Holds,
            WIDE,
        ),
        (
            r"RandomElement([{1} -> 0..2147483647])[1] \in Nat",
            Holds,
            WIDE,
        ),
        (
            r"RandomElement({1} \X (0..2147483647))[2] \in Nat",
            Holds,
            WIDE,
        ),
        (
            r"RandomElement(SUBSET (1..12)) \subseteq 1..12",
            Holds,
            Holds,
        ),
        (
            r"RandomElement(SUBSET (1..32)) \subseteq 1..32",
            Fails("SUBSET (1..32)"),
            Fails("SUBSET (1..32)"),
        ),
        (
            r"RandomElement(UNION {[1..80 -> BOOLEAN]})[1] \in BOOLEAN",
            GROWN,
            GROWN,
        ),
        ("RandomElement({}) = 1", EMPTY, EMPTY),
        ("RandomElement(1..0) = 1", EMPTY, EMPTY),
        (r"RandomElement({1} \cap {2}) = 1", EMPTY, EMPTY),
        ("RandomElement([{1} -> {}])[1] = 1", EMPTY, EMPTY),
        ("RandomElement([{} -> {}]) = <<>>", Holds, Holds),
        (
            "RandomElement(1) = 1",
            Fails("which is not a finite set"),
            Fails("which is not a finite set"),
        ),
    ];
    let dir = tempfile::tempdir().expect("a temp dir");
    for (expr, wide, narrow) in cases {
        let tla = format!("---- MODULE M ----\nEXTENDS Integers, TLC\nASSUME {expr}\n====\n");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, "");
        for (flags, want) in [(vec![], wide), (vec!["--tlc-ints".to_string()], narrow)] {
            // no search starts, so the storage modes add nothing
            for backend in ["interp", "jit", AUTO_COLD] {
                let (code, v) = check(&spec, &conf, backend, &flags);
                let at = format!("{expr} {flags:?} on {backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                match want {
                    Holds => assert_eq!((code, &v["result"]), (Some(0), &"ok".into()), "{at}"),
                    Fails(why) => {
                        assert_eq!((code, &v["result"]), (Some(10), &"error".into()), "{at}");
                        assert_eq!(v["error"]["kind"], "assumption", "{at}");
                        assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
                        let message = v["error"]["message"].as_str().expect("a message");
                        assert!(message.contains(why), "{at}");
                    }
                }
            }
        }
    }
}

/// A state draws anew, so a check whose states draw gives no answer. A set TLC cannot draw from
/// fails whatever it would draw, so the error is TLC's with its counts and trace. A definition
/// that fails at startup is left for the state that reads it, as `C` is
#[test]
fn a_state_that_cannot_draw_fails_as_tlcs_does() {
    let ints: &[&str] = &["--tlc-ints"];
    let error = |code, kind, counts| Ends::Fails { code, kind, counts };
    let step = "Init == x = 0\nNext == x < 3 /\\ x' = IF x = 2 THEN RandomElement({}) ELSE x + 1";
    let count = "Init == x = 0\nNext == x < 3 /\\ x' = x + 1";
    let initial = "Init == x \\in 0..3\nNext == x' = x";
    let constant = "C == RandomElement(0..2147483647)\nInit == x = C\nNext == x' = C";
    for (body, inv, flags, want, trace) in [
        (
            step,
            "x >= 0",
            &[][..],
            error(75, "next_evaluation", (3, 3, 3)),
            3,
        ),
        (
            count,
            "x < 2 \\/ RandomElement({}) = 1",
            &[],
            error(76, "evaluation", (3, 3, 3)),
            3,
        ),
        (
            initial,
            "x < 2 \\/ RandomElement([{1} -> 1..0]) = <<1>>",
            &[],
            error(75, "evaluation", (3, 3, 1)),
            1,
        ),
        (
            initial,
            "x < 2 \\/ RandomElement(0..(2147483645 + x)) >= 0",
            ints,
            error(75, "evaluation", (3, 3, 1)),
            1,
        ),
        (
            constant,
            "x >= 0",
            ints,
            error(75, "init_evaluation", (0, 0, 0)),
            0,
        ),
        // what the search would draw is TLC's own, so a set it can draw from is no answer
        (
            initial,
            "x < 2 \\/ RandomElement({1}) = 1",
            &[],
            Ends::Stops,
            0,
        ),
    ] {
        let dir = tempfile::tempdir().expect("a temp dir");
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\n{body}\nInv == {inv}\n====\n"
        );
        let (spec, conf) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let flags: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&spec, &conf, backend, &flags);
            let at = format!("{body} {inv} on {backend}");
            ends_as(&at, code, &v, want);
            assert_eq!(
                v["trace"].as_array().map_or(0, Vec::len),
                trace,
                "{at}: {v}"
            );
        }
    }
}

/// An argument of an expression call is cached for that call alone, as TLC's `evalAppl` makes
/// a `LazyValue` per call, and so is a LET definition per evaluation of the LET. `Read`, read
/// once with register 0 set to 0 and again with it set to 1, reached the same argument in the
/// same scope both times, so the compiled checks reused the first register read and found the
/// invariant violated in the initial state, where TLC 2026.11.28 passes it. They now decline
/// the reads, whose order they do not fix
#[test]
fn each_call_reads_its_argument_anew() {
    let inv = "Inv == TLCSet(0, 0) /\\ Read = x /\\ TLCSet(0, 1) /\\ Read = x + 1";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (name, read) in [
        ("CallArg", "Id(a) == a\nRead == Id(TLCGet(0)) + x"),
        ("LetDef", "Read == LET y == TLCGet(0) IN y + x"),
    ] {
        let dir = tempfile::tempdir().expect("a temp dir");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLES x\n{read}\n\
             Init == x = 0\nNext == x' = 1 - x\n{inv}\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        for backend in ["interp"].into_iter().chain(BACKENDS) {
            let (code, v) = check(&spec, &conf, backend, &[]);
            let at = format!("{name} on {backend}");
            if forced(backend) {
                crate::evaluation_order::assert_declined(
                    &at,
                    code,
                    &v,
                    crate::evaluation_order::Decline::Generation(
                        "TLCSet in an invariant, a PROPERTY or the VIEW",
                    ),
                );
            } else {
                Answer::new(0, (2, 3, 2)).assert(&at, code, &v);
            }
        }
    }
}

/// A call's argument read first inside an `IF` the run decides and again after `TLCSet`
/// changes the register: TLC reads the value it cached at the first read where `x = 0`, and
/// finds the invariant violated in the initial state (exit 12, TLC 2026.11.28), while a
/// fresh read there gives the new register. The compiled checks, which cannot carry the
/// first read across the branch, refuse it, and tier 0 gives TLC's violation
#[test]
fn an_argument_read_in_a_branch_keeps_its_first_value() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE BranchArg ----\nEXTENDS Naturals, TLC\nVARIABLES x\n\
               Init == x = 0\nNext == x' = 1 - x\n\
               Read(a) == (IF x = 0 THEN a = 0 ELSE TRUE) /\\ TLCSet(0, 1) /\\ a = 1\n\
               Inv == TLCSet(0, 0) /\\ Read(TLCGet(0))\n====\n";
    let (spec, conf) = write_spec(
        dir.path(),
        "BranchArg",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let initial = [serde_json::json!({"x": 0})];
    for backend in ["interp"].into_iter().chain(BACKENDS) {
        let (code, v) = check(&spec, &conf, backend, &[]);
        let want = match backend {
            "jit" | "rustc" => Tlc::Refused,
            _ => Tlc::Violated("Inv", &initial),
        };
        assert_report(&format!("BranchArg on {backend}"), code, v, &want);
    }
}

/// An argument read in both arms of an `IF` the run decides, then again under the first
/// arm's condition after `TLCSet`: TLC reuses the `0` it cached in the `THEN` arm and finds
/// the invariant violated in the initial state (exit 12, TLC 2026.11.28). Staging the `ELSE`
/// arm replaced the `THEN` arm's cached read, so the last read could take the new register
/// and pass; every guarded read stays on record, and the compiled checks refuse it
#[test]
fn an_argument_read_in_both_arms_keeps_the_first_value() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE ArmsArg ----\nEXTENDS Naturals, TLC\nVARIABLES x\n\
               Init == x = 0\nNext == x' = 1 - x\n\
               Read(a) == LET p == x = 0 IN\n    \
               <<(IF p THEN a ELSE a), TLCSet(0, 1), (IF p THEN a ELSE 1)>>\n\
               Inv == TLCSet(0, 0) /\\ Read(TLCGet(0)) = <<0, TRUE, 1>>\n====\n";
    let (spec, conf) = write_spec(
        dir.path(),
        "ArmsArg",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let initial = [serde_json::json!({"x": 0})];
    for backend in ["interp"].into_iter().chain(BACKENDS) {
        let (code, v) = check(&spec, &conf, backend, &[]);
        let want = match backend {
            "jit" | "rustc" => Tlc::Refused,
            _ => Tlc::Violated("Inv", &initial),
        };
        assert_report(&format!("ArmsArg on {backend}"), code, v, &want);
    }
}
