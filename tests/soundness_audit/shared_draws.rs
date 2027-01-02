//! A value TLC computes once that warpspec once computed at each read: the set that the names
//! of `\A x, y \in S` share, and an operator argument an expression call reads more than once
//! (TLC's `LazyValue` caches it at its first read). A set or argument that draws at random
//! told the two apart, so `\A x, y \in RandomSubset(1, S) : x = y` and
//! `Twice(RandomElement(S))[1] = Twice(RandomElement(S))[2]`, both TRUE in TLC 2026.11.28,
//! came out FALSE, failing an ASSUME of TLC's own `ModuleSemanticsAssume` model. TLC also
//! draws from an interval without listing it, so one past -maxSetSize, which warpspec
//! refused, is drawn from

use crate::evaluation_order::leaves_initial_open;
use crate::gen_error_class::{Answer, forced};
use crate::support::{
    BACKENDS, Expect, Tlc, assert_every_redrawn_run, assert_every_run, assert_report, check,
    write_spec,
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
/// first read across the branch, decline it, and the interpreter gives TLC's violation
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
        assert!(
            !forced(backend) || leaves_initial_open(&v),
            "BranchArg on {backend}: {v}"
        );
        let want = Tlc::Violated("Inv", &initial);
        assert_report(&format!("BranchArg on {backend}"), code, v, &want);
    }
}

/// An argument read in both arms of an `IF` the run decides, then again under the first
/// arm's condition after `TLCSet`: TLC reuses the `0` it cached in the `THEN` arm and finds
/// the invariant violated in the initial state (exit 12, TLC 2026.11.28). Staging the `ELSE`
/// arm replaced the `THEN` arm's cached read, so the last read could take the new register
/// and pass; every guarded read stays on record, and where the compiled checks decline it the
/// interpreter finds the violation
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
        assert!(
            !forced(backend) || leaves_initial_open(&v),
            "ArmsArg on {backend}: {v}"
        );
        let want = Tlc::Violated("Inv", &initial);
        assert_report(&format!("ArmsArg on {backend}"), code, v, &want);
    }
}
