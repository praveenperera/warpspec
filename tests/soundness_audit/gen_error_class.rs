//! Error-class parity for function constructors, `Nat`/`Int`/`STRING`/`Seq` membership, and
//! unsettled `Raise::Unknown` fail-closed handling (confirmed with TLC 2026.11.28, `-workers 1`).
//!
//! 1. TLC's `Tool.eval` eagerly materializes `[x \in S |-> e]` (`toFcnRcd`) whenever every bound
//!    set is `Reducible` and `KeepLazy` is unset (i.e. outside direct `f[k]` application). Under
//!    `CallStackTool`, `toFcnRcd` catches any `RuntimeException` from the body — including
//!    standard-module `EvalException` (exit 255) and false `Assert` (exit 14) — and wraps it in
//!    `FingerprintException` (exit 75). Direct application sets `KeepLazy` and preserves the
//!    body's own class; lazy domains (`SUBSET`) defer evaluation until comparison.
//! 2. `Nat`, `Int`, `STRING`, and `Seq(S)` are `UserObj` module sets whose `member()` throws
//!    `EvalException` directly (exit 255 in `Next`), whereas composite sets (`SUBSET`, `\cup`,
//!    `[a : S]`, `[D -> R]`) wrap inner exceptions in `FingerprintException` (exit 75).
//! 3. A growing nested set exceeds the compiler's layout width. Both default selection and
//!    the interpreter still give TLC's exit 255 before and after the initial state budget

use serde_json::Value;

use crate::evaluation_order::{self, assert_declined};
use crate::harness::AUTO_COLD;
use crate::support::{
    Expect, Tlc, Verdict, arg, assert_default_verdict, assert_every_run, assert_verdict_past,
    check, check_all_modes, check_fixture_with, check_modes, tlc, write_spec,
};

const ALL_BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &[AUTO_COLD, "jit", "rustc", "interp"],
    fast: &[AUTO_COLD, "jit", "interp"],
};

/// Every backend, the compiled searches asked for by name first, so a test checks that they
/// decline before it checks an answer the report may not hold in full
pub(crate) const EVERY_BACKEND: crate::harness::BackendList = crate::harness::BackendList {
    all: &["jit", "rustc", AUTO_COLD, "interp"],
    fast: &["jit", AUTO_COLD, "interp"],
};

/// Why a compiled search asked for by name declines a model whose answer TLC takes from Java
/// internals, or from the order it explores states in, which the interpreter alone follows
#[derive(Clone, Copy, Debug)]
pub(crate) enum Decline {
    /// It prints, sets a register or writes a file as the search runs
    Effects,
    /// TLC's output reports events of the search, such as prints, registers or temporal checks,
    /// which `warpspec tlc` takes from the interpreter alone
    Transcript,
    /// It calls TLCSet where the search evaluates no action
    RegisterOutsideWalk,
    /// The compiler has no plan for the ToString operator
    ToString,
    /// It calls this operator (`Module!Name`), which TLC computes in Java, with no known order
    /// for its operands
    JavaMethod(&'static str),
}

impl Decline {
    /// What the refusal says
    fn message(self) -> String {
        match self {
            Self::Effects => "the compilation is granted no effects".to_string(),
            Self::Transcript => {
                "TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter".to_string()
            }
            Self::RegisterOutsideWalk => {
                "TLCSet in an invariant, a PROPERTY or the VIEW".to_string()
            }
            Self::ToString => "unsupported feature: the operator ToString".to_string(),
            Self::JavaMethod(name) => {
                format!("{name}, a Java method without a proven operand plan")
            }
        }
    }

    /// Asserts the check labeled `at`, which exited with `code` and reported `v`, declined for
    /// this reason before giving any part of an answer
    pub(crate) fn assert(self, at: &str, code: Option<i32>, v: &Value) {
        self.assert_after(at, code, v, &[]);
    }

    /// Asserts as [`Decline::assert`] does, where the spec's startup printed `startup` first
    pub(crate) fn assert_after(self, at: &str, code: Option<i32>, v: &Value, startup: &[&str]) {
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains(&self.message()), "{at}: {self:?}: {v}");
        for part in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
            assert!(v[part].is_null(), "{at}: {part}: {v}");
        }
        assert_eq!(v["prints"], serde_json::json!(startup), "{at}: {v}");
    }

    /// Asserts `warpspec tlc`, labeled `at`, exited with `code` and printed `text`, declining
    /// for this reason with no verdict or counts
    pub(crate) fn assert_tlc(self, at: &str, code: Option<i32>, text: &str) {
        assert_eq!(code, Some(1), "{at}: {text}");
        assert!(text.contains(&self.message()), "{at}: {self:?}: {text}");
        for part in [
            "states generated",
            "No error has been found",
            "is violated",
            "State 1:",
        ] {
            assert!(!text.contains(part), "{at}: {part}: {text}");
        }
    }
}

/// TLC's whole answer for a model, which the default cold check must give wherever a compiled
/// search asked for by name declines
#[derive(Clone, Copy, Debug)]
pub(crate) struct Answer<'a> {
    pub(crate) exit: i32,
    /// The distinct and generated states and the depth, where the search ended or stopped, or
    /// `None` where an initial state failed its check, which TLC reports with no counts
    pub(crate) counts: Option<(u64, u64, u64)>,
    pub(crate) prints: &'a [&'a str],
    /// Each state of the behavior shown, as its variables in name order, `x = 0, y = 1`
    pub(crate) trace: &'a [&'a str],
    /// Whether the run searched with `--dfid`
    depth_first: bool,
    /// Whether an initial state failed its check, which the interpreter finds even where the
    /// compiled search a user asked for declines
    fails_initially: bool,
}

impl<'a> Answer<'a> {
    /// The answer that prints nothing and shows no behavior
    pub(crate) fn new(exit: i32, counts: (u64, u64, u64)) -> Self {
        Self {
            exit,
            counts: Some(counts),
            prints: &[],
            trace: &[],
            depth_first: false,
            fails_initially: false,
        }
    }

    /// The answer where the initial state `state` fails its check
    pub(crate) fn initial(exit: i32, state: &'a [&'a str; 1]) -> Self {
        Self {
            exit,
            counts: None,
            prints: &[],
            trace: state,
            depth_first: false,
            fails_initially: true,
        }
    }

    /// This answer showing the behavior `trace`
    pub(crate) fn trace(self, trace: &'a [&'a str]) -> Self {
        Self { trace, ..self }
    }

    /// This answer printing `prints`
    pub(crate) fn prints(self, prints: &'a [&'a str]) -> Self {
        Self { prints, ..self }
    }

    /// This answer from a `--dfid` run
    pub(crate) fn depth_first(self) -> Self {
        Self {
            depth_first: true,
            ..self
        }
    }

    /// This answer where an initial state raised the error
    pub(crate) fn raised_initially(self) -> Self {
        Self {
            fails_initially: true,
            ..self
        }
    }

    /// The part of the report `v` that holds its counts: the final statistics of a search that
    /// ran to its end (exit 0, or 10 for a POSTCONDITION false after it) or of a `--dfid` run,
    /// else `stopped_bfs`, the totals where a failure stopped the breadth-first search. The
    /// runner's own record of them is no substitute
    fn totals<'v>(&self, v: &'v Value) -> &'v Value {
        if self.depth_first || matches!(self.exit, 0 | 10) {
            &v["stats"]
        } else {
            &v["stopped_bfs"]
        }
    }

    /// Asserts the check labeled `at`, which exited with `code` and reported `v`, gave it
    pub(crate) fn assert(&self, at: &str, code: Option<i32>, v: &Value) {
        self.assert_counted(at, code, v, self.totals(v));
    }

    /// Asserts a compiled search asked for by name that declines for `why` gives no part of an
    /// answer, or the whole of this one where the interpreter must find the initial failure
    pub(crate) fn assert_declined(&self, why: Decline, at: &str, code: Option<i32>, v: &Value) {
        if !(self.fails_initially && evaluation_order::leaves_initial_open(v)) {
            return why.assert(at, code, v);
        }
        self.assert(at, code, v);
        assert!(v["cpu_backend"].is_null(), "no search ran: {at}: {v}");
        let named = |note: &Value| note.as_str().is_some_and(|n| n.contains(&why.message()));
        let notes = v["notes"].as_array().expect("notes");
        assert!(notes.iter().any(named), "{at}: {why:?}: {v}");
    }

    /// [`Self::assert`] of a run on `backend`, where a compiled search may answer. One that an
    /// error stopped reports what it counted as `compiled_bfs`, and the default backend reports
    /// whichever engine answered first
    pub(crate) fn assert_on(&self, backend: &str, at: &str, code: Option<i32>, v: &Value) {
        let totals = match self.totals(v) {
            Value::Null if backend != "interp" => &v["compiled_bfs"],
            totals => totals,
        };
        self.assert_counted(at, code, v, totals);
    }

    fn assert_counted(&self, at: &str, code: Option<i32>, v: &Value, totals: &Value) {
        assert_eq!(code, Some(self.exit), "{at}: {v}");
        assert_eq!(v["prints"], serde_json::json!(self.prints), "{at}: {v}");
        let trace: Vec<String> = v["trace"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|state| {
                let mut shown: Vec<String> = state["tla"]
                    .as_object()
                    .unwrap_or_else(|| panic!("{at}: a state without values: {v}"))
                    .iter()
                    .map(|(name, value)| format!("{name} = {}", value.as_str().unwrap_or("?")))
                    .collect();
                shown.sort();
                shown.join(", ")
            })
            .collect();
        assert_eq!(trace, self.trace, "{at}: {v}");
        // last, so a report that fails here has every other part right
        if let Some((distinct, generated, depth)) = self.counts {
            let given = ["distinct", "generated", "depth"].map(|k| totals[k].as_u64());
            let want = [distinct, generated, depth].map(Some);
            assert_eq!(given, want, "distinct, generated, depth: {at}: {v}");
        } else {
            assert!(v["stats"].is_null(), "{at}: {v}");
            assert!(v["stopped_bfs"].is_null(), "{at}: {v}");
            assert!(v["runner"]["stopped_bfs"].is_null(), "{at}: {v}");
        }
    }
}

/// Whether a test names `backend` as a compiled search, which never falls back
pub(crate) fn forced(backend: &str) -> bool {
    matches!(backend, "jit" | "rustc")
}

/// The exit code and output of [`tlc`] on a model whose TLC output reports events of the search,
/// or `None` where `backend` names a compiled search, asserted to decline it with no answer
pub(crate) fn transcript(
    dir: &std::path::Path,
    backend: &str,
    args: &[&str],
) -> Option<(Option<i32>, String)> {
    let (code, text) = tlc(dir, backend, args);
    if forced(backend) {
        Decline::Transcript.assert_tlc(&format!("{backend} {args:?}"), code, &text);
        return None;
    }
    Some((code, text))
}

/// Whether `at`, a run as [`check_every_mode`] names it, is a compiled search asked for by name
pub(crate) fn forced_run(at: &str) -> bool {
    at.split(' ').any(forced)
}

/// Checks as [`check_all_modes`] does, then on the interpreter, which has only exact storage
pub(crate) fn check_every_mode(
    dir: &std::path::Path,
    name: &str,
    tla: &str,
    cfg: &str,
    mut assert_case: impl FnMut(&str, Option<i32>, &Value),
) {
    check_all_modes(dir, name, tla, cfg, &mut assert_case);
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let (code, v) = check(&spec, &conf, "interp", &[]);
    assert_case(&format!("{name} interp exact"), code, &v);
}

/// Asserts checking module `M` with `tla` and `cfg` beside `others` gives `answer` on the
/// default cold check and the interpreter
pub(crate) fn assert_answers(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    answer: &Answer<'_>,
) {
    for backend in [AUTO_COLD, "interp"] {
        for (at, (code, v)) in check_modes(tla, cfg, others, backend) {
            answer.assert(&format!("{what} on {at}"), code, &v);
        }
    }
}

/// Asserts checking module `M` with `tla` and `cfg` gives `answer` on every engine, in every
/// storage mode it has
pub(crate) fn assert_every_answer(what: &str, tla: &str, cfg: &str, answer: &Answer<'_>) {
    for backend in EVERY_BACKEND {
        for (at, (code, v)) in check_modes(tla, cfg, &[], backend) {
            answer.assert_on(backend, &format!("{what} on {at}"), code, &v);
        }
    }
}

/// Asserts checking module `M` with `tla` and `cfg` beside `others` gives `want`, and the whole
/// `answer`, on the default cold check, and that each compiled search asked for by name
/// declines it for `why` in every storage mode
pub(crate) fn assert_verdict_declined(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    why: Decline,
    want: Verdict,
    answer: &Answer<'_>,
) {
    assert_default_verdict(what, tla, cfg, others, want);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for (at, (code, v)) in check_modes(tla, cfg, others, backend) {
            answer.assert_declined(why, &format!("{what} on {at}"), code, &v);
        }
    }
    assert_answers(what, tla, cfg, others, answer);
}

/// Asserts the fixture `module`, checked with the extra flags `extra`, reports `want`, and the
/// whole `answer`, on the interpreter and the default backend, and that each compiled search
/// asked for by name declines it for `why` under exact, `--compact` and `--spill` storage
pub(crate) fn assert_every_run_declined(
    module: &str,
    extra: &[&str],
    why: Decline,
    want: Tlc,
    answer: &Answer<'_>,
) {
    let expect = Expect {
        tier0: want,
        ..Expect::everywhere(Tlc::Refused)
    };
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in EVERY_BACKEND {
        let spill = dir.path().join(format!("spill-{backend}"));
        let storages: [&[&str]; 3] = [
            &[],
            &["--compact", "1024"],
            &["--compact", "1024", "--spill", arg(&spill)],
        ];
        for storage in storages {
            if !forced(backend) && !storage.is_empty() {
                continue;
            }
            let args: Vec<String> = [&["--cpu-backend", backend][..], storage, extra]
                .concat()
                .into_iter()
                .map(String::from)
                .collect();
            let (code, v) = check_fixture_with(module, &args);
            let at = format!("{module} {extra:?} on {backend} {storage:?}");
            if forced(backend) {
                answer.assert_declined(why, &at, code, &v);
            } else {
                answer.assert(&at, code, &v);
            }
        }
    }
    assert_every_run(module, extra, &expect);
}

fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().filter_map(|s| s["vars"]["x"].as_i64()).collect())
        .unwrap_or_default()
}

const DIV_FN: &str = "[i \\in {1,2} |-> IF i = 2 THEN 1 \\div (x - x) ELSE 0]";
const ASSERT_FN: &str = "[i \\in {1,2} |-> IF i = 2 THEN Assert(FALSE, \"boom\") ELSE 0]";
const ZERO_FN: &str = "[i \\in {1,2} |-> 0]";
const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
const INTERN_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

crate::support::case_tests! {
    /// Eager function body errors exit 75 on all four backends
    eager_func_cons_body_errors_exit_75_like_tlc, check_eager;
    cmp_div => (
        "CmpDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {DIV_FN} = {ZERO_FN})"),
    ),
    cmp_assert => (
        "CmpAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {ASSERT_FN} = {ZERO_FN})"),
    ),
    assign_div => (
        "AssignDiv",
        "x, f",
        &format!("x = 0 /\\ f = {ZERO_FN}"),
        format!("x < 3 /\\ x' = x + 1 /\\ f' = IF x = 1 THEN {DIV_FN} ELSE {ZERO_FN}"),
    ),
    assign_assert => (
        "AssignAssert",
        "x, f",
        &format!("x = 0 /\\ f = {ZERO_FN}"),
        format!("x < 3 /\\ x' = x + 1 /\\ f' = IF x = 1 THEN {ASSERT_FN} ELSE {ZERO_FN}"),
    ),
    domain_div => (
        "DomainDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => DOMAIN {DIV_FN} = {{1,2}})"),
    ),
    domain_assert => (
        "DomainAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => DOMAIN {ASSERT_FN} = {{1,2}})"),
    ),
    in_set_div => (
        "InSetDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {{{DIV_FN}}} = {{{ZERO_FN}}})"),
    ),
    in_set_assert => (
        "InSetAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => {{{ASSERT_FN}}} = {{{ZERO_FN}}})"),
    ),
    rec_field_div => (
        "RecFieldDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => [a |-> {DIV_FN}] = [a |-> {ZERO_FN}])"),
    ),
    rec_field_assert => (
        "RecFieldAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => [a |-> {ASSERT_FN}] = [a |-> {ZERO_FN}])"),
    ),
    op_call_div => (
        "OpCallDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Id({DIV_FN}) = {ZERO_FN})"),
    ),
    op_call_assert => (
        "OpCallAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Id({ASSERT_FN}) = {ZERO_FN})"),
    ),
    card_div => (
        "CardDiv",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Cardinality({{{DIV_FN}}}) = 1)"),
    ),
    card_assert => (
        "CardAssert",
        "x",
        "x = 0",
        format!("x < 3 /\\ x' = x + 1 /\\ (x = 1 => Cardinality({{{ASSERT_FN}}}) = 1)"),
    ),
}

fn check_eager((name, vars, init, next): (&str, &str, &str, String)) {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLES {vars}\nId(y) == y\nInit == {init}\nNext == {next}\n====\n"
    );
    let (p, f) = write_spec(dir.path(), name, &tla, CFG);
    for backend in ALL_BACKENDS {
        let extra = if backend == "interp" {
            vec!["--no-cache".to_string()]
        } else {
            Vec::new()
        };
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(75), "{name} on {backend}: {v}");
        assert_eq!(v["result"], "error", "{name} on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "{name} on {backend}: {v}"
        );
        assert_eq!(xs(&v), [0, 1], "{name} on {backend}: {v}");
    }
}

#[test]
fn eager_func_cons_body_errors_exit_75_like_tlc_direct_application() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Direct application sets KeepLazy in TLC: body keeps its own error class (255 / 14), and
    // an unreached arm raises no error (exit 0).
    for (name, expr, want_code, want_kind) in [
        (
            "ApplyDiv",
            format!("{DIV_FN}[2] = 0"),
            255,
            Some("next_evaluation"),
        ),
        (
            "ApplyAssert",
            format!("{ASSERT_FN}[2] = 0"),
            14,
            Some("assert"),
        ),
        ("ApplyOkArm", format!("{DIV_FN}[1] = 0"), 0, None),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => {expr})\n====\n"
        );
        let (p, f) = write_spec(dir.path(), name, &tla, CFG);
        for backend in ALL_BACKENDS {
            let extra = if backend == "interp" {
                vec!["--no-cache".to_string()]
            } else {
                Vec::new()
            };
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(want_code), "{name} on {backend}: {v}");
            if let Some(kind) = want_kind {
                assert_eq!(v["error"]["kind"], kind, "{name} on {backend}: {v}");
                assert_eq!(xs(&v), [0, 1], "{name} on {backend}: {v}");
            } else {
                assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
                assert_eq!(v["stats"]["distinct"], 4, "{name} on {backend}: {v}");
            }
        }
    }
}

#[test]
fn eager_func_cons_body_errors_exit_75_like_tlc_with_integer_checks() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Under `--tlc-ints`, integer arithmetic errors (`0^0`, 32-bit overflow) inside an eager
    // function constructor body still take TLC's fingerprint class (exit 75, not `EvalError::Int`
    // exit 255).
    for (name, body_arm) in [("PowInFn", "0 ^ 0"), ("OvfInFn", "2147483647 + x")] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => [i \\in {{1,2}} |-> IF i = 2 THEN {body_arm} ELSE 0] = {ZERO_FN})\n====\n"
        );
        let (p, f) = write_spec(dir.path(), name, &tla, CFG);
        for backend in ALL_BACKENDS {
            let mut extra = vec!["--tlc-ints".to_string()];
            if backend == "interp" {
                extra.push("--no-cache".to_string());
            }
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(75), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "error", "{name} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "next_evaluation",
                "{name} on {backend}: {v}"
            );
            assert_eq!(xs(&v), [0, 1], "{name} on {backend}: {v}");
        }
    }
}

#[test]
fn lazy_domains_keep_module_errors_when_comparison_forces_the_body() {
    let dir = tempfile::tempdir().expect("temp dir");
    // the replay uses a FcnLambdaValue without a source
    for (name, decline, tla) in [
        (
            "LazySubsetBody",
            None,
            "---- MODULE LazySubsetBody ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => [i \\in SUBSET {1} |-> IF i = {1} THEN 1 \\div (x - x) ELSE 0] = [i \\in SUBSET {1} |-> 0])\n====\n",
        ),
        (
            "DomExceptLazy",
            Some(evaluation_order::Decline::Generation(
                "startup kept a lazy function or filter",
            )),
            "---- MODULE DomExceptLazy ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nF == [s \\in SUBSET {1} |-> 0]\nG == [F EXCEPT ![{}] = 1]\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => [y \\in DOMAIN G |-> IF y = {1} THEN 1 \\div (x - x) ELSE 0] = [y \\in DOMAIN G |-> 0])\n====\n",
        ),
    ] {
        let (p, f) = write_spec(dir.path(), name, tla, CFG);
        for backend in ALL_BACKENDS {
            let extra = if backend == "interp" {
                vec!["--no-cache".to_string()]
            } else {
                Vec::new()
            };
            let (code, v) = check(&p, &f, backend, &extra);
            if let Some(why) = decline.filter(|_| forced(backend)) {
                assert_declined(name, code, &v, why);
            } else {
                let trace = ["0", "1"].map(|x| serde_json::json!({"x":x}));
                let want =
                    evaluation_order::Answer::error(255, "next_evaluation", (2, 2, 2), &trace);
                evaluation_order::assert_answer(name, code, &v, &want);
            }
        }
    }
}

fn compact_args() -> Vec<String> {
    ["--compact", "1024"].map(String::from).to_vec()
}

fn dfid_args() -> Vec<String> {
    ["--dfid", "5"].map(String::from).to_vec()
}

crate::support::case_tests! {
    /// `Nat`, `Int`, `STRING`, and `Seq(S)` membership errors exit 255 even past the 50,000-state
    /// tier-0 recheck cap and across every backend and storage mode, composite sets demote inner
    /// module errors to 75, and an unsettled `Raise::Unknown` error settles within 50k states on
    /// `AUTO_COLD` but fails closed past 50k states and on compiled-only backends (while `--dfid`
    /// answers TLC's exit 255).
    membership_error_class_and_unknown_fail_closed, check_membership;
    mem_seq_nat => ("MemSeqNat", "<<\"a\">> \\in Seq(Nat)", 255),
    mem_int => ("MemInt", "\"a\" \\in Int", 255),
    mem_string => ("MemString", "1 \\in STRING", 255),
    mem_seq_non_seq => ("MemSeqNonSeq", "\"a\" \\in Seq(Nat)", 255),
    mem_subset_seq_nat => ("MemSubsetSeqNat", "{<<\"a\">>} \\in SUBSET Seq(Nat)", 75),
    mem_cup_nat => ("MemCupNat", "\"a\" \\in Nat \\cup {1}", 75),
    mem_cup_nat_int => ("MemCupNatInt", "\"a\" \\in (Nat \\cup Int)", 75),
    mem_filter_nat => ("MemFilterNat", "\"a\" \\in {n \\in Nat : n > 0}", 75),
    mem_filter_assert => (
        "MemFilterAssert",
        "1 \\in {n \\in Nat : Assert(FALSE, \"boom\")}",
        75,
    ),
    mem_rec_set_nat => ("MemRecSetNat", "[a |-> \"a\"] \\in [a : Nat]", 75),
    mem_func_set_nat => (
        "MemFuncSetNat",
        "[i \\in {1} |-> \"a\"] \\in [{1} -> Nat]",
        75,
    ),
}

fn check_membership((name, expr, bfs_exit): (&str, &str, i32)) {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1 /\\ (x = 1 => {expr})\n====\n"
    );
    let (p, f) = write_spec(dir.path(), name, &tla, CFG);
    let spill_dir = dir.path().join(format!("spill_{name}"));
    let spill = [
        compact_args(),
        vec!["--spill".into(), spill_dir.to_string_lossy().into_owned()],
    ]
    .concat();
    for (label, backend, extra, want) in crate::harness::active_rows(
        [
            ("auto_cold", AUTO_COLD, Vec::new(), bfs_exit),
            ("interp", "interp", vec!["--no-cache".into()], bfs_exit),
            ("jit", "jit", Vec::new(), bfs_exit),
            ("compact", "jit", compact_args(), bfs_exit),
            ("spill", "jit", spill, bfs_exit),
            ("rustc", "rustc", Vec::new(), bfs_exit),
            ("dfid", "jit", dfid_args(), 255),
        ],
        |row| row.1,
    ) {
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(want), "{name} on {label}: {v}");
        assert_eq!(v["result"], "error", "{name} on {label}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "{name} on {label}: {v}"
        );
        assert_eq!(xs(&v), [0, 1], "{name} on {label}: {v}");
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_nat_past_cap() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Past the 50,000-state tier-0 recheck cap: `"a" \in Nat` is statically classified as
    // `Raise::Module` (exit 255) across every compiled backend and storage mode.
    let nat_60k = "---- MODULE MemNatPast50k ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 70000 /\\ x' = x + 1 /\\ (x = 60000 => \"a\" \\in Nat)\n====\n";
    let (p, f) = write_spec(dir.path(), "MemNatPast50k", nat_60k, CFG);
    let spill_nat = [
        compact_args(),
        vec![
            "--spill".into(),
            dir.path()
                .join("spill_nat60k")
                .to_string_lossy()
                .into_owned(),
        ],
    ]
    .concat();
    let compact_60k = vec!["--compact".into(), "16384".into()];
    for (label, backend, extra) in crate::harness::active_rows(
        [
            ("auto_cold", AUTO_COLD, vec!["--no-trace".into()]),
            ("jit", "jit", vec!["--no-trace".into()]),
            (
                "compact",
                "jit",
                [compact_60k, vec!["--no-trace".into()]].concat(),
            ),
            (
                "spill",
                "jit",
                [spill_nat, vec!["--no-trace".into()]].concat(),
            ),
            ("rustc", "rustc", vec!["--no-trace".into()]),
        ],
        |row| row.1,
    ) {
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(255), "MemNatPast50k on {label}: {v}");
        assert_eq!(v["result"], "error", "MemNatPast50k on {label}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "MemNatPast50k on {label}: {v}"
        );
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_interned_comparison() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Interned non-integer passed to a standard-module integer operator (`<`): `int_in`
    // propagates `Raise::Module` (exit 255) on every backend and storage mode.
    let intern_lt = "---- MODULE InternLt ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, v\nInit == x = 0 /\\ v = <<>>\nTypeOK == v \\in Seq(Seq(Nat))\nNext == x < 3 /\\ x' = x + 1 /\\ v' = (IF x = 0 THEN Append(v, <<>>) ELSE v) /\\ (x = 1 => v < 1)\n====\n";
    let (p, f) = write_spec(dir.path(), "InternLt", intern_lt, INTERN_CFG);
    let spill_lt = [
        compact_args(),
        vec![
            "--spill".into(),
            dir.path()
                .join("spill_intern_lt")
                .to_string_lossy()
                .into_owned(),
        ],
    ]
    .concat();
    for (label, backend, extra) in crate::harness::active_rows(
        [
            ("auto_cold", AUTO_COLD, Vec::new()),
            ("interp", "interp", vec!["--no-cache".into()]),
            ("jit", "jit", Vec::new()),
            ("compact", "jit", compact_args()),
            ("spill", "jit", spill_lt),
            ("rustc", "rustc", Vec::new()),
            ("dfid", "jit", dfid_args()),
        ],
        |row| row.1,
    ) {
        let (code, v) = check(&p, &f, backend, &extra);
        assert_eq!(code, Some(255), "InternLt on {label}: {v}");
        assert_eq!(v["result"], "error", "InternLt on {label}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "InternLt on {label}: {v}"
        );
        assert_eq!(xs(&v), [0, 1], "InternLt on {label}: {v}");
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_interned_loops() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Quantifier, CHOOSE, and SelectSeq loops over interned values:
    // - `LoopNat`: standard-module error (`e \in Nat`) precedes core error (`CHOOSE` over `{}`) -> 255
    // - `ChooseNat`: CHOOSE predicate raises standard-module error (`e \in Nat`) before no-witness -> 255
    // - `ChooseNoWitness`: CHOOSE predicate returns FALSE cleanly with no witness -> 75
    // - `SelectNonBool`: SelectSeq predicate returns non-boolean -> 255
    for (name, expr, want_exit) in [
        (
            "LoopNat",
            "\\A e \\in {s} : (e \\in Nat) \\/ ((CHOOSE y \\in {} : TRUE) = 0)",
            255,
        ),
        ("ChooseNat", "(CHOOSE e \\in {s} : e \\in Nat) = 0", 255),
        ("ChooseNoWitness", "(CHOOSE e \\in {s} : FALSE) = 0", 75),
        ("SelectNonBool", "SelectSeq(s, Id) = <<>>", 255),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, s\nInit == x = 0 /\\ s = << <<>> >>\nTypeOK == s \\in Seq(Seq(Nat))\nId(e) == e\nNext == x < 3 /\\ x' = x + 1 /\\ s' = s /\\ (x = 1 => {expr})\n====\n"
        );
        let (p, f) = write_spec(dir.path(), name, &tla, INTERN_CFG);
        for (label, backend, extra) in crate::harness::active_rows(
            [
                ("auto_cold", AUTO_COLD, Vec::new()),
                ("interp", "interp", vec!["--no-cache".into()]),
                ("jit", "jit", Vec::new()),
                ("rustc", "rustc", Vec::new()),
            ],
            |row| row.1,
        ) {
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(want_exit), "{name} on {label}: {v}");
            assert_eq!(v["result"], "error", "{name} on {label}: {v}");
            assert_eq!(
                v["error"]["kind"], "next_evaluation",
                "{name} on {label}: {v}"
            );
            assert_eq!(xs(&v), [0, 1], "{name} on {label}: {v}");
        }
    }
}

#[test]
fn membership_error_class_and_unknown_fail_closed_unknown_within_cap() {
    let dir = tempfile::tempdir().expect("temp dir");
    let unk_small = "---- MODULE UnknownSmall ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, s\nInit == x = 0 /\\ s = {}\nNext == x < 3 /\\ x' = x + 1 /\\ s' = (IF x = 0 THEN {s} ELSE s) /\\ (x = 1 => s \\in Seq({1, 2}))\n====\n";
    let (p, f) = write_spec(dir.path(), "UnknownSmall", unk_small, CFG);
    for backend in EVERY_BACKEND {
        for flags in [Vec::new(), dfid_args()] {
            let (code, v) = check(&p, &f, backend, &flags);
            let at = format!("UnknownSmall on {backend} {flags:?}");
            if forced(backend) {
                assert_declined(&at, code, &v, NESTED_LAYOUT);
                continue;
            }
            let generated = if flags.is_empty() { 2 } else { 3 };
            evaluation_order::assert_answer(
                &at,
                code,
                &v,
                &evaluation_order::Answer::error(
                    255,
                    "next_evaluation",
                    (2, generated, 2),
                    &[
                        serde_json::json!({"s":"{}", "x":"0"}),
                        serde_json::json!({"s":"{{}}", "x":"1"}),
                    ],
                ),
            );
        }
        if forced(backend) {
            let spill = dir.path().join(backend);
            let mut spilled = compact_args();
            spilled.extend(["--spill".to_owned(), arg(&spill).to_owned()]);
            for flags in [compact_args(), spilled] {
                let (code, v) = check(&p, &f, backend, &flags);
                assert_declined(backend, code, &v, NESTED_LAYOUT);
            }
        }
    }
}

const NESTED_LAYOUT: evaluation_order::Decline = evaluation_order::Decline::Generation(
    "layout limit: bit width overflow multiplying 274027861 by 16",
);

#[test]
fn membership_error_class_and_unknown_fail_closed_unknown_past_cap() {
    let dir = tempfile::tempdir().expect("temp dir");
    let compact_60k = vec!["--compact".into(), "16384".into()];
    let unk_60k = "---- MODULE UnknownPast50k ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, s\nInit == x = 0 /\\ s = {}\nNext == x < 70000 /\\ x' = x + 1 /\\ s' = (IF x = 59999 THEN {s} ELSE s) /\\ (x = 60000 => s \\in Seq({1, 2}))\n====\n";
    let (p, f) = write_spec(dir.path(), "UnknownPast50k", unk_60k, CFG);
    let spill_unk60k = [
        compact_args(),
        vec![
            "--spill".into(),
            dir.path()
                .join("spill_unk_60k")
                .to_string_lossy()
                .into_owned(),
        ],
    ]
    .concat();
    for (label, backend, extra) in crate::harness::active_rows(
        [
            ("auto_cold", AUTO_COLD, vec!["--no-trace".into()]),
            ("interp", "interp", vec!["--no-trace".into()]),
            ("jit", "jit", vec!["--no-trace".into()]),
            (
                "compact",
                "jit",
                [compact_60k, vec!["--no-trace".into()]].concat(),
            ),
            (
                "spill",
                "jit",
                [spill_unk60k, vec!["--no-trace".into()]].concat(),
            ),
            ("rustc", "rustc", vec!["--no-trace".into()]),
        ],
        |row| row.1,
    ) {
        let (code, v) = check(&p, &f, backend, &extra);
        if forced(backend) {
            assert_declined(label, code, &v, NESTED_LAYOUT);
        } else {
            evaluation_order::assert_answer(
                label,
                code,
                &v,
                &evaluation_order::Answer::error(
                    255,
                    "next_evaluation",
                    (60001, 60001, 60001),
                    &[],
                ),
            );
            assert!(v["trace"].is_null(), "{label}: {v}");
        }
    }

    // the last state is the first that stores the nested set
    for backend in [AUTO_COLD, "interp"] {
        let (code, v) = check(&p, &f, backend, &[]);
        assert_eq!(code, Some(255), "{backend}: {}", v["error"]);
        assert_eq!(v["result"], "error", "{backend}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}");
        assert_eq!(
            crate::harness::counts(&v),
            (60001, 60001, 60001),
            "{backend}"
        );
        let trace = v["trace"].as_array().expect("the behavior up to the error");
        assert_eq!(trace.len(), 60001, "{backend}");
        for (x, state) in trace.iter().enumerate() {
            let s = if x == 60000 { "{{}}" } else { "{}" };
            assert_eq!(
                state["tla"],
                serde_json::json!({"x": x.to_string(), "s": s}),
                "{backend} state {x}"
            );
        }
    }
}

/// `BagRemove(@, t)` and `BagAdd(@, ...)` inside an `EXCEPT` on a fingerprinted state
/// variable keep eager domains (`DomEagerness::Eager`) so the model compiles and matches TLC
/// (2 distinct, 3 generated, depth 2)
#[test]
fn except_bag_updates_keep_eager_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    let bag_except = "---- MODULE BagExcept ----\nEXTENDS Integers, Bags, BagsExt\nVARIABLES net\nNode == {0, 1}\nInit == net = [n \\in Node |-> IF n = 0 THEN SetToBag({[q |-> 0]}) ELSE EmptyBag]\nPass(n) == \\E t \\in DOMAIN net[n] :\n             LET q == IF n = 0 THEN 1 ELSE 0\n             IN  net' = [net EXCEPT ![n] = BagRemove(@, t), ![1 - n] = BagAdd(@, [q |-> q])]\nNext == \\E n \\in Node : Pass(n)\n====\n";
    let (spec, cfg) = write_spec(
        dir.path(),
        "BagExcept",
        bag_except,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let (code, v) = check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(0), "BagExcept on {b}: {v}");
        assert_eq!(
            crate::harness::counts(&v),
            (2, 3, 2),
            "BagExcept on {b}: {v}"
        );
    }
}

/// The second update reads the new domain through `@` and fails when its body runs
#[test]
fn lazy_after_except_preserves_the_error_in_the_second_update() {
    let dir = tempfile::tempdir().expect("temp dir");
    let lazy_after_except = "---- MODULE LazyAfterExcept ----\nEXTENDS Integers\nVARIABLE f\nInit == f = [n \\in {0, 1} |-> [k \\in {1} |-> 0]]\nNext == \\E n \\in {0, 1} : f' = [f EXCEPT ![0] = [s \\in SUBSET {1} |-> 0], ![n] = [k \\in DOMAIN @ |-> 1 \\div 0]]\n====\n";
    let (p, c) = write_spec(
        dir.path(),
        "LazyAfterExcept",
        lazy_after_except,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let trace = [serde_json::json!({"f": "(0 :> <<0>> @@ 1 :> <<0>>)"})];
    let want = evaluation_order::Answer::error(255, "next_evaluation", (1, 2, 1), &trace);
    for b in EVERY_BACKEND {
        let (code, v) = check(&p, &c, b, &[]);
        if forced(b) {
            assert_declined(
                b,
                code,
                &v,
                evaluation_order::Decline::Generation(
                    "a function entry that fails, which TLC may never build",
                ),
            );
        } else {
            evaluation_order::assert_answer(b, code, &v, &want);
        }
    }
}

#[test]
fn keep_lazy_preserves_the_product_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Under `KeepLazy` (e.g. `F(x)[1]` where `F` returns a tuple of a multi-bound function),
    // TLC keeps the nested multi-bound `FcnLambdaValue` unforced so its `DOMAIN` is a lazy
    // `SetOfTuplesValue` and the outer constructor's body `1 \div (x - x)` is never evaluated
    // (TLC exits 0 with 2 distinct, 2 generated, depth 2)
    let keep_lazy_multi = "---- MODULE KeepLazyMulti ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\nF(n) == <<[a \\in {1}, b \\in {2} |-> n]>>\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1 /\\ Cardinality(DOMAIN [k \\in DOMAIN F(x)[1] |-> 1 \\div (x - x)]) = 1\n====\n";
    let (kp, kc) = write_spec(
        dir.path(),
        "KeepLazyMulti",
        keep_lazy_multi,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for b in EVERY_BACKEND {
        let (code, v) = check(&kp, &kc, b, &[]);
        if forced(b) {
            assert_declined(
                b,
                code,
                &v,
                evaluation_order::Decline::Runner("unsupported construct in compiled model"),
            );
        } else {
            evaluation_order::assert_answer(
                b,
                code,
                &v,
                &evaluation_order::Answer::passed((2, 2, 2)),
            );
        }
    }
}

#[test]
fn assertion_exit_depends_on_when_tlc_forces_the_value() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let rec = r#"f[i \in BOOLEAN] == IF i THEN Assert(FALSE, "boom") ELSE f[~i]"#;
    for (def, expr, want) in [
        (rec, r#"f = [i \in {TRUE} |-> TRUE]"#.to_string(), 14),
        (
            "",
            format!(r#"(LET {rec} IN f) = [i \in {{TRUE}} |-> TRUE]"#),
            14,
        ),
        ("", r#"TLCEval(Assert(FALSE, "boom"))"#.into(), 75),
        (
            "",
            r#"[i \in {TRUE} |-> Assert(FALSE, "boom")] = [i \in {TRUE} |-> TRUE]"#.into(),
            75,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\n{def}\nInit == x = 0\nNext == x' = 1 /\\ {expr}\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in ALL_BACKENDS {
            let (code, v) = check(&spec, &conf, backend, &[]);
            assert_eq!(code, Some(want), "{tla} on {backend}: {v}");
            assert_eq!(xs(&v), [0], "{tla} on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"],
                if want == 14 {
                    "assert"
                } else {
                    "next_evaluation"
                }
            );
        }
    }
    let tla = format!(
        "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\n{rec}\nInit == x = 0\nNext == x' = 1 /\\ DOMAIN f = BOOLEAN /\\ DOMAIN (IF x = 0 THEN f ELSE <<>>) = BOOLEAN\n====\n"
    );
    let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
    for backend in ALL_BACKENDS {
        let (code, v) = check(&spec, &conf, backend, &[]);
        assert_eq!(code, Some(0), "{tla} on {backend}: {v}");
        assert_eq!(crate::harness::counts(&v), (2, 2, 2));
    }
}

#[test]
fn application_targets_and_parameterized_functions_stay_lazy_until_forced() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("PM.tla"),
        r#"---- MODULE PM ----
EXTENDS TLC
CONSTANT a
f[i \in BOOLEAN] == IF i THEN Assert(FALSE,"boom") ELSE f[~i]
====
"#,
    )
    .unwrap();
    let cfg = "INIT Init\nNEXT Next\nCONSTANT m1 = m1\nCHECK_DEADLOCK FALSE\n";
    for (expr, want, counts) in [
        (r"P(1)!f = [i \in {TRUE} |-> TRUE]", 14, None),
        (
            r#"(IF [i \in {1} |-> Assert(FALSE, "boom")] = <<1>> THEN <<1>> ELSE <<2>>)[1] = 1"#,
            14,
            None,
        ),
        (r"m1 = f", 0, Some((1, 1, 1))),
        (
            r#"([a \in {1} |-> <<42>>][IF m1 = [i \in {1} |-> Assert(FALSE, "boom")] THEN 2 ELSE 1])[1] = 42"#,
            0,
            Some((2, 3, 2)),
        ),
        (
            r"DOMAIN P(1)!f = BOOLEAN /\ <<f,1>>[2] = 1 /\ ([a |-> g]).a[FALSE] = 1 /\ (LET r == [a |-> f] IN r.a[FALSE] = 1)",
            0,
            Some((2, 3, 2)),
        ),
    ] {
        let spec = format!(
            r#"---- MODULE M ----
EXTENDS TLC
CONSTANT m1
VARIABLE x
P(a) == INSTANCE PM
f[i \in BOOLEAN] == IF i THEN Assert(FALSE,"boom") ELSE IF FALSE THEN f[~i] ELSE 1
g[i \in BOOLEAN] == IF i THEN Assert(FALSE,"boom") ELSE 1
Init == x = 0
Next == x' = 1 /\ {expr}
====
"#
        );
        let (tla, conf) = write_spec(dir.path(), "M", &spec, cfg);
        for backend in ALL_BACKENDS {
            let (code, v) = check(&tla, &conf, backend, &[]);
            assert_eq!(code, Some(want), "{expr} on {backend}: {v}");
            if let Some(expected) = counts {
                assert_eq!(
                    crate::harness::counts(&v),
                    expected,
                    "{expr} on {backend}: {v}"
                );
            } else {
                assert_eq!(v["error"]["kind"], "assert");
                assert_eq!(xs(&v), [0]);
            }
        }
    }
}

#[test]
fn lazy_membership_and_conditional_domains_preserve_tlc_errors() {
    use crate::support::{Tlc, assert_report};
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCONSTANT m1 = m1\nCHECK_DEADLOCK FALSE\n";
    let trace = [serde_json::json!({"x": 0})];
    let error = Tlc::Successor(75, "next_evaluation", &trace);
    let pass = Tlc::Passed((2, 3, 2));
    for (expr, expected) in [
        (
            r"[i \in DOMAIN (IF x = 0 THEN <<1, 2>> ELSE <<3, 4>>) |-> i] = (m1 :> 1 @@ 2 :> 2)",
            &error,
        ),
        (
            r"[i \in DOMAIN (CASE x = 0 -> <<1, 2>> [] OTHER -> <<3, 4>>) |-> i] = (m1 :> 1 @@ 2 :> 2)",
            &error,
        ),
        (r"f \in {[i \in BOOLEAN |-> TRUE]}", &error),
        (
            r#"(IF [i \in {1} |-> Assert(FALSE, "boom")] \in {[i \in {1} |-> 1]} THEN <<1>> ELSE <<2>>)[1] = 1"#,
            &error,
        ),
        (
            r#"([a \in {[i \in {1} |-> 1]} |-> <<42>>][[i \in {1} |-> Assert(FALSE, "boom")]])[1] = 42"#,
            &error,
        ),
        (
            r#"LET r == [a |-> g] IN r.a[FALSE] = 1 /\ DOMAIN r = {"a"}"#,
            &pass,
        ),
    ] {
        let spec = format!(
            r#"---- MODULE M ----
EXTENDS TLC
CONSTANT m1
VARIABLE x
f[i \in BOOLEAN] == IF i THEN Assert(FALSE, "boom") ELSE f[~i]
g[i \in BOOLEAN] == IF i THEN Assert(FALSE, "boom") ELSE 1
Init == x = 0
Next == x' = 1 /\ {expr}
====
"#
        );
        let (tla, conf) = write_spec(dir.path(), "M", &spec, cfg);
        for backend in ALL_BACKENDS {
            let (code, v) = check(&tla, &conf, backend, &[]);
            // a compiled check can decline a forced comparison it cannot stage
            let want = if matches!(backend, "jit" | "rustc") && code == Some(1) {
                &Tlc::Refused
            } else {
                expected
            };
            assert_report(&format!("{expr} on {backend}"), code, v, want);
        }
    }
}

/// A checked bag argument keeps its domain through local names, calls and selection
#[test]
fn rebound_bag_domains_are_eager_on_all_storage_modes() {
    use crate::support::{Expect, Tlc, assert_every_run};
    assert_every_run("Rebound", &[], &Expect::everywhere(Tlc::Passed((3, 3, 3))));
}

/// TLC raises the overflow before reaching the branch that requests an exit
#[test]
fn a_later_exit_cannot_hide_the_first_overflow() {
    let dir = tempfile::tempdir().unwrap();
    let tla = r#"---- MODULE FirstError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 2147483647
Next == \/ x' = x + 1
        \/ TLCSet("exit", TRUE) /\ x' = x
====
"#;
    let (spec, cfg) = write_spec(dir.path(), "FirstError", tla, "INIT Init\nNEXT Next\n");
    let flags = vec!["--tlc-ints".to_string()];
    for backend in ALL_BACKENDS {
        let (code, v) = check(&spec, &cfg, backend, &flags);
        let at = format!("{backend} {flags:?}: {v}");
        assert_eq!(code, Some(255), "{at}");
        assert_eq!(v["error"]["kind"], "int_overflow", "{at}");
        assert_eq!(v["error"]["computing"], "2147483647+1", "{at}");
        assert_eq!(xs(&v), [2147483647], "{at}");
        assert_eq!(crate::support::stopped_counts(&v), (1, 1, 1), "{at}");
    }
}

/// The failing arithmetic operation has the module's exit in TLC integer mode
#[test]
fn integer_module_faults_keep_the_source_state() {
    let dir = tempfile::tempdir().unwrap();
    for (name, expr) in [
        ("AddOverflow", "x + 1"),
        ("DivZero", "x \\div (x - x)"),
        ("DivMinimum", "(-x - 1) \\div (-1)"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 2147483647 /\\ y = 0\nNext == x' = x /\\ y' = {expr}\n====\n"
        );
        let (spec, cfg) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\n");
        let mut modes = vec![vec!["--tlc-ints".to_string()]];
        if name == "DivZero" {
            modes.push(vec![]);
        }
        for flags in modes {
            for backend in ALL_BACKENDS {
                let (code, v) = check(&spec, &cfg, backend, &flags);
                assert_eq!(code, Some(255), "{name} on {backend}: {v}");
                assert_eq!(
                    v["error"]["kind"],
                    if name != "DivZero" {
                        "int_overflow"
                    } else {
                        "next_evaluation"
                    },
                    "{name} on {backend}: {v}"
                );
                assert_eq!(xs(&v), [2147483647], "{name} on {backend}: {v}");
                assert_eq!(v["trace"][0]["vars"]["y"], 0);
            }
        }
    }
}

/// The unused branch reaches the machine minimum when evaluated speculatively
#[test]
fn unused_division_and_modulo_do_not_trap() {
    use crate::support::{Tlc, assert_report, check_modes};
    let tla = r#"---- MODULE M ----
EXTENDS Integers
VARIABLES x, d, y
Init == x = 1073741824 /\ d \in {-1, 1} /\ y = 0
Next == /\ UNCHANGED <<x, d>>
        /\ y' = IF y = 1 THEN (((x * x) * (-8)) \div d) + (((x * x) * (-8)) % d) ELSE 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
        for (at, (code, report)) in check_modes(tla, cfg, &[], backend) {
            assert_report(&at, code, report, &Tlc::Passed((2, 4, 1)));
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(dir.path(), "M", tla, cfg);
    let (code, report) = check(&spec, &cfg, "interp", &[]);
    assert_report("interp", code, report, &Tlc::Passed((2, 4, 1)));
}

/// TLC evaluates these constant-level operands with no state. Each fails
/// on x in the first state, before any print or register write
#[test]
fn tlc_eval_declines_state_reads_hidden_from_sany() {
    for inv in [
        "LET F(q) == 2*q IN TLCEval(F(x)) < 4",
        "LET F(q) == 2*q IN TLCEval(F(x)) = TLCEval(F(x))",
        "LET F(q) == 2*x IN TLCEval(F(1)) = 0",
        "LET F(q) == q*q IN TLCEval({F(x)}) # {}",
        "LET F(q) == 2*q IN LET G(r) == F(r) IN TLCEval(G(x)) < 4",
        "TLCEval(Assert(TRUE, x))",
        "TLCEval(Print(x, TRUE))",
        "TLCEval(PrintT(x))",
        "TLCEval(TLCSet(0, x))",
        "TLCEval(TLCGet(x)) = 0",
        "TLCEval(LET F(q) == q*q IN F(x)) < 5",
        "LET F(q) == 2*x IN LET G(r) == F(r) IN TLCEval(G(1)) < 4",
    ] {
        check_tlc_eval("TRUE", inv, &Tlc::Refused);
    }
    check_tlc_eval("TLCEval(Assert(TRUE, x))", "TRUE", &Tlc::Refused);
}

/// A visible state read keeps the state available to the entire operand
#[test]
fn tlc_eval_preserves_visible_state_reads() {
    for inv in [
        "LET F(q) == 2+q IN TLCEval(F(x)) < 5",
        "LET F(q) == 2*q IN TLCEval(x+1) < 4",
        "TLCEval(Assert(x < 3, 0))",
        "LET F(q) == 2*q IN TLCEval(F(x) + x) < 7",
        "LET F(q) == q + x IN TLCEval(F(1)) < 4",
    ] {
        check_tlc_eval("TRUE", inv, &Tlc::Passed((3, 4, 3)));
    }
}

fn check_tlc_eval(guard: &str, inv: &str, expected: &Tlc<'_>) {
    let dir = tempfile::tempdir().unwrap();
    let spec = format!(
        r"---- MODULE EvalLevel ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x+1)%3 /\ {guard}
Inv == {inv}
===="
    );
    let (tla, cfg) = write_spec(
        dir.path(),
        "EvalLevel",
        &spec,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, report) = check(&tla, &cfg, backend, &[]);
        let at = format!("{backend} {guard} {inv}");
        let report = crate::support::assert_report(&at, code, report, expected);
        if matches!(expected, Tlc::Refused) {
            assert_eq!(report["result"], "stopped", "{at}: {report}");
            assert_eq!(report["error"]["kind"], "generation", "{at}: {report}");
            for part in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                assert!(report[part].is_null(), "{at}: {part}: {report}");
            }
            assert_eq!(report["prints"], serde_json::json!([]), "{at}: {report}");
        }
    }
}

#[test]
fn community_predicate_errors_keep_their_class() {
    let cfg = "INIT Init\nNEXT Next\n";
    for (module, call, compiled, oracle) in [
        (
            "Graphs",
            r"AreConnectedIn(x,x,[i \in {1,2} |-> {x}])",
            255,
            255,
        ),
        (
            "UndirectedGraphs",
            r#"~AreConnectedIn(0,1,[node |-> {0,1,2}, edge |-> {{"a"}}])"#,
            1,
            75,
        ),
        (
            "Functions, TLC",
            r#"~IsInjective(1:>x @@ 2:>x @@ 3:>"a")"#,
            75,
            75,
        ),
        ("SequencesExt", "IsPrefix(0, <<1,2>>)", 255, 255),
    ] {
        let spec = format!(
            "---- MODULE M ----\nEXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == ({call}) /\\ x' = x\n====\n"
        );
        assert_verdict_past(
            call,
            &spec,
            cfg,
            &[],
            if compiled == 1 {
                Verdict::Refused
            } else {
                Verdict::ErrorTrace(compiled, "x", &["0"])
            },
            Verdict::ErrorTrace(oracle, "x", &["0"]),
        );
    }
}
