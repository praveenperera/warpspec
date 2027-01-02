#[path = "support/harness.rs"]
mod harness;

use std::fs;
use std::path::Path;
use std::process::Command;

use harness::{AUTO_COLD, counts, json, tier0, warpspec};
use serde_json::{Value, json};

const INTERPRETED: [&str; 2] = ["interp", AUTO_COLD];
const COMPILED: crate::harness::BackendList = crate::harness::BackendList {
    all: &["jit", "rustc"],
    fast: &["jit"],
};

/// An intersection whose first step compares a set with a tuple
const BAD: &str = r"((SUBSET {0}) \cap ({0} \X {0}))";
/// A filter whose second member raises an error
const FAILS_SECOND: &str = r"{s \in SUBSET {x} : IF s = {} THEN TRUE ELSE 1 \div 0 = 0}";
const PRINTS: &str = r"{s \in SUBSET {1} : PrintT(s)}";

fn invariant(expr: &str) -> String {
    format!(
        r"EXTENDS Integers, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == {expr}"
    )
}

struct Model(tempfile::TempDir);

impl Model {
    fn new(body: &str, constants: &str) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let write = |name, text: String| fs::write(dir.path().join(name), text).unwrap();
        write("M.tla", format!("---- MODULE M ----\n{body}\n====\n"));
        write(
            "M.cfg",
            format!("{constants}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        );
        Model(dir)
    }

    fn check(&self, start: fn(&[&str]) -> Command, backend: &str, cache: &Path) -> (i32, Value) {
        let out = start(&[
            "check",
            "M.tla",
            "M.cfg",
            "--cpu",
            "--threads",
            "1",
            "--json",
            "--cpu-backend",
            backend,
        ])
        .current_dir(self.0.path())
        .env("WARPSPEC_CACHE_DIR", cache)
        .output()
        .unwrap();
        (out.status.code().unwrap(), json(&out))
    }

    fn holds(&self, backend: &str, totals: (u64, u64, u64), prints: &Value) {
        let (exit, v) = self.check(warpspec, backend, &harness::cache_dir());
        assert_holds(backend, exit, &v, totals, prints);
    }

    fn refuses(&self, backend: &str) -> Value {
        let (exit, v) = self.check(warpspec, backend, &harness::cache_dir());
        assert_eq!(exit, 1, "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        for part in ["stats", "trace", "violation"] {
            assert!(v[part].is_null(), "{backend} {part}: {v}");
        }
        v
    }
}

fn assert_holds(at: &str, exit: i32, v: &Value, totals: (u64, u64, u64), prints: &Value) {
    assert_eq!(exit, 0, "{at}: {v}");
    assert_eq!(v["result"], "ok", "{at}: {v}");
    assert_eq!(counts(v), totals, "{at}: {v}");
    assert_eq!(&v["prints"], prints, "{at}: {v}");
}

const ONE_STATE: (u64, u64, u64) = (1, 2, 1);

#[test]
fn unions_of_record_sets_settle_inside_a_product() {
    for expr in [
        r"Cardinality((UNION {[a : {q}, b : (SUBSET {q}) \cup {{3}}] : q \in {1,2}}) \X {1}) = 6",
        r"Cardinality((UNION {[a : {q}, b : {s \in SUBSET {1,q} : s # {}}] : q \in {1,2}}) \X {1}) = 4",
        r"Cardinality((UNION {[a : [c : {q}, d : {1}], b : {q}] : q \in {1,2}}) \X {1}) = 2",
        r"Cardinality((UNION {{q} \X ((SUBSET {q}) \cup {{3}}) : q \in {1,2}}) \X {1}) = 6",
        r"Cardinality((UNION {[a : {q}, b : 2..q] : q \in {1,2,3}}) \X {1}) = 3",
    ] {
        let model = Model::new(&invariant(expr), "");
        for backend in INTERPRETED.into_iter().chain(COMPILED) {
            model.holds(backend, ONE_STATE, &json!([]));
        }

        // the JIT check caches the image a second automatic check runs
        let cache = tempfile::tempdir().unwrap();
        for (backend, engine) in [("jit", "jit"), ("auto", "jit")] {
            let (exit, v) = model.check(tier0, backend, cache.path());
            assert_holds(backend, exit, &v, ONE_STATE, &json!([]));
            assert_eq!(v["cpu_backend"], engine, "{backend} {expr}: {v}");
        }
    }
}

/// The operation identifiers of `InnerSerial`, whose record sets take their domain from a
/// state variable's sequence
#[test]
fn record_sets_over_state_domains_settle_in_an_action() {
    let model = Model::new(
        r"EXTENDS Integers, FiniteSets, Sequences
CONSTANT Proc
VARIABLES opQ, opOrder
opId == UNION {[proc : {p}, idx : DOMAIN opQ[p]] : p \in Proc}
Init == opQ = [p \in Proc |-> <<>>] /\ opOrder = {}
Issue(p) == /\ Len(opQ[p]) < 1
            /\ opQ' = [opQ EXCEPT ![p] = Append(@, 0)]
            /\ UNCHANGED opOrder
Order == /\ opOrder' \in SUBSET (opId \X opId)
         /\ opOrder \subseteq opOrder'
         /\ UNCHANGED opQ
Next == Order \/ \E p \in Proc : Issue(p)
Inv == /\ opOrder \subseteq (opId \X opId)
       /\ Cardinality(opId \X opId) = Cardinality(opId) * Cardinality(opId)",
        "CONSTANT Proc = {p1, p2}",
    );
    for backend in INTERPRETED {
        model.holds(backend, (21, 95, 4), &json!([]));
    }
    let cache = tempfile::tempdir().unwrap();
    for run in ["first automatic check", "second automatic check"] {
        let (exit, v) = model.check(tier0, "auto", cache.path());
        assert_holds(run, exit, &v, (21, 95, 4), &json!([]));
    }
}

#[test]
fn an_empty_factor_hides_only_the_errors_after_it() {
    let empty_first = Model::new(&invariant(&format!(r"({{}} \X {BAD}) = {{}}")), "");
    for backend in INTERPRETED.into_iter().chain(COMPILED) {
        empty_first.holds(backend, ONE_STATE, &json!([]));
    }

    for expr in [
        format!(r"({BAD} \X {{}}) = {{}}"),
        format!(r"({{1}} \X {BAD} \X {{}}) = {{}}"),
    ] {
        let model = Model::new(&invariant(&expr), "");
        for backend in INTERPRETED {
            let (exit, v) = model.check(warpspec, backend, &harness::cache_dir());
            assert_eq!(exit, 75, "{backend} {expr}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{backend} {expr}: {v}");
            assert_eq!(counts(&v), (1, 1, 1), "{backend} {expr}: {v}");
            assert_eq!(v["prints"], json!([]), "{backend} {expr}: {v}");
            let trace = v["trace"].as_array().unwrap();
            assert_eq!(trace.len(), 1, "{backend} {expr}: {v}");
            assert_eq!(trace[0]["tla"], json!({"x": "0"}), "{backend} {expr}: {v}");
        }
        for backend in COMPILED {
            let v = model.refuses(backend);
            assert_eq!(v["error"]["kind"], "generation", "{backend} {expr}: {v}");
        }
    }
}

#[test]
fn a_factor_steps_only_once_the_later_ones_are_exhausted() {
    let union_opens = |last: &str| {
        invariant(&format!(
            r"(((({FAILS_SECOND}) \X {last}) \cup (SUBSET {{1}})) \X {{}}) = {{}}"
        ))
    };
    let shielded = Model::new(&union_opens("{1,2}"), "");
    // TLC fails on the filter's second member here
    let reached = Model::new(&union_opens("{1}"), "");
    for backend in INTERPRETED {
        shielded.holds(backend, ONE_STATE, &json!([]));
        let v = reached.refuses(backend);
        assert_eq!(v["error"]["reason"], "unsettled", "{backend}: {v}");
    }
}

#[test]
fn an_empty_product_prints_as_far_as_tlc_steps() {
    for (expr, prints) in [
        (format!(r"({PRINTS} \X {{}}) = {{}}"), json!(["{}"])),
        (format!(r"({{}} \X {PRINTS}) = {{}}"), json!([])),
        (
            format!(r"((({PRINTS} \X {{1,2}}) \cup {{}}) \X {{}}) = {{}}"),
            json!(["{}"]),
        ),
    ] {
        let model = Model::new(&invariant(&expr), "");
        for backend in INTERPRETED {
            model.holds(backend, ONE_STATE, &prints);
        }
    }
}
