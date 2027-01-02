//! What TLC evaluates as it computes the states and once the check is done comes in TLC's
//! order: a `_POSSIBLE` predicate that fails on an initial state is TLC's error there, before
//! a PROPERTY that state breaks, an invariant that fails to evaluate on it, or an error the
//! search meets later; one that fails on a successor is refused rather than hidden behind
//! Next's later error; a POSTCONDITION reads the files as the ASSUMEs left them on disk; and
//! a `TLCGet("config")` field whose value only TLC knows is refused; and TLC's depth-first
//! search checks no postcondition at all; a `-continue` search that stops past a violation
//! checks them only where TLC would without `-continue`

use std::path::Path;

use serde_json::Value;

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{Answer, EVERY_BACKEND, forced};
use crate::harness::{AUTO_COLD, json, run};
use crate::startup_checks::assert_unsupported;
use crate::support::{BACKENDS, arg, tlc, write_spec};

/// The exit code and report of checking `tla` (module `name`) with `cfg` on `backend`, one
/// thread
fn check(dir: &Path, name: &str, tla: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// Asserts a compiled search asked for by name left a `_POSSIBLE` witness that raises or reads a
/// register to the interpreter, before it searched: a typed refusal holding only what startup
/// printed
fn assert_witness_declined(at: &str, code: Option<i32>, v: &Value, prints: &[&str]) {
    assert_unsupported(
        code,
        v,
        "unsupported effect: an argument with effects, which TLC evaluates at each use",
        prints,
    );
    for field in ["stopped_bfs", "compiled_bfs", "postcondition", "coverage"] {
        assert!(v[field].is_null(), "{at} {field}: {v}");
    }
}

/// Asserts TLC's error from a `_POSSIBLE` predicate on the first initial state (exit 75), with
/// one state generated, none kept and no trace
fn assert_witness_error_in_init(at: &str, code: Option<i32>, v: &Value, message: &str) {
    assert_eq!(code, Some(75), "{at}: {v}");
    assert_eq!(v["result"], "error", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "possible_evaluation", "{at}: {v}");
    assert_eq!(v["error"]["message"], message, "{at}: {v}");
    assert_eq!(v["stopped_bfs"]["generated"], 1, "{at}: {v}");
    assert_eq!(v["stopped_bfs"]["distinct"], 0, "{at}: {v}");
    assert!(v["violation"].is_null(), "{at}: {v}");
    assert!(v["trace"].is_null(), "{at}: {v}");
}

/// The message of TLC's `Assert(FALSE, "text")`
fn assert_message(text: &str) -> String {
    format!("The first argument of Assert evaluated to FALSE; the second argument was:\n\"{text}\"")
}

/// TLC (2026.11.28): WITNESS ERROR computing the initial states, exit 75
const BEFORE_PROPERTY: &str = "---- MODULE BeforeProperty ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 1
Witness == IF x = 0 THEN Assert(FALSE, \"WITNESS ERROR\") ELSE TRUE
====
";

/// TLC (2026.11.28): WITNESS ERROR computing the initial states, exit 75, before NEXT ERROR
const BEFORE_SEARCH_ERROR: &str = "---- MODULE CompetingFaults ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE Assert(FALSE, \"NEXT ERROR\") /\\ UNCHANGED x
Witness == IF x = 0 THEN Assert(FALSE, \"WITNESS ERROR\") ELSE TRUE
====
";

/// TLC (2026.11.28): WITNESS ERROR generating x = 1, exit 14, before NEXT ERROR expanding it
const BEFORE_NEXT: &str = "---- MODULE BeforeNext ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE Assert(FALSE, \"NEXT ERROR\") /\\ UNCHANGED x
Witness == IF x = 1 THEN Assert(FALSE, \"WITNESS ERROR\") ELSE TRUE
====
";

#[test]
fn a_possible_failure_on_an_initial_state_comes_first() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = write_spec(
        dir.path(),
        "Early",
        r#"---- MODULE Early ----
EXTENDS TLC, Integers
ASSUME PrintT("startup")
VARIABLE x
Init == x = 0
Next == PrintT(x) /\ x' = 1 - x
P == (1 \div 0) = 0
===="#,
        "INIT Init NEXT Next _POSSIBLE P",
    );
    for b in EVERY_BACKEND {
        let (code, v) = crate::support::check(&spec, &cfg, b, &["--coverage".into()]);
        if forced(b) {
            assert_witness_declined(b, code, &v, &["\"startup\""]);
        } else {
            assert_witness_error_in_init(b, code, &v, "The second argument of \\div is 0.");
            assert_eq!(v["prints"], serde_json::json!(["\"startup\""]), "{b}: {v}");
        }
        for (name, tla, cfg) in [
            (
                "BeforeProperty",
                BEFORE_PROPERTY,
                "INIT Init\nNEXT Next\nPROPERTY P\n_POSSIBLE Witness\n",
            ),
            (
                "CompetingFaults",
                BEFORE_SEARCH_ERROR,
                "INIT Init\nNEXT Next\n_POSSIBLE Witness\n",
            ),
        ] {
            let (code, v) = check(dir.path(), name, tla, cfg, b);
            let at = format!("{b} {name}");
            if forced(b) {
                assert_witness_declined(&at, code, &v, &[]);
            } else {
                assert_witness_error_in_init(&at, code, &v, &assert_message("WITNESS ERROR"));
            }
        }
    }
}

#[test]
fn a_possible_failure_on_a_successor_is_not_hidden_by_a_later_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in EVERY_BACKEND {
        let cfg = "INIT Init\nNEXT Next\n_POSSIBLE Witness\n";
        let (code, v) = check(dir.path(), "BeforeNext", BEFORE_NEXT, cfg, b);
        if forced(b) {
            assert_witness_declined(b, code, &v, &[]);
        } else {
            assert_witness_error_on_x1(b, code, &v, "WITNESS ERROR");
        }
    }
}

/// Asserts TLC's error from a `_POSSIBLE` predicate on the successor x = 1 of x = 0 (exit 14),
/// with TLC's totals and trace
fn assert_witness_error_on_x1(at: &str, code: Option<i32>, v: &Value, text: &str) {
    assert_eq!(code, Some(14), "{at}: {v}");
    assert_eq!(v["result"], "error", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "assert", "{at}: {v}");
    assert_eq!(v["error"]["message"], assert_message(text), "{at}: {v}");
    assert!(v["violation"].is_null(), "{at}: {v}");
    let totals = &v["stopped_bfs"];
    assert_eq!(
        (&totals["generated"], &totals["distinct"]),
        (&2.into(), &1.into()),
        "{at}: {v}"
    );
    let xs: Vec<_> = (v["trace"].as_array().expect("a trace").iter())
        .map(|s| s["vars"]["x"].clone())
        .collect();
    assert_eq!(xs, [0, 1], "{at}: {v}");
}

/// TLC (2026.11.28): the ASSUME rewrote value.json to `[false]`, so Check is false, exit 10
#[test]
fn a_postcondition_reads_what_the_assumes_wrote() {
    let dir = tempfile::tempdir().expect("temp dir");
    let value = dir.path().join("value.json");
    let tla = format!(
        "---- MODULE PostFresh ----
EXTENDS TLC, Json, Naturals
VARIABLE x
ASSUME JsonSerialize(\"{0}\", <<FALSE>>)
Init == x = 0
Next == UNCHANGED x
Check == TLCGet(\"generated\") > 0 /\\ JsonDeserialize(\"{0}\")[1]
====
",
        arg(&value)
    );
    for b in BACKENDS {
        std::fs::write(&value, "[true]\n").expect("write the value");
        let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Check\n";
        let (code, v) = check(dir.path(), "PostFresh", &tla, cfg, b);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Check", "{b}: {v}");
    }
}

/// TLC (2026.11.28): WITNESS ERROR generating x = 1, exit 14, before the pruned x = 2 that
/// fails Good
const HIDDEN_WITNESS: &str = "---- MODULE HiddenWitness ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \\/ (x' = 2)
Good == x # 2
W == IF x = 1 THEN Assert(FALSE, \"WITNESS\") ELSE TRUE
====
";

/// TLC (2026.11.28): P fails on the initial x = 0 before Inv fails on x = 1, exit 75
const EARLY_INIT: &str = "---- MODULE EarlyInit ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x \\in {0, 1}
Next == UNCHANGED x
P == IF x = 0 THEN Assert(FALSE, \"FIRST\") ELSE x \\in 1
Inv == x # 1
====
";

#[test]
fn a_possible_replay_tlc_may_stop_on_hides_the_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in EVERY_BACKEND {
        let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Good\nINVARIANT Good\n_POSSIBLE W\n";
        let (code, v) = check(dir.path(), "HiddenWitness", HIDDEN_WITNESS, cfg, b);
        if forced(b) {
            assert_witness_declined(b, code, &v, &[]);
        } else {
            assert_witness_error_on_x1(b, code, &v, "WITNESS");
        }

        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE P\n";
        let (code, v) = check(dir.path(), "EarlyInit", EARLY_INIT, cfg, b);
        if forced(b) {
            assert_witness_declined(b, code, &v, &[]);
        } else {
            assert_witness_error_in_init(b, code, &v, &assert_message("FIRST"));
        }
    }
}

/// `--no-trace` hides the counterexample from the dumps as from the report, as before the
/// dumps were written among the POSTCONDITIONs
#[test]
fn a_hidden_trace_is_dumped_nowhere() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE Hidden ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
====
";
    for b in BACKENDS {
        let (spec, conf) = write_spec(
            dir.path(),
            "Hidden",
            tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let dump = dir.path().join(format!("{b}.json"));
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--tlc-ints",
            "--no-trace",
            "--dump-trace-json",
            arg(&dump),
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert!(v["trace"].is_null(), "{b}: {v}");
        assert!(!dump.exists(), "{b}: {v}");
    }
}

/// A check whose Init reads field `field` of `TLCGet("config")` and whose Inv holds where that
/// is `value`
fn read_config(field: &str, value: &str, backend: &str) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = format!(
        "---- MODULE Fp ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet(\"config\").{field}
Next == UNCHANGED x
Inv == x = {value}
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check(dir.path(), "Fp", &spec, cfg, backend)
}

/// TLC picks its fingerprint polynomial at random unless -fp gives one, so `warpspec check`,
/// which takes no -fp, refuses to read it. A compiled search asked for by name declines it as
/// it does TLC's registers
#[test]
fn a_random_fingerprint_is_refused() {
    for b in EVERY_BACKEND {
        let (code, v) = read_config("fingerprint", "\"0\"", b);
        if forced(b) {
            let declined = "unsupported effect: the named TLC register \"config\"";
            assert_unsupported(code, &v, declined, &[]);
            continue;
        }
        assert_eq!(code, Some(1), "{b}: {v}");
        assert!(
            v.to_string()
                .contains("TLC picks its fingerprint polynomial at random"),
            "{b}: {v}"
        );
    }
}

/// No search changes the config record's mode, so each must read it
#[test]
fn every_search_reads_the_mode() {
    for b in EVERY_BACKEND {
        let (code, v) = read_config("mode", "\"bfs\"", b);
        if forced(b) {
            assert_declined(
                b,
                code,
                &v,
                Decline::Generation(r#"unsupported effect: the named TLC register "config""#),
            );
        } else {
            Answer::new(0, (1, 2, 1)).assert(b, code, &v);
        }
    }
}

/// TLC (2026.11.28): the predicate's Assert on the initial state, exit 75, before the
/// invariant that fails to evaluate there; no counterexample
const BEFORE_INIT_INV: &str = "---- MODULE BeforeInitInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == 1 \\div x = 0
Seen == x = 0 /\\ Assert(FALSE, \"possible-before-invariant\")
====
";

/// TLC (2026.11.28): `install` is where TLC is installed, never "", so Seen is never
/// witnessed and TLC exits 10
const INSTALL: &str = "---- MODULE Install ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = x
Seen == x = 0 /\\ TLCGet(\"config\").install = \"\"
====
";

#[test]
fn an_initial_state_error_does_not_hide_the_possible_failure_before_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in EVERY_BACKEND {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE Seen\n";
        let (code, v) = check(dir.path(), "BeforeInitInv", BEFORE_INIT_INV, cfg, b);
        if forced(b) {
            assert_witness_declined(b, code, &v, &[]);
        } else {
            assert_witness_error_in_init(b, code, &v, &assert_message("possible-before-invariant"));
        }
    }
}

#[test]
fn a_config_field_warpspec_does_not_know_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in EVERY_BACKEND {
        let cfg = "INIT Init\nNEXT Next\n_POSSIBLE Seen\n";
        let (code, v) = check(dir.path(), "Install", INSTALL, cfg, b);
        if forced(b) {
            assert_witness_declined(b, code, &v, &[]);
            continue;
        }
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(
            message.contains(
                "TLCGet(\"config\").install: TLC reports the directory its own installation runs from, which warpspec does not know"
            ),
            "{b}: {v}"
        );
    }
}

/// TLC (2026.11.28): `-workers 2 -simulate num=1` walks one behavior on each worker and
/// reports 2 traces, so Init is x = 2 and fails Inv, exit 12; `warpspec check` walking 2
/// behaviors on 2 threads is that run. A compiled walk asked for by name leaves a TLCGet to
/// the interpreter
const SIM_WORKERS: &str = "---- MODULE SimWorkers ----
EXTENDS TLC
VARIABLE x
Init == x = TLCGet(\"config\").traces
Next == UNCHANGED x
Inv == x = 1
====
";

/// Why a compiled walk asked for by name leaves TLC's runtime and its `-seed` draws alone
const WALK_LEFT_TO_INTERPRETER: &str =
    "this walk requires the interpreter for TLC runtime operations, properties or seeded draws";

#[test]
fn a_simulation_reports_its_traces_times_the_workers() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "SimWorkers",
        SIM_WORKERS,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in EVERY_BACKEND {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "2",
            "--simulate",
            "--num-traces",
            "2",
            "--depth",
            "1",
            "--seed",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if forced(b) {
            assert_unsupported(out.status.code(), &v, WALK_LEFT_TO_INTERPRETER, &[]);
            continue;
        }
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 2, "{b}: {v}");
    }
}

/// TLC (2026.11.28): `-postCondition` option modules and their transitive dependencies stay
/// in their own scope: model CFG constants do not override option-only definitions or bind
/// option-only CONSTANT declarations, and option-only definitions are invisible to the model
/// CFG (while shared EXTENDS modules still share CFG constants)
#[test]
fn postcondition_option_scope_boundaries_match_tlc() {
    let run_tlc = crate::support::tlc;

    // NestedScope: model sets CONSTANT Shared = TRUE; Addon extends Support (Shared == FALSE);
    // TLC exits 10 (Post is false)
    let nested = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        nested.path().join("Support.tla"),
        "---- MODULE Support ----\nShared == FALSE\n====\n",
    )
    .unwrap();
    std::fs::write(
        nested.path().join("Addon.tla"),
        "---- MODULE Addon ----\nEXTENDS Support\nPost == Shared\n====\n",
    )
    .unwrap();
    std::fs::write(
        nested.path().join("NestedScope.tla"),
        "---- MODULE NestedScope ----\nCONSTANT Shared\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        nested.path().join("NestedScope.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Shared = TRUE\n",
    )
    .unwrap();

    // CfgScope: model CFG names INVARIANT Hidden defined only in Addon; TLC exits 151
    let cfg_scope = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        cfg_scope.path().join("Addon.tla"),
        "---- MODULE Addon ----\nHidden == TRUE\nPost == TRUE\n====\n",
    )
    .unwrap();
    std::fs::write(
        cfg_scope.path().join("CfgScope.tla"),
        "---- MODULE CfgScope ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        cfg_scope.path().join("CfgScope.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Hidden\n",
    )
    .unwrap();

    // PostOutsideConstant: CFG assigns Foo = TRUE, only Addon declares CONSTANT Foo;
    // TLC exits 10 (evaluating P fails)
    let outside = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        outside.path().join("Addon.tla"),
        "---- MODULE Addon ----\nCONSTANT Foo\nP == Foo\n====\n",
    )
    .unwrap();
    std::fs::write(
        outside.path().join("PostOutsideConstant.tla"),
        "---- MODULE PostOutsideConstant ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        outside.path().join("PostOutsideConstant.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Foo = TRUE\n",
    )
    .unwrap();

    // SharedDep: both model and Addon extend Common (CONSTANT Shared = TRUE); TLC exits 0
    let shared = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        shared.path().join("Common.tla"),
        "---- MODULE Common ----\nCONSTANT Shared\n====\n",
    )
    .unwrap();
    std::fs::write(
        shared.path().join("Addon.tla"),
        "---- MODULE Addon ----\nEXTENDS Common\nPost == Shared\n====\n",
    )
    .unwrap();
    std::fs::write(
        shared.path().join("SharedDep.tla"),
        "---- MODULE SharedDep ----\nEXTENDS Common\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(
        shared.path().join("SharedDep.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT Shared = TRUE\n",
    )
    .unwrap();

    for b in BACKENDS {
        let (code, text) = run_tlc(
            nested.path(),
            b,
            &["-postCondition", "Addon!Post", "NestedScope"],
        );
        assert_eq!(code, Some(10), "{b} NestedScope: {text}");
        assert!(
            text.contains("Postcondition Post") && text.contains("of module Addon is false."),
            "{b} NestedScope: {text}"
        );

        let (code, text) = run_tlc(
            cfg_scope.path(),
            b,
            &["-postCondition", "Addon!Post", "CfgScope"],
        );
        assert_eq!(code, Some(151), "{b} CfgScope: {text}");
        assert!(
            text.contains("The invariant Hidden specified in the configuration file\nis not defined in the specification."),
            "{b} CfgScope: {text}"
        );

        let (code, text) = run_tlc(
            outside.path(),
            b,
            &["-postCondition", "Addon!P", "PostOutsideConstant"],
        );
        assert_eq!(code, Some(10), "{b} PostOutsideConstant: {text}");
        assert!(
            text.contains("Evaluating postcondition P")
                && text.contains("of module Addon failed.")
                && text.contains(
                    "In evaluation, the identifier Foo is either undefined or not an operator."
                ),
            "{b} PostOutsideConstant: {text}"
        );

        let (code, text) = run_tlc(
            shared.path(),
            b,
            &["-postCondition", "Addon!Post", "SharedDep"],
        );
        assert_eq!(code, Some(0), "{b} SharedDep: {text}");
        assert!(
            text.contains("Model checking completed. No error has been found."),
            "{b} SharedDep: {text}"
        );
    }
}

/// TLC (2026.12.04): `-dfid` never checks a postcondition, so a false cfg POSTCONDITION and a
/// `-postCondition` naming a false operator of another module both finish clean, exit 0 with
/// 2 states generated and 1 distinct, as does one naming an operator that module lacks;
/// TLC still parses the module, so one it cannot find fails, exit 150
#[test]
fn a_depth_first_search_checks_no_postcondition() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    crate::support::write_module(
        d,
        "DfidCfgPost",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nPost == FALSE",
    );
    std::fs::write(
        d.join("DfidCfgPost.cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .unwrap();
    crate::support::write_module(
        d,
        "DfidExternalPost",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
    );
    std::fs::write(d.join("DfidExternalPost.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    crate::support::write_module(d, "Ops", "Post == FALSE");
    for b in BACKENDS {
        for args in [
            &["-dfid", "3", "DfidCfgPost"][..],
            &[
                "-dfid",
                "3",
                "-postCondition",
                "Ops!Post",
                "DfidExternalPost",
            ],
            &[
                "-dfid",
                "3",
                "-postCondition",
                "Ops!Missing",
                "DfidExternalPost",
            ],
        ] {
            let (code, text) = crate::support::tlc(d, b, args);
            assert_eq!(code, Some(0), "{b} {args:?}: {text}");
            assert!(
                text.contains("Model checking completed. No error has been found.")
                    && text.contains("2 states generated, 1 distinct states found.")
                    && !text.contains("Postcondition"),
                "{b} {args:?}: {text}"
            );
        }
        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-dfid",
                "3",
                "-postCondition",
                "Nope!Missing",
                "DfidExternalPost",
            ],
        );
        assert_eq!(code, Some(150), "{b}: {text}");
        assert!(
            text.contains("cannot find source file for module Nope")
                && !text.contains("Model checking completed."),
            "{b}: {text}"
        );
    }
}

/// TLC (2026.11.28): external `-postCondition` module startup prints run before the root
/// module's startup prints (both in BFS and under `-dfid`, even when the named operator is
/// missing under `-dfid`)
#[test]
fn external_postcondition_startup_order_and_dfid_effects() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    crate::support::write_module(
        d,
        "MainPrint",
        "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nStartup == PrintT(\"main startup\")",
    );
    std::fs::write(d.join("MainPrint.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    crate::support::write_module(
        d,
        "ExternalPrint",
        "EXTENDS TLC\nFirst == PrintT(\"external startup\")",
    );
    for b in BACKENDS {
        let bfs_log = d.join(format!("bfs-{b}.log"));
        let _ = std::fs::remove_file(&bfs_log);
        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-postCondition",
                "ExternalPrint!First",
                "-userFile",
                arg(&bfs_log),
                "MainPrint",
            ],
        );
        assert_eq!(code, Some(0), "{b} BFS: {text}");
        let lines: Vec<String> = std::fs::read_to_string(&bfs_log)
            .expect("bfs log")
            .lines()
            .map(String::from)
            .collect();
        assert_eq!(
            lines,
            [
                "\"external startup\"",
                "\"main startup\"",
                "\"external startup\""
            ],
            "{b} BFS user.log"
        );

        let dfid_log = d.join(format!("dfid-{b}.log"));
        let _ = std::fs::remove_file(&dfid_log);
        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-dfid",
                "4",
                "-postCondition",
                "ExternalPrint!Missing",
                "-userFile",
                arg(&dfid_log),
                "MainPrint",
            ],
        );
        assert_eq!(code, Some(0), "{b} DFID: {text}");
        let lines: Vec<String> = std::fs::read_to_string(&dfid_log)
            .expect("dfid log")
            .lines()
            .map(String::from)
            .collect();
        assert_eq!(
            lines,
            ["\"external startup\"", "\"main startup\""],
            "{b} DFID user.log"
        );
    }
}

/// TLC (2026.11.28): rejecting a constant `_POSSIBLE` preserves earlier startup prints in
/// `-userFile` and exits 151
#[test]
fn constant_possible_refusal_preserves_startup_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    crate::support::write_module(
        d,
        "PossibleConstantEffect",
        "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nWitness == Print(\"constant possible\", TRUE)",
    );
    std::fs::write(
        d.join("PossibleConstantEffect.cfg"),
        "INIT Init\nNEXT Next\n_POSSIBLE Witness\n",
    )
    .unwrap();
    for b in BACKENDS {
        let log = d.join(format!("poss-{b}.log"));
        let _ = std::fs::remove_file(&log);
        let (code, text) =
            crate::support::tlc(d, b, &["-userFile", arg(&log), "PossibleConstantEffect"]);
        assert_eq!(code, Some(151), "{b}: {text}");
        assert!(
            text.contains("The possible Witness cannot be a constant."),
            "{b}: {text}"
        );
        let content = std::fs::read_to_string(&log).expect("user.log");
        assert!(
            content.contains("\"constant possible\"  TRUE"),
            "{b} user.log: {content:?}"
        );
    }
}

/// TLC (2026.11.28): `-dfid` classifies a CONSTRAINT `Assert(FALSE, ...)` as an unexpected
/// exception (exit 255) with trace `x = 0, 1` and 1 distinct state, not a Next exit 14. A
/// compiled search asked for by name has no ordered step for it and gives no answer
#[test]
fn dfid_constraint_fault_exits_255_and_names_constraint() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    crate::support::write_module(
        d,
        "DfidError",
        "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nKeep == IF x = 1 THEN Assert(FALSE, \"constraint fault\") ELSE TRUE",
    );
    std::fs::write(
        d.join("DfidError.cfg"),
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
    )
    .unwrap();
    for b in EVERY_BACKEND {
        let (code, text) = crate::support::tlc(d, b, &["-dfid", "4", "DfidError"]);
        if forced(b) {
            assert_eq!(code, Some(1), "{b}: {text}");
            assert!(
                text.contains("incomplete depth-first action vector"),
                "{b}: {text}"
            );
            for answer in ["TLC threw", "constraint fault", "State 1:", "states found"] {
                assert!(!text.contains(answer), "{b} {answer}: {text}");
            }
            let (spec, conf) = (d.join("DfidError.tla"), d.join("DfidError.cfg"));
            let (code, v) = crate::support::check(&spec, &conf, b, &["--dfid".into(), "4".into()]);
            // the runner names itself
            let runner = if b == "rustc" { "rustc" } else { "JIT" };
            let stop = format!("the {runner} runner stopped: incomplete depth-first action vector");
            assert_unsupported(code, &v, &stop, &[]);
            assert_eq!(v["error"]["kind"], "runner", "{b}: {v}");
            continue;
        }
        assert_eq!(code, Some(255), "{b}: {text}");
        // the source range is the CONSTRAINT's
        for part in [
            "TLC threw an unexpected exception.",
            "The error occurred when TLC was computing the set of next states.",
            "\"constraint fault\"",
            "State 1:\nx = 0\n\nState 2:\nx = 1\n\n",
            "0. Line 6, column 9 to line 6, column 65 in DfidError",
            "3 states generated, 1 distinct states found.",
        ] {
            assert!(text.contains(part), "{b} {part}: {text}");
        }
    }
}

/// TLC (2026.11.28): a constant cfg `POSTCONDITION` (`Post == FALSE` or `Post == Print(...,
/// FALSE)`) is rejected by `getPostConditionSpec()` before `-dumpTrace` or `-postCondition`
/// run: after a BFS violation it leaves `trace.json` absent and keeps exit 12 without printing
/// `Postcondition ... is false`; after a clean BFS run it exits 255; under `-simulate` it
/// exits 151, where a compiled walk asked for by name leaves TLC's `-seed` to the interpreter
#[test]
fn constant_cfg_postcondition_skips_dumps_and_matches_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    crate::support::write_module(
        d,
        "PostLiteral",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nSafe == x = 0\nPost == FALSE",
    );
    std::fs::write(
        d.join("PostLiteral.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Safe\nPOSTCONDITION Post\n",
    )
    .unwrap();
    crate::support::write_module(
        d,
        "PostFalse",
        "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nSafe == x = 0\nPost == Print(\"finalizer\", FALSE)",
    );
    std::fs::write(
        d.join("PostFalse.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Safe\nPOSTCONDITION Post\n",
    )
    .unwrap();
    crate::support::write_module(
        d,
        "PostFalseOk",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nSafe == x \\in 0..1\nPost == FALSE",
    );
    std::fs::write(
        d.join("PostFalseOk.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Safe\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for b in EVERY_BACKEND {
        let dump = d.join(format!("post-lit-{b}.json"));
        let _ = std::fs::remove_file(&dump);
        let (code, text) =
            crate::support::tlc(d, b, &["-dumpTrace", "json", arg(&dump), "PostLiteral"]);
        assert_eq!(code, Some(12), "{b} PostLiteral: {text}");
        assert!(
            text.contains("Invariant Safe is violated.")
                && text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                )
                && !text.contains("Postcondition Post")
                && !text.contains("CounterExample written"),
            "{b} PostLiteral: {text}"
        );
        assert!(
            !dump.exists(),
            "{b} PostLiteral: trace.json should not exist"
        );

        let dump2 = d.join(format!("post-false-{b}.json"));
        let log2 = d.join(format!("post-false-{b}.log"));
        let _ = std::fs::remove_file(&dump2);
        let _ = std::fs::remove_file(&log2);
        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-dumpTrace",
                "json",
                arg(&dump2),
                "-userFile",
                arg(&log2),
                "PostFalse",
            ],
        );
        assert_eq!(code, Some(12), "{b} PostFalse: {text}");
        assert!(
            text.contains("Invariant Safe is violated.")
                && !text.contains("Postcondition Post")
                && !text.contains("CounterExample written"),
            "{b} PostFalse: {text}"
        );
        assert!(
            !dump2.exists(),
            "{b} PostFalse: trace.json should not exist"
        );
        let log_text = std::fs::read_to_string(&log2).expect("post-false user.log");
        assert!(
            log_text.contains("\"finalizer\"  FALSE"),
            "{b} PostFalse user.log: {log_text:?}"
        );

        let (code, text) = crate::support::tlc(d, b, &["PostFalseOk"]);
        assert_eq!(code, Some(255), "{b} PostFalseOk BFS: {text}");
        assert!(
            text.contains("The post condition Post cannot be a constant."),
            "{b} PostFalseOk BFS: {text}"
        );

        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-simulate",
                "num=2",
                "-depth",
                "3",
                "-seed",
                "1",
                "PostFalseOk",
            ],
        );
        if forced(b) {
            assert_eq!(code, Some(1), "{b} PostFalseOk Sim: {text}");
            assert!(
                text.contains(WALK_LEFT_TO_INTERPRETER) && !text.contains("The post condition"),
                "{b} PostFalseOk Sim: {text}"
            );
            continue;
        }
        assert_eq!(code, Some(151), "{b} PostFalseOk Sim: {text}");
        assert!(
            text.contains("The post condition Post cannot be a constant."),
            "{b} PostFalseOk Sim: {text}"
        );
    }
}

/// Searches past `Inv`'s failure at x = 1 under -continue, then stops at a failure of
/// another kind: `Inv` raises on x = 3, a successor `Bound` prunes, or `Halting` deadlocks at
/// x = 2
const CONTINUE_STOP: &str = "---- MODULE ContinueStop ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 4 /\\ x' = x + 1
Bound == x < 3
Inv == IF x = 3 THEN Assert(FALSE, \"pruned\") ELSE x # 1
Halting == x < 2 /\\ x' = x + 1
Post == PrintT(<<\"post\", TLCGet(\"distinct\")>>)
====
";

/// TLC's -continue that stops past a violated invariant runs its POSTCONDITION only as it does
/// without -continue: after a deadlock, never after an error. TLC (2026.11.28): exit 14 with
/// no `<<"post", 3>>` for the pruned invariant's error, exit 11 printing it for the deadlock
#[test]
fn a_continue_stop_runs_postconditions_as_its_failure_allows() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, cfg, code, post) in [
        (
            "PrunedStop",
            "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n",
            14,
            false,
        ),
        (
            "DeadlockStop",
            "INIT Init\nNEXT Halting\nINVARIANT Inv\nPOSTCONDITION Post\n",
            11,
            true,
        ),
    ] {
        let tla = CONTINUE_STOP.replace("ContinueStop", name);
        write_spec(dir.path(), name, &tla, cfg);
        for b in EVERY_BACKEND {
            let (got, text) = tlc(dir.path(), b, &["-continue", name]);
            assert_eq!(got, Some(code), "{b} {name}: {text}");
            assert!(
                text.contains("Invariant Inv is violated."),
                "{b} {name}: {text}"
            );
            assert_eq!(
                text.contains("<<\"post\", 3>>\n"),
                post,
                "{b} {name}: {text}"
            );
        }
    }
}

/// `-maxSetSize` bounds sets constructed during `POSTCONDITION` evaluation as well as during
/// startup and search: under `-maxSetSize 5`, `{s \in SUBSET (1..4) : s /= {}}` (15 elements)
/// exceeds TLC's `ValueVec` bound (`max(10, 5)`), failing the postcondition with exit 10
#[test]
fn postcondition_honors_max_set_size() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE PostMaxSetSize ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Post == TLCGet(\"distinct\") >= 1 /\\ Cardinality({s \\in SUBSET (1..4) : s /= {}}) = 15
====
";
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";
    write_spec(dir.path(), "PostMaxSetSize", tla, cfg);
    for b in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let (code, text) = tlc(dir.path(), b, &["-maxSetSize", "5", "PostMaxSetSize"]);
        assert_eq!(code, Some(10), "{b}: {text}");
        assert!(
            text.contains("Evaluating postcondition Post")
                && text.contains("Attempted to construct a set with too many elements (>5)."),
            "{b}: {text}"
        );
    }
}

/// TLC skips POSTCONDITION evaluation after a VIEW error during Init (exit 75), a false
/// ASSUME (exit 10), and a DFID violation (exit 12)
#[test]
fn init_view_assume_and_dfid_skip_postcondition() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();

    let (init_view_spec, init_view_cfg) = write_spec(
        d,
        "PostInitView",
        "---- MODULE PostInitView ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {1, 0}
Next == UNCHANGED x
Key == 1 \\div x
Post == PrintT(<<\"POST-RAN\", TLCGet(\"distinct\")>>)
====
",
        "INIT Init\nNEXT Next\nVIEW Key\nPOSTCONDITION Post\n",
    );
    let (assume_spec, assume_cfg) = write_spec(
        d,
        "PostAssume",
        "---- MODULE PostAssume ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME FALSE
Init == x = 0
Next == UNCHANGED x
Post == PrintT(<<\"POST-RAN\", TLCGet(\"distinct\")>>)
====
",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    );
    let (dfid_spec, dfid_cfg) = write_spec(
        d,
        "PostDfid",
        "---- MODULE PostDfid ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\\ x' = x + 1
Safe == x < 2
Post == PrintT(<<\"POST-RAN\", TLCGet(\"distinct\")>>)
====
",
        "INIT Init\nNEXT Next\nINVARIANT Safe\nPOSTCONDITION Post\n",
    );

    for b in [AUTO_COLD, "interp", "jit"] {
        let (code, v) = crate::support::check(&init_view_spec, &init_view_cfg, b, &[]);
        assert_eq!(code, Some(75), "{b} PostInitView: {v}");
        assert_eq!(v["result"], "error", "{b} PostInitView: {v}");
        assert_eq!(
            v["error"]["kind"], "view_evaluation",
            "{b} PostInitView: {v}"
        );
        let totals = crate::harness::closing(&v);
        assert_eq!(totals["generated"], 1, "{b} PostInitView: {v}");
        assert_eq!(totals["distinct"], 0, "{b} PostInitView: {v}");
        assert_eq!(v["prints"], serde_json::json!([]), "{b} PostInitView: {v}");
        assert!(v.get("postcondition").is_none(), "{b} PostInitView: {v}");

        let (code, v) = crate::support::check(&assume_spec, &assume_cfg, b, &[]);
        assert_eq!(code, Some(10), "{b} PostAssume: {v}");
        assert_eq!(v["result"], "error", "{b} PostAssume: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{b} PostAssume: {v}");
        assert_eq!(v["prints"], serde_json::json!([]), "{b} PostAssume: {v}");
        assert!(v.get("postcondition").is_none(), "{b} PostAssume: {v}");

        let (code, v) =
            crate::support::check(&dfid_spec, &dfid_cfg, b, &["--dfid".into(), "5".into()]);
        assert_eq!(code, Some(12), "{b} PostDfid: {v}");
        assert_eq!(v["result"], "violation", "{b} PostDfid: {v}");
        assert_eq!(v["violation"]["property"], "Safe", "{b} PostDfid: {v}");
        assert_eq!(v["stats"]["generated"], 4, "{b} PostDfid: {v}");
        assert_eq!(v["stats"]["distinct"], 3, "{b} PostDfid: {v}");
        assert_eq!(v["prints"], serde_json::json!([]), "{b} PostDfid: {v}");
        assert!(v.get("postcondition").is_none(), "{b} PostDfid: {v}");
    }
}
