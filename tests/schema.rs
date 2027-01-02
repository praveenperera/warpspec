//! `warpspec check --json` against its published contract, docs/schema/check-v1.json: real
//! reports of every kind of outcome must validate, so a field added, removed or retyped
//! without the schema changing too fails here
//!
//! The published schema lets objects carry keys it does not list, since adding a field is a
//! compatible change within a version. The tests validate against a closed copy, every
//! object's keys limited to those it lists, so a field the producer adds still needs the
//! schema to describe it

#[path = "support/harness.rs"]
mod harness;

use serde_json::Value;

use harness::{json, repo, run, target, tier0, warpspec};

/// The published schema
fn schema() -> Value {
    let path = repo().join("docs/schema/check-v1.json");
    let text = std::fs::read_to_string(&path).expect("read the schema");
    serde_json::from_str(&text).expect("the schema is JSON")
}

/// Limits every object schema that lists `properties` to those keys
fn close(schema: &mut Value) {
    match schema {
        Value::Object(map) => {
            if map.contains_key("properties") && !map.contains_key("additionalProperties") {
                map.insert("additionalProperties".into(), Value::Bool(false));
            }
            map.values_mut().for_each(close);
        }
        Value::Array(items) => items.iter_mut().for_each(close),
        _ => {}
    }
}

/// The closed schema, compiled
fn validator() -> jsonschema::Validator {
    let mut schema = schema();
    close(&mut schema);
    jsonschema::draft202012::new(&schema).expect("the schema compiles")
}

/// Runs `warpspec check ARGS --json`, checks its exit code and result, and validates the
/// report
fn check(v: &jsonschema::Validator, args: &[&str], exit: i32, result: &str) -> Value {
    validated(
        v,
        args,
        exit,
        result,
        run(&[&["check"], args, &["--json"]].concat()),
    )
}

/// [`check`] with tier 0 on, as a user's check runs
fn check_tier0(
    v: &jsonschema::Validator,
    args: &[&str],
    env: &[(&str, &str)],
    exit: i32,
    result: &str,
) -> Value {
    let out = tier0(&[&["check"], args, &["--json", "--no-cache"]].concat())
        .envs(env.iter().copied())
        .output()
        .expect("run warpspec");
    validated(v, args, exit, result, out)
}

/// The report `out` printed, after its exit code, result and schema are checked
fn validated(
    v: &jsonschema::Validator,
    args: &[&str],
    exit: i32,
    result: &str,
    out: std::process::Output,
) -> Value {
    let report = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {report:#}");
    assert_eq!(report["result"], result, "{args:?}: {report:#}");
    assert_eq!(report["exit_code"], exit, "{args:?}");
    let errors: Vec<String> = v
        .iter_errors(&report)
        .map(|e| format!("{} at {}", e, e.instance_path()))
        .collect();
    assert!(
        errors.is_empty(),
        "{args:?} does not match docs/schema/check-v1.json:\n{}\n{report:#}",
        errors.join("\n")
    );
    report
}

#[test]
fn simulation_reports_and_refusals_match_the_schema() {
    let v = validator();
    // only the interpreter walks a model that prints, so `--gpu` stops on every machine
    let dir = tempfile::tempdir().unwrap();
    let prints = dir.path().join("Prints.tla");
    std::fs::write(
        &prints,
        "---- MODULE Prints ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
         Init == x = 0\nNext == x' = x + 1 /\\ PrintT(x)\n====\n",
    )
    .unwrap();
    std::fs::write(prints.with_extension("cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for mode in ["--simulate", "--generate"] {
        let args = [
            "tests/specs/SimAllPruned.tla",
            mode,
            "--traces",
            "2",
            "--seed",
            "7",
            "--depth",
            "4",
        ];
        let report = check(&v, &args, 12, "violation");
        assert_eq!(report["simulation"]["states_generated"], 2);
        assert_eq!(report["simulation"]["failing_trace"], 0);
        assert_eq!(report["trace"][1]["vars"]["x"], 1);
        assert_eq!(report["trace"][1]["pruned"], true);
        assert!(report["stats"].is_null());
        let forced = [&[prints.to_str().unwrap()], &args[1..], &["--gpu"]].concat();
        let stop = check(&v, &forced, 1, "stopped");
        assert_closed_stop(&stop, 0);
        assert_eq!(stop["error"]["reason"], "unsupported");
        let pass = check(
            &v,
            &[
                "tests/specs/tlc/Counter.tla",
                "tests/specs/tlc/Counter.cfg",
                mode,
                "--traces",
                "2",
                "--depth",
                "1",
                "--seed",
                "7",
            ],
            0,
            "ok",
        );
        assert_eq!(pass["simulation"]["traces_completed"], 2);
        assert_eq!(pass["simulation"]["states_generated"], 3);
    }
}

#[test]
fn continued_reports_match_the_schema() {
    let v = validator();
    let cache = tempfile::tempdir().unwrap();
    let grid_check = |extra: &[&str]| {
        let args = [
            &[
                "tests/specs/ContinueGrid.tla",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--cache-dir",
                cache.path().to_str().unwrap(),
            ][..],
            extra,
        ]
        .concat();
        check(&v, &args, 12, "violation")
    };
    let cold = grid_check(&[]);
    let warm = grid_check(&[]);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["key"], cold["cache"]["key"]);
    let continued = grid_check(&["--continue"]);
    assert_eq!(continued["cache"]["hit"], false, "{continued}");
    assert_ne!(continued["cache"]["key"], warm["cache"]["key"]);
    assert_eq!(harness::counts(&continued), (20, 32, 8));
    let again = grid_check(&["--continue"]);
    assert_eq!(again["cache"]["hit"], true, "{again}");
    assert_eq!(again["violations"], continued["violations"]);
    assert_eq!(grid_check(&[])["cache"]["key"], warm["cache"]["key"]);
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let run = |spec, exit, result| {
            check(
                &v,
                &[spec, "--cpu", "--cpu-backend", backend, "--continue"],
                exit,
                result,
            )
        };
        let grid = run("tests/specs/ContinueGrid.tla", 12, "violation");
        assert_eq!(harness::counts(&grid), (20, 32, 8));
        assert_eq!(grid["violations"].as_array().unwrap().len(), 2);
        assert_eq!(grid["violations"][0]["name"], "NotXTwo");
        assert_eq!(grid["violations"][0]["states"], 4);
        assert_eq!(grid["violations"][1]["name"], "SumBelowSix");
        assert_eq!(grid["violations"][1]["states"], 3);
        let deadlock = run("tests/specs/ContinueDeadlock.tla", 11, "deadlock");
        assert_eq!(
            deadlock["invariants_before_stop"],
            serde_json::json!(["NotTwo"])
        );
        assert_eq!(
            deadlock["failures_before_stop"][0]["trace"][2]["vars"]["x"],
            2
        );
        assert_eq!(deadlock["trace"][1]["vars"]["x"], 11);
    }
}

#[test]
fn every_kind_of_report_matches_the_schema() {
    let v = validator();
    let live = "specs/regress/LiveCounter.tla";
    let inv = "tests/specs/InvariantsInOrder.tla";
    let dead = "tests/specs/ContinueDeadlock.tla";

    let pass = check(
        &v,
        &[live, "specs/regress/LiveCounter.cfg", "--cpu"],
        0,
        "ok",
    );
    assert_eq!(pass["schema_version"], 1);
    assert!(pass["stats"]["distinct"].as_u64().is_some_and(|n| n > 0));

    let violated = check(
        &v,
        &[inv, "tests/specs/InvariantsInOrder.cfg", "--cpu"],
        12,
        "violation",
    );
    assert_eq!(violated["violation"]["property"], "First");
    assert!(violated["trace"].as_array().is_some_and(|t| !t.is_empty()));

    // without the invariant, which TLC meets at x = 2 before the deadlock at x = 11
    let deadlock = check(
        &v,
        &[dead, "tests/specs/ContinueDeadlockOnly.cfg", "--cpu"],
        11,
        "deadlock",
    );
    assert!(deadlock["trace"].is_array());

    let lasso = check(
        &v,
        &[live, "specs/regress/LiveCounterUnfair.cfg", "--cpu"],
        13,
        "violation",
    );
    assert_eq!(lasso["violation"]["kind"], "temporal");
    assert!(lasso["lasso_trace"]["back_to"].is_object());

    let simulated = check(
        &v,
        &[
            live,
            "specs/regress/LiveCounter.cfg",
            "--simulate",
            "--seed",
            "3",
            "--skip-liveness",
            "--cpu",
        ],
        0,
        "ok",
    );
    assert!(
        simulated["simulation"]["traces_completed"]
            .as_u64()
            .is_some()
    );
    let sim_violation = check(
        &v,
        &[
            inv,
            "tests/specs/InvariantsInOrder.cfg",
            "--simulate",
            "--seed",
            "3",
            "--cpu",
        ],
        12,
        "violation",
    );
    assert_eq!(sim_violation["simulation"]["failing_trace"], 0);

    let continued = check(
        &v,
        &[
            dead,
            "tests/specs/ContinueDeadlock.cfg",
            "--cpu",
            "--continue",
        ],
        11,
        "deadlock",
    );
    // TLC's -continue meets NotTwo at x = 2, then stops at the deadlock at x = 11
    assert_eq!(
        continued["invariants_before_stop"],
        serde_json::json!(["NotTwo"])
    );
    assert_eq!(continued["compiled_bfs"]["distinct"], 5);
    assert_eq!(continued["compiled_bfs"]["queue"], 1);

    let dot = target().join("schema-test.dot");
    let diagnosed = check(
        &v,
        &[
            live,
            "--cpu",
            "--coverage",
            "--dump-dot",
            dot.to_str().unwrap(),
        ],
        0,
        "ok",
    );
    assert_eq!(diagnosed["cpu_backend"], "interp");
    assert!(diagnosed["coverage"].is_array(), "{diagnosed}");

    let dfid = check(
        &v,
        &[
            live,
            "specs/regress/LiveCounter.cfg",
            "--dfid",
            "3",
            "--skip-liveness",
        ],
        0,
        "ok",
    );
    assert_eq!(dfid["stats"]["dfid"]["max_depth"], 3);

    let aliased = check(
        &v,
        &[
            "tests/specs/AliasTrace.tla",
            "tests/specs/AliasTraceDerived.cfg",
            "--cpu",
        ],
        12,
        "violation",
    );
    assert_eq!(aliased["alias"]["name"], "Derived");

    let sym = check(
        &v,
        &["specs/regress/SymEdges.tla", "--cpu"],
        13,
        "violation",
    );
    assert_eq!(sym["symmetry_liveness"]["mode"], "unreduced");
    assert_eq!(sym["violation"]["property"], "Prop");

    let post = "tests/specs/tlc/Post.tla";
    let held = check(&v, &[post, "tests/specs/tlc/Post.cfg", "--cpu"], 0, "ok");
    assert_eq!(held["postcondition"]["checked"][0]["outcome"], "true");
    let post_false = check(
        &v,
        &[post, "tests/specs/tlc/PostFalse.cfg", "--cpu"],
        10,
        "violation",
    );
    assert_eq!(post_false["violation"]["kind"], "postcondition");
    assert_eq!(post_false["violation"]["property"], "Miscounted");

    // a _POSSIBLE predicate never witnessed, after the ones that were
    let unwitnessed = check(
        &v,
        &[
            "tests/specs/tlc/Possible.tla",
            "tests/specs/tlc/PossibleState.cfg",
            "--cpu",
        ],
        10,
        "violation",
    );
    assert_eq!(unwitnessed["violation"]["kind"], "possible");
    assert_eq!(unwitnessed["violation"]["property"], "Never");
    let checked = &unwitnessed["postcondition"]["checked"];
    assert_eq!(checked[0]["kind"], "possible");
    assert_eq!(checked[0]["outcome"], "true");
    assert_eq!(checked[1]["outcome"], "false");
    assert_eq!(
        unwitnessed["postcondition"]["printed"][0],
        "[AtOne |-> 1, Never |-> 0]"
    );
    // a v1 report from before `kind` was added still validates, its checks read as
    // POSTCONDITIONs
    let mut earlier = unwitnessed.clone();
    for c in earlier["postcondition"]["checked"]
        .as_array_mut()
        .expect("checked is an array")
    {
        c.as_object_mut().expect("a check").remove("kind");
    }
    let errors: Vec<String> = v.iter_errors(&earlier).map(|e| e.to_string()).collect();
    assert!(errors.is_empty(), "{errors:?}");

    let eval = check(
        &v,
        &[
            "tests/specs/ActionFail.tla",
            "tests/specs/ActionFail.cfg",
            "--cpu",
        ],
        14,
        "error",
    );
    assert_eq!(eval["error"]["kind"], "action_property_assert");
    assert_eq!(eval["error"]["property"], "Prop");
    let assume = check(
        &v,
        &[
            "specs/regress/AssumeNonBool.tla",
            "specs/regress/AssumeNonBool.cfg",
            "--cpu",
        ],
        10,
        "error",
    );
    assert_eq!(assume["error"]["kind"], "assumption");
    // an error computing the initial states, and one evaluating an invariant on an initial
    // state, which TLC raises while it still computes them
    let init = check(
        &v,
        &[
            "specs/regress/InitTailEmpty.tla",
            "specs/regress/InitTailEmpty.cfg",
            "--cpu",
        ],
        75,
        "error",
    );
    assert_eq!(init["error"]["kind"], "init_evaluation");
    let init_inv = check(
        &v,
        &[
            "specs/regress/InitInvariantError.tla",
            "specs/regress/InitInvariantError.cfg",
            "--cpu",
        ],
        75,
        "error",
    );
    assert_eq!(init_inv["error"]["kind"], "evaluation");
    assert_eq!(init_inv["error"]["invariant"], "Inv");

    // TLC's errors computing a state: a false Assert, any other error, and either in a
    // [][A]_v property, which names it
    let errors = "tests/specs/tlc/Errors.tla";
    let tlc_cfg = |c: &str| format!("tests/specs/tlc/{c}");
    let asserted = check(
        &v,
        &[errors, &tlc_cfg("ErrorsNextAssert.cfg"), "--cpu"],
        14,
        "error",
    );
    assert_eq!(asserted["error"]["kind"], "assert");
    let property = check(
        &v,
        &[errors, &tlc_cfg("ErrorsActionDiv.cfg"), "--cpu"],
        255,
        "error",
    );
    assert_eq!(property["error"]["kind"], "action_property_evaluation");
    assert!(property["error"]["property"].is_string(), "{property:#}");
    let init = check(
        &v,
        &[errors, &tlc_cfg("ErrorsInitDiv.cfg"), "--cpu"],
        75,
        "error",
    );
    assert_eq!(init["error"]["kind"], "init_evaluation");
    let skipped = check(
        &v,
        &["specs/regress/GuardErr.tla", "--cpu", "--continue"],
        255,
        "error",
    );
    // TLC's -continue stops at the error, after the successor x = 3 x = 2 generated first,
    // so it finds no deadlock there (4 generated, 4 distinct, 1 left)
    assert_eq!(skipped["error"]["kind"], "next_evaluation");
    assert_eq!(skipped["invariants_before_stop"], serde_json::json!([]));
    assert_eq!(harness::continued_stop(&skipped)["generated"], 4);
    assert_eq!(harness::continued_stop(&skipped)["queue"], 1);

    // TLC's integer errors under --tlc-ints carry fields of their own
    let ints = "tests/specs/tlc_ints";
    let overflow = check(
        &v,
        &[
            &format!("{ints}/Overflow.tla"),
            &format!("{ints}/Add.cfg"),
            "--cpu",
            "--tlc-ints",
        ],
        255,
        "error",
    );
    assert_eq!(overflow["error"]["kind"], "int_overflow");
    assert_eq!(overflow["error"]["computing"], "2147483647+1");
    assert_eq!(overflow["error"]["site"], "next");
    let zero_pow = check(
        &v,
        &[
            &format!("{ints}/Overflow.tla"),
            &format!("{ints}/ZeroPow.cfg"),
            "--cpu",
            "--tlc-ints",
        ],
        255,
        "error",
    );
    assert_eq!(zero_pow["error"]["kind"], "int_error");
    let too_big = check(
        &v,
        &[
            &format!("{ints}/Big.tla"),
            &format!("{ints}/Big.cfg"),
            "--cpu",
            "--tlc-ints",
        ],
        255,
        "error",
    );
    assert_eq!(too_big["error"]["kind"], "number_too_big");
    assert_eq!(too_big["error"]["site"], "spec");

    // what TLC refuses in the cfg's INVARIANTs and PROPERTYs before it computes a state
    let tlc = "tests/specs/tlc";
    let level = check(
        &v,
        &[
            &format!("{tlc}/InvalidInvariant.tla"),
            &format!("{tlc}/InvalidInvariant.cfg"),
            "--cpu",
        ],
        76,
        "error",
    );
    assert_eq!(level["error"]["kind"], "invariant_level");
    assert_eq!(level["error"]["invariant"], "Primed");
    let tautology = check(
        &v,
        &[
            &format!("{tlc}/Tautology.tla"),
            &format!("{tlc}/Tautology.cfg"),
            "--cpu",
        ],
        77,
        "error",
    );
    assert_eq!(tautology["error"]["kind"], "tautology");
    let temporal = check(
        &v,
        &[
            &format!("{tlc}/Tautology.tla"),
            &format!("{tlc}/TautologyFailing.cfg"),
            "--cpu",
        ],
        255,
        "error",
    );
    assert_eq!(temporal["error"]["kind"], "temporal_evaluation");
    assert_eq!(temporal["error"]["property"], "Failing");

    let safe = "tests/specs/WidenCount.tla";
    let built = check(&v, &[safe, "--cpu", "--build-only"], 0, "built");
    assert_eq!(built["cpu_backend"], "jit");
    assert!(built["cache"]["key"].is_string(), "{built}");
    for key in ["stats", "trace", "violation", "error"] {
        assert!(built[key].is_null(), "{key}: {built}");
    }
    let unbuilt = check(
        &v,
        &[safe, "--cpu-backend", "interp", "--build-only"],
        1,
        "stopped",
    );
    assert_closed_stop(&unbuilt, 0);
    assert_eq!(unbuilt["error"]["reason"], "unsupported");

    let widened = check(&v, &["tests/specs/WidenCount.tla", "--cpu"], 0, "ok");
    assert_eq!(harness::counts(&widened), (101, 101, 101));
    assert!(pass["auto_widen"].is_null());
    let overflow = check(
        &v,
        &[
            "tests/specs/WidenCount.tla",
            "--cpu",
            "--int-bits",
            "6",
            "--no-auto-widen",
        ],
        1,
        "stopped",
    );
    assert_eq!(overflow["error"]["kind"], "encoding_overflow");
    assert_eq!(overflow["error"]["cause"]["kind"], "int");
    let sequence = check(
        &v,
        &[
            "tests/specs/PrunedTruncatedWide.tla",
            "--cpu",
            "--seq-words",
            "1",
            "--no-auto-widen",
        ],
        1,
        "stopped",
    );
    assert_eq!(sequence["error"]["cause"]["kind"], "seq_len");
    let fallback = check(&v, &["tests/specs/SeqLimit.tla", "--cpu"], 12, "violation");
    assert_eq!(fallback["violation"]["property"], "Safe");
    assert_eq!(fallback["trace"][1]["vars"]["s"][100], 1023);

    let no_next = check(
        &v,
        &[
            "tests/specs/tlc/NoNextAction.tla",
            "tests/specs/tlc/NoNextAction.cfg",
            "--cpu",
        ],
        75,
        "error",
    );
    assert_eq!(no_next["error"]["kind"], "no_next_action");

    let live_setup_dir = tempfile::tempdir().expect("temp dir");
    let live_setup_tla = live_setup_dir.path().join("LiveSetupSchema.tla");
    let live_setup_cfg = live_setup_dir.path().join("LiveSetupSchema.cfg");
    std::fs::write(
        &live_setup_tla,
        "---- MODULE LiveSetupSchema ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == <>(x = 0 \\/ Assert(FALSE, \"setup\"))\n====\n",
    )
    .expect("write LiveSetupSchema.tla");
    std::fs::write(&live_setup_cfg, "INIT Init\nNEXT Next\nPROPERTY P\n")
        .expect("write LiveSetupSchema.cfg");
    let live_setup = check(
        &v,
        &[
            live_setup_tla.to_str().expect("utf-8"),
            live_setup_cfg.to_str().expect("utf-8"),
            "--cpu",
        ],
        255,
        "error",
    );
    assert_eq!(live_setup["error"]["kind"], "temporal_evaluation");
    assert_eq!(live_setup["error"]["property"], "P");

    let no_cfg = check(&v, &["missing/Nope.tla"], 151, "stopped");
    assert_eq!(no_cfg["error"]["kind"], "config");
    let usage = check(&v, &["--no-such-flag"], 1, "stopped");
    assert_eq!(usage["error"]["kind"], "usage");
}

/// Asserts that `report`, a stop at a runtime effect or a check the interpreter declined
/// once it ran, carries no answer: no totals, violation, simulation, postcondition or tier-0
/// check, and of its prints only the `startup` ones TLC prints before any verdict. Only a
/// compiled search that met its own encoding limit reports what it did on the way, the path
/// and prints up to the stop, beside the partial `compiled_bfs` and `invariants_before_stop`
/// any compiled stop may give, which the schema describes apart
fn assert_closed_stop(report: &Value, startup: usize) {
    assert_eq!(report["result"], "stopped", "{report:#}");
    assert_eq!(report["exit_code"], 1, "{report:#}");
    for field in [
        "stats",
        "stopped_bfs",
        "checkpoint",
        "violation",
        "violations",
        "lasso_trace",
        "simulation",
        "postcondition",
    ] {
        assert!(report[field].is_null(), "{field}: {report:#}");
    }
    assert_ne!(report["tier0"]["outcome"], "checked", "{report:#}");
    if report["error"]["kind"] != "encoding_overflow" {
        assert!(report["trace"].is_null(), "{report:#}");
        let prints = report["prints"].as_array().map(Vec::len);
        assert_eq!(prints, Some(startup), "{report:#}");
    }
}

#[test]
fn a_postcondition_refusal_drops_the_completed_search_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Saved.tla");
    let cfg = spec.with_extension("cfg");
    let checkpoint = dir.path().join("ck");
    std::fs::write(
        &spec,
        r#"---- MODULE Saved ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Post == TLCGet("config").seed >= 0
====
"#,
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let report = check(
        &validator(),
        &[
            spec.to_str().unwrap(),
            cfg.to_str().unwrap(),
            "--checkpoint",
            checkpoint.to_str().unwrap(),
            "--checkpoint-interval",
            "0",
        ],
        1,
        "stopped",
    );
    assert_eq!(report["error"]["reason"], "unsupported", "{report:#}");
    assert!(report["runner"].is_null(), "{report:#}");
    assert!(report["checkpoint"].is_null(), "{report:#}");
    assert!(checkpoint.read_dir().unwrap().next().is_some());
}

/// A draw during the search makes the interpreter decline the run before it returns any output
#[test]
fn a_refused_interpreter_check_leaves_a_closed_stop() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Redraw.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r#"---- MODULE Redraw ----
EXTENDS Naturals, TLC
VARIABLE x
Pick == RandomElement(1..5)
Init == x = 0
Next == x < RandomElement(3..5) /\ PrintT(<<"step", x>>) /\ x' = x + 1
Inv == x < 2
Alias == [x |-> x, pick |-> Pick]
Post == PrintT(<<"POST", Pick>>)
====
"#,
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Alias\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let base = [
        spec.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        "interp",
    ];
    for extra in [&[][..], &["--simulate", "--num-traces", "3", "--seed", "1"]] {
        let args = [&base[..], extra].concat();
        let report = check_tier0(&v, &args, &[], 1, "stopped");
        // TLC folds constant-level `Post == PrintT(<<"POST", Pick>>)` at startup, so a
        // post-startup refusal keeps that single startup print and discards all search prints
        assert_closed_stop(&report, 1);
        let prints = report["prints"].as_array().unwrap();
        assert!(
            prints[0].as_str().unwrap().starts_with("<<\"POST\", "),
            "expected startup print only: {report:#}"
        );
        assert_eq!(report["error"]["kind"], "runner", "{report:#}");
        assert_eq!(report["error"]["reason"], "unsupported", "{report:#}");
        assert!(report["compiled_bfs"].is_null(), "{report:#}");
    }
}

/// Writes a module `name` with `body` and `cfg` beside each other in `dir`
fn write_model(dir: &std::path::Path, name: &str, body: &str, cfg: &str) -> [String; 2] {
    let spec = dir.join(format!("{name}.tla"));
    std::fs::write(&spec, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    [spec.clone(), spec.with_extension("cfg")].map(|path| path.to_str().unwrap().to_owned())
}

#[test]
fn cold_and_cached_traps_retain_the_placed_state_on_both_paths() {
    use warpspec_abi::TrapReason;
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let make = |name, body| write_model(dir.path(), name, body, cfg);
    let order = make(
        "Ordered",
        r"EXTENDS Integers
VARIABLES n, x, y
S(m) == SUBSET {1, m}
Init == n \in {2, 3} /\ y = 0 /\ x = {}
Next == y = 0 /\ y' = 1 /\ n' = n /\ x' \in (IF n = 2 THEN S(n) \cup S(n) ELSE S(n))",
    );
    let builtin = make(
        "Builtin",
        r"EXTENDS SequencesExt, Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ Contains(<<x>>, x) /\ x' = 1",
    );
    let depth = make(
        "Depth",
        r"EXTENDS Integers
VARIABLE x
RECURSIVE Down(_)
Down(n) == IF n = 0 \/ n = -40 THEN 0 ELSE Down(n - 1)
Init == x = 0
Next == x < 3 /\ x' = x + 1 + Down(x - 2)",
    );
    let interval = write_model(
        dir.path(),
        "Interval",
        r"EXTENDS Integers, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == x < 14 /\ x' = x + 1 /\ y' = (y * 7) % 100003
Inv == x < 10 \/ Cardinality(1 .. y) >= 0",
        &format!("{cfg}INVARIANT Inv\n"),
    );
    let mixed = [
        "specs/regress/EnumExceptKinds.tla".into(),
        "specs/regress/EnumExceptKinds.cfg".into(),
    ];
    let cache = dir.path().join("cache");
    for ([spec, cfg], trap, stage, bits, actions, counts) in [
        (order, TrapReason::SetOrder, "next", 5, 1, (10, 14, 2)),
        (
            builtin,
            TrapReason::UnsupportedBuiltin,
            "next",
            1,
            1,
            (2, 2, 2),
        ),
        (depth, TrapReason::RecursionDepth, "next", 2, 1, (4, 4, 4)),
        (
            interval,
            TrapReason::IntervalRoom,
            "invariant",
            21,
            1,
            (15, 15, 15),
        ),
        (mixed, TrapReason::MixedKinds, "invariant", 34, 2, (3, 7, 2)),
    ] {
        let run = |backend, exit, result| {
            let args = [
                spec.as_str(),
                &cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--cache-dir",
                cache.to_str().unwrap(),
            ];
            let out = warpspec(&[&["check"][..], &args, &["--json"]].concat())
                .output()
                .unwrap();
            validated(&v, &args, exit, result, out)
        };
        let forced = run("jit", 1, "stopped");
        assert_closed_stop(&forced, 0);
        assert_eq!(forced["cpu_backend"], "jit");
        assert!(forced["model"].is_string());
        let compiled = &forced["compile"];
        assert_eq!(compiled["outcome"], "trapped", "{forced:#}");
        assert_eq!(compiled["reason"], trap.as_wire());
        assert_eq!(compiled["stage"], stage);
        assert_eq!(compiled["state"]["words"], 1);
        assert_eq!(compiled["state"]["bits"], bits);
        assert_eq!(compiled["state"]["actions"], actions);
        let auto = run("auto", 0, "ok");
        assert_eq!(auto["cpu_backend"], "interp");
        assert_eq!(auto["tier0"]["fallback_trap"], trap.as_wire());
        assert_eq!(&auto["compile"], compiled);
        assert!(auto["model"].is_null());
        assert_eq!(harness::counts(&auto), counts);
        if trap.is_encoding_limit() {
            let walk = |backend, code, result| {
                check(
                    &v,
                    &[
                        &spec,
                        &cfg,
                        "--cpu",
                        "--cpu-backend",
                        backend,
                        "--simulate",
                        "--traces",
                        "1",
                        "--seed",
                        "1",
                        "--depth",
                        "16",
                    ],
                    code,
                    result,
                )
            };
            let stopped = walk("jit", 1, "stopped");
            assert_closed_stop(&stopped, 0);
            assert_eq!(&stopped["compile"], compiled);
            let answered = walk("auto", 0, "ok");
            assert_eq!(&answered["compile"], compiled);
            assert_eq!(answered["tier0"]["fallback_trap"], trap.as_wire());
            assert_eq!(answered["simulation"]["traces_completed"], 1);
            assert_eq!(answered["simulation"]["states_generated"], counts.1);
        }
    }
}

#[test]
fn build_only_and_search_name_the_same_compiler_decline() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let [spec, cfg] = write_model(
        dir.path(),
        "WideInt",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 2147483648\nNext == x' = x",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let args = [spec.as_str(), cfg.as_str(), "--cpu", "--cpu-backend", "jit"];
    let search = check(&v, &args, 1, "stopped");
    let built = check(&v, &[&args[..], &["--build-only"]].concat(), 1, "stopped");
    for stopped in [&built, &search] {
        assert_closed_stop(stopped, 0);
        assert_eq!(stopped["error"]["kind"], "generation");
        assert_eq!(
            stopped["compile"],
            serde_json::json!({
                "outcome":"declined", "reason":"integer_width", "stage":null, "state":null
            })
        );
    }
    let auto = check(
        &v,
        &[&spec, &cfg, "--cpu", "--cpu-backend", "auto"],
        0,
        "ok",
    );
    assert_eq!(auto["compile"], built["compile"]);
    assert_eq!(auto["cpu_backend"], "interp");
    assert_eq!(harness::counts(&auto), (1, 2, 1));
}

#[test]
fn compile_limits_and_search_capacity_have_distinct_evidence() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let [spec, cfg] = write_model(
        dir.path(),
        "Count",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 100 /\\ x' = x + 1",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let cache = dir.path().join("cache");
    let run = |extra: &[&str], exit, result| {
        let args = [
            &[
                spec.as_str(),
                &cfg,
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
                "--cache-dir",
                cache.to_str().unwrap(),
            ][..],
            extra,
        ]
        .concat();
        let out = warpspec(&[&["check"][..], &args, &["--json"]].concat())
            .output()
            .unwrap();
        validated(&v, &args, exit, result, out)
    };
    let budget = run(&["--max-temps", "1"], 1, "stopped");
    assert_closed_stop(&budget, 0);
    assert_eq!(budget["compile"]["outcome"], "limit");
    assert_eq!(budget["compile"]["reason"], "budget");
    assert!(budget["compile"]["state"].is_null());
    let cold = run(&[], 0, "ok");
    let warm = run(&[], 0, "ok");
    assert_eq!(harness::counts(&cold), (101, 101, 101));
    assert_eq!(harness::counts(&warm), (101, 101, 101));
    assert_eq!(cold["cache"]["hit"], false);
    assert_eq!(warm["cache"]["hit"], true);
    assert_eq!(cold["compile"], warm["compile"]);
    assert_eq!(
        cold["compile"]["state"],
        serde_json::json!({
            "words":1, "bits":7, "actions":1, "variables":[{"name":"x", "bits":7}]
        })
    );
    let capacity = run(&["--slots", "2"], 1, "stopped");
    assert_closed_stop(&capacity, 0);
    assert_eq!(capacity["compile"]["outcome"], "limit");
    assert_eq!(capacity["compile"]["reason"], "table_full");
    assert_eq!(capacity["compile"]["state"], warm["compile"]["state"]);
}

/// `tier0.fallback_kind` classes each takeover by the interpreter, and no other report has one
#[test]
fn a_takeover_names_its_kind_and_no_other_check_does() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let model = |name, body| write_model(dir.path(), name, body, cfg);
    let encoding = model(
        "Encoding",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 1\n\
         Next == x' = IF x = 1 THEN x + 2147483647 ELSE 1",
    );
    let unsupported = model(
        "Unsupported",
        "EXTENDS Integers\nVARIABLES x, s\nInit == x = 0 /\\ s = {1}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} \
         /\\ (x < 5 \\/ \\E f \\in [s -> s] : f[1] = 1)",
    );
    let unsettled = model(
        "Unsettled",
        "EXTENDS Integers, FiniteSets\nVARIABLES x, s\nInit == x = 0 /\\ s = {}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} \
         /\\ (x < 5 \\/ Cardinality((SUBSET s) \\cup {{9}}) > 1)",
    );
    let simple = model(
        "Simple",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1",
    );
    let dot = dir.path().join("graph.dot");
    let graph = ["--dump-dot", dot.to_str().unwrap()];
    let off = &[("WARPSPEC_TIER0", "off")][..];
    let check = |[spec, cfg]: &[String; 2], backend, extra: &[&str], env, exit, result| {
        let args = [
            &[spec.as_str(), cfg, "--cpu", "--cpu-backend", backend][..],
            extra,
        ]
        .concat();
        check_tier0(&v, &args, env, exit, result)
    };

    let set_size = &["--max-set-size", "33"][..];
    for (model, extra, distinct, kind, trap) in [
        (&encoding, &[][..], 2, "encoding", Some("capacity")),
        (&unsupported, &[], 7, "unsupported", Some("unsupported")),
        (&unsettled, set_size, 7, "unsettled", Some("set_charge")),
        (&simple, &graph, 4, "declined", None),
    ] {
        let report = check(model, "auto", extra, off, 0, "ok");
        assert_eq!(report["cpu_backend"], "interp", "{report:#}");
        assert_eq!(report["stats"]["distinct"], distinct, "{report:#}");
        let tier0 = &report["tier0"];
        assert_eq!(tier0["outcome"], "fallback", "{report:#}");
        assert_eq!(tier0["fallback_kind"], kind, "{report:#}");
        let compile = &report["compile"];
        if let Some(reason) = trap {
            assert_eq!(compile["outcome"], "trapped", "{report:#}");
            assert_eq!(compile["reason"], reason, "{report:#}");
            assert_eq!(compile["stage"], "next", "{report:#}");
            let state = &compile["state"];
            assert!(state["words"].as_u64().unwrap() >= 1);
            assert_eq!(state["actions"], 1, "{report:#}");
            let bits: u64 = state["variables"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v["bits"].as_u64().unwrap())
                .sum();
            assert!(bits > 0);
            assert_eq!(state["bits"], bits);
            assert!(report["model"].is_null());
            let forced = check(model, "jit", extra, off, 1, "stopped");
            assert_closed_stop(&forced, 0);
            assert!(forced["trace"].is_null());
            assert!(forced["tier0"].is_null());
            assert_eq!(&forced["compile"], compile);
        } else {
            assert_eq!(compile["outcome"], "routed");
            assert_eq!(compile["reason"], "graph");
            assert!(compile["state"].is_null());
        }
        let trap = trap.map(Value::from);
        assert_eq!(tier0.get("fallback_trap"), trap.as_ref(), "{report:#}");
        assert!(tier0["reason"].is_string(), "{report:#}");
    }

    let forced = check(&encoding, "jit", &[], &[], 1, "stopped");
    assert_closed_stop(&forced, 0);
    assert_eq!(forced["error"]["kind"], "encoding_overflow", "{forced:#}");
    assert!(forced["compiled_bfs"].is_null(), "{forced:#}");
    assert!(forced["tier0"].is_null(), "{forced:#}");

    for backend in ["jit", "auto"] {
        let compiled = check(&simple, backend, &[], off, 0, "ok");
        assert_eq!(compiled["cpu_backend"], "jit", "{compiled:#}");
        assert_eq!(harness::counts(&compiled), (4, 4, 4));
        assert_eq!(compiled["compile"]["outcome"], "compiled");
        assert_eq!(compiled["compile"]["state"]["words"], 1);
        assert_eq!(compiled["compile"]["state"]["variables"][0]["name"], "x");
        assert!(compiled["tier0"].is_null(), "{compiled:#}");
    }

    let chosen = check(&simple, "interp", &[], &[], 0, "ok");
    assert!(chosen["speculative"].is_null(), "{chosen:#}");
    // a bounded probe with a long head start answers before the compiled search begins
    let bounded = &[
        ("WARPSPEC_TIER0_RACE", "off"),
        ("WARPSPEC_TIER0_MAX_MS", "60000"),
    ][..];
    let raced = check(&simple, "auto", &[], bounded, 0, "ok");
    assert_eq!(raced["speculative"], "tier0", "{raced:#}");
    for report in [chosen, raced] {
        assert_eq!(report["cpu_backend"], "interp", "{report:#}");
        assert_eq!(harness::counts(&report), (4, 4, 4));
        assert_eq!(report["tier0"]["outcome"], "checked", "{report:#}");
        assert!(report["tier0"]["fallback_kind"].is_null(), "{report:#}");
    }
}

/// The interpreter takes this check over and then refuses it, which leaves no answer to class
#[test]
fn a_stop_after_a_takeover_names_no_fallback_kind() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let [spec, cfg] = write_model(
        dir.path(),
        "Redraw",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x < RandomElement(3..5) /\\ x' = x + 1",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let args = [&spec, &cfg, "--cpu", "--cpu-backend", "auto"];
    let report = check_tier0(&v, &args, &[("WARPSPEC_TIER0", "off")], 1, "stopped");
    assert_closed_stop(&report, 0);
    assert_eq!(report["tier0"]["outcome"], "refused", "{report:#}");
    assert!(report["tier0"]["fallback_kind"].is_null(), "{report:#}");
    assert!(report["compiled_bfs"].is_null(), "{report:#}");
}

/// TLC's message stream has no place for how the check ran
#[test]
fn tlc_output_names_no_fallback_kind() {
    let dir = tempfile::tempdir().unwrap();
    let [spec, cfg] = write_model(
        dir.path(),
        "Unsupported",
        "EXTENDS Integers\nVARIABLES x, s\nInit == x = 0 /\\ s = {1}\n\
         Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x} \
         /\\ (x < 5 \\/ \\E f \\in [s -> s] : f[1] = 1)",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let off = ("WARPSPEC_TIER0", "off");
    let checked = check_tier0(
        &validator(),
        &[&spec, &cfg, "--cpu", "--tlc-ints"],
        &[off],
        0,
        "ok",
    );
    assert_eq!(
        checked["tier0"]["fallback_kind"], "unsupported",
        "{checked:#}"
    );
    for tool in [&[][..], &["-tool"]] {
        let out = warpspec(&[&["tlc"], tool, &["-config", &cfg, &spec]].concat())
            .env("WARPSPEC_NO_GPU", "1")
            .env(off.0, off.1)
            .output()
            .expect("run warpspec tlc");
        let shown = harness::stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{shown}");
        assert!(shown.contains("7 distinct states found"), "{shown}");
        for field in ["fallback_kind", "fallback_trap", "tier0"] {
            assert!(!shown.contains(field), "{field}: {shown}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(!stderr.contains(field), "{field}: {stderr}");
        }
    }
}

/// The schema lists every trap a takeover can name
#[test]
fn the_schema_lists_every_fallback_trap() {
    let tier0 = &schema()["properties"]["tier0"]["properties"];
    let traps = warpspec_abi::TrapReason::ALL.map(|trap| trap.as_wire());
    assert_eq!(tier0["fallback_trap"]["enum"], serde_json::json!(traps));
    let schema = schema();
    let reasons = schema["properties"]["compile"]["properties"]["reason"]["enum"]
        .as_array()
        .unwrap();
    for trap in traps {
        assert!(reasons.iter().any(|r| r == trap), "{trap}");
    }
}

/// A continued search stops on a deadlock after a Next error. The postcondition TLC runs there
/// is part of the report, whatever hides the trace
#[test]
fn a_continued_stop_and_its_postcondition_match_the_schema() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Raise.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r#"---- MODULE Raise ----
EXTENDS Naturals, TLC
ASSUME PrintT("startup")
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 10}
        \/ x = 1 /\ x' = 1 \div (x - 1)
        \/ x = 10 /\ x' = 11
Early == x # 10
Shown == [double |-> 2 * x]
Post == PrintT(<<"POST", TLCGet("distinct")>>)
====
"#,
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Early\n").unwrap();
    let base = [
        spec.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--continue",
        "--threads",
        "1",
        "--cpu-backend",
    ];
    for backend in ["interp", "jit"] {
        let args = [&base[..], &[backend]].concat();
        let report = check_tier0(&v, &args, &[], 11, "deadlock");
        assert_eq!(
            report["error_before_stop"]["kind"], "next_evaluation",
            "{report:#}"
        );
        assert_eq!(
            report["invariants_before_stop"],
            serde_json::json!(["Early"]),
            "{report:#}"
        );
        assert_eq!(
            report["trace"].as_array().map(Vec::len),
            Some(2),
            "{report:#}"
        );
        let totals = harness::continued_stop(&report);
        assert_eq!(
            totals,
            &report[if backend == "jit" {
                "compiled_bfs"
            } else {
                "stopped_bfs"
            }]
        );
        assert_eq!(totals["generated"], 3);
        assert_eq!(totals["distinct"], 3);
        assert_eq!(totals["queue"], 1);
        assert_eq!(report["prints"], serde_json::json!(["\"startup\""]));
    }

    std::fs::write(
        &cfg,
        "INIT Init NEXT Next INVARIANT Early ALIAS Shown POSTCONDITION Post",
    )
    .unwrap();
    for backend in ["interp", "jit"] {
        for extra in [
            &[][..],
            &["--trace-limit", "1"],
            &["--no-trace", "--trace-limit", "1"],
        ] {
            let args = [&base[..], &[backend], extra].concat();
            let report = check_tier0(&v, &args, &[], 11, "deadlock");
            assert_eq!(
                report["postcondition"]["printed"],
                serde_json::json!([r#"<<"POST", 3>>"#]),
                "{report:#}"
            );
            assert_eq!(
                report["postcondition"]["checked"][0]["outcome"], "true",
                "{report:#}"
            );
            assert_eq!(
                report["prints"],
                serde_json::json!(["\"startup\"", r#"<<"POST", 3>>"#]),
                "{report:#}"
            );
            let rows = report["trace"].as_array();
            let doubles = rows.map(|t| t.iter().map(|s| &s["vars"]["double"]).collect::<Vec<_>>());
            if extra.is_empty() {
                assert_eq!(doubles, Some(vec![&0.into(), &2.into()]), "{report:#}");
            } else {
                assert_eq!(doubles, None, "{report:#}");
            }
        }
    }
}

#[test]
fn runtime_effect_stops_match_the_schema() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Effects.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r#"---- MODULE Effects ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 6
Exit == Next /\ TLCSet("exit", TRUE)
Early == x # 1
Quit == x # 2 \/ TLCSet("exit", TRUE)
Late == x # 4
====
"#,
    )
    .unwrap();
    let stopped = |config: &str, flags: &[&str], backend: Option<&str>| {
        std::fs::write(&cfg, config).unwrap();
        let mut args = vec![
            spec.to_str().unwrap(),
            cfg.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "1",
        ];
        args.extend_from_slice(flags);
        let report = check(&v, &args, 1, "stopped");
        // the forced compiler declines before it can publish a search or ordered failures
        assert_closed_stop(&report, 0);
        assert_eq!(report["error"]["reason"], "unsupported", "{report}");
        assert_eq!(report["cpu_backend"], serde_json::json!(backend));
        let kind = if backend.is_some() {
            "runner"
        } else {
            "generation"
        };
        assert_eq!(report["error"]["kind"], kind);
        assert!(report["compiled_bfs"].is_null());
        assert!(report.get("invariants_before_stop").is_none());
    };

    let continued = "INIT Init\nNEXT Next\nINVARIANT Early Quit Late\n";
    for flags in [
        &["--continue"][..],
        &["--continue", "--no-trace"],
        &["--continue", "--trace-limit", "1"],
    ] {
        stopped(continued, flags, None);
    }
    stopped("INIT Init\nNEXT Exit\n", &[], None);
    stopped("INIT Init\nNEXT Next\nINVARIANT Quit\n", &[], Some("jit"));
}

#[test]
fn the_schema_requires_what_every_report_carries() {
    let v = validator();
    // a report with a field the schema does not know fails it, so a new field needs the
    // schema too
    let out = run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        "--cpu",
        "--json",
    ]);
    let mut report = json(&out);
    assert!(v.is_valid(&report));
    report["surprise"] = Value::Bool(true);
    assert!(
        !v.is_valid(&report),
        "an unknown field passed the closed schema"
    );
    // the published one lets a reader of v1 take a report with a field added later
    let published = jsonschema::draft202012::new(&schema()).expect("the schema compiles");
    assert!(
        published.is_valid(&report),
        "the published schema refused an added field"
    );
    report
        .as_object_mut()
        .expect("an object")
        .remove("surprise");
    report.as_object_mut().expect("an object").remove("timings");
    assert!(
        !v.is_valid(&report),
        "a report without timings passed the schema"
    );
}

/// The schema itself refuses a part of an answer on a stopped report, so a reader of
/// `result: stopped` can rely on it, and takes each thing a stop may still carry
#[test]
fn the_schema_refuses_an_answer_on_a_stopped_report() {
    let published = jsonschema::draft202012::new(&schema()).expect("the schema compiles");
    let dir = tempfile::tempdir().unwrap();
    let [spec, cfg] = write_model(
        dir.path(),
        "Overflow",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 5\n\
         Next == x' = IF x = 5 THEN 1 ELSE 5\n\
         Inv == (IF x = 5 THEN x + 2147483647 ELSE 1) > 0",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let model = [spec.as_str(), &cfg, "--cpu", "--cpu-backend"];
    let v = validator();
    let passed = check(&v, &[&model[..], &["interp"]].concat(), 0, "ok");
    let overflow = check(&v, &[&model[..], &["jit"]].concat(), 1, "stopped");
    let refused = check(&v, &["missing/Nope.tla"], 151, "stopped");
    let with = |report: &Value, field: &str, value: Value| {
        let mut report = report.clone();
        report[field] = value;
        report
    };
    let totals = serde_json::json!({
        "generated":1, "distinct":1, "depth":1, "queue":0, "init":1
    });
    for stopped in [&overflow, &refused] {
        for (field, answer) in [
            ("stats", passed["stats"].clone()),
            ("stopped_bfs", totals.clone()),
            ("violations", serde_json::json!([])),
            ("lasso_trace", serde_json::json!({"stem":[], "cycle":[]})),
            ("speculative", "tier0".into()),
            (
                "tier0",
                serde_json::json!({"outcome":"checked", "seconds":0}),
            ),
            ("error", Value::Null),
        ] {
            let report = with(stopped, field, answer);
            assert!(!published.is_valid(&report), "{field}: {report:#}");
        }
        for (field, allowed) in [
            ("compiled_bfs", totals.clone()),
            ("invariants_before_stop", serde_json::json!(["Inv"])),
            ("prints", serde_json::json!(["\"start\""])),
            (
                "tier0",
                serde_json::json!({"outcome":"promoted", "seconds":0}),
            ),
        ] {
            let report = with(stopped, field, allowed);
            assert!(published.is_valid(&report), "{field}: {report:#}");
        }
    }
    // only an encoding overflow was met on a path
    let path = overflow["trace"].clone();
    assert_eq!(path.as_array().map(Vec::len), Some(1), "{overflow:#}");
    assert!(!published.is_valid(&with(&refused, "trace", path.clone())));
    let mut violated = with(&refused, "trace", path);
    violated["result"] = "violation".into();
    assert!(published.is_valid(&violated), "{violated:#}");
}

/// A CONSTRAINT prunes the only initial state, whose invariant then leaves the compiled
/// encoding. `auto` hands it to the interpreter, which passes as TLC does, and a forced JIT
/// stops there with the pruned state as its path
#[test]
fn a_pruned_initial_states_overflow_falls_back_or_stops_with_its_state() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let [spec, cfg] = write_model(
        dir.path(),
        "PrunedInit",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 5\n\
         Next == x' = IF x = 5 THEN 1 ELSE 5\n\
         Inv == (IF x = 5 THEN x + 2147483647 ELSE 1) > 0\nSmall == x < 3",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Small\nCHECK_DEADLOCK FALSE\n",
    );
    let run = |backend, exit, result| {
        let args = [spec.as_str(), &cfg, "--cpu", "--cpu-backend", backend];
        check_tier0(&v, &args, &[("WARPSPEC_TIER0", "off")], exit, result)
    };
    let auto = run("auto", 0, "ok");
    assert_eq!(auto["cpu_backend"], "interp", "{auto:#}");
    assert_eq!(harness::counts(&auto), (0, 1, 1));
    assert_eq!(auto["tier0"]["fallback_kind"], "encoding", "{auto:#}");
    assert_eq!(auto["tier0"]["fallback_trap"], "capacity", "{auto:#}");
    assert_eq!(auto["compile"]["stage"], "invariant", "{auto:#}");

    let forced = run("jit", 1, "stopped");
    assert_closed_stop(&forced, 0);
    assert_eq!(forced["error"]["kind"], "encoding_overflow", "{forced:#}");
    assert_eq!(forced["error"]["invariant"], "Inv", "{forced:#}");
    assert_eq!(forced["compile"], auto["compile"]);
    let trace = forced["trace"].as_array().expect("the pruned state");
    assert_eq!(trace.len(), 1, "{forced:#}");
    assert_eq!(trace[0]["vars"], serde_json::json!({"x": 5}));
    assert_eq!(trace[0]["pruned"], true);
    assert_eq!(forced["compiled_bfs"]["generated"], 1, "{forced:#}");
    assert_eq!(forced["compiled_bfs"]["distinct"], 0, "{forced:#}");
}

/// The tier-0 interpreter's reports keep the contract: `cpu_backend` `interp` and the `tier0`
/// object, with its `reason` when the compiled model took over
#[test]
fn interpreter_and_compiled_reports_match_the_schema() {
    let v = validator();
    let inv = "tests/specs/InvariantsInOrder.tla";
    let only = ["--cpu", "--cpu-backend", "interp"];

    let pass = check_tier0(
        &v,
        &[&["skills/warpspec/examples/Lock.tla"][..], &only].concat(),
        &[],
        0,
        "ok",
    );
    assert_eq!(pass["cpu_backend"], "interp", "{pass:#}");
    assert_eq!(harness::counts(&pass).0, 20);

    let violated = check_tier0(
        &v,
        &[&[inv, "tests/specs/InvariantsInOrder.cfg"][..], &only].concat(),
        &[],
        12,
        "violation",
    );
    assert_eq!(violated["cpu_backend"], "interp", "{violated:#}");
    assert!(violated["trace"].as_array().is_some_and(|t| !t.is_empty()));

    let compiled = check(
        &v,
        &[
            "skills/warpspec/examples/Lock.tla",
            "--cpu",
            "--cpu-backend",
            "jit",
        ],
        0,
        "ok",
    );
    assert_eq!(compiled["cpu_backend"], "jit");
    assert_eq!(harness::counts(&compiled), harness::counts(&pass));
}

#[test]
fn liveness_assert_and_spec_evaluation_match_the_schema() {
    let v = validator();
    let dir = tempfile::tempdir().expect("temp dir");

    // a false Assert inside a temporal state predicate on a successor emits `liveness_assert`
    let live_tla = dir.path().join("LiveAssertSchema.tla");
    let live_cfg = dir.path().join("LiveAssertSchema.cfg");
    std::fs::write(
        &live_tla,
        "---- MODULE LiveAssertSchema ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\nLive == <>Assert(x # 1, \"live boom\")\n====\n",
    )
    .expect("write LiveAssertSchema.tla");
    std::fs::write(&live_cfg, "INIT Init\nNEXT Next\nPROPERTY Live\n")
        .expect("write LiveAssertSchema.cfg");
    let live_assert = check(
        &v,
        &[
            live_tla.to_str().expect("utf-8"),
            live_cfg.to_str().expect("utf-8"),
            "--cpu",
        ],
        14,
        "error",
    );
    assert_eq!(live_assert["error"]["kind"], "liveness_assert");
    assert!(live_assert["error"]["atom"].is_string(), "{live_assert:#}");

    let spec_tla = dir.path().join("CyclicSubSchema.tla");
    let spec_cfg = dir.path().join("CyclicSubSchema.cfg");
    std::fs::write(
        &spec_tla,
        "---- MODULE CyclicSubSchema ----\nVARIABLE x, z\nvars == <<x>>\nReDefVars == <<vars, z>>\nInit == x = 0 /\\ z = 0\nNext == x' = x /\\ z' = z\nSpec == Init /\\ [][Next]_vars\n====\n",
    )
    .expect("write CyclicSubSchema.tla");
    std::fs::write(
        &spec_cfg,
        "SPECIFICATION Spec\nCONSTANT vars <- ReDefVars\n",
    )
    .expect("write CyclicSubSchema.cfg");
    let spec_eval = check_tier0(
        &v,
        &[
            spec_tla.to_str().expect("utf-8"),
            spec_cfg.to_str().expect("utf-8"),
            "--cpu",
            "--cpu-backend",
            "interp",
        ],
        &[],
        1,
        "stopped",
    );
    assert_eq!(spec_eval["error"]["reason"], "unsupported");
}

#[test]
fn usage_keeps_the_complete_diagnostic() {
    let args = ["check", "--json", "--not-a-check-option"];
    let out = run(&args);
    let diagnostic = String::from_utf8(out.stderr.clone()).unwrap();
    let report = validated(&validator(), &args, 1, "stopped", out);
    assert_closed_stop(&report, 0);
    assert_eq!(report["error"]["kind"], "usage");
    assert_eq!(report["error"]["message"], diagnostic);
    assert_eq!(report["spec"], Value::Null);
    assert_eq!(report["backend"], Value::Null);
}

fn probe(definitions: &str, config: &str, cpu: &str, exit: i32, result: &str) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Probe.tla");
    std::fs::write(
        &spec,
        format!(
            r#"---- MODULE Probe ----
EXTENDS TLC, Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = (x+1)%3
Inv == x < 2
Bad == PrintT(TLCGet("distinct")) /\ TLCGet("distinct") = 99
Refuse == TLCGet("config").seed >= 0
Broken == TLCGet("distinct") = CHOOSE n \in {{}} : TRUE
ASSUME PrintT("start")
{definitions}
====
"#
        ),
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{config}\n"),
    )
    .unwrap();
    check(
        &validator(),
        &[spec.to_str().unwrap(), "--cpu-backend", cpu],
        exit,
        result,
    )
}

#[test]
fn startup_answers_and_refusals_have_no_search_backend() {
    let settled = probe("ASSUME FALSE", "", "interp", 10, "error");
    assert_eq!(settled["error"]["kind"], "assumption");
    let stopped = probe(
        "F(k) == TLCCache(k + 1, k)\nASSUME F(1) = 2",
        "",
        "jit",
        1,
        "stopped",
    );
    assert_closed_stop(&stopped, 1);
    assert_eq!(stopped["error"]["reason"], "unsupported");
    for r in [settled, stopped] {
        assert_eq!(r["prints"], serde_json::json!(["\"start\""]));
        for key in ["backend", "cpu_backend", "trace", "stats"] {
            assert_eq!(r[key], Value::Null);
        }
    }
}

#[test]
fn first_failure_and_final_checks_are_reported_together() {
    for (name, held) in [("Bad", "false"), ("Broken", "failed"), ("Missing", "")] {
        let r = probe(
            "",
            &format!("INVARIANT Inv\nPOSTCONDITION {name}"),
            "interp",
            12,
            "violation",
        );
        assert_eq!(r["backend"], "cpu");
        assert_eq!(r["cpu_backend"], "interp");
        assert_eq!(r["violation"], serde_json::json!({"property":"Inv"}));
        assert_eq!(r["error"], Value::Null);
        assert!(r["stats"].is_null(), "{r}");
        for key in ["generated", "distinct", "depth"] {
            assert_eq!(r["stopped_bfs"][key], 3);
        }
        assert_eq!(r["stopped_bfs"]["queue"], 0);
        let states: Vec<_> = r["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"]["x"].as_u64().unwrap())
            .collect();
        assert_eq!(states, [0, 1, 2]);
        let post = &r["postcondition"];
        if name == "Missing" {
            assert_eq!(post["checked"], serde_json::json!([]));
            assert_eq!(
                post["error"],
                "The post condition Missing specified in the configuration file\nis not defined in the specification."
            );
        } else {
            assert_eq!(post["checked"][0]["outcome"], held);
            assert_eq!(post["checked"][0]["name"], name);
        }
        if name == "Bad" {
            assert_eq!(r["prints"], serde_json::json!(["\"start\"", "3"]));
            assert_eq!(post["printed"], serde_json::json!(["3"]));
        } else {
            assert_eq!(r["prints"], serde_json::json!(["\"start\""]));
        }
    }
    let stop = probe(
        "",
        "INVARIANT Inv\nPOSTCONDITION Refuse",
        "interp",
        1,
        "stopped",
    );
    assert_eq!(stop["postcondition"]["checked"][0]["outcome"], "refused");
    assert_eq!(stop["prints"], serde_json::json!(["\"start\""]));
    assert_eq!(stop["error"]["reason"], "unsupported");
    for k in [
        "stats",
        "trace",
        "lasso_trace",
        "simulation",
        "violation",
        "tier0",
    ] {
        assert_eq!(stop[k], Value::Null);
    }
}

#[test]
fn final_checks_can_fail_a_completed_search() {
    for name in ["Bad", "Broken", "Missing"] {
        let (code, result) = if name == "Missing" {
            (255, "error")
        } else {
            (10, "violation")
        };
        let r = probe("", &format!("POSTCONDITION {name}"), "interp", code, result);
        assert_eq!(r["stats"]["generated"], 4);
        assert_eq!(r["stats"]["distinct"], 3);
        assert_eq!(r["trace"], Value::Null);
        if name == "Missing" {
            assert_eq!(r["error"]["kind"], "spec_evaluation");
            assert_eq!(r["error"]["message"], r["postcondition"]["error"]);
        } else {
            assert_eq!(
                r["violation"],
                serde_json::json!({"kind":"postcondition","property":name})
            );
        }
    }
}

#[test]
fn computed_set_members_do_not_overflow_the_state_layout() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Overflow.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE Overflow ----
EXTENDS FiniteSets, Naturals, TLC
VARIABLE q,x
ASSUME PrintT("start")
Init == q = <<1,2>> /\ x = 0
Next == q' = q /\ x' = 1
Keep == x = 0
\* the computed member 41 never enters the stored state
Inv == x = 0 \/ Cardinality({x + 40, 1}) = 2
====
"#,
    )
    .unwrap();
    let v = validator();
    for (constraint, distinct) in [("", 2), ("CONSTRAINT Keep", 1)] {
        std::fs::write(
            spec.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{constraint}\n"),
        )
        .unwrap();
        let r = check(
            &v,
            &[spec.to_str().unwrap(), "--cpu-backend", "jit"],
            0,
            "ok",
        );
        assert_eq!(r["prints"], serde_json::json!(["\"start\""]));
        assert_eq!(r["cpu_backend"], "jit");
        assert_eq!(harness::counts(&r), (distinct, distinct + 1, distinct));
        assert!(r["compiled_bfs"].is_null());
        assert!(r["trace"].is_null());
    }
}

#[test]
fn only_a_full_table_keeps_search_prints_on_these_stops() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Prints.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE Prints ----
EXTENDS TLC, Naturals
VARIABLE x
ASSUME PrintT("start")
Init == x = 0
Next == PrintT(x) /\ x' = (x+1)%3
Inv == x < 2
Refuse == TLCGet("config").seed >= 0
====
"#,
    )
    .unwrap();
    let cfg = spec.with_extension("cfg");
    let v = validator();
    let path = spec.to_str().unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    let full = check(
        &v,
        &[path, "--cpu-backend", "interp", "--slots", "2"],
        1,
        "stopped",
    );
    assert_eq!(full["error"]["kind"], "capacity");
    assert_eq!(full["prints"], serde_json::json!(["\"start\"", "0", "1"]));
    std::fs::write(
        cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Refuse\n",
    )
    .unwrap();
    let refused = check(&v, &[path, "--cpu-backend", "interp"], 1, "stopped");
    assert_eq!(refused["prints"], serde_json::json!(["\"start\""]));
    assert_eq!(refused["postcondition"]["checked"][0]["outcome"], "refused");
    for r in [full, refused] {
        assert_eq!(r["cpu_backend"], "interp");
        for key in [
            "stats",
            "violation",
            "trace",
            "lasso_trace",
            "simulation",
            "tier0",
        ] {
            assert_eq!(r[key], Value::Null);
        }
    }
}

/// A last step TLC cannot build again names what stopped it in `trace_rebuild`, whether or not
/// the trace is shown, and one it can build leaves the field out: TLC exits 12 on both, and on
/// the first prints Init's state and then the Assert's error
#[test]
fn a_failed_rebuild_of_the_last_step_is_named() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Rebuild.tla");
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let v = validator();
    for (guard, met) in [("FALSE", Some("assert")), ("TRUE", None)] {
        let text = format!(
            "---- MODULE Rebuild ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
             Next == x = 0 /\\ \\/ x' = 1\n                 \\/ Assert({guard}, \"late\") /\\ x' = 2\n\
             Inv == x = 0\n====\n"
        );
        std::fs::write(&spec, text).unwrap();
        for hidden in [&[][..], &["--no-trace"]] {
            let args = [&[spec.to_str().unwrap(), "--cpu-backend", "interp"], hidden].concat();
            let r = check(&v, &args, 12, "violation");
            assert_eq!(r["violation"]["property"], "Inv", "{r}");
            assert_eq!(
                r.get("trace_rebuild").and_then(Value::as_str),
                met,
                "{hidden:?}: {r}"
            );
            assert_eq!(r["trace"].is_null(), !hidden.is_empty(), "{r}");
        }
    }
}

#[test]
fn compare_both_agreed_and_mismatch_reports_match_the_schema() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let [ok_spec, ok_cfg] = write_model(
        dir.path(),
        "CompareOk",
        "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nInv == x < 4",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let agreed = check_tier0(
        &v,
        &[&ok_spec, &ok_cfg, "--cpu"],
        &[("WARPSPEC_TIER0_POLICY", "compare-both")],
        0,
        "ok",
    );
    assert_eq!(agreed["cpu_backend"], "jit", "{agreed:#}");
    assert_eq!(agreed["tier0"]["policy"], "compare_both", "{agreed:#}");
    assert_eq!(agreed["tier0"]["compare"]["status"], "agreed", "{agreed:#}");

    let [declined_spec, declined_cfg] = write_model(
        dir.path(),
        "CompareMismatch",
        "EXTENDS Naturals, SequencesExt\nVARIABLE x\nInit == x = 0\n\
         Next == x' = IF x < 4 THEN x + 1 ELSE x\nInv == Contains(<<x, x + 1>>, x)",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let mismatch = check_tier0(
        &v,
        &[&declined_spec, &declined_cfg, "--cpu"],
        &[("WARPSPEC_TIER0_POLICY", "compare-both")],
        1,
        "stopped",
    );
    assert_closed_stop(&mismatch, 0);
    assert_eq!(mismatch["tier0"]["policy"], "compare_both", "{mismatch:#}");
    assert_eq!(
        mismatch["tier0"]["compare"]["status"], "mismatch",
        "{mismatch:#}"
    );
    assert_eq!(
        mismatch["tier0"]["compare"]["mismatch"], "compiled_unanswered",
        "{mismatch:#}"
    );
}

/// Under a storage option a report says how the search that gave the answer kept its states and
/// within what: the interpreter's whole states with the memory they took, a compiled search's
/// index, or nothing where startup settled the check. Without an option, and on a stopped
/// report, there is no `storage`
#[test]
fn storage_reports_match_the_schema() {
    let v = validator();
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().join("spill");
    let spill = spill.to_str().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let steps = |effect: &str| {
        format!(
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0{effect}\n\
             Next == x < 3 /\\ x' = x + 1"
        )
    };
    let printing = write_model(dir.path(), "Printing", &steps(" /\\ PrintT(0)"), cfg);
    let silent = write_model(dir.path(), "Silent", &steps(""), cfg);
    let run = |[spec, cfg]: &[String; 2], extra: &[&str], exit, result| {
        let args = [&[spec.as_str(), cfg, "--cpu"], extra].concat();
        check(&v, &args, exit, result)
    };
    let limit = |option: &str, counts: &str, most: u64| serde_json::json!({"option":option, "counts":counts, "most":most});
    let unspilled = |report: &Value| {
        let notes = report["notes"].as_array().expect("notes");
        let wrote_none = |n: &&Value| n.as_str().is_some_and(|n| n.contains("wrote no file"));
        notes.iter().filter(wrote_none).count()
    };

    let compact = ["--compact", "64", "--slots", "8"];
    let states = [
        limit("--compact", "states", 512),
        limit("--slots", "level_states", 8),
    ];
    let bytes = ["--spill", spill, "--spill-ram", "1M", "--frontier", "8"];
    let whole = run(&printing, &compact, 0, "ok");
    assert_eq!(whole["storage"]["keeps"], "whole_states", "{whole:#}");
    assert_eq!(whole["storage"]["limits"], serde_json::json!(states));
    assert_eq!(unspilled(&whole), 0, "{whole:#}");
    if cfg!(target_os = "linux") {
        assert!(whole["storage"]["peak_growth"].is_u64(), "{whole:#}");
    }
    let whole = run(&printing, &bytes, 0, "ok");
    let limits = |most| {
        serde_json::json!([
            limit("--frontier", "level_states", 8),
            limit("--spill-ram", "bytes", most)
        ])
    };
    assert_eq!(whole["storage"]["limits"], limits(64 << 20), "{whole:#}");
    assert_eq!(unspilled(&whole), 1, "{whole:#}");

    let keys = run(&silent, &compact, 0, "ok");
    assert_eq!(
        keys["storage"],
        serde_json::json!({"keeps":"compact", "limits":states, "peak_growth":null}),
        "{keys:#}"
    );
    let keys = run(&silent, &bytes, 0, "ok");
    assert_eq!(keys["storage"]["keeps"], keys["runner"]["index"]["kind"]);
    assert_eq!(keys["storage"]["limits"], limits(1 << 20), "{keys:#}");
    assert_eq!(unspilled(&keys), 0, "{keys:#}");

    assert!(run(&printing, &[], 0, "ok")["storage"].is_null());
    let short = run(&printing, &["--slots", "3"], 1, "stopped");
    assert!(short["storage"].is_null(), "{short:#}");
    let hint = short["error"]["hint"].as_str();
    assert_eq!(hint, Some("--slots allows 3 states. Raise --slots."));
}
