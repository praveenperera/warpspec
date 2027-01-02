//! Spec text that spells a call of a sparse-set helper, or Rust comment, raw string and char
//! syntax, in its strings, function keys, action names and comments: the generated model once
//! defined a helper for each `sp_build_K_L(` or `sp_keep_K(` it found anywhere in its own text,
//! so a string could add a 999,999-slot helper or one the real calls never needed

use serde_json::{Value, json};
use tempfile::tempdir;

use crate::evaluation_order::{Decline as SearchDecline, assert_declined, assert_declined_after};
use crate::gen_error_class::{Answer, Decline, forced};
use crate::harness::{AUTO_COLD, counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

const SPEC: &str = r##"---- MODULE SparseHostile ----
\* sp_build_9_9(x, y) sp_keep_8(z) sp_build_999999_1( */ // r#"x"# "# 'a' '\''
(* sp_build_9_9(x, y) /* sp_keep_8(z) */ sp_build_999999_1( // r#'a'# *)
EXTENDS Naturals, FiniteSets
VARIABLES sent, log
Tags == {"sp_build_9_9(x, y)", "sp_keep_8(z)", "sp_build_999999_1(",
         "*/ // r#\"raw\"# \"#", "'a' '\\''"}
Keys == {"sp_build_9_9(x, y)", "sp_keep_8(z)", "*/ r#\"k\"#"}
Msg == [from : 1..1000, tag : Tags]
TypeOK == /\ sent \subseteq Msg
          /\ Cardinality(sent) <= 3
          /\ log \in [Keys -> 0..3]
Init == /\ sent = {}
        /\ log = [k \in Keys |-> 0]
sp_build_999999_1(t) == /\ Cardinality(sent) < 3
                        /\ sent' = sent \cup {[from |-> 1, tag |-> t]}
                        /\ log' = [log EXCEPT !["sp_build_9_9(x, y)"] = Cardinality(sent')]
sp_keep_8(z) == /\ \E m \in sent : m.tag = z
                /\ sent' = {m \in sent : m.tag # z}
                /\ log' = [log EXCEPT !["sp_keep_8(z)"] = Cardinality(sent')]
sp_build_9_9 == /\ sent # {}
                /\ \E m \in sent : sent' = (sent \ {m}) \cup {[from |-> 2, tag |-> m.tag]}
                /\ log' = [log EXCEPT !["*/ r#\"k\"#"] = Cardinality(sent')]
Next == \/ \E t \in Tags : sp_build_999999_1(t)
        \/ \E z \in Tags : sp_keep_8(z)
        \/ sp_build_9_9
Inv == \A m \in sent : m.tag \in Tags
Moved == ~\E m \in sent : m.tag = "sp_keep_8(z)" /\ m.from = 2
====
"##;

/// The spec checks as TLC 2.19 does: no error, 1,593 distinct of 11,316 generated states, to
/// depth 11, its sets rebuilt by `sp_build` and filtered by `sp_keep`
#[test]
fn sparse_sets_beside_helper_text_check_as_tlc() {
    let dir = tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "SparseHostile",
        SPEC,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{b}: {v}");
        assert_eq!(v["result"], "ok", "{b}: {v}");
        assert_eq!(counts(&v), (1593, 11316, 11), "{b}: {v}");
    }
}

/// A violation's trace prints the hostile strings as values, in TLC 2.19's shortest
/// counterexample: Init, then `sp_build_999999_1("sp_keep_8(z)")`, then `sp_build_9_9`
#[test]
fn helper_text_in_a_sparse_trace_prints_as_tlc() {
    let dir = tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "SparseHostile",
        SPEC,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv Moved\nCHECK_DEADLOCK FALSE\n",
    );
    for b in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(v["result"], "violation", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Moved", "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 3, "{b}: {v}");
        assert_eq!(
            trace[1]["call"], r#"sp_build_999999_1("sp_keep_8(z)")"#,
            "{b}"
        );
        assert_eq!(trace[2]["action"], "sp_build_9_9", "{b}");
        assert_eq!(
            trace[2]["vars"],
            json!({
                "sent": [{"from": 2, "tag": "sp_keep_8(z)"}],
                "log": {"*/ r#\"k\"#": 1, "sp_build_9_9(x, y)": 1, "sp_keep_8(z)": 0},
            }),
            "{b}"
        );
    }
}

#[test]
fn string_functions_use_record_syntax_only_for_names() {
    let tla = r#"---- MODULE M ----
EXTENDS TLC, Naturals
VARIABLE x
r == [k \in {"", "$x"} |-> 0]
Keys == {"sp_build_9_9(", "", "$x"}
ASSUME PrintT([a |-> 1, b |-> 2])
ASSUME PrintT([k \in {"a", "b"} |-> 1])
ASSUME PrintT(r)
ASSUME PrintT("a" :> 1)
ASSUME PrintT("" :> 0)
ASSUME PrintT([r EXCEPT ![""] = 1])
Init == x = [k \in Keys |-> 0]
Next == UNCHANGED x
TypeOK == x \in [Keys -> 0..1]
Inv == x[""] = 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], backend) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(
                v["prints"],
                json!([
                    "[a |-> 1, b |-> 2]",
                    "[a |-> 1, b |-> 1]",
                    r#"("" :> 0 @@ "$x" :> 0)"#,
                    "[a |-> 1]",
                    r#"("" :> 0)"#,
                    r#"("" :> 1 @@ "$x" :> 0)"#
                ]),
                "{at}: {v}"
            );
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}: {v}");
            assert_eq!(
                v["trace"][0]["tla"]["x"], r#"("" :> 0 @@ "$x" :> 0 @@ "sp_build_9_9(" :> 0)"#,
                "{at}: {v}"
            );
        }
    }
}

fn assert_record_refusal(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(
        v["error"]["kind"],
        crate::harness::refusal_kind(v),
        "{at}: {v}"
    );
    for field in [
        "stats",
        "trace",
        "violation",
        "simulation",
        "compiled_bfs",
        "stopped_bfs",
    ] {
        assert_eq!(v[field], json!(null), "{at} {field}: {v}");
    }
    assert_eq!(v["prints"], json!([]), "{at}: {v}");
}

#[test]
fn external_records_keep_their_field_names() {
    for (module, read, data, text) in [
        (
            "Json",
            r#"JsonDeserialize("data")"#,
            br#"{"":1,"a b":2}"#.as_slice(),
            "[ |-> 1, a b |-> 2]",
        ),
        (
            "Json",
            r#"ndJsonDeserialize("data")"#,
            b"1\n{\"ok\":[{\"a b\":2}]}\n",
            "<<1, [ok |-> <<[a b |-> 2]>>]>>",
        ),
        (
            "CSV",
            r#"CSVRead(<<"", "a b">>, ",", "data")"#,
            b"1,2\n",
            r#"<<[ |-> "1", a b |-> "2"]>>"#,
        ),
        ("CBOR", "FromCBOR(<<161, 96, 1>>)", b"", "[ |-> 1]"),
        // TLC's IOSerialize(JsonDeserialize("data"), "r.vos", TRUE) on the first JSON input
        (
            "IOUtils",
            r#"IODeserialize("data", TRUE)"#,
            include_bytes!("fixtures/non_name_fields.vos"),
            "[ |-> 1, a b |-> 2]",
        ),
    ] {
        let dir = tempdir().unwrap();
        let path = dir.path().join("data");
        std::fs::write(&path, data).unwrap();
        let read = read.replace("\"data\"", &format!("\"{}\"", path.display()));
        // startup evaluates these definitions even when no action reads them
        if module != "IOUtils" {
            let unused = format!(
                "---- MODULE M ----\nEXTENDS {module}\nVARIABLE x\nInput == {read}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            );
            for backend in crate::gen_error_class::EVERY_BACKEND {
                for (at, (code, v)) in
                    crate::support::check_modes(&unused, "INIT Init\nNEXT Next\n", &[], backend)
                {
                    Answer::new(0, (1, 2, 1)).assert(&format!("unused {read} {at}"), code, &v);
                }
            }
        }
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, {module}\nVARIABLE x\nASSUME PrintT({read})\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in
                crate::support::check_modes(&tla, "INIT Init\nNEXT Next\n", &[], backend)
            {
                Answer::new(0, (1, 2, 1))
                    .prints(&[text])
                    .assert(&format!("{read} {at}"), code, &v);
            }
        }
    }
}

/// TLC prints an environment name that is no identifier as a field like any other. The whole
/// record is its text for exactly this environment, whose names decide the order
#[cfg(unix)]
#[test]
fn an_environment_name_may_be_no_identifier() {
    let dir = tempdir().unwrap();
    let [home, path] = ["HOME", "PATH"].map(|name| std::env::var(name).expect(name));
    let record = format!(
        r#"[WS_FIELD |-> "value", HOME |-> {home:?}, WARPSPEC_NO_GPU |-> "1", a b |-> "other", WARPSPEC_CODE_CACHE_MAX |-> "0", PATH |-> {path:?}, WS_N |-> "17", CUDA_VISIBLE_DEVICES |-> ""]"#
    );
    for (expr, print) in [
        ("IOEnv.WS_FIELD", "\"value\""),
        (
            r#"IF "WS_N" \in DOMAIN IOEnv THEN atoi(IOEnv.WS_N) ELSE 3"#,
            "17",
        ),
        (r#""a b" \in DOMAIN IOEnv"#, "TRUE"),
        ("IOEnv", record.as_str()),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS IOUtils, TLC\nVARIABLE x\nEnv == IOEnv\nASSUME PrintT({expr})\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        );
        let (spec, cfg) = write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = isolated_environment(&mut crate::harness::warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]))
            .env("a b", "other")
            .env("WS_FIELD", "value")
            .env("WS_N", "17")
            .output()
            .unwrap();
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{expr} {backend}: {v}");
            assert_eq!(v["prints"], json!([print]), "{expr} {backend}: {v}");
            assert_eq!(v["stats"]["distinct"], 1, "{v}");
            assert_eq!(v["stats"]["generated"], 2, "{v}");
        }
    }
}

#[test]
fn compiled_environment_domain_includes_non_field_names() {
    let dir = tempdir().unwrap();
    let tla = r#"---- MODULE M ----
EXTENDS Integers, FiniteSets, IOUtils, TLC
VARIABLE x
ASSUME PrintT(Cardinality(DOMAIN IOEnv) > 0)
Init == x = 0
Next == UNCHANGED x
====
"#;
    let (spec, cfg) = write_spec(dir.path(), "M", tla, "INIT Init\nNEXT Next\n");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = crate::harness::warpspec(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .env("a b", "other")
        .output()
        .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["prints"], json!(["TRUE"]), "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{v}");
        assert_eq!(v["stats"]["generated"], 2, "{v}");
    }
}

/// TLC keeps a RecordValue's field syntax through EXCEPT and state storage
#[test]
fn a_record_and_its_equal_function_keep_their_own_text() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("record.json");
    std::fs::write(&path, r#"{"0":1}"#).unwrap();
    let tla = format!(
        r#"---- MODULE M ----
EXTENDS TLC, Json
VARIABLE x
rec == JsonDeserialize("{}")
fn == "0" :> 1
ASSUME PrintT(<<rec, fn, rec = fn, [rec EXCEPT !["0"] = 2]>>)
Init == x = rec
Next == UNCHANGED x
Inv == x # fn
====
"#,
        path.display()
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let printed = r#"<<[0 |-> 1], ("0" :> 1), TRUE, [0 |-> 2]>>"#;
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(&tla, cfg, &[], backend) {
            if matches!(backend, "jit" | "rustc") {
                assert_declined_after(
                    &at,
                    code,
                    &v,
                    SearchDecline::Generation("startup definition rec is not canonical"),
                    &[printed],
                );
                assert!(v["compiled_bfs"].is_null(), "{at}: {v}");
                continue;
            }
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["prints"], json!([printed]), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}: {v}");
            assert_eq!(v["trace"][0]["tla"]["x"], "[0 |-> 1]", "{at}: {v}");
            assert_eq!(v["trace"][0]["vars"]["x"], json!({"0":1}), "{at}: {v}");
        }
    }
}

/// TLC reaches the invariant failure at depth three. Only the interpreter can
/// keep the two forms apart, including when the cold default check uses it
fn check_record_forms(tla: &str, verify: impl Fn(&str, &Value)) {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for backend in BACKENDS.into_iter().chain(["interp", "auto"]) {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], backend) {
            if matches!(backend, "jit" | "rustc") || (backend == "auto" && code == Some(1)) {
                assert_record_refusal(&at, code, &v);
                continue;
            }
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 3, "{at}: {v}");
            let totals = if v["compiled_bfs"].is_null() {
                &v["stopped_bfs"]
            } else {
                &v["compiled_bfs"]
            };
            for field in ["distinct", "generated", "depth"] {
                assert_eq!(totals[field], 3, "{at}: {v}");
            }
            assert_eq!(totals["queue"], 0, "{at}: {v}");
            verify(&at, &v);
        }
    }
}

/// The states change the printed form of y, including inside a set
#[test]
fn equal_records_and_functions_can_change_form_between_states() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("r.json");
    std::fs::write(&path, r#"{"0":1}"#).unwrap();
    let rec = "[0 |-> 1]";
    let fun = r#"("0" :> 1)"#;
    for (first, next, expected) in [
        ("rec", "IF x = 0 THEN rec ELSE fn", [rec, rec, fun]),
        ("fn", "IF x = 0 THEN fn ELSE rec", [fun, fun, rec]),
        (
            "{rec}",
            "IF x = 0 THEN {rec} ELSE {fn}",
            ["{[0 |-> 1]}", "{[0 |-> 1]}", r#"{("0" :> 1)}"#],
        ),
        // a direct store can lose the form even without a runtime choice
        ("rec", "fn", [rec, fun, fun]),
        ("fn", "rec", [fun, rec, rec]),
        (
            "{rec}",
            "{fn}",
            ["{[0 |-> 1]}", r#"{("0" :> 1)}"#, r#"{("0" :> 1)}"#],
        ),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, Json, TLC
VARIABLES x, y
rec == JsonDeserialize("{}")
fn == "0" :> 1
Init == x = 0 /\ y = {first}
Next == x < 2 /\ x' = x + 1 /\ y' = {next}
Inv == x < 2
====
"#,
            path.display()
        );
        check_record_forms(&tla, |at, v| {
            for (i, y) in expected.into_iter().enumerate() {
                assert_eq!(
                    v["trace"][i]["tla"],
                    json!({"x":i.to_string(),"y":y}),
                    "{first} to {next} on {at}: {v}"
                );
            }
        });
    }
}

/// A temporary can lose the same distinction before PrintT sees it
#[test]
fn a_runtime_choice_of_equal_values_keeps_their_tlc_text() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("r.json");
    std::fs::write(&path, r#"{"0":1}"#).unwrap();
    let rec = "[0 |-> 1]";
    let fun = r#"("0" :> 1)"#;
    let records = "{[0 |-> 1]}";
    let functions = r#"{("0" :> 1)}"#;
    for (expr, first, second) in [
        ("IF x = 0 THEN rec ELSE fn", rec, fun),
        (
            r"{v \in {rec} : x = 0} \cup {v \in {fn} : x # 0}",
            records,
            functions,
        ),
        (r"{rec} \cup {v \in {fn} : x = 1}", records, records),
        (
            r"CHOOSE v \in ({v \in {rec} : x = 0} \cup {v \in {fn} : x # 0}) : TRUE",
            rec,
            fun,
        ),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, Json, TLC
VARIABLE x
rec == JsonDeserialize("{}")
fn == "0" :> 1
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ PrintT({expr})
Inv == x < 2
====
"#,
            path.display()
        );
        check_record_forms(&tla, |at, v| {
            // TLC runs each step again when it constructs and prints the trace
            assert_eq!(
                v["prints"],
                json!([first, second, first, second, first, second]),
                "{expr} on {at}: {v}"
            );
            for i in 0..3 {
                assert_eq!(
                    v["trace"][i]["tla"],
                    json!({"x":i.to_string()}),
                    "{at}: {v}"
                );
            }
        });
    }
}

/// SVG casts both arguments to RecordValue, even when a function prints as a record
#[test]
fn point_on_line_requires_record_arguments() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m = m\n";
    for (extra, points) in [
        (r#" @@ "0" :> 0"#, "P, Q"),
        (" @@ m :> 0", "P, Q"),
        ("", "P, Q"),
        ("", "Q, P"),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, TLC, SVG
VARIABLE x
CONSTANT m
P == ("x" :> 0 @@ "y" :> 0{extra})
Q == [x |-> 4, y |-> 4]
ASSUME PrintT(PointOnLine({points}, 2))
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
"#
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, cfg, &[], b) {
                assert_eq!(code, Some(10), "{extra} {points} on {at}: {v}");
                assert_eq!(v["prints"], json!([]), "{at}: {v}");
                assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}: {v}");
            }
        }
    }
}

/// TLC preserves the fields of a real record through ALIAS and CounterExample
#[test]
fn replay_keeps_external_fields_in_alias_and_counterexample() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("r.json");
    std::fs::write(&path, r#"{"0":1,"a b":2,"a-b":3,"":4}"#).unwrap();
    let rec = "[0 |-> 1, a b |-> 2, a-b |-> 3,  |-> 4]";
    for (option, def) in [
        (
            "ALIAS A",
            r#"A == [x |-> x, y |-> y, both |-> {y, ("0" :> 1 @@ "a b" :> 2 @@ "a-b" :> 3 @@ "" :> 4)}]"#,
        ),
        (
            "POSTCONDITION Post",
            r#"Post == PrintT(<<"post", ToTrace(CounterExample)>>)"#,
        ),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS TLC, Naturals, Json, TLCExt
VARIABLES x, y
rec == JsonDeserialize("{}")
{def}
Init == x = 0 /\ y = rec
Next == x' = 1 /\ UNCHANGED y
Inv == x = 0
====
"#,
            path.display()
        );
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{option}\n");
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, &cfg, &[], b) {
                if matches!(b, "jit" | "rustc") {
                    assert_record_refusal(&at, code, &v);
                    continue;
                }
                assert_eq!(code, Some(12), "{option} on {at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                for field in ["distinct", "generated", "depth"] {
                    assert_eq!(v["stopped_bfs"][field], 2, "{at}: {v}");
                }
                assert_eq!(v["trace"].as_array().unwrap().len(), 2, "{at}: {v}");
                for i in 0..2 {
                    let mut expected = json!({"x": i.to_string(), "y": rec});
                    if option == "ALIAS A" {
                        expected["both"] = json!(format!("{{{rec}}}"));
                    }
                    assert_eq!(v["trace"][i]["tla"], expected, "{at}: {v}");
                }
                if option == "ALIAS A" {
                    assert_eq!(
                        v["alias"],
                        json!({"name":"A","error":null,"warnings":[]}),
                        "{at}: {v}"
                    );
                } else {
                    let printed = format!(
                        r#"<<"post", <<[x |-> 0, y |-> {rec}], [x |-> 1, y |-> {rec}]>>>>"#
                    );
                    assert_eq!(v["postcondition"]["printed"], json!([printed]), "{at}: {v}");
                }
            }
        }
    }
}

/// The postcondition sees the recorded value even when it came from a startup draw
#[test]
fn replay_keeps_external_fields_in_registers_and_draws() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("r.json");
    std::fs::write(&path, r#"{"0":1,"a b":2,"a-b":3,"":4}"#).unwrap();
    let rec = "[0 |-> 1, a b |-> 2, a-b |-> 3,  |-> 4]";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n";
    for (startup, expr, printed) in [
        (
            "ASSUME TLCSet(1, rec)",
            r#"<<"post", TLCGet(1), TLCGet(1) = rec>>"#,
            format!(r#"<<"post", {rec}, TRUE>>"#),
        ),
        (
            "D == RandomElement({rec})",
            r#"<<"draw", D, D = rec, TLCGet("distinct")>>"#,
            format!(r#"<<"draw", {rec}, TRUE, 1>>"#),
        ),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS TLC, Naturals, Json, TLCExt
VARIABLE x
rec == JsonDeserialize("{}")
{startup}
Post == PrintT({expr})
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
"#,
            path.display()
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, cfg, &[], b) {
                if forced(b) && startup == "ASSUME TLCSet(1, rec)" {
                    assert_declined(
                        &at,
                        code,
                        &v,
                        SearchDecline::Runner("noncanonical startup register"),
                    );
                    assert!(v["compiled_bfs"].is_null(), "{at}: {v}");
                    continue;
                }
                assert_eq!(code, Some(0), "{startup} on {at}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
                assert_eq!(v["prints"], json!([printed]), "{at}: {v}");
                assert_eq!(v["postcondition"]["printed"], json!([printed]), "{at}: {v}");
                assert_eq!(
                    v["postcondition"]["checked"][0]["outcome"], "true",
                    "{at}: {v}"
                );
            }
        }
    }
}

/// TLC rejects a function passed through another expression to either SVG override
#[test]
fn indirect_svg_arguments_keep_their_java_class() {
    for p in [
        "LET a == P IN a",
        r"CHOOSE a \in {P} : TRUE",
        "IF 1 = 1 THEN P ELSE Q",
        "F(0)",
        "<<P>>[1]",
    ] {
        for call in [
            format!("PointOnLine({p}, Q, 2)"),
            format!("PointOnLine(Q, {p}, 2)"),
            format!("SVGElemToString({p})"),
            format!(r#"SVGElemToString(SVGElem("svg", <<>>, <<{p}>>, ""))"#),
        ] {
            let tla = format!(
                r#"---- MODULE M ----
EXTENDS TLC, Naturals, SVG
VARIABLE x
P == ("x" :> 0 @@ "y" :> 0 @@ "name" :> "g" @@ "attrs" :> <<>> @@ "children" :> <<>> @@ "innerText" :> "")
Q == [x |-> 4, y |-> 4]
F(i) == P
ASSUME PrintT({call})
Init == x = 0
Next == UNCHANGED x
====
"#
            );
            for b in BACKENDS.into_iter().chain(["interp"]) {
                for (at, (code, v)) in
                    crate::support::check_modes(&tla, "INIT Init\nNEXT Next\n", &[], b)
                {
                    let at = format!("{call} on {at}");
                    match code {
                        Some(10) => {
                            assert_eq!(v["prints"], json!([]), "{at}: {v}");
                            assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}: {v}");
                        }
                        _ => assert_record_refusal(&at, code, &v),
                    }
                }
            }
        }
    }
}

/// TLC keeps one record inside a single tuple element. Its unquoted text can also
/// denote two fields or two tuple elements, so replay must stop before parsing it
#[test]
fn ambiguous_external_fields_stop_before_replay() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("r.json");
    for field in ["a |-> 1, b", "], [a", "]", " a", "b "] {
        std::fs::write(&path, json!({field: 2}).to_string()).unwrap();
        for (setup, check, cfg, interp_passes) in [
            (
                "",
                "A == [x |-> x, valid |-> Len(y) = 1 /\\ y[1] = rec]",
                "INVARIANT Inv\nALIAS A",
                false,
            ),
            (
                "ASSUME TLCSet(1, <<rec>>)",
                "Post == Len(TLCGet(1)) = 1 /\\ TLCGet(1)[1] = rec",
                "POSTCONDITION Post",
                true,
            ),
            (
                "D == RandomElement({<<rec>>})",
                r#"Post == Len(D) = 1 /\ D[1] = rec /\ TLCGet("distinct") = 2"#,
                "POSTCONDITION Post",
                true,
            ),
            (
                "",
                r#"Post == PrintT(ToTrace(CounterExample))"#,
                "INVARIANT Inv\nPOSTCONDITION Post",
                false,
            ),
        ] {
            let tla = format!(
                r#"---- MODULE M ----
EXTENDS TLC, Naturals, Json, Sequences, TLCExt
VARIABLES x, y
rec == JsonDeserialize("{}")
{setup}
Init == x = 0 /\ y = <<rec>>
Next == x' = 1 /\ UNCHANGED y
Inv == x = 0
{check}
====
"#,
                path.display()
            );
            let cfg = format!("INIT Init\nNEXT Next\n{cfg}\n");
            for b in BACKENDS.into_iter().chain(["interp"]) {
                for (at, (code, v)) in crate::support::check_modes(&tla, &cfg, &[], b) {
                    if forced(b) {
                        assert_declined(
                            &at,
                            code,
                            &v,
                            SearchDecline::Generation("startup definition rec is not canonical"),
                        );
                        assert!(v["compiled_bfs"].is_null(), "{at}: {v}");
                    } else if interp_passes {
                        // the interpreter runs POSTCONDITION directly on values without
                        // text replay when no counterexample trace is rendered, matching TLC
                        assert_eq!(code, Some(0), "{field:?} {check} on {at}: {v}");
                        assert_eq!(v["prints"], json!([]), "{at}: {v}");
                        assert_eq!(
                            v["postcondition"]["checked"][0]["outcome"], "true",
                            "{at}: {v}"
                        );
                        assert_eq!(counts(&v), (2, 3, 2), "{field:?} {check} on {at}: {v}");
                    } else {
                        assert_record_refusal(&format!("{field:?} {check} on {at}"), code, &v);
                    }
                }
            }
        }
    }
}

/// SVG takes Java records, while ToJsonArray accepts functions as JSON objects
#[test]
fn java_overrides_keep_the_class_of_nested_and_default_values() {
    for (expr, exit) in [
        ("PointOnLine(TLCGetOrDefault(1, P), Q, 2)", 10),
        ("SVGElemToString(TLCGetOrDefault(1, G))", 10),
        (
            r#"SVGElemToString([name |-> "svg", attrs |-> <<>>, children |-> (0 :> G), innerText |-> ""])"#,
            10,
        ),
        (r#"ToJsonArray(TLCGetOrDefault(1, ("a" :> 1)))"#, 0),
        (r#"ToJsonArray(("a" :> 1))"#, 0),
        (r#"ToJsonObject([i \in 1..1 |-> 10])"#, 0),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt, SVG, Json
VARIABLE x
P == ("x" :> 0 @@ "y" :> 0)
Q == [x |-> 4, y |-> 4]
G == ("name" :> "g" @@ "attrs" :> <<>> @@ "children" :> <<>> @@ "innerText" :> "")
ASSUME PrintT({expr})
Init == x = 0
Next == UNCHANGED x
====
"#
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in
                crate::support::check_modes(&tla, "INIT Init\nNEXT Next\n", &[], b)
            {
                assert_eq!(code, Some(exit), "{expr} on {at}: {v}");
                if exit == 0 {
                    assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
                    let expected = if expr.starts_with("ToJsonObject") {
                        r#""[10]""#
                    } else {
                        r#""{\"a\":1}""#
                    };
                    assert_eq!(v["prints"], json!([expected]), "{at}: {v}");
                } else {
                    assert_eq!(v["error"]["kind"], "assumption", "{at}: {v}");
                    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}: {v}");
                    assert_eq!(v["prints"], json!([]), "{at}: {v}");
                }
            }
        }
    }
}

/// TLC preserves field order while normalizing the set inside the record
#[test]
fn json_trace_dumps_preserve_record_order() {
    let dir = tempdir().unwrap();
    let tla = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = [zeta |-> 1, alpha |-> {"q", "b"}]
Next == UNCHANGED x
Inv == x.zeta # 1
====
"#;
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let dest = dir.path().join(format!("trace-{b}.json"));
        let out = run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--no-cache",
            "--dump-trace-json",
            arg(&dest),
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{b}: {v}");
        let dump = std::fs::read_to_string(dest).unwrap();
        assert_eq!(
            dump.trim(),
            r#"{"counterexample":{"action":[],"state":[[1,{"x":{"zeta":1,"alpha":["b","q"]}}]]},"vars":["x"]}"#,
            "{b}"
        );
    }
}

/// TLC keeps the original keys even if two different records print the same way
#[test]
fn json_trace_dumps_preserve_unquoted_record_keys() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("r.json");
    let tla = format!(
        r#"---- MODULE M ----
EXTENDS TLC, Naturals, Json
VARIABLES x, y
Init == x = JsonDeserialize("{}") /\ y = 0
Next == y' = 1 /\ UNCHANGED x
Inv == y = 0
====
"#,
        path.display()
    );
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        &tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for (i, rec) in [
        json!({"a |-> 1, b":2}),
        json!({"a b":3,"":4}),
        json!({"], [a":1}),
    ]
    .into_iter()
    .enumerate()
    {
        std::fs::write(&path, rec.to_string()).unwrap();
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let dest = dir.path().join(format!("trace-{i}-{b}.json"));
            let out = run(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--dump-trace-json",
                arg(&dest),
                "--json",
            ]);
            let v = json(&out);
            if matches!(b, "jit" | "rustc") {
                assert_record_refusal(b, out.status.code(), &v);
                assert!(!dest.exists());
                continue;
            }
            assert_eq!(out.status.code(), Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
            for k in ["distinct", "generated", "depth"] {
                assert_eq!(v["stopped_bfs"][k], 2, "{b}: {v}");
            }
            assert!(v["trace_dumps"][0]["error"].is_null(), "{b}: {v}");
            let data: Value = serde_json::from_slice(&std::fs::read(dest).unwrap()).unwrap();
            let ce = &data["counterexample"];
            let expected = json!([[1, {"x":rec, "y":0}], [2, {"x":rec, "y":1}]]);
            assert_eq!(ce["state"], expected, "{b}: {data}");
            assert_eq!(ce["action"][0][0], expected[0], "{b}: {data}");
            assert_eq!(ce["action"][0][2], expected[1], "{b}: {data}");
        }
    }
}

/// IOUtils interns the environment at the first startup definition that reads it
#[test]
#[cfg(unix)]
fn environment_names_precede_computed_strings() {
    let dir = tempdir().unwrap();
    let names = r#"A1 == "z" \o "_key" A2 == "a" \o "_key""#;
    let order = "ASSUME PrintT(SetToSeq({A1, A2}))";
    let early = json!([r#"<<"a_key", "z_key">>"#]);
    let late = json!([r#"<<"z_key", "a_key">>"#]);
    for (defs, init, inv, prints) in [
        (
            format!("Env == IOEnv\n{names}\nASSUME SetToSeq({{A1, A2}})[1] = A2"),
            "0",
            "x = 0",
            json!([]),
        ),
        (
            "Env == IOEnv".to_owned(),
            r#"SetToSeq({"z" \o "_key", "a" \o "_key"})"#,
            r#"x[1] = "a" \o "_key""#,
            json!([]),
        ),
        (
            "Env == IOEnv".to_owned(),
            "0",
            r#"IOEnv.HOME # """#,
            json!([]),
        ),
        (format!("{names}\n{order}"), "0", "x = 0", late.clone()),
        (
            format!("{names}\nEnv == IOEnv\n{order}"),
            "0",
            "x = 0",
            late,
        ),
        (
            format!("N == atoi(\"1\")\n{names}\n{order}"),
            "0",
            "x = 0",
            early.clone(),
        ),
        (
            format!("H == IOEnv.HOME\n{names}\n{order}"),
            "0",
            "x = 0",
            early,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, IOUtils, Sequences, SequencesExt\nVARIABLE x\n{defs}\nInit == x = {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        );
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let mut cmd = crate::harness::warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
                "--no-cache",
            ]);
            // at least 64 bins in OpenJDK's environment map, even in a minimal shell
            for i in 0..26 {
                cmd.env(format!("WS_TEST_{i}"), "1");
            }
            let out = cmd
                .env("z_key", "1")
                .env("a_key", "2")
                .env("_", "other")
                .env("A-B", "other")
                .output()
                .unwrap();
            let v = json(&out);
            if forced(b) && init.starts_with("SetToSeq") {
                let why = SearchDecline::JavaMethod("SequencesExt!SetToSeq");
                assert_declined(b, out.status.code(), &v, why);
                continue;
            }
            assert_eq!(v["prints"], prints, "{defs} {b}: {v}");
            assert_eq!(out.status.code(), Some(0), "{init} {b}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{init} {b}: {v}");
            assert!(v["trace"].is_null(), "{v}");
        }
    }
}

/// IOUtils can run without the order of System.getenv until two new names need ordering
#[test]
fn unknown_environment_order_allows_independent_io_utils_calls() {
    let dir = tempdir().unwrap();
    for (defs, init, exit) in [
        (r#"ASSUME atoi("bad") = 0"#, "0", 10),
        (r#"N == atoi("1") ASSUME IOEnv.WS_FIELD = "works""#, "0", 0),
        (
            r#"N == atoi("1") ASSUME PrintT(SetToSeq({"z" \o "_key", "a" \o "_key"}))"#,
            "0",
            1,
        ),
        (
            r#"N == atoi("1") ASSUME PrintT(SetToSeq({"z" \o "_key", "later" \o "_key"}))"#,
            "0",
            1,
        ),
        (
            r#"N == atoi("1")"#,
            r#"SetToSeq({"z" \o "_key", "a" \o "_key"})"#,
            1,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, IOUtils, Sequences, SequencesExt\nVARIABLE x\n{defs}\nInit == x = {init}\nNext == UNCHANGED x\n====\n"
        );
        let (spec, cfg) = write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let mut cmd = crate::harness::warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
                "--no-cache",
            ]);
            // Aa and BB have the same Java hash. A tree bin forces the unknown
            // order path on Unix too, independent of the size of the environment
            for i in 0..16 {
                let key: String = (0..4)
                    .map(|bit| if i & (1 << bit) == 0 { "Aa" } else { "BB" })
                    .collect();
                cmd.env(key, "1");
            }
            let out = cmd
                .env("WS_FIELD", "works")
                .env("z_key", "1")
                .env("a_key", "2")
                .output()
                .unwrap();
            let v = json(&out);
            if forced(b) && defs.ends_with(r#"IOEnv.WS_FIELD = "works""#) {
                let why = SearchDecline::Generation(
                    "startup interned strings in an order the interpreter cannot carry to another machine",
                );
                assert_declined(b, out.status.code(), &v, why);
                continue;
            }
            assert_eq!(out.status.code(), Some(exit), "{defs} {init} {b}: {v}");
            assert_eq!(v["prints"], json!([]), "{b}: {v}");
            if exit == 1 {
                assert_eq!(v["result"], "stopped", "{b}: {v}");
                for field in ["stats", "violation", "trace"] {
                    assert_eq!(v[field], json!(null), "{b}: {v}");
                }
            } else if exit == 0 {
                assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
            }
        }
    }
}

/// Replay reads the order of fields observed in the search without moving
/// their names into the startup interner
#[test]
fn search_records_keep_field_order_in_finalizers() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("r.json");
    let rec = "[z_dyn |-> 1, 0_dyn |-> 2]";
    let input = r#"{"z_dyn":1,"0_dyn":2}"#;
    for (option, def, data, expected) in [
        ("ALIAS A", "A == [q |-> x]", input, Some(rec.to_owned())),
        (
            "POSTCONDITION Post",
            "Post == PrintT(CounterExample)",
            input,
            Some(format!(
                "[state |-> {{<<1, [x |-> {rec}]>>}}, action |-> {{}}]"
            )),
        ),
        (
            "POSTCONDITION Post",
            r#"Post == ToJson(TLCGet(1)) = "{" \o "\"z" \o "_dyn\":1,\"0" \o "_dyn\":2}""#,
            input,
            None,
        ),
        (
            "POSTCONDITION Post",
            r#"Post == ToJson([TLCGet(1) EXCEPT !["0" \o "_dyn"] = 9]) = "{" \o "\"z" \o "_dyn\":1,\"0" \o "_dyn\":9}""#,
            input,
            None,
        ),
        (
            "ALIAS A",
            r#"A == [q |-> [x EXCEPT !["a" \o "_dyn"] = 9]]"#,
            r#"{"z_dyn":1,"a_dyn":2}"#,
            Some("[z_dyn |-> 1, a_dyn |-> 9]".to_owned()),
        ),
        (
            "POSTCONDITION Post",
            r#"Post == PrintT([ToTrace(CounterExample)[1].x EXCEPT !["0" \o "_dyn"] = 9])"#,
            input,
            Some("[z_dyn |-> 1, 0_dyn |-> 9]".to_owned()),
        ),
    ] {
        std::fs::write(&path, data).unwrap();
        let register = expected.is_none();
        let read = format!(r#"JsonDeserialize("{}")"#, path.display());
        let (init, inv) = if register {
            (format!(r#"TLCSet(1, {read}) /\ x = 0"#), "x = 0")
        } else {
            (format!("x = {read}"), "x # x")
        };
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Json, Sequences, TLCExt\nVARIABLE x\n{def}\nInit == {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{option}\n");
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in crate::support::check_modes(&tla, &cfg, &[], b) {
                if matches!(b, "jit" | "rustc") && code == Some(1) {
                    assert_record_refusal(&at, code, &v);
                } else if register {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
                    assert!(v["trace"].is_null(), "{v}");
                } else {
                    assert_eq!(code, Some(12), "{at}: {v}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                    assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}: {v}");
                    if option == "ALIAS A" {
                        assert_eq!(v["trace"][0]["tla"], json!({"q":expected}), "{at}: {v}");
                    } else {
                        assert_eq!(
                            v["postcondition"]["printed"],
                            json!([expected]),
                            "{at}: {v}"
                        );
                    }
                }
            }
        }
    }
}

/// TLC lists the entire powerset in a JSON dump even when the report uses a
/// description. A user set such as Nat fails the dump, not the invariant check
#[test]
fn unlisted_sets_do_not_become_json_strings() {
    let dir = tempdir().unwrap();
    for (vars, init, inv, view) in [
        ("x", "x = SUBSET (1..13)", "x = {}", ""),
        ("x, y", r#"x = Nat /\ y = 0"#, "y = 1", "VIEW View"),
    ] {
        let def = if view.is_empty() { "" } else { "View == y" };
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES {vars}\n{def}\nInit == {init}\nNext == UNCHANGED <<{vars}>>\nInv == {inv}\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{view}\n");
        let (spec, cfg) = write_spec(dir.path(), "M", &tla, &cfg);
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let dest = dir.path().join(format!("trace-{vars}-{b}.json"));
            let out = run(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--dump-trace-json",
                arg(&dest),
                "--json",
            ]);
            let v = json(&out);
            if matches!(b, "jit" | "rustc") {
                assert_record_refusal(b, out.status.code(), &v);
            } else {
                assert_eq!(out.status.code(), Some(12), "{b}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
                if view.is_empty() {
                    assert_eq!(v["trace_dumps"][0]["format"], "json", "{b}: {v}");
                    let dump: Value =
                        serde_json::from_slice(&std::fs::read(&dest).unwrap()).unwrap();
                    let subsets = dump["counterexample"]["state"][0][1]["x"]
                        .as_array()
                        .unwrap();
                    assert_eq!(subsets.len(), 8192, "{b}");
                    let mut expected = (0..8192)
                        .map(|mask| {
                            (1..=13)
                                .filter(|n| mask & (1 << (n - 1)) != 0)
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>();
                    expected.sort_by(|a, b| a.len().cmp(&b.len()).then(a.cmp(b)));
                    for (subset, members) in subsets.iter().zip(expected) {
                        assert_eq!(subset, &json!(members), "{b}");
                    }
                    continue;
                }
                assert!(v.get("trace_dumps").is_none(), "{b}: {v}");
                let check = &v["postcondition"]["checked"][0];
                assert_eq!(check["name"], "_JsonTrace", "{b}: {v}");
                assert_eq!(check["kind"], "postcondition", "{b}: {v}");
                assert_eq!(check["outcome"], "failed", "{b}: {v}");
            }
            assert!(
                !dest.exists() || std::fs::metadata(dest).unwrap().len() == 0,
                "{b}: {v}"
            );
        }
    }
}

/// JSON opens the destination before conversion, but the TLA writer first
/// evaluates ToString and catches its failure in Serialize
#[test]
fn failed_dump_conversion_preserves_the_violation_and_file_order() {
    let dir = tempdir().unwrap();
    for (format, value, name, outcome, contents) in [
        ("json", "Nat", "_JsonTrace", "failed", ""),
        (
            "tla",
            r"(SUBSET {1}) \cup {TRUE}",
            "_TLAPlusCounterExample",
            "false",
            "old trace",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nView == 0\nInit == x = {value}\nNext == UNCHANGED x\nInv == FALSE /\\ x = x\n====\n"
        );
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW View\n",
        );
        let dest = dir.path().join(format!("Trace.{format}"));
        for b in [AUTO_COLD, "interp"] {
            std::fs::write(&dest, "old trace").unwrap();
            let out = run(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                &format!("--dump-trace-{format}"),
                arg(&dest),
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{b}: {v}");
            assert!(v.get("trace_dumps").is_none(), "{b}: {v}");
            let check = &v["postcondition"]["checked"][0];
            assert_eq!(check["name"], name, "{b}: {v}");
            assert_eq!(check["kind"], "postcondition", "{b}: {v}");
            assert_eq!(check["outcome"], outcome, "{b}: {v}");
            assert_eq!(
                std::fs::read_to_string(&dest).unwrap(),
                contents,
                "{b}: {v}"
            );
        }
    }
}

/// The TXT callbacks initialize IOUtils before they evaluate paths or payloads
#[test]
#[cfg(unix)]
fn text_io_initializes_the_environment_before_arguments() {
    let dir = tempdir().unwrap();
    for (call, suffix, result) in [
        (
            r#"Deserialize("FRESH" \o "_PATH", [format |-> "TXT", charset |-> "UTF-8"])"#,
            "_PATH",
            "1",
        ),
        (
            r#"Serialize("FRESH" \o "_PAY", "out.txt", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"CREATE", "WRITE", "TRUNCATE_EXISTING">>])"#,
            "_PAY",
            "0",
        ),
    ] {
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, IOUtils, SequencesExt
VARIABLE x
ASSUME PrintT({call}.exitValue)
    /\ PrintT(SetToSeq({{"FRESH" \o "{suffix}", "ZZZ" \o "_ENV"}}))
    /\ SetToSeq({{"FRESH" \o "{suffix}", "ZZZ" \o "_ENV"}})[1] = ("ZZZ" \o "_ENV")
Init == x = 0
Next == UNCHANGED x
====
"#
        );
        let (spec, cfg) = write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let out = crate::harness::warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
                "--no-cache",
            ])
            .current_dir(dir.path())
            .env_remove("FRESH_PATH")
            .env_remove("FRESH_PAY")
            .env("ZZZ_ENV", "v")
            .output()
            .unwrap();
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{call} {b}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
            assert_eq!(
                v["prints"],
                json!([result, format!(r#"<<"ZZZ_ENV", "FRESH{suffix}">>"#)]),
                "{b}: {v}"
            );
            assert!(v["trace"].is_null(), "{b}: {v}");
            if result == "0" {
                assert_eq!(
                    std::fs::read_to_string(dir.path().join("out.txt")).unwrap(),
                    "FRESH_PAY"
                );
                std::fs::remove_file(dir.path().join("out.txt")).unwrap();
            }
        }
    }
}

/// JSON keys and values are interned as the ASSUME reads them, before later expressions. Init
/// reads another file, whose Java reader the compiled searches decline once startup has printed
#[test]
fn assumptions_intern_json_names_in_input_order() {
    let dir = tempdir().unwrap();
    std::fs::write(dir.path().join("prior.json"), r#"{"a1":1,"z1":2}"#).unwrap();
    for (op, data) in [
        (
            "JsonDeserialize",
            r#"[{"z_key":"a_val"},{"a_key":"z_val"}]"#,
        ),
        (
            "ndJsonDeserialize",
            "{\"z_key\":\"a_val\"}\n{\"a_key\":\"z_val\"}\n",
        ),
    ] {
        std::fs::write(dir.path().join("in.json"), data).unwrap();
        let tla = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, Json, SequencesExt
VARIABLE x
Prior == [z1 |-> 0, a1 |-> 0]
ASSUME Len({op}("in.json")) = 2
    /\ PrintT(SetToSeq({{"a" \o "_val", "z" \o "_key"}}))
    /\ SetToSeq({{"a" \o "_val", "z" \o "_key"}})[1] = ("z" \o "_key")
Init == x = 0 /\ PrintT(JsonDeserialize("prior.json"))
Next == UNCHANGED x
====
"#
        );
        let (spec, cfg) = write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let out = crate::harness::warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
                "--no-cache",
            ])
            .current_dir(dir.path())
            .output()
            .unwrap();
            let v = json(&out);
            let ranked = r#"<<"z_key", "a_val">>"#;
            if forced(b) {
                Decline::JavaMethod("Json!JsonDeserialize").assert_after(
                    &format!("{op} {b}"),
                    out.status.code(),
                    &v,
                    &[ranked],
                );
                continue;
            }
            Answer::new(0, (1, 2, 1))
                .prints(&[ranked, "[z1 |-> 2, a1 |-> 1]"])
                .assert(&format!("{op} {b}"), out.status.code(), &v);
        }
    }
}

/// A runtime arena cannot use lexical order for private strings that IOUtils already interned
#[test]
#[cfg(unix)]
fn compiled_arenas_cannot_drop_environment_ranks() {
    for call in [
        "ASSUME atoi(\"1\") = 1\nInit == ",
        "Init == atoi(\"1\") = 1 /\\ ",
    ] {
        check_arena_order(call);
    }
}

#[cfg(unix)]
fn isolated_environment(cmd: &mut std::process::Command) -> &mut std::process::Command {
    // keep the compiler available without importing arbitrary names into IOEnv
    cmd.env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap())
        .env("HOME", std::env::var_os("HOME").unwrap())
        .env("WARPSPEC_CODE_CACHE_MAX", "0")
        .env("CUDA_VISIBLE_DEVICES", "")
        .env("WARPSPEC_NO_GPU", "1")
}

#[cfg(unix)]
fn check_arena_order(call: &str) {
    let dir = tempdir().unwrap();
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC, Sequences, IOUtils
VARIABLE x, n
CALL x = {"AKEY" \o "_30"} /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ x' = IF n = 0 THEN x \cup {"ZKEY" \o "_131"} ELSE {x}
Inv == (n # 1) \/ ((CHOOSE s \in x : TRUE) = ("ZKEY" \o "_131"))
====
"#;
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        &tla.replace("CALL", call),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let mut cmd = crate::harness::warpspec(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
            "--no-cache",
        ]);
        // force 128 buckets so ZKEY_131 precedes AKEY_30 regardless of the host
        isolated_environment(&mut cmd)
            .env("ZKEY_131", "1")
            .env("AKEY_30", "1");
        for i in 0..48 {
            cmd.env(format!("WS_TEST_{i}"), "1");
        }
        let out = cmd.output().unwrap();
        let v = json(&out);
        if forced(b) && call.starts_with("Init") {
            Decline::JavaMethod("IOUtils!atoi").assert(b, out.status.code(), &v);
        } else {
            assert_eq!(out.status.code(), Some(11), "{b}: {v}");
            assert_eq!(v["result"], "deadlock", "{b}: {v}");
            assert_eq!(counts(&v), (3, 3, 3), "{b}: {v}");
            assert_eq!(v["prints"], json!([]), "{b}: {v}");
            assert_eq!(
                v["trace"][0]["vars"],
                json!({"n":0,"x":["AKEY_30"]}),
                "{b}: {v}"
            );
            assert_eq!(
                v["trace"][2]["vars"],
                json!({"n":2,"x":[["ZKEY_131","AKEY_30"]]}),
                "{b}: {v}"
            );
            assert_eq!(v["trace"].as_array().unwrap().len(), 3, "{b}: {v}");
            assert_eq!(
                v["trace"][1]["vars"],
                json!({"n":1,"x":["ZKEY_131","AKEY_30"]}),
                "{b}: {v}"
            );
        }
    }
}

/// TLC displays the alias on an initial error but saves the original state.
/// Later violations dump the alias with each record's observed field order
#[test]
fn alias_dumps_keep_the_record_order_seen_by_tlc() {
    let dir = tempdir().unwrap();
    std::fs::write(dir.path().join("r.json"), r#"{"0":1,"a b":2,"":3}"#).unwrap();
    let cases = [
        (
            "Initial",
            r#"EXTENDS Naturals
VARIABLE x
Init == x = [zeta |-> 1, alpha |-> 2]
Next == UNCHANGED x
Inv == x.zeta = 99
Show == [rec |-> x, other |-> [zeta |-> 1, alpha |-> 2]]"#,
            r#"[[1,{"x":{"zeta":1,"alpha":2}}]]"#,
        ),
        (
            "Later",
            r#"EXTENDS Naturals
VARIABLE x
Init == x = [zeta |-> 1, alpha |-> 2]
Next == x' = [x EXCEPT !.zeta = 2]
Inv == x.zeta = 1
Show == [rec |-> x, other |-> [zeta |-> 1, alpha |-> 2]]"#,
            concat!(
                r#"[[1,{"rec":{"zeta":1,"alpha":2},"other":{"zeta":1,"alpha":2}}],"#,
                r#"[2,{"rec":{"zeta":2,"alpha":2},"other":{"zeta":1,"alpha":2}}]]"#
            ),
        ),
        (
            "External",
            r#"EXTENDS Naturals, Json
VARIABLES x, y
Init == x = JsonDeserialize("r.json") /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = [x EXCEPT !["0"] = 9]
Inv == y = 0
Show == [rec |-> x, step |-> y]"#,
            r#"[[1,{"rec":{"0":1,"a b":2,"":3},"step":0}],[2,{"rec":{"0":9,"a b":2,"":3},"step":1}]]"#,
        ),
    ];

    for (name, body, expected) in cases {
        let tla = format!("---- MODULE M ----\n{body}\n====\n");
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Show\n",
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let dest = dir.path().join(format!("{name}-{b}.json"));
            let out = crate::harness::warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--no-cache",
                "--json",
                "--dump-trace-json",
                arg(&dest),
            ])
            .current_dir(dir.path())
            .output()
            .unwrap();
            let v = json(&out);
            if name == "External" && matches!(b, "jit" | "rustc") {
                assert_record_refusal(b, out.status.code(), &v);
                assert!(!dest.exists());
                continue;
            }
            assert_eq!(out.status.code(), Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "Inv");
            assert_eq!(
                v["trace"].as_array().unwrap().len(),
                if name == "Initial" { 1 } else { 2 }
            );
            if name != "External" {
                for field in ["rec", "other"] {
                    assert_eq!(
                        v["trace"][0]["vars"][field].to_string(),
                        r#"{"zeta":1,"alpha":2}"#
                    );
                }
            }
            let dump: Value = serde_json::from_slice(&std::fs::read(dest).unwrap()).unwrap();
            assert_eq!(
                dump["counterexample"]["state"].to_string(),
                expected,
                "{b}: {dump}"
            );
        }
    }
}

/// A string made during Init can already have a rank from the first IOUtils call.
/// Even without IOUtils, TLC orders fresh function keys by creation time
#[test]
#[cfg(unix)]
fn search_time_string_order_is_not_lexical() {
    let dir = tempdir().unwrap();
    for (i, (init, value)) in [
        (
            r#"atoi("1") = 1 /\ x = {"A" \o "1", "Z" \o "1"}"#,
            r#"{"Z1", "A1"}"#,
        ),
        (r#"x = {IOEnv.Z_KEY, "A" \o "1"}"#, r#"{"Z_VAL", "A1"}"#),
        (
            r#"atoi("1") = 1 /\ x = ("A" \o "1" :> 1 @@ "Z" \o "1" :> 2)"#,
            r#"[Z1 |-> 2, A1 |-> 1]"#,
        ),
        (
            r#"x = ("Z" \o "1" :> 1 @@ "A" \o "1" :> 2)"#,
            r#"[Z1 |-> 1, A1 |-> 2]"#,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Sequences, IOUtils\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\nInv == x # x\n====\n"
        );
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let out = isolated_environment(&mut crate::harness::warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--no-cache",
                "--json",
            ]))
            .env("Z1", "val")
            .env("Z_KEY", "Z_VAL")
            .output()
            .unwrap();
            let v = json(&out);
            if forced(b) {
                let why = match i {
                    0 | 2 => SearchDecline::JavaMethod("IOUtils!atoi"),
                    1 => SearchDecline::JavaMethod("IOUtils!IOEnv"),
                    _ => SearchDecline::Identity(
                        "TLC's order of names is not known here: compared strings first made during search",
                    ),
                };
                assert_declined(b, out.status.code(), &v, why);
                continue;
            }
            assert_eq!(out.status.code(), Some(12), "{i} {b}: {v}");
            assert_eq!(v["prints"], json!([]), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "Inv");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1);
            assert_eq!(v["trace"][0]["tla"]["x"], value, "{i} {b}: {v}");
        }
    }
}

/// TLC counts the empty record and the empty tuple once. Neither tier may
/// return a violation by counting their different representations separately
#[test]
fn empty_json_records_stop_before_an_unequal_comparison() {
    let dir = tempdir().unwrap();
    std::fs::write(dir.path().join("empty.json"), "{}").unwrap();
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, FiniteSets, Json
VARIABLE x
R == JsonDeserialize("empty.json")
Init == x = 0
Next == UNCHANGED x
Inv == (x = 0) => Cardinality({R, <<>>}) = 1
====
"#;
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let out = crate::harness::warpspec(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--no-cache",
            "--json",
        ])
        .current_dir(dir.path())
        .output()
        .unwrap();
        assert_record_refusal(b, out.status.code(), &json(&out));
    }
}
