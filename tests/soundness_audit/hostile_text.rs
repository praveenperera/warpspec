//! Spec text that spells a call of a sparse-set helper, or Rust comment, raw string and char
//! syntax, in its strings, function keys, action names and comments: the generated model once
//! defined a helper for each `sp_build_K_L(` or `sp_keep_K(` it found anywhere in its own text,
//! so a string could add a 999,999-slot helper or one the real calls never needed

use serde_json::json;
use tempfile::tempdir;

use crate::harness::{counts, json, run};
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
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, {module}\nVARIABLE x\nASSUME PrintT({read})\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (at, (code, v)) in
                crate::support::check_modes(&tla, "INIT Init\nNEXT Next\n", &[], backend)
            {
                if module == "IOUtils" && matches!(backend, "jit" | "rustc") {
                    assert_eq!(code, Some(1), "{read} {at}: {v}");
                    assert_eq!(v["result"], "stopped", "{read} {at}: {v}");
                    assert_eq!(v["prints"], json!([]), "{read} {at}: {v}");
                } else {
                    assert_eq!(code, Some(0), "{read} {at}: {v}");
                    assert_eq!(v["prints"], json!([text]), "{read} {at}: {v}");
                    assert_eq!(counts(&v), (1, 2, 1), "{read} {at}: {v}");
                }
            }
        }
    }
}

#[test]
fn an_invalid_environment_field_only_blocks_the_whole_record() {
    let dir = tempdir().unwrap();
    for (expr, exit, prints) in [
        ("IOEnv.WS_FIELD", 0, json!(["\"value\""])),
        (
            r#"IF "WS_N" \in DOMAIN IOEnv THEN atoi(IOEnv.WS_N) ELSE 3"#,
            0,
            json!(["17"]),
        ),
        (r#""a b" \in DOMAIN IOEnv"#, 0, json!(["TRUE"])),
        ("IOEnv", 1, json!([])),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS IOUtils, TLC\nVARIABLE x\nASSUME PrintT({expr})\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        );
        let (spec, cfg) = write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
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
            .env("WS_FIELD", "value")
            .env("WS_N", "17")
            .output()
            .unwrap();
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{expr} {backend}: {v}");
            assert_eq!(v["prints"], prints, "{expr} {backend}: {v}");
            if exit == 0 {
                assert_eq!(v["stats"]["distinct"], 1, "{v}");
                assert_eq!(v["stats"]["generated"], 2, "{v}");
            } else {
                assert_eq!(v["result"], "stopped", "{v}");
                assert_eq!(v["stats"], json!(null), "{v}");
                assert_eq!(v["trace"], json!(null), "{v}");
            }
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
    for backend in ["jit", "rustc"] {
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
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in crate::support::check_modes(&tla, cfg, &[], backend) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(
                v["prints"],
                json!([r#"<<[0 |-> 1], ("0" :> 1), TRUE, [0 |-> 2]>>"#]),
                "{at}: {v}"
            );
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}: {v}");
            assert_eq!(v["trace"][0]["tla"]["x"], "[0 |-> 1]", "{at}: {v}");
            assert_eq!(v["trace"][0]["vars"]["x"], json!({"0":1}), "{at}: {v}");
        }
    }
}
