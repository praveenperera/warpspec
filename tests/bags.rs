//! TLC's Java bag queries across packed and interned values

#[path = "support/harness.rs"]
mod harness;

use std::{fs, path::Path};

use harness::{AUTO_COLD, SelectCpu, counts, json, repo, warpspec};

const BACKENDS: [&str; 3] = ["jit", "rustc", AUTO_COLD];

fn check(spec: &Path, cfg: &Path, backend: &str, extra: &[&str], exit: i32) -> serde_json::Value {
    let out = warpspec(&["check"])
        .arg(spec)
        .arg(cfg)
        .args(["--cpu", "--threads", "1", "--json"])
        .cpu_backend_arg(backend)
        .args(extra)
        .env("WARPSPEC_CACHE_DIR", harness::cache_dir())
        .output()
        .unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{backend} {extra:?} {v}");
    if backend != AUTO_COLD {
        assert_eq!(v["cpu_backend"], backend, "{v}");
    }
    v
}

fn passes(spec: &Path, cfg: &Path, expected: (u64, u64, u64), extra: &[&str]) {
    for backend in BACKENDS {
        let v = check(spec, cfg, backend, extra, 0);
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(counts(&v), expected, "{v}");
        assert!(v["trace"].is_null(), "{v}");
    }
}

#[test]
fn function_graphs_match_tlc() {
    let dir = repo().join("specs/regress");
    for (spec, cfg) in [
        ("BagNonFunction", "BagNonFunction"),
        ("BagRuntime", "BagRuntimeRecord"),
        ("BagRuntime", "BagRuntimeRtFun"),
        ("BagRuntime", "BagRuntimeValue"),
        ("BagSparse", "BagSparse"),
        ("BagValue", "BagValue"),
        ("BagVarRecord", "BagVarRecord"),
        ("BagVarRecord", "BagVarRecordValue"),
    ] {
        passes(
            &dir.join(format!("{spec}.tla")),
            &dir.join(format!("{cfg}.cfg")),
            (2, 4, 1),
            &[],
        );
    }
    let base = repo().join("tests/specs/tier0/StandardReplaceBags");
    passes(
        &base.with_extension("tla"),
        &base.with_extension("cfg"),
        (3, 4, 3),
        &[],
    );
}

#[test]
fn only_the_matching_count_matters_in_every_store() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Counts.tla");
    let cfg = spec.with_extension("cfg");
    fs::write(
        &cfg,
        "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    fs::write(
        &spec,
        r#"
---- MODULE Counts ----
EXTENDS Integers, Bags, TLC
CONSTANT M
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
V == IF x = 0 THEN TRUE ELSE x
B == IF x = 0 THEN [a |-> 2] ELSE <<x, x + 1>>
Inv == /\ IsABag(<<>>) /\ IsABag([i \in {} |-> 0])
       /\ ~IsABag(M) /\ ~IsABag(<<{1}>>) /\ ~IsABag(<<0>>)
       /\ IsABag([a |-> V]) = (x > 0)
       /\ IsABag(B) /\ BagCardinality(B) = (IF x = 0 THEN 2 ELSE 2 * x + 1)
       /\ CopiesIn(IF x = 0 THEN "a" ELSE 1, B) = (IF x = 0 THEN 2 ELSE x)
       /\ BagIn(IF x = 0 THEN "a" ELSE 1, B)
       /\ CopiesIn(1, <<x-1, "bad">>) = x-1
       /\ BagIn(1, <<x-1, "bad">>) = (x > 1)
       /\ CopiesIn(3, <<V>>) = 0 /\ ~BagIn(3, <<V>>)
       /\ CopiesIn(1, (1 :> 2) @@ (2 :> "bad")) = 2
       /\ CopiesIn(3, (2 :> "bad")) = 0
       /\ BagCardinality(<<>>) = 0 /\ CopiesIn("a", <<>>) = 0
====
"#,
    )
    .unwrap();
    let spill = tempfile::tempdir().unwrap();
    passes(&spec, &cfg, (3, 4, 3), &[]);
    passes(&spec, &cfg, (3, 4, 3), &["--compact", "1024"]);
    passes(
        &spec,
        &cfg,
        (3, 4, 3),
        &[
            "--spill",
            spill.path().to_str().unwrap(),
            "--spill-ram",
            "0",
        ],
    );
}

#[test]
fn next_errors_keep_their_class_and_witness() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("BadCount.tla");
    let cfg = spec.with_extension("cfg");
    fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    for (guard, exit, kind) in [
        ("BagIn(x+1, [a |-> 2])", 75, "next_evaluation"),
        ("CopiesIn(x+1, <<FALSE>>) = 0", 255, "next_evaluation"),
        ("BagCardinality(<<x>>) = 0", 255, "next_evaluation"),
        (
            "BagCardinality(<<2147483647,x+1>>) = 0",
            255,
            "int_overflow",
        ),
        (
            r"BagCardinality([i \in 1..(x+2) |-> 1073741824]) = 0",
            255,
            "int_overflow",
        ),
    ] {
        fs::write(
            &spec,
            format!(
                r"---- MODULE BadCount ----
EXTENDS Integers, Bags
VARIABLE x
Init == x = 0
Next == ({guard}) /\ x' = 1
====
"
            ),
        )
        .unwrap();
        for backend in BACKENDS {
            let v = check(&spec, &cfg, backend, &["--tlc-ints"], exit);
            assert_eq!(v["result"], "error", "{v}");
            assert_eq!(v["error"]["kind"], kind, "{v}");
            assert_eq!(counts(&v), (1, 1, 1), "{v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{v}");
            assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
        }
    }
}
