//! Drive capture and assembly with the complete Examples inventory and stub binaries

#[path = "fixtures/release.rs"]
mod release;

use serde_json::{Value, json};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, Output};

const CANDIDATE: &str = "0123456789abcdef0123456789abcdef01234567";
const EXAMPLES: &str = include_str!("../../results/examples-revision.txt");
const MODELS: &str = include_str!("../../results/examples-models.tsv");

fn script(dir: &Path, name: &str, body: &str) {
    let path = dir.join(name);
    fs::write(&path, format!("#!/bin/sh\nset -eu\n{body}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn setup(root: &Path) {
    for dir in ["bin", "results", "inputs/fuzz", "corpus/examples", "common"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::write(root.join("results/examples-models.tsv"), MODELS).unwrap();
    let bin = root.join("bin");
    script(
        &bin,
        "git",
        r#"
case "$*" in
    'rev-parse --show-toplevel') pwd ;;
    'status '*|'submodule status --recursive') ;;
    'rev-parse HEAD')
        if test "$PWD" = "$ROOT/corpus/examples"; then echo "$EXAMPLES"; else echo "$CANDIDATE"; fi ;;
    'describe '*) echo v0.4.0 ;;
    'rev-parse v0.4.0^{commit}') echo "$PREVIOUS" ;;
    'rev-parse --path-format=absolute --git-common-dir') echo "$ROOT/common" ;;
    'archive -o '*) tar -cf "$3" -T /dev/null ;;
    *) echo "unexpected git $*" >&2; exit 1 ;;
esac"#,
    );
    script(
        &bin,
        "cargo",
        r#"
test "$*" = "build --locked --release -p warpspec --target-dir $7"
mkdir -p "$7/release"
cp "$ROOT/bin/check" "$7/release/warpspec""#,
    );
    script(
        &bin,
        "check",
        r#"
test "$1" = check
test "$4 $5 $6 $7 $8" = "--json --threads 1 --cpu --cpu-backend"
case "$9" in
    auto) test "${10}" = --no-cache; engine=interp ;;
    jit) engine=jit ;;
    *) exit 1 ;;
esac
echo "$9 $3" >> "$ROOT/runs"
echo '{"tool":"warpspec","exit_code":0,"result":"ok","cpu_backend":"'"$engine"'","stats":{"distinct":3,"generated":5,"depth":2},"violation":null,"trace":null,"lasso_trace":null,"error":null}'"#,
    );
    script(
        &bin,
        "gh",
        r#"
case "$2" in
    view) echo '{"headSha":"'"$CANDIDATE"'","attempt":1,"conclusion":"success","workflowName":"FuzzTLA stock matrix"}' ;;
    download) cp "$ROOT/matrix.json" "$7/summary.json" ;;
    *) exit 1 ;;
esac"#,
    );

    let evidence = release::evidence(CANDIDATE, release::shards(CANDIDATE), b"archive");
    let inputs = root.join("inputs");
    let write = |name: &str, value: &Value| {
        fs::write(inputs.join(format!("{name}.json")), value.to_string()).unwrap();
    };
    write(
        "metadata",
        &json!({"tlc_version":evidence["tlc_version"],"workflows":evidence["workflows"]}),
    );
    for shard in evidence["soundness_audit"]["shards"].as_array().unwrap() {
        write(&format!("audit-{}", shard["index"]), shard);
    }
    for (name, result) in evidence["hardware_checks"].as_object().unwrap() {
        write(name, result);
    }
    let summaries = &evidence["summaries"];
    write("tlc-suite", &summaries["tlc_suite"]);
    write("cross-product", &summaries["cross_product"]);
    for (i, campaign) in summaries["fuzz_diff"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
    {
        write(&format!("fuzz/{i:03}"), campaign);
    }
    fs::write(root.join("matrix.json"), summaries["fuzztla"].to_string()).unwrap();
}

fn run(root: &Path, args: &[&str]) -> Output {
    let mut paths = vec![root.join("bin")];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    Command::new(env!("CARGO_BIN_EXE_xtask"))
        .current_dir(root)
        .env("PATH", std::env::join_paths(paths).unwrap())
        .env("ROOT", root)
        .env("CANDIDATE", CANDIDATE)
        .env("PREVIOUS", release::PREVIOUS)
        .env("EXAMPLES", EXAMPLES.trim())
        .args(["--root", ".", "release-evidence", "inputs"])
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn release_record_reuses_only_complete_unchanged_captures() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    let capture = run(&root, &["--run", "corpus"]);
    assert_eq!(capture.status.code(), Some(0), "{capture:?}");
    let path = root.join("inputs/corpus.json");
    let bytes = fs::read(&path).unwrap();
    let saved: Value = serde_json::from_slice(&bytes).unwrap();
    let inputs = &saved["inputs"];
    assert_eq!(inputs["candidate_commit"], CANDIDATE);
    assert_eq!(inputs["previous_commit"], release::PREVIOUS);
    assert_eq!(inputs["corpus_rev"], EXAMPLES.trim());
    let models = inputs["models"].as_object().unwrap();
    let cfg = models.keys().next().unwrap();
    assert_eq!(models.len(), 191);
    assert_eq!(
        fs::read_to_string(root.join("runs"))
            .unwrap()
            .lines()
            .count(),
        models.len() * 4
    );
    for (mode, engine) in [("default", "interp"), ("jit", "jit")] {
        let checks = &saved["checks"][mode];
        assert_eq!(checks.as_object().unwrap().len(), models.len());
        for side in ["baseline", "candidate"] {
            assert_eq!(checks[cfg][side]["engine"], engine);
            let answer = &checks[cfg][side]["answer"];
            assert_eq!(answer["exit_code"], 0);
            assert_eq!(answer["verdict"], "ok");
            assert_eq!(answer["totals"]["counts"]["generated"], 5);
        }
    }

    // a saved capture must not change assembly without an explicit request
    fs::remove_file(root.join("runs")).unwrap();
    let fresh = run(&root, &[]);
    assert_eq!(fresh.status.code(), Some(0), "{fresh:?}");
    assert_eq!(
        fs::read_to_string(root.join("runs"))
            .unwrap()
            .lines()
            .count(),
        models.len() * 4
    );
    // any attempted build on reuse now fails
    script(&root.join("bin"), "cargo", "exit 89");
    let reuse = || run(&root, &["--reuse-corpus", "inputs/corpus.json"]);
    let assembled = reuse();
    assert_eq!(assembled.status.code(), Some(0), "{assembled:?}");
    let actual: Value = serde_json::from_slice(&assembled.stdout).unwrap();
    assert_eq!(
        actual["summaries"]["corpus"]["jit"][cfg]["candidate"]["answer"]["totals"]["counts"]["distinct"],
        3
    );
    assert_eq!(assembled.stdout, fresh.stdout);

    let reject = |data: &[u8], reason: &str| {
        fs::write(&path, data).unwrap();
        let out = reuse();
        assert_eq!(out.status.code(), Some(1), "{reason}: {out:?}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(reason),
            "{out:?}"
        );
    };
    for key in ["previous_commit", "candidate_commit", "corpus_rev"] {
        let mut bad = saved.clone();
        bad["inputs"][key] = json!("a".repeat(40));
        reject(
            &serde_json::to_vec(&bad).unwrap(),
            &format!("{key} differs"),
        );
    }
    let mut bad = saved.clone();
    bad["inputs"]["models"][cfg] = json!("other.tla");
    reject(&serde_json::to_vec(&bad).unwrap(), "spec/config inventory");
    let mut bad = saved.clone();
    bad["checks"]["jit"].as_object_mut().unwrap().remove(cfg);
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "incomplete jit corpus inventory",
    );
    let mut bad = saved.clone();
    bad["checks"].as_object_mut().unwrap().remove("default");
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "missing field `default`",
    );
    for (key, value) in [
        ("threads", json!(2)),
        ("hardware_sha256", json!("b".repeat(64))),
    ] {
        let mut bad = saved.clone();
        bad["execution"][key] = value;
        reject(
            &serde_json::to_vec(&bad).unwrap(),
            "platform or hardware differs",
        );
    }
    let mut bad = saved.clone();
    bad["checks"]["jit"][cfg]["candidate"]["engine"] = json!("interp");
    reject(&serde_json::to_vec(&bad).unwrap(), "CPU engine");
    let mut bad = saved.clone();
    bad["checks"]["default"][cfg]["candidate"]["answer"]["exit_code"] = json!(11);
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "invalid default corpus answer",
    );
    let mut bad = saved.clone();
    for side in ["baseline", "candidate"] {
        bad["checks"]["default"][cfg][side]["answer"]["totals"]["counts"]["depth"] = json!(9);
    }
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "no matching capture checksum",
    );
    reject(&bytes[..bytes.len() / 2], "parsing corpus evidence");
    reject(b"not JSON", "parsing corpus evidence");
    assert_eq!(
        fs::read_to_string(root.join("runs"))
            .unwrap()
            .lines()
            .count(),
        models.len() * 4
    );
}
