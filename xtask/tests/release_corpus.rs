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
const ORACLE: &str = include_str!("../../results/examples-oracle.tsv");
const CONFIGS: [(&str, &str); 4] = [
    ("default", "interp"),
    ("jit", "jit"),
    ("cpu", "rustc"),
    ("cpu_jit", "jit"),
];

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
    // a build uses whatever compiler PATH names, so a test can change it
    script(
        &bin,
        "rustc",
        r#"
test "$*" = -vV
echo 'rustc 1.90.0 (stub)'"#,
    );
    fs::write(root.join("oracle.tsv"), ORACLE).unwrap();
    // a stub that names each configuration's backend and gives TLC's totals where the
    // Examples oracle has them. `$ROOT/broken` lists what goes wrong with the candidate
    script(
        &bin,
        "check",
        r#"
test "$1" = check
cfg=$3
# hidden from the GPU, and with a cache that only this model's runs on this release share
test "${CUDA_VISIBLE_DEVICES-unset}" = ""
case "$XDG_CACHE_HOME" in "$ROOT"/inputs/*) ;; *) exit 1 ;; esac
mkdir -p "$XDG_CACHE_HOME"
echo "$0 $cfg" > "$XDG_CACHE_HOME/now"
test ! -f "$XDG_CACHE_HOME/first" || cmp "$XDG_CACHE_HOME/now" "$XDG_CACHE_HOME/first"
mv "$XDG_CACHE_HOME/now" "$XDG_CACHE_HOME/first"
test "$4 $5 $6" = "--json --threads 1"
shift 6
case "$*" in
    --no-cache) config=default; engine=interp ;;
    '--cpu-backend jit') config=jit; engine=jit ;;
    '--cpu --cpu-backend auto --no-cache') config=cpu; engine=rustc ;;
    '--cpu --cpu-backend jit') config=cpu_jit; engine=jit ;;
    *) exit 1 ;;
esac
echo "$config $cfg" >> "$ROOT/runs"
counts=$(awk -F'\t' -v c="$cfg" 'NR > 1 && substr(c, length(c) - length($1)) == "/" $1 && $6 == "success" { print "\"distinct\":" $2 ",\"generated\":" $3 ",\"depth\":" $4 }' "$ROOT/oracle.tsv")
test -n "$counts" || counts='"distinct":3,"generated":5,"depth":2'
broken=
prints='"\"x\""'
case "$0" in
    */candidate/*) test ! -f "$ROOT/broken" || broken=$(awk -v c="$config ${cfg#*corpus/examples/}" '$1 " " $2 == c { print $3 }' "$ROOT/broken") ;;
esac
case "$broken" in
    '') ;;
    counts) counts='"distinct":1,"generated":1,"depth":1' ;;
    prints) prints='"\"y\""' ;;
    silent) exit 0 ;;
    fault)
        echo '{"tool":"warpspec","version":"0.5.0","exit_code":1,"result":"stopped","backend":"cpu","cpu_backend":"'"$engine"'","prints":[],"stats":null,"violation":null,"trace":null,"lasso_trace":null,"error":{"kind":"runner","reason":"fault"}}'
        exit 1 ;;
    *) exit 1 ;;
esac
echo '{"tool":"warpspec","version":"0.5.0","exit_code":0,"result":"ok","backend":"cpu","cpu_backend":"'"$engine"'","prints":['"$prints"'],"stats":{'"$counts"'},"violation":null,"trace":null,"lasso_trace":null,"error":null}'"#,
    );
    script(
        &bin,
        "gh",
        r#"
case "$*" in
    'api repos/{owner}/{repo}/actions/runs/13')
        echo '{"id":13,"name":"FuzzTLA stock matrix","run_attempt":'"${RUN_ATTEMPT:-1}"',"head_sha":"'"$CANDIDATE"'","status":"completed","conclusion":"success"}' ;;
    'run download 13 '*) cp "$ROOT/matrix.json" "$7/summary.json" ;;
    *) echo "unexpected gh $*" >&2; exit 1 ;;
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
    run_with(root, args, &[])
}

fn run_with(root: &Path, args: &[&str], envs: &[(&str, &str)]) -> Output {
    let mut paths = vec![root.join("bin")];
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap()));
    Command::new(env!("CARGO_BIN_EXE_xtask"))
        .current_dir(root)
        .env("PATH", std::env::join_paths(paths).unwrap())
        .env("ROOT", root)
        .env("CANDIDATE", CANDIDATE)
        .env("PREVIOUS", release::PREVIOUS)
        .env("EXAMPLES", EXAMPLES.trim())
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .envs(envs.iter().copied())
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
        models.len() * CONFIGS.len() * 2
    );
    for (config, engine) in CONFIGS {
        let checks = &saved["checks"][config];
        let cpu = config.starts_with("cpu");
        let cpu_backend = if config.ends_with("jit") {
            "jit"
        } else {
            "auto"
        };
        assert_eq!(
            checks["requested"],
            json!({"cpu":cpu,"cpu_backend":cpu_backend}),
            "{config}"
        );
        let rows = &checks["rows"];
        assert_eq!(rows.as_object().unwrap().len(), models.len());
        for side in ["baseline", "candidate"] {
            assert_eq!(rows[cfg][side]["result"], "answer");
            let answer = &rows[cfg][side]["answer"];
            assert_eq!(answer["backend"], engine, "{config}");
            assert_eq!(answer["exit_code"], 0);
            assert_eq!(answer["verdict"], "ok");
            assert_eq!(answer["witness"], "none");
            assert_eq!(
                answer["prints_sha256"],
                rows[cfg]["baseline"]["answer"]["prints_sha256"]
            );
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
        models.len() * CONFIGS.len() * 2
    );
    // any attempted build on reuse now fails
    script(&root.join("bin"), "cargo", "exit 89");
    let reuse = || run(&root, &["--reuse-corpus", "inputs/corpus.json"]);
    let assembled = reuse();
    assert_eq!(assembled.status.code(), Some(0), "{assembled:?}");
    let actual: Value = serde_json::from_slice(&assembled.stdout).unwrap();
    assert_eq!(
        actual["summaries"]["corpus"]["jit"]["rows"][cfg]["candidate"]["answer"]["totals"],
        saved["checks"]["jit"]["rows"][cfg]["candidate"]["answer"]["totals"]
    );
    assert_eq!(assembled.stdout, fresh.stdout);
    // a later attempt on GitHub than the recorded one
    let rerun = run_with(
        &root,
        &["--reuse-corpus", "inputs/corpus.json"],
        &[("RUN_ATTEMPT", "2")],
    );
    assert_eq!(rerun.status.code(), Some(1), "{rerun:?}");
    assert!(
        String::from_utf8_lossy(&rerun.stderr).contains("wrong FuzzTLA workflow attempt"),
        "{rerun:?}"
    );

    // the same bytes no longer describe what this host would build
    let changed = |envs: &[(&str, &str)]| {
        let out = run_with(&root, &["--reuse-corpus", "inputs/corpus.json"], envs);
        assert_eq!(out.status.code(), Some(1), "{envs:?}: {out:?}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains("rustc, RUSTFLAGS or CARGO_ENCODED_RUSTFLAGS differs"),
            "{envs:?}: {out:?}"
        );
    };
    changed(&[("RUSTFLAGS", "-Ctarget-cpu=native")]);
    changed(&[("RUSTFLAGS", "")]);
    changed(&[("CARGO_ENCODED_RUSTFLAGS", "-Ctarget-cpu=native")]);
    let rustc = fs::read(root.join("bin/rustc")).unwrap();
    script(&root.join("bin"), "rustc", "echo 'rustc 1.91.0 (stub)'");
    changed(&[]);
    fs::write(root.join("bin/rustc"), rustc).unwrap();
    assert_eq!(reuse().status.code(), Some(0));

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
    bad["checks"]["jit"]["rows"]
        .as_object_mut()
        .unwrap()
        .remove(cfg);
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "incomplete jit corpus inventory",
    );
    let mut bad = saved.clone();
    bad["checks"].as_object_mut().unwrap().remove("cpu_jit");
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "missing field `cpu_jit`",
    );
    for (key, value) in [
        ("/settings/threads", json!(2)),
        ("/settings/memory_mib", json!(1)),
        ("/hardware_sha256", json!("b".repeat(64))),
    ] {
        let mut bad = saved.clone();
        *bad["execution"].pointer_mut(key).unwrap() = value;
        reject(
            &serde_json::to_vec(&bad).unwrap(),
            "platform or hardware differs",
        );
    }
    let mut old = saved.clone();
    old["execution"]
        .as_object_mut()
        .unwrap()
        .remove("toolchain")
        .unwrap();
    reject(
        &serde_json::to_vec(&old).unwrap(),
        "the capture does not record its toolchain, so capture the corpus again",
    );
    let mut bad = saved.clone();
    bad["checks"]["cpu_jit"]["rows"][cfg]["candidate"]["answer"]["backend"] = json!("interp");
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "which the cpu_jit configuration does not request",
    );
    let mut bad = saved.clone();
    bad["checks"]["cpu"]["requested"]["cpu"] = json!(false);
    reject(
        &serde_json::to_vec(&bad).unwrap(),
        "cpu corpus runs record another requested backend",
    );
    let passing = "specifications/transaction_commit/PaxosCommit.cfg";
    let mut wrong = saved["checks"]["jit"]["rows"][passing]["baseline"].clone();
    wrong["answer"]["totals"]["counts"]["depth"] = json!(29);
    let stop =
        |kind: &str, exit| json!({"result":"stopped","stop":kind,"backend":"jit","exit_code":exit});
    // a valid change reaches the independent receipt check
    let unchanged = "no matching capture checksum";
    for (baseline, accepted) in [
        (wrong, unchanged),
        (stop("capacity", 1), unchanged),
        (
            json!({"result":"timeout"}),
            "the candidate stopped (runner:unsupported) where the baseline reached the time limit",
        ),
        (
            json!({"result":"memory"}),
            "the candidate stopped (runner:unsupported) where the baseline reached the memory limit",
        ),
    ] {
        let mut changed = saved.clone();
        changed["checks"]["jit"]["rows"][passing]["baseline"] = baseline;
        for (kind, exit, reason) in [
            ("build", 1, "invalid corpus stop build"),
            ("runner", 1, "invalid corpus stop runner"),
            ("runner:fault", 1, "invalid corpus stop runner:fault"),
            ("usage", 1, "invalid corpus stop usage"),
            ("spec", 150, "invalid stopped exit code 150"),
            ("config", 151, "invalid stopped exit code 151"),
            ("runner:unsupported", 1, accepted),
        ] {
            changed["checks"]["jit"]["rows"][passing]["candidate"] = stop(kind, exit);
            reject(&serde_json::to_vec(&changed).unwrap(), reason);
        }
    }
    // every invalid run is reported, not just the first
    let mut bad = saved.clone();
    bad["checks"]["default"]["rows"][cfg]["candidate"]["answer"]["exit_code"] = json!(11);
    bad["checks"]["jit"]["rows"][cfg]["baseline"] = stop("generation", 0);
    fs::write(&path, serde_json::to_vec(&bad).unwrap()).unwrap();
    let out = reuse();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    for reason in [
        "default corpus answer for",
        "invalid baseline run",
        "invalid stopped exit code 0",
    ] {
        assert!(stderr.contains(reason), "{reason}: {stderr}");
    }
    let mut bad = saved.clone();
    for side in ["baseline", "candidate"] {
        // a consistent edit only the capture's checksum can catch
        bad["checks"]["default"]["rows"][cfg][side]["answer"]["prints_sha256"] =
            json!("c".repeat(64));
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
        models.len() * CONFIGS.len() * 2
    );
}

#[test]
fn a_wrong_examples_pin_is_refused_before_any_model_runs() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    // neither a capture nor a comparison made while assembling may start
    let args: [&[&str]; 2] = [&["--run", "corpus"], &[]];
    for args in args {
        let out = run_with(&root, args, &[("EXAMPLES", &"a".repeat(40))]);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains("corpus_rev differs from the pinned Examples checkout"),
            "{args:?}: {out:?}"
        );
        assert!(!root.join("runs").exists(), "{args:?} ran a model");
        assert!(!root.join("inputs/corpus.json").exists());
    }
}

#[test]
fn a_failed_comparison_names_every_regression_and_saves_nothing() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    let passing = "specifications/transaction_commit/PaxosCommit.cfg";
    // the comparison runs only the models TLC searches exhaustively
    let models: Vec<_> = MODELS
        .lines()
        .skip(1)
        .filter_map(|line| {
            let mut fields = line.split('\t').skip(1);
            let (cfg, mode) = (fields.next()?, fields.next()?);
            (mode == "exhaustive search" && cfg != passing).then_some(cfg)
        })
        .collect();
    assert_eq!(models.len(), 190);
    let (first, last) = (models[0], models[models.len() - 1]);
    fs::write(
        root.join("broken"),
        format!(
            "default {first} fault\ncpu_jit {last} silent\njit {passing} counts\ncpu {passing} prints\n"
        ),
    )
    .unwrap();
    let out = run(&root, &["--run", "corpus"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    for reason in [
        format!("default candidate run of {first}: invalid corpus stop runner:fault"),
        format!("cpu_jit candidate run of {last}: no report"),
        format!("jit corpus answer for {passing}: the answer disagrees with TLC"),
        // no TLC is installed here to say whose prints are right
        format!("cpu corpus answer for {passing}: the prints changed, and no run of TLC"),
    ] {
        assert!(stderr.contains(&reason), "{reason}: {stderr}");
    }
    assert!(!root.join("inputs/corpus.json").exists());
    // the first failure did not cut the comparison short
    assert_eq!(
        fs::read_to_string(root.join("runs"))
            .unwrap()
            .lines()
            .count(),
        (models.len() + 1) * CONFIGS.len() * 2
    );
}
