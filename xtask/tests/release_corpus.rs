//! Drive capture and assembly with the complete Examples inventory and stub binaries

#[path = "fixtures/release.rs"]
mod release;

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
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
    */candidate/*|*/corpus-binary-candidate) test ! -f "$ROOT/broken" || broken=$(awk -v c="$config ${cfg#*corpus/examples/}" '$1 " " $2 == c { print $3 }' "$ROOT/broken") ;;
esac
case "$broken" in
    '') ;;
    counts) counts='"distinct":1,"generated":1,"depth":1' ;;
    prints) prints='"\"y\""' ;;
    silent) exit 0 ;;
    die) kill -9 "$PPID"; exit 1 ;;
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
    'api repos/{owner}/{repo}/actions/runs/14')
        echo '{"id":14,"name":"Corpus shards","head_sha":"'"${RUN_SHA:-$CANDIDATE}"'","conclusion":"'"${CONCLUSION:-success}"'"}' ;;
    'api repos/{owner}/{repo}/actions/runs/15')
        echo '{"id":15,"name":"Other checks","head_sha":"'"$CANDIDATE"'","conclusion":"success"}' ;;
    'run download 14 -D '*|'run download 15 -D '*) mkdir "$5"; cp -R "$ROOT/run-$3/." "$5" ;;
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

const PASSING: &str = "specifications/transaction_commit/PaxosCommit.cfg";

fn succeed(root: &Path, step: &str) -> Output {
    let out = run(root, &["--run", step]);
    assert_eq!(out.status.code(), Some(0), "{step}: {out:?}");
    out
}

fn saved(root: &Path, name: &str) -> Value {
    serde_json::from_slice(&fs::read(root.join("inputs").join(name)).unwrap()).unwrap()
}

/// A part's first line and its rows
fn part(root: &Path, name: &str) -> Value {
    let text = fs::read_to_string(root.join("inputs").join(name)).unwrap();
    let mut lines = text
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap());
    json!({"identity": lines.next().unwrap(), "rows": lines.collect::<Vec<_>>()})
}

fn part_text(part: &Value) -> String {
    let rows = part["rows"].as_array().unwrap();
    std::iter::once(&part["identity"])
        .chain(rows)
        .map(|line| format!("{line}\n"))
        .collect()
}

/// Saves `text` with the receipt a capture on this machine would have left, so that only what
/// it says can refuse it
fn plant(root: &Path, name: &str, text: &str) {
    fs::write(root.join("inputs").join(name), text).unwrap();
    fs::write(receipt(root, text.as_bytes()), []).unwrap();
}

fn receipt(root: &Path, bytes: &[u8]) -> PathBuf {
    root.join(format!(
        "common/warpspec/corpus/{:x}",
        Sha256::digest(bytes)
    ))
}

fn row<'a>(part: &'a mut Value, config: &str, cfg: &str) -> Option<&'a mut Value> {
    part["rows"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["config"] == config && row["cfg"] == cfg)
}

fn model_runs(root: &Path) -> Vec<String> {
    let mut runs: Vec<_> = fs::read_to_string(root.join("runs"))
        .unwrap_or_default()
        .lines()
        .map(str::to_owned)
        .collect();
    runs.sort();
    runs
}

/// Captures both halves, the baseline in two parts and the candidate in three
fn capture_parts(root: &Path) -> Vec<String> {
    let mut names = Vec::new();
    for (side, count) in [("baseline", 2), ("candidate", 3)] {
        succeed(root, &format!("corpus-binary-{side}"));
        for index in 1..=count {
            let step = format!("corpus-{side}-{index}-of-{count}");
            succeed(root, &step);
            names.push(format!("{step}.jsonl"));
        }
    }
    names
}

fn timeout() -> Value {
    json!({"end": "timeout"})
}

/// A captured set of parts that tests break in one place at a time
struct Parts {
    root: PathBuf,
    names: Vec<String>,
}

impl Parts {
    fn refused(&self, reason: &str) {
        let out = run(&self.root, &["--run", "corpus-join"]);
        assert_eq!(out.status.code(), Some(1), "{reason}: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(reason), "{reason}: {stderr}");
        assert!(!self.root.join("inputs/corpus.json").exists(), "{reason}");
    }

    /// The part of `side` that has the model the tests break
    fn holder(&self, side: &str) -> &str {
        self.names
            .iter()
            .filter(|name| name.contains(side))
            .find(|name| row(&mut part(&self.root, name), "cpu", PASSING).is_some())
            .unwrap()
    }

    fn refuse_edit(&self, name: &str, edit: impl Fn(&mut Value), reason: &str) {
        let path = self.root.join("inputs").join(name);
        let before = fs::read(&path).unwrap();
        let mut changed = part(&self.root, name);
        edit(&mut changed);
        plant(&self.root, name, &part_text(&changed));
        self.refused(reason);
        fs::write(path, before).unwrap();
    }
}

#[test]
fn a_comparison_in_parts_equals_the_serial_one_and_refuses_any_other_set() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    let corpus = root.join("inputs/corpus.json");
    succeed(&root, "corpus");
    let serial = saved(&root, "corpus.json");
    let serial_runs = model_runs(&root);
    fs::remove_file(root.join("runs")).unwrap();
    fs::remove_file(&corpus).unwrap();

    let parts = Parts {
        names: capture_parts(&root),
        root: root.clone(),
    };
    let names = &parts.names;
    assert_eq!(model_runs(&root), serial_runs);
    succeed(&root, "corpus-join");
    let joined = saved(&root, "corpus.json");
    for field in ["inputs", "execution", "checks"] {
        assert_eq!(joined[field], serial[field], "{field}");
    }
    let sources: Vec<_> = joined["joined"]["parts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|source| source["name"].as_str().unwrap())
        .collect();
    assert_eq!(sources, *names);
    assert_eq!(joined["joined"]["retried"], json!([]));
    let assembled = run(&root, &["--reuse-corpus", "inputs/corpus.json"]);
    assert_eq!(assembled.status.code(), Some(0), "{assembled:?}");
    fs::remove_file(&corpus).unwrap();
    for name in names {
        let cache = root.join("inputs").join(name).with_extension("cache");
        assert!(!cache.exists(), "{name} left its cache");
    }

    let (baseline, candidate) = (parts.holder("baseline"), parts.holder("candidate"));
    let cpu_row = |part: &Value| {
        let rows = part["rows"].as_array().unwrap();
        rows.iter()
            .position(|row| row["config"] == "cpu" && row["cfg"] == PASSING)
            .unwrap()
    };
    parts.refuse_edit(
        candidate,
        |part| {
            let i = cpu_row(part);
            part["rows"].as_array_mut().unwrap().remove(i);
        },
        &format!("{candidate}: the cpu run of {PASSING} is missing"),
    );
    parts.refuse_edit(
        candidate,
        |part| {
            let twice = part["rows"][cpu_row(part)].clone();
            part["rows"].as_array_mut().unwrap().push(twice);
        },
        &format!("{candidate}: the cpu run of {PASSING} is given twice"),
    );
    parts.refuse_edit(
        candidate,
        |part| row(part, "cpu", PASSING).unwrap()["cfg"] = json!("specifications/Other.cfg"),
        "the cpu run of specifications/Other.cfg is not in its shard",
    );
    let other = json!("a".repeat(40));
    let digest = json!("b".repeat(64));
    for (pointer, value, reason) in [
        ("/binary/commit", &other, "is for another commit"),
        ("/corpus_rev", &other, "ran another Examples revision"),
        ("/binary/sha256", &digest, "ran another candidate binary"),
        ("/plan/costs_sha256", &digest, "follows another shard plan"),
        ("/plan/count", &json!(4), "follows another shard plan"),
        ("/runs", &json!("baseline"), "is for the other release"),
        (
            "/binary/toolchain/rustc",
            &json!("rustc 1.91.0 (stub)"),
            "ran a binary built by another command, rustc or flags",
        ),
    ] {
        // not the first part, which the others are held to
        parts.refuse_edit(
            &names[3],
            |part| *part["identity"].pointer_mut(pointer).unwrap() = value.clone(),
            &format!("{} {reason}", names[3]),
        );
    }
    for (pointer, value) in [
        ("/arguments/cpu", json!(["--cpu"])),
        ("/environment", json!({})),
        ("/threads", json!(2)),
        ("/timeout_secs", json!(60)),
        ("/memory_mib", json!(4096)),
    ] {
        for name in [baseline, candidate] {
            parts.refuse_edit(
                name,
                |part| {
                    let settings = &mut part["identity"]["settings"];
                    *settings.pointer_mut(pointer).unwrap() = value.clone();
                },
                "ran with other arguments, environment, threads, limits or cache",
            );
        }
    }
    parts.refuse_edit(
        baseline,
        |part| part["identity"]["models"][PASSING] = json!("other.tla"),
        "ran another spec/config inventory",
    );

    // a real lost answer: the candidate's own report says it stopped
    let stop = |part: &mut Value| {
        let run = &mut row(part, "cpu", PASSING).unwrap()["run"];
        let mut report: Value = serde_json::from_str(run["report"].as_str().unwrap()).unwrap();
        report["result"] = json!("stopped");
        report["exit_code"] = json!(1);
        report["stats"] = Value::Null;
        report["error"] = json!({"kind": "capacity"});
        *run = json!({"end": "report", "exit_code": 1, "report": report.to_string()});
    };
    parts.refuse_edit(
        candidate,
        stop,
        &format!("cpu corpus answer for {PASSING}: an answer that agreed with TLC is gone"),
    );
    // the same stop where the baseline only ran out of memory is no answer lost for certain,
    // and is refused under its own name. Where the baseline stops too, nothing was lost
    let path = root.join("inputs").join(baseline);
    let before = fs::read(&path).unwrap();
    let (mut limited, mut stops_too) = (part(&root, baseline), part(&root, baseline));
    row(&mut limited, "cpu", PASSING).unwrap()["run"] = json!({"end": "memory"});
    plant(&root, baseline, &part_text(&limited));
    parts.refuse_edit(
        candidate,
        stop,
        &format!(
            "cpu corpus run of {PASSING}: the candidate stopped (capacity) where the baseline \
             reached the memory limit, and no accepted stop covers it"
        ),
    );
    stop(&mut stops_too);
    plant(&root, baseline, &part_text(&stops_too));
    let candidate_path = root.join("inputs").join(candidate);
    let candidate_before = fs::read_to_string(&candidate_path).unwrap();
    let mut stopped = part(&root, candidate);
    stop(&mut stopped);
    plant(&root, candidate, &part_text(&stopped));
    succeed(&root, "corpus-join");
    fs::remove_file(&corpus).unwrap();
    fs::write(&path, before).unwrap();

    // a cut-off row, an edited answer that is otherwise consistent, and an edited checksum
    let text = candidate_before;
    plant(&root, candidate, &text[..text.len() - 20]);
    parts.refused(&format!("{candidate}: its last row is cut off"));
    let cut = text[..text.len() - 1].rfind('\n').unwrap() + 1;
    plant(&root, candidate, &text[..cut]);
    parts.refused("is missing");
    let edited = text.replacen("\"wall_ms\":", "\"wall_ms\":1", 1);
    fs::write(&candidate_path, edited).unwrap();
    parts.refused(&format!("{candidate}: no matching capture checksum"));
    fs::write(&candidate_path, &text).unwrap();
    let (kept, moved) = (receipt(&root, text.as_bytes()), root.join("moved"));
    fs::rename(&kept, &moved).unwrap();
    parts.refused(&format!("{candidate}: no matching capture checksum"));
    fs::rename(moved, kept).unwrap();

    // a shard given twice, and one not given at all
    let again = root.join("inputs/corpus-candidate-9-of-9.jsonl");
    fs::copy(root.join("inputs").join(&names[3]), &again).unwrap();
    parts.refused("corpus-candidate-9-of-9.jsonl gives shard 2 twice");
    fs::remove_file(again).unwrap();
    let shard = root.join("inputs").join(&names[3]);
    fs::rename(&shard, root.join("aside")).unwrap();
    parts.refused(&format!("{} is missing", names[3]));
    fs::rename(root.join("aside"), &shard).unwrap();
    succeed(&root, "corpus-join");
}

#[test]
fn a_timeout_that_could_lose_an_answer_is_tried_once_more_on_the_joining_machine() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    let parts = Parts {
        names: capture_parts(&root),
        root: root.clone(),
    };
    let corpus = root.join("inputs/corpus.json");
    let (baseline, candidate) = (parts.holder("baseline"), parts.holder("candidate"));
    let set = |name: &str, ends: &[(&str, Value)]| {
        let mut changed = part(&root, name);
        for (config, end) in ends {
            row(&mut changed, config, PASSING).unwrap()["run"] = end.clone();
        }
        plant(&root, name, &part_text(&changed));
    };
    // cpu: only the candidate timed out. jit: only the baseline did, and nothing can be lost
    set(candidate, &[("cpu", timeout())]);
    set(baseline, &[("jit", timeout())]);
    fs::remove_file(root.join("runs")).unwrap();
    let out = succeed(&root, "corpus-join");
    let cfg = root.join("corpus/examples").join(PASSING);
    assert_eq!(model_runs(&root), [format!("cpu {}", cfg.display())]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let note =
        format!("note: 1 jit baseline runs reached the time limit and gave no answer: {PASSING}");
    assert!(stderr.contains(&note), "{stderr}");
    let joined = saved(&root, "corpus.json");
    assert_eq!(
        joined["joined"]["retried"],
        json!([format!("cpu candidate {PASSING}")])
    );
    let row_of = |config: &str| joined["checks"][config]["rows"][PASSING].clone();
    assert_eq!(row_of("cpu")["candidate"], row_of("cpu")["baseline"]);
    assert_eq!(row_of("jit")["baseline"], json!({"result": "timeout"}));
    fs::remove_file(&corpus).unwrap();

    // both timed out: the baseline's second try answers here, and the candidate's does too
    set(baseline, &[("cpu", timeout())]);
    fs::remove_file(root.join("runs")).unwrap();
    succeed(&root, "corpus-join");
    assert_eq!(model_runs(&root).len(), 2);
    let retried = saved(&root, "corpus.json")["joined"]["retried"].clone();
    assert_eq!(
        retried,
        json!([
            format!("cpu baseline {PASSING}"),
            format!("cpu candidate {PASSING}")
        ])
    );
    fs::remove_file(&corpus).unwrap();
    // a second try that gives nothing loses the answer
    fs::write(root.join("broken"), format!("cpu {PASSING} silent\n")).unwrap();
    parts.refused(&format!("cpu candidate run of {PASSING}: no report"));
    fs::remove_file(root.join("broken")).unwrap();

    // second tries made ahead run exactly the part's timeouts and spare the join the baseline's
    let step = baseline
        .trim_end_matches(".jsonl")
        .replace("baseline-", "baseline-again-");
    let again = format!("{step}.jsonl");
    fs::remove_file(root.join("runs")).unwrap();
    succeed(&root, &step);
    let made = model_runs(&root);
    assert_eq!(
        made,
        ["cpu", "jit"].map(|config| format!("{config} {}", cfg.display()))
    );
    fs::remove_file(root.join("runs")).unwrap();
    succeed(&root, "corpus-join");
    assert_eq!(model_runs(&root), [format!("cpu {}", cfg.display())]);
    let joined = saved(&root, "corpus.json");
    assert_eq!(
        joined["checks"]["jit"]["rows"][PASSING]["baseline"]["result"],
        "answer"
    );
    fs::remove_file(&corpus).unwrap();

    // another machine's second try says nothing here, so the join makes its own
    let before = fs::read_to_string(root.join("inputs").join(&again)).unwrap();
    let mut elsewhere = part(&root, &again);
    elsewhere["identity"]["hardware_sha256"] = json!("b".repeat(64));
    plant(&root, &again, &part_text(&elsewhere));
    fs::remove_file(root.join("runs")).unwrap();
    succeed(&root, "corpus-join");
    assert_eq!(model_runs(&root).len(), 2);
    fs::remove_file(&corpus).unwrap();
    plant(&root, &again, &before);

    parts.refuse_edit(
        &again,
        |part| part["rows"][0]["config"] = json!("default"),
        &format!("{again}: the default run of {PASSING} was no timeout"),
    );
    parts.refuse_edit(
        &again,
        |part| {
            let twice = part["rows"][0].clone();
            part["rows"].as_array_mut().unwrap().push(twice);
        },
        "is given twice",
    );
    set(baseline, &[("default", timeout())]);
    parts.refused(&format!("{again} tries the runs of another baseline again"));
}

#[test]
fn an_interrupted_part_keeps_its_finished_runs_and_resumes_only_what_it_wrote() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    succeed(&root, "corpus-binary-candidate");
    let (step, name) = ("corpus-candidate-1-of-3", "corpus-candidate-1-of-3.jsonl");
    succeed(&root, step);
    let whole = part(&root, name);
    let path = root.join("inputs").join(name);
    let again = run(&root, &["--run", step]);
    assert_eq!(again.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&again.stderr);
    assert!(
        stderr.contains("is complete or was not started here"),
        "{stderr}"
    );
    fs::remove_file(&path).unwrap();
    fs::remove_file(root.join("runs")).unwrap();

    // the collector dies in the middle of its tenth run
    let rows = whole["rows"].as_array().unwrap();
    let victim = &rows[9];
    let (config, cfg) = (
        victim["config"].as_str().unwrap(),
        victim["cfg"].as_str().unwrap(),
    );
    fs::write(root.join("broken"), format!("{config} {cfg} die\n")).unwrap();
    let died = run(&root, &["--run", step]);
    assert_eq!(died.status.code(), None, "{died:?}");
    fs::remove_file(root.join("broken")).unwrap();
    let key = |row: &Value| (row["config"].clone(), row["cfg"].clone());
    let keys =
        |part: &Value| -> Vec<_> { part["rows"].as_array().unwrap().iter().map(key).collect() };
    assert_eq!(keys(&part(&root, name)), keys(&whole)[..9]);

    // an edited row, and a part of another setting, are not taken up
    let resume_refused = |text: &str, reason: &str| {
        let before = fs::read_to_string(&path).unwrap();
        fs::write(&path, text).unwrap();
        let out = run(&root, &["--run", step]);
        assert_eq!(out.status.code(), Some(1), "{reason}: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(reason), "{reason}: {stderr}");
        fs::write(&path, before).unwrap();
    };
    let text = fs::read_to_string(&path).unwrap();
    resume_refused(
        &text.replacen("\"distinct\\\":", "\"distinct\\\":1", 1),
        "changed since it was interrupted",
    );
    let binary = root.join("inputs/corpus-binary-candidate");
    let record = fs::read_to_string(binary.with_extension("json")).unwrap();
    let bytes = fs::read(&binary).unwrap();
    let other = [bytes.as_slice(), b"\n# another build\n"].concat();
    fs::write(&binary, &other).unwrap();
    let mut changed: Value = serde_json::from_str(&record).unwrap();
    changed["sha256"] = json!(format!("{:x}", Sha256::digest(&other)));
    fs::write(binary.with_extension("json"), changed.to_string()).unwrap();
    resume_refused(&text, "was started with another binary");
    fs::write(&binary, bytes).unwrap();
    fs::write(binary.with_extension("json"), record).unwrap();

    // it runs the open run and the rest again, and drops what an interrupted write left
    fs::remove_file(root.join("runs")).unwrap();
    fs::write(&path, format!("{text}{{\"config\":\"cp")).unwrap();
    succeed(&root, step);
    assert_eq!(keys(&part(&root, name)), keys(&whole));
    assert_eq!(model_runs(&root).len(), rows.len() - 9);
}

#[test]
fn no_part_runs_a_binary_without_its_own_build_record() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    for (side, other) in [("baseline", "candidate"), ("candidate", "baseline")] {
        let binary = root.join(format!("inputs/corpus-binary-{side}"));
        let record = binary.with_extension("json");
        let step = format!("corpus-{side}-1-of-2");
        let refused = |reason: &str| {
            let out = run(&root, &["--run", &step]);
            assert_eq!(out.status.code(), Some(1), "{reason}: {out:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(stderr.contains(reason), "{reason}: {stderr}");
            assert!(!root.join("runs").exists(), "{reason}: a model ran");
            assert!(!root.join(format!("inputs/{step}.jsonl")).exists());
        };
        fs::copy(root.join("bin/check"), &binary).unwrap();
        refused(&format!("the {side} binary has no readable build record"));
        fs::remove_file(&binary).unwrap();

        succeed(&root, &format!("corpus-binary-{side}"));
        let saved = fs::read(&record).unwrap();
        let right: Value = serde_json::from_slice(&saved).unwrap();
        let commit = match other {
            "baseline" => release::PREVIOUS,
            _ => CANDIDATE,
        };
        for (field, value, reason) in [
            ("commit", json!(commit), "was built from"),
            (
                "command",
                json!(["build", "-p", "warpspec"]),
                "was not built with cargo build --locked --release -p warpspec",
            ),
            ("arch", json!("other"), "is for another platform"),
            (
                "sha256",
                json!("b".repeat(64)),
                "differs from its build record",
            ),
        ] {
            let mut wrong = right.clone();
            wrong[field] = value;
            fs::write(&record, wrong.to_string()).unwrap();
            refused(&format!("the {side} binary {reason}"));
        }
        fs::write(&record, &saved).unwrap();
        // the record of one build does not cover another file
        let bytes = fs::read(&binary).unwrap();
        fs::write(&binary, "#!/bin/sh\nexit 0\n").unwrap();
        refused(&format!("the {side} binary differs from its build record"));
        fs::write(&binary, bytes).unwrap();
    }
}

#[test]
fn a_github_run_gives_only_the_parts_it_can_vouch_for() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    setup(&root);
    let names = capture_parts(&root);
    let inputs = root.join("inputs");
    for (run, side) in [("run-14", "candidate"), ("run-15", "baseline")] {
        // one artifact for each part, and its own copy of the binary in each
        for name in names.iter().filter(|name| name.contains(side)) {
            let to = root.join(run).join(name.trim_end_matches(".jsonl"));
            fs::create_dir_all(&to).unwrap();
            fs::rename(inputs.join(name), to.join(name)).unwrap();
            fs::write(to.join("log.txt"), "not a part").unwrap();
            for binary in [
                format!("corpus-binary-{side}"),
                format!("corpus-binary-{side}.json"),
            ] {
                fs::copy(inputs.join(&binary), to.join(&binary)).unwrap();
            }
            let binary = to.join(format!("corpus-binary-{side}"));
            fs::set_permissions(binary, fs::Permissions::from_mode(0o644)).unwrap();
        }
        fs::remove_file(inputs.join(format!("corpus-binary-{side}"))).unwrap();
        fs::remove_file(inputs.join(format!("corpus-binary-{side}.json"))).unwrap();
    }
    // the runner's machine is not this one and left no receipt here
    fs::remove_dir_all(root.join("common/warpspec/corpus")).unwrap();

    let refused = |id: u32, envs: &[(&str, &str)], reason: &str| {
        let out = run_with(&root, &["--run", &format!("corpus-import-{id}")], envs);
        assert_eq!(out.status.code(), Some(1), "{reason}: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(reason), "{reason}: {stderr}");
    };
    refused(
        14,
        &[("RUN_SHA", &"a".repeat(40))],
        "workflow run 14 is not a Corpus shards run on",
    );
    refused(
        14,
        &[("CONCLUSION", "failure")],
        "workflow run 14 did not succeed",
    );
    assert!(!inputs.join("corpus-binary-candidate").exists());

    // another workflow cannot vouch for the candidate, only for the release nothing here changes
    let moved = root.join("run-14/corpus-candidate-1-of-3");
    let foreign = root.join("run-15/candidate");
    fs::rename(&moved, &foreign).unwrap();
    refused(15, &[], "workflow run 15 is not a Corpus shards run on");
    fs::rename(foreign, moved).unwrap();

    let first = fs::read(root.join("run-15/corpus-baseline-1-of-2").join(&names[0])).unwrap();
    let mut again: Value =
        serde_json::from_slice(first.split(|&byte| byte == b'\n').next().unwrap()).unwrap();
    again["runs"] = json!({"baseline_again": {"first_sha256": "b".repeat(64)}});
    let extra = root.join("run-15/again");
    fs::create_dir(&extra).unwrap();
    fs::write(
        extra.join("corpus-baseline-again-1-of-2.jsonl"),
        format!("{again}\n"),
    )
    .unwrap();
    refused(15, &[], "second tries count only on the machine that joins");
    fs::remove_dir_all(extra).unwrap();

    succeed(&root, "corpus-import-14");
    succeed(&root, "corpus-import-15");
    succeed(&root, "corpus-join");

    // jobs that built different binaries do not make one half
    let other = root.join("run-15/corpus-baseline-2-of-2/corpus-binary-baseline");
    fs::write(other, "another build").unwrap();
    refused(15, &[], "corpus-binary-baseline differs from the one here");
}
