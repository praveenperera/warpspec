//! `warpspec check --gpu-report`: whether this build's GPU backend can check a spec, every
//! blocker with its place, and this machine's GPU, on a machine with none. The JSON form is
//! checked against its published contract, docs/schema/gpu-report-v1.json, closed as
//! tests/schema.rs closes check-v1.json, so a field added without the schema fails here

#[path = "support/harness.rs"]
mod harness;

use std::process::Output;

use serde_json::{Value, json};

use harness::{json, repo, stdout, warpspec};

/// The GPU backend this build reports on, as the text names it
const BACKEND: &str = if cfg!(all(feature = "metal", target_os = "macos")) {
    "Metal"
} else {
    "CUDA"
};

/// The device lines of a machine whose GPU `WARPSPEC_NO_GPU` keeps off
const NO_DEVICE: &str = "device: none usable: WARPSPEC_NO_GPU is set\n  to use a GPU here: unset WARPSPEC_NO_GPU (it keeps every check off the GPU)\n";

/// Runs `warpspec check SPEC --gpu-report ARGS` with no GPU usable
fn report(spec: &str, args: &[&str]) -> Output {
    warpspec(&[&["check", spec, "--gpu-report"], args].concat())
        .env("WARPSPEC_NO_GPU", "1")
        .env("CUDA_VISIBLE_DEVICES", "")
        .output()
        .expect("run warpspec")
}

/// The published schema, every object limited to the keys it lists
fn validator() -> jsonschema::Validator {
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
    let text = std::fs::read_to_string(repo().join("docs/schema/gpu-report-v1.json"))
        .expect("read the schema");
    let mut schema: Value = serde_json::from_str(&text).expect("the schema is JSON");
    close(&mut schema);
    jsonschema::draft202012::new(&schema).expect("the schema compiles")
}

/// The `--json` report of `spec`, after its exit code and schema are checked
fn report_json(spec: &str, args: &[&str]) -> Value {
    let out = report(spec, &[args, &["--json"]].concat());
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    let errors: Vec<String> = validator().iter_errors(&v).map(|e| e.to_string()).collect();
    assert!(errors.is_empty(), "{errors:#?}\n{v:#}");
    v
}

/// The device object of a machine whose GPU `WARPSPEC_NO_GPU` keeps off
fn no_device() -> Value {
    json!({
        "usable": false,
        "name": null,
        "blocker": {
            "kind": "device",
            "subject": { "kind": "env", "name": "WARPSPEC_NO_GPU" },
            "location": null,
            "reason": "WARPSPEC_NO_GPU is set",
            "hint": "unset WARPSPEC_NO_GPU (it keeps every check off the GPU)",
        },
    })
}

#[test]
fn an_eligible_spec_is_eligible_on_a_machine_without_a_gpu() {
    let spec = "tests/specs/Coverage.tla";
    let out = report(spec, &[]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert_eq!(
        stdout(&out),
        format!("GPU eligible: yes ({BACKEND})\n{NO_DEVICE}")
    );

    let v = report_json(spec, &[]);
    assert_eq!(v["kind"], "gpu_report", "{v}");
    assert_eq!(v["backend"], BACKEND.to_lowercase(), "{v}");
    assert_eq!(v["eligible"], true, "{v}");
    assert_eq!(v["blockers"], json!([]), "{v}");
    assert_eq!(v["device"], no_device(), "{v}");
    let abs = |p: &str| repo().join(p).to_string_lossy().into_owned();
    assert_eq!(v["spec"], abs(spec), "{v}");
    assert_eq!(v["cfg"], abs("tests/specs/Coverage.cfg"), "{v}");

    // a flag the GPU searches lack keeps the same spec off them
    let v = report_json(spec, &["--continue"]);
    assert_eq!(v["eligible"], false, "{v}");
    assert_eq!(
        v["blockers"],
        json!([{
            "kind": "mode",
            "subject": { "kind": "flag", "name": "--continue" },
            "location": null,
            "reason": "--continue searches on the CPU; the GPU searches stop at the first violation",
            "hint": "drop --continue to stop at the first violation on the GPU",
        }]),
        "{v}"
    );
    let v = report_json(spec, &["--fp128"]);
    assert_eq!(v["eligible"], false, "{v}");
    assert_eq!(
        v["blockers"],
        json!([{
            "kind": "mode",
            "subject": { "kind": "flag", "name": "--fp128" },
            "location": null,
            "reason": "--fp128 keys the visited set on 128-bit fingerprints, which the GPU searches do not",
            "hint": "drop --fp128 to search on the GPU with 64-bit fingerprints",
        }]),
        "{v}"
    );
}

/// A spec two pre-lowering checks refuse lists both, each with its place, not just the first
#[test]
fn a_blocked_spec_lists_every_blocker_with_its_place() {
    let spec = "tests/specs/GpuReportBlocked.tla";
    let out = report(spec, &[]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let text = stdout(&out);
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(
        lines[0],
        format!("GPU eligible: no ({BACKEND}): 2 blockers"),
        "{text}"
    );
    assert!(
        lines[1].starts_with("  - variable `q` holds handles into the interned-value arena")
            && lines[1].ends_with("(GpuReportBlocked.tla:7:10)"),
        "{text}"
    );
    assert!(
        lines[2].starts_with("    to run on the GPU: bound `q`'s shape"),
        "{text}"
    );
    assert!(
        lines[3].starts_with("  - `PrintT` is a CPU-only runtime builtin")
            && lines[3].ends_with("(GpuReportBlocked.tla:11:12)"),
        "{text}"
    );
    assert_eq!(
        lines[4], "    to run on the GPU: remove the PrintT calls",
        "{text}"
    );
    assert!(text.ends_with(NO_DEVICE), "{text}");
    assert_eq!(lines.len(), 7, "{text}");

    let v = report_json(spec, &[]);
    assert_eq!(v["eligible"], false, "{v}");
    let file = repo().join(spec).to_string_lossy().into_owned();
    let placed: Vec<(&str, &str, &str, &str, u64, u64)> = v["blockers"]
        .as_array()
        .expect("blockers")
        .iter()
        .map(|b| {
            (
                b["kind"].as_str().expect("kind"),
                b["subject"]["kind"].as_str().expect("subject kind"),
                b["subject"]["name"].as_str().expect("subject"),
                b["location"]["file"].as_str().expect("file"),
                b["location"]["line"].as_u64().expect("line"),
                b["location"]["column"].as_u64().expect("column"),
            )
        })
        .collect();
    assert_eq!(
        placed,
        [
            ("interned_handle", "variable", "q", file.as_str(), 7, 10),
            (
                "cpu_only_builtin",
                "operator",
                "PrintT",
                file.as_str(),
                11,
                12
            ),
        ],
        "{v}"
    );
    assert_eq!(v["device"], no_device(), "{v}");
}

/// A spec that stops a check stops the report with the check's report and exit code
#[test]
fn a_spec_that_does_not_parse_keeps_the_checks_exit_code() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("Bad.tla");
    std::fs::write(
        &spec,
        "---- MODULE Bad ----\nVARIABLE x\nInit == x =\nNext == x' = x\n====\n",
    )
    .expect("write the spec");
    std::fs::write(dir.path().join("Bad.cfg"), "INIT Init\nNEXT Next\n").expect("write the cfg");
    let spec = spec.to_str().expect("utf-8 path");

    let out = report(spec, &[]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(150), "{text}");
    assert!(
        text.starts_with("warpspec: spec: parse error in module Bad at line 3"),
        "{text}"
    );

    let out = report(spec, &["--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(150), "{v}");
    assert_eq!(v["exit_code"], 150, "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "spec", "{v}");
    assert!(
        v.get("kind").is_none(),
        "a check's report, not a GPU report: {v}"
    );
}

/// The report performs none of a spec's effects, so a process an ASSUME needs the output of
/// leaves it unable to decide, and the process never runs
#[test]
fn a_spec_whose_assume_runs_a_process_is_refused_without_running_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("Exec.tla"),
        "---- MODULE Exec ----\nEXTENDS Naturals, IOUtils\nVARIABLE x\n\
         ASSUME IOExec(<<\"sh\", \"-c\", \"touch ran\">>).exitValue = 0\n\
         Init == x = 0\nNext == x' = x\n====\n",
    )
    .expect("write the spec");
    std::fs::write(dir.path().join("Exec.cfg"), "INIT Init\nNEXT Next\n").expect("write the cfg");
    let out = warpspec(&["check", "Exec.tla", "--gpu-report", "--json"])
        .current_dir(dir.path())
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "usage", "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.starts_with("--gpu-report cannot tell")),
        "{v}"
    );
    assert!(!dir.path().join("ran").exists(), "the report ran IOExec");
}

/// The report checks nothing, so the flags that pick how a check runs or what it writes are
/// refused beside it
#[test]
fn flags_for_running_a_check_are_refused_beside_the_report() {
    for flag in ["--cpu", "--gpu", "--build-only", "--coverage"] {
        let out = report("tests/specs/Coverage.tla", &[flag]);
        assert_eq!(out.status.code(), Some(1), "{flag}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains(&format!(
                "the argument '--gpu-report' cannot be used with '{flag}'"
            )),
            "{flag}: {err}"
        );
    }
}

/// A cfg's `_POSSIBLE` predicates send a check to the CPU, whose labeled search counts them,
/// so the report names each one as a blocker
#[test]
fn a_cfg_with_possible_predicates_is_blocked() {
    let v = report_json("tests/specs/tlc/LaterAction.tla", &[]);
    assert_eq!(v["eligible"], false, "{v}");
    let possible: Vec<(&str, &str, &str)> = v["blockers"]
        .as_array()
        .expect("blockers")
        .iter()
        .filter(|b| {
            b["reason"]
                .as_str()
                .is_some_and(|r| r.contains("_POSSIBLE"))
        })
        .map(|b| {
            (
                b["kind"].as_str().expect("kind"),
                b["subject"]["kind"].as_str().expect("subject kind"),
                b["subject"]["name"].as_str().expect("subject"),
            )
        })
        .collect();
    assert_eq!(
        possible,
        [("mode", "operator", "Seen"), ("mode", "operator", "Never")],
        "{v}"
    );
}

/// The GPU's simulation kernels check no PROPERTY on a behavior, so a check sends a
/// simulation of a model with one to the CPU, and the report says so; without `--simulate` the
/// liveness pass runs on the GPU
#[test]
fn a_simulation_with_properties_is_blocked() {
    let spec = "tests/specs/tlc/Counter.tla";
    let cfg = "tests/specs/tlc/CounterLiveness.cfg";
    let v = report_json(spec, &[cfg, "--simulate", "--seed", "1"]);
    assert_eq!(v["eligible"], false, "{v}");
    let blocked: Vec<(&str, &str, &str)> = v["blockers"]
        .as_array()
        .expect("blockers")
        .iter()
        .map(|b| {
            (
                b["kind"].as_str().expect("kind"),
                b["subject"]["kind"].as_str().expect("subject kind"),
                b["subject"]["name"].as_str().expect("subject"),
            )
        })
        .collect();
    assert_eq!(blocked, [("liveness", "property", "ReachesFive")], "{v}");
    let v = report_json(spec, &[cfg]);
    assert_eq!(v["eligible"], true, "{v}");
}

/// `WARPSPEC_ARCH` builds for an arch without looking for a GPU, so the report names no device
#[test]
fn an_arch_override_names_no_device() {
    if cfg!(all(feature = "metal", target_os = "macos")) {
        return;
    }
    let out = warpspec(&[
        "check",
        "tests/specs/Coverage.tla",
        "--gpu-report",
        "--json",
    ])
    .env_remove("WARPSPEC_NO_GPU")
    .env("CUDA_VISIBLE_DEVICES", "")
    .env("WARPSPEC_ARCH", "sm_80")
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(
        v["device"],
        json!({
            "usable": false,
            "name": null,
            "blocker": {
                "kind": "device",
                "subject": { "kind": "env", "name": "WARPSPEC_ARCH" },
                "location": null,
                "reason": "WARPSPEC_ARCH=sm_80 builds for that arch without looking for a GPU",
                "hint": "unset WARPSPEC_ARCH to probe this machine's GPU",
            },
        }),
        "{v}"
    );
}

/// Flags a check refuses together stop the report with the check's usage error
#[test]
fn flags_a_check_refuses_together_stop_the_report() {
    let out = report(
        "tests/specs/Coverage.tla",
        &["--continue", "--compact", "64"],
    );
    let text = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(
        text.contains("--continue keeps the visited set in the fingerprint table"),
        "{text}"
    );
}

#[test]
fn a_code_limit_hint_names_the_limit_that_keeps_the_set_packed() {
    let spec = "tests/specs/GpuReportCap.tla";
    let args = ["--max-code-mb", "1"];
    let v = report_json(spec, &args);
    assert_eq!(v["blockers"][0]["kind"], "interned_handle", "{v}");
    let hint = "raise --max-code-mb to 2 to keep `s` packed";
    assert_eq!(v["blockers"][0]["hint"], hint, "{v}");
    assert!(stdout(&report(spec, &args)).contains(&format!("to run on the GPU: {hint}")));
    let packed = report_json(spec, &["--max-code-mb", "2"]);
    assert_eq!(packed["eligible"], true, "{packed}");
    let shape = report_json("tests/specs/GpuReportBlocked.tla", &[]);
    assert_eq!(shape["blockers"][0]["kind"], "interned_handle");
    assert!(
        !shape["blockers"][0]["hint"]
            .as_str()
            .unwrap()
            .contains("--max-code-mb")
    );
}
