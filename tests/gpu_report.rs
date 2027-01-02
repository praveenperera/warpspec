//! `warpspec check --gpu-report`: whether a GPU backend can check a spec, every
//! blocker with its place, and this machine's GPU, on a machine with none. The JSON form is
//! checked against its published contract, docs/schema/gpu-report-v1.json, closed as
//! tests/schema.rs closes check-v1.json, so a field added without the schema fails here

#[path = "support/harness.rs"]
mod harness;

use std::process::Output;

use serde_json::{Value, json};

use harness::{below_heading, json, repo, stdout, warpspec};

/// The GPU backend this build reports on unless asked for one, as the text names it
const BACKEND: &str = if cfg!(all(feature = "metal", target_os = "macos")) {
    "Metal"
} else {
    "CUDA"
};

/// A spec the pipeline compiles for the GPU
const ELIGIBLE: &str = "tests/specs/ContinueGrid.tla";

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
    valid(&report(spec, &[args, &["--json"]].concat()))
}

/// The report `out` printed as JSON, after its exit code and schema are checked
fn valid(out: &Output) -> Value {
    let v = json(out);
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
    let spec = ELIGIBLE;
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
    assert_eq!(v["cfg"], abs("tests/specs/ContinueGrid.cfg"), "{v}");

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

/// Every system gives the same report of a GPU, whichever one it has. The answers below are the
/// ones a Mac must give for its own GPU too, and a forced check there must stop for the same
/// reason or only for want of a device, so another system's Metal report stands for a Mac's
#[test]
fn every_system_gives_the_report_of_either_gpu() {
    type Blockers = &'static [(&'static str, Option<&'static str>)];
    let cases: [(&str, &str, Blockers); 3] = [
        (
            "tests/specs/ContinueGrid.tla",
            "tests/specs/ContinueGrid.cfg",
            &[],
        ),
        (
            "tests/specs/GpuReportBlocked.tla",
            "tests/specs/GpuReportBlocked.cfg",
            &[
                ("interned_handle", Some("q")),
                ("cpu_only_builtin", Some("PrintT")),
            ],
        ),
        (
            "specs/regress/ViewEvalError.tla",
            "specs/regress/ViewEvalErrorInit.cfg",
            &[("unsupported_construct", None)],
        ),
    ];
    for (spec, cfg, expected) in cases {
        for (value, title) in [("cuda", "CUDA"), ("metal", "Metal")] {
            let ask = format!("--gpu-report={value}");
            let run = |args: &[&str]| {
                warpspec(&[&["check", spec, cfg, &ask], args].concat())
                    .env("WARPSPEC_NO_GPU", "1")
                    .output()
                    .expect("run warpspec")
            };
            let v = json(&run(&["--json"]));
            assert_eq!(v["backend"], value, "{spec}: {v}");
            assert_eq!(v["eligible"], expected.is_empty(), "{spec} {value}: {v}");
            let found: Vec<(&str, Option<&str>)> = v["blockers"]
                .as_array()
                .expect("blockers")
                .iter()
                .map(|b| {
                    (
                        b["kind"].as_str().expect("kind"),
                        b["subject"]["name"].as_str(),
                    )
                })
                .collect();
            assert_eq!(found, expected, "{spec} {value}: {v}");
            let text = stdout(&run(&[]));
            let first = text.lines().next().expect("a report");
            let answer = if expected.is_empty() { "yes" } else { "no" };
            assert!(
                first.starts_with(&format!("GPU eligible: {answer} ({title})")),
                "{spec}: {text}"
            );
            if title != BACKEND {
                continue;
            }
            assert_eq!(report_json(spec, &[cfg]), v, "{spec}");
            let check = warpspec(&["check", spec, cfg, "--gpu", "--json"])
                .env("WARPSPEC_NO_GPU", "1")
                .output()
                .expect("run warpspec");
            let check = json(&check);
            assert_eq!(check["result"], "stopped", "{spec}: {check}");
            match expected.first() {
                None => assert_eq!(check["error"]["kind"], "gpu_unavailable", "{spec}: {check}"),
                Some((kind, _)) => assert_eq!(
                    check["gpu_ineligible"]["blockers"][0]["kind"], *kind,
                    "{spec}: {check}"
                ),
            }
        }
    }
}

/// The GPU is part of the flag, so a spec after a bare `--gpu-report` stays the spec, and
/// `WARPSPEC_CUDA_BACKEND` picks among CUDA's compilers without turning a Metal report into one
#[test]
fn the_report_takes_its_gpu_after_an_equals_sign() {
    let run = |args: &[&str]| {
        warpspec(args)
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CUDA_BACKEND", "nvrtc")
            .output()
            .expect("run warpspec")
    };
    let v = json(&run(&["check", "--gpu-report", ELIGIBLE, "--json"]));
    assert_eq!(v["eligible"], true, "{v}");
    assert_eq!(v["backend"], "cuda", "{v}");
    let v = json(&run(&["check", "--gpu-report=metal", ELIGIBLE, "--json"]));
    assert_eq!(v["eligible"], true, "{v}");
    assert_eq!(v["backend"], "metal", "{v}");

    let out = run(&["check", ELIGIBLE, "--gpu-report=vulkan"]);
    assert_eq!(out.status.code(), Some(1), "{}", stdout(&out));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("[possible values: cuda, metal]"), "{err}");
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

/// A flag has no place in the spec, and one blocker is counted in the singular
#[test]
fn one_blocker_is_counted_in_the_singular() {
    let out = report(ELIGIBLE, &["--continue"]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert_eq!(
        stdout(&out),
        format!(
            "GPU eligible: no ({BACKEND}): 1 blocker\n  \
             - --continue searches on the CPU; the GPU searches stop at the first violation\n    \
             to run on the GPU: drop --continue to stop at the first violation on the GPU\n{NO_DEVICE}"
        )
    );
}

/// Each builtin that keeps a model on the CPU is named with its place, why and what to remove,
/// and asking for its Metal source writes no file
#[test]
fn the_report_names_each_builtin_that_keeps_a_model_off_the_gpu() {
    let spec = "specs/regress/RuntimePrint.tla";
    let v = report_json(spec, &["specs/regress/RuntimePrint.cfg"]);
    let file = repo().join(spec).to_string_lossy().into_owned();
    let blocker = |name: &str, line: u64| {
        json!({
            "kind": "cpu_only_builtin",
            "subject": { "kind": "operator", "name": name },
            "location": { "file": file, "line": line, "column": 12 },
            "reason": format!(
                "`{name}` is a CPU-only runtime builtin: it prints as states are explored, \
                 which the {BACKEND} kernels do not"
            ),
            "hint": format!("remove the {name} calls"),
        })
    };
    assert_eq!(
        v["blockers"],
        json!([blocker("PrintT", 7), blocker("Print", 10)]),
        "{v}"
    );

    let dir = tempfile::tempdir().expect("temp dir");
    let (rust, msl) = (dir.path().join("model.rs"), dir.path().join("model.metal"));
    let out = warpspec(&["gen", spec, "specs/regress/RuntimePrint.cfg"])
        .arg(&rust)
        .arg("--emit-msl")
        .arg(&msl)
        .output()
        .expect("run warpspec");
    let text = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("no effects"), "{text}");
    assert!(
        !msl.exists() && !rust.exists(),
        "a refused model was written"
    );
}

/// A blocker's place is the module's own declaration or definition of the name, not the LET
/// local or the proof's DEFINE of the same name before it
#[test]
fn a_blocker_names_the_top_level_declaration_and_definition() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("Places.tla");
    std::fs::write(
        &spec,
        r"---- MODULE Places ----
EXTENDS Naturals
VARIABLES x,
  box
Inc(n) == n + 1
Local == LET Seen == x
         IN Seen >= 0
THEOREM Holds == x = x
  <1>1. DEFINE Seen == 1
  <1> QED
Seen == x = Inc(1)
Init == x = 0 /\ box = <<0>>
Next == /\ x < 2
        /\ x' = Inc(x)
        /\ box' = IF x = 0 THEN {box} ELSE [a |-> box]
====
",
    )
    .expect("write the spec");
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Local\n_POSSIBLE Seen\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    let v = report_json(spec.to_str().expect("utf-8 path"), &[]);
    let places: Vec<_> = v["blockers"]
        .as_array()
        .expect("blockers")
        .iter()
        .map(|b| {
            let at = &b["location"];
            (&b["subject"]["name"], &at["line"], &at["column"])
        })
        .collect();
    assert_eq!(
        places,
        [
            (&json!("Seen"), &json!(11), &json!(1)),
            (&json!("box"), &json!(4), &json!(3)),
        ],
        "{v}"
    );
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
    let text = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(150), "{text}");
    assert!(
        text.starts_with("spec: parse error in module Bad at line 3"),
        "{text}"
    );
    let check = warpspec(&["check", spec]).output().expect("run warpspec");
    assert_eq!(check, out);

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

/// A file an ASSUME writes does not keep the report from judging the model, and the report
/// writes none, even where a later definition reads the file back
#[test]
fn a_spec_whose_assume_writes_a_file_is_judged_without_writing_it() {
    for (spec, written) in [
        ("tier0/AliasAfterWrite", "log.csv"),
        ("tier0/FifoRead", "out.csv"),
        ("tlc/AliasSnapshot", "value.json"),
        ("tlc/LogOverwrite", "user.json"),
        ("tlc/PostFresh", "value.json"),
        ("tlc/PostSnapshot", "value.json"),
        ("tlc/ViewSnapshot", "value.json"),
        ("CommunityCBOR", "out.cbor"),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        for ext in ["tla", "cfg"] {
            let from = repo().join(format!("tests/specs/{spec}.{ext}"));
            std::fs::copy(&from, dir.path().join(format!("{}.{ext}", stem(spec)))).expect("copy");
        }
        let out = warpspec(&[
            "check",
            &format!("{}.tla", stem(spec)),
            "--gpu-report",
            "--json",
        ])
        .current_dir(dir.path())
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{spec}: {v}");
        assert_eq!(v["eligible"], true, "{spec}: {v}");
        assert_eq!(v["blockers"], json!([]), "{spec}: {v}");
        assert!(!dir.path().join(written).exists(), "{spec} wrote {written}");
    }
}

/// The file name of `spec`, a path below tests/specs
fn stem(spec: &str) -> &str {
    spec.rsplit('/').next().unwrap_or(spec)
}

/// Runs `warpspec check ARGS` on a one-state spec with the line `startup` and the cfg line
/// `checked`, with no GPU usable
fn check_printing(startup: &str, checked: &str, args: &[&str]) -> Output {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("ReportPrint.tla"),
        format!(
            "---- MODULE ReportPrint ----\nEXTENDS TLC\nVARIABLE x\n{startup}\n\
             Init == x = 0\nNext == x' = x\n====\n"
        ),
    )
    .expect("write the spec");
    std::fs::write(
        dir.path().join("ReportPrint.cfg"),
        format!("INIT Init\nNEXT Next\n{checked}\n"),
    )
    .expect("write the cfg");
    warpspec(&[&["check", "ReportPrint.tla"], args].concat())
        .current_dir(dir.path())
        .env("WARPSPEC_NO_GPU", "1")
        .env("CUDA_VISIBLE_DEVICES", "")
        .output()
        .expect("run warpspec")
}

/// Both streams of `out`, stdout first
fn streams(out: &Output) -> String {
    stdout(out) + &String::from_utf8_lossy(&out.stderr)
}

/// A startup that prints and then ends the check ends the report with the check's error and
/// exit code, but without the print, which only the check shows
#[test]
fn a_report_that_startup_ends_shows_no_print() {
    for (startup, checked, code, message) in [
        // startup settles the check
        (
            r#"ASSUME PrintT("startup") /\ FALSE"#,
            "",
            10,
            "Assumption line 4, col 8 to line 4, col 33 of module ReportPrint is false",
        ),
        // startup stops the check
        (
            r#"Constant == PrintT("startup") /\ FALSE"#,
            "INVARIANT Constant",
            151,
            "The invariant of Constant is equal to FALSE",
        ),
    ] {
        for walk in [&[][..], &["--simulate"]] {
            let run = |args: &[&str]| check_printing(startup, checked, &[args, walk].concat());

            let out = run(&["--gpu-report"]);
            let text = streams(&out);
            assert_eq!(out.status.code(), Some(code), "{text}");
            assert!(text.contains(message), "{text}");
            assert!(!text.contains("startup"), "{text}");

            let out = run(&["--gpu-report", "--json"]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(code), "{v}");
            assert_eq!(v["exit_code"], code, "{v}");
            assert_eq!(v["error"]["message"], message, "{v}");
            assert_eq!(v["prints"], json!([]), "{v}");
            assert!(!streams(&out).contains("startup"), "{v}");

            let out = run(&[]);
            let text = streams(&out);
            assert_eq!(out.status.code(), Some(code), "{text}");
            assert!(text.contains(message), "{text}");
            assert_eq!(text.matches("\"startup\"\n").count(), 1, "{text}");

            let out = run(&["--json"]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(code), "{v}");
            assert_eq!(v["error"]["message"], message, "{v}");
            assert_eq!(v["prints"], json!(["\"startup\""]), "{v}");
        }
    }
}

/// A spec with no Init and no Next has nothing to search, so the report is the flags' alone:
/// it is no check's answer, and nothing its ASSUMEs or its cfg's finalizer print shows
#[test]
fn a_spec_with_no_behavior_gets_the_report() {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("Assumes.tla"),
        "---- MODULE Assumes ----\nEXTENDS Naturals, TLC\n\
         ASSUME PrintT(\"startup\") /\\ 1 + 1 = 2\n\
         ASSUME TLCSet(1, 7) /\\ TLCGet(1) = 7\n\
         After == PrintT(\"after\")\n====\n",
    )
    .expect("write the spec");
    std::fs::write(dir.path().join("Empty.cfg"), "").expect("write the cfg");
    std::fs::write(dir.path().join("After.cfg"), "POSTCONDITION After\n").expect("write the cfg");
    let run = |cfg: &str, args: &[&str]| {
        warpspec(&[&["check", "Assumes.tla", cfg, "--gpu-report"], args].concat())
            .current_dir(dir.path())
            .env("WARPSPEC_NO_GPU", "1")
            .env("CUDA_VISIBLE_DEVICES", "")
            .output()
            .expect("run warpspec")
    };
    // the kinds and flags that block, by the options given
    let cases: [(&[&str], &[&str]); 5] = [
        (&[], &[]),
        (&["--simulate"], &[]),
        (&["--skip-liveness"], &[]),
        (&["--continue"], &["--continue"]),
        (
            &["--continue", "--fp128", "--threads", "2"],
            &["--continue", "--fp128"],
        ),
    ];
    for cfg in ["Empty.cfg", "After.cfg"] {
        for (args, flags) in cases {
            let out = run(cfg, args);
            let text = streams(&out);
            assert_eq!(out.status.code(), Some(0), "{cfg} {args:?}: {text}");
            let first = match flags.len() {
                0 => format!("GPU eligible: yes ({BACKEND})\n"),
                1 => format!("GPU eligible: no ({BACKEND}): 1 blocker\n"),
                n => format!("GPU eligible: no ({BACKEND}): {n} blockers\n"),
            };
            assert!(text.starts_with(&first), "{cfg} {args:?}: {text}");
            assert!(text.ends_with(NO_DEVICE), "{cfg} {args:?}: {text}");
            let lines = 3 + 2 * flags.len();
            assert_eq!(text.lines().count(), lines, "{cfg} {args:?}: {text}");

            let out = run(cfg, &[args, &["--json"]].concat());
            let v = valid(&out);
            assert_eq!(streams(&out).lines().count(), 1, "{v}");
            assert_eq!(v["kind"], "gpu_report", "{v}");
            assert_eq!(v["eligible"], flags.is_empty(), "{v}");
            let blocked: Vec<_> = v["blockers"]
                .as_array()
                .expect("blockers")
                .iter()
                .map(|b| (&b["kind"], &b["subject"]["kind"], &b["subject"]["name"]))
                .collect();
            let (mode, flag) = (json!("mode"), json!("flag"));
            let names: Vec<Value> = flags.iter().map(|f| json!(f)).collect();
            let expected: Vec<_> = names.iter().map(|n| (&mode, &flag, n)).collect();
            assert_eq!(blocked, expected, "{v}");
            assert_eq!(v["device"], no_device(), "{v}");
        }
    }
}

/// A startup that prints and goes on to the search is reported on without the print
#[test]
fn a_report_on_a_spec_that_prints_at_startup_shows_no_print() {
    let run = |args: &[&str]| check_printing(r#"ASSUME PrintT("startup")"#, "", args);

    let out = run(&["--gpu-report"]);
    assert_eq!(out.status.code(), Some(0), "{}", streams(&out));
    assert_eq!(
        streams(&out),
        format!("GPU eligible: yes ({BACKEND})\n{NO_DEVICE}")
    );

    let out = run(&["--gpu-report", "--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["kind"], "gpu_report", "{v}");
    assert_eq!(v["eligible"], true, "{v}");
    assert!(!streams(&out).contains("startup"), "{v}");

    let out = run(&[]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{}", streams(&out));
    let shown = below_heading(&text, "ReportPrint.tla with ReportPrint.cfg");
    assert!(shown.starts_with("\"startup\"\n"), "{text}");

    let out = run(&["--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["prints"], json!(["\"startup\""]), "{v}");
}

/// The report checks nothing, so the flags that pick how a check runs or what it writes are
/// refused beside it
#[test]
fn flags_for_running_a_check_are_refused_beside_the_report() {
    for flag in ["--cpu", "--gpu", "--build-only", "--coverage"] {
        let out = report(ELIGIBLE, &[flag]);
        assert_eq!(out.status.code(), Some(1), "{flag}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains(&format!(
                "the argument '--gpu-report[=<GPU>]' cannot be used with '{flag}'"
            )),
            "{flag}: {err}"
        );
    }
}

/// A GPU search sets no register, so a POSTCONDITION or an ALIAS that reads one reads what
/// startup left, as after a CPU search
#[test]
fn finalizers_read_the_registers_startup_left() {
    let refused: Vec<String> = [
        ("specs/regress/AliasLevel", "specs/regress/AliasLevel"),
        ("specs/regress/AliasLevel", "specs/regress/AliasLevelNext"),
        ("specs/sentinel/Post", "specs/sentinel/Post"),
        (
            "tests/specs/AliasShapes",
            "tests/specs/AliasShapesLaterRefused",
        ),
        ("tests/specs/TraceLog", "tests/specs/TraceLogMatched"),
        ("tests/specs/TraceLog", "tests/specs/TraceLogUnmatched"),
        ("tests/specs/tlc/AllPruned", "tests/specs/tlc/AllPruned"),
        (
            "tests/specs/tlc/Fingerprint",
            "tests/specs/tlc/FingerprintShow",
        ),
        (
            "tests/specs/tlc/NamedWorkerRange",
            "tests/specs/tlc/NamedWorkerRange",
        ),
        (
            "tests/specs/tlc/PossibleSeed",
            "tests/specs/tlc/PossibleSeedShow",
        ),
        ("tests/specs/tlc/Post", "tests/specs/tlc/Post"),
        ("tests/specs/tlc/Post", "tests/specs/tlc/PostConfig"),
        ("tests/specs/tlc/Post", "tests/specs/tlc/PostConfigFields"),
        ("tests/specs/tlc/Post", "tests/specs/tlc/PostContinue"),
        ("tests/specs/tlc/Post", "tests/specs/tlc/PostFailed"),
        ("tests/specs/tlc/Post", "tests/specs/tlc/PostFalse"),
        (
            "tests/specs/tlc/PostLiveStats",
            "tests/specs/tlc/PostLiveStats",
        ),
        ("tests/specs/tlc/PostMode", "tests/specs/tlc/PostMode"),
        ("tests/specs/tlc/PostNamed", "tests/specs/tlc/PostNamed"),
        (
            "tests/specs/tlc/PostNamedHelper",
            "tests/specs/tlc/PostNamedHelper",
        ),
        (
            "tests/specs/tlc/PostNamedRead",
            "tests/specs/tlc/PostNamedRead",
        ),
        ("tests/specs/tlc/Post", "tests/specs/tlc/PostSimFields"),
        (
            "tests/specs/tlc/SimWalkStats",
            "tests/specs/tlc/SimWalkStats",
        ),
        (
            "tests/specs/tlc/SimWorkerActual",
            "tests/specs/tlc/SimWorkerActual",
        ),
    ]
    .into_iter()
    .filter_map(|(spec, cfg)| {
        let v = report_json(&format!("{spec}.tla"), &[&format!("{cfg}.cfg")]);
        (v["eligible"] != true).then(|| format!("{cfg}: {}", v["blockers"]))
    })
    .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n"));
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

/// The GPU search checks a temporal PROPERTY, and no GPU walk does, so the report on a walk
/// names it with its place, and `--skip-liveness`, which leaves the safety checks, makes the
/// spec eligible
#[test]
fn properties_block_walks_and_not_a_search() {
    let spec = "tests/specs/tlc/Counter.tla";
    let cfg = "tests/specs/tlc/CounterLiveness.cfg";
    let v = report_json(spec, &[cfg]);
    assert_eq!(
        (&v["eligible"], &v["blockers"]),
        (&json!(true), &json!([])),
        "{v}"
    );

    let walks = ["--simulate", "--seed", "1"];
    let v = report_json(spec, &[&[cfg], &walks[..]].concat());
    assert_eq!(v["eligible"], false, "{v}");
    let [property] = &v["blockers"].as_array().expect("blockers")[..] else {
        panic!("{v}");
    };
    assert_eq!(property["kind"], "liveness", "{v}");
    assert_eq!(
        property["subject"],
        json!({ "kind": "property", "name": "ReachesFive" }),
        "{v}"
    );
    assert_eq!(property["location"]["line"], 25, "{v}");
    let v = report_json(spec, &[&[cfg, "--skip-liveness"], &walks[..]].concat());
    assert_eq!(v["eligible"], true, "{v}");
}

/// `WARPSPEC_ARCH` builds for an arch without looking for a GPU, so the report names no device
#[test]
fn an_arch_override_names_no_device() {
    // a chosen CUDA compiler reports on CUDA on a Mac too
    let out = warpspec(&["check", ELIGIBLE, "--gpu-report", "--json"])
        .env_remove("WARPSPEC_NO_GPU")
        .env("CUDA_VISIBLE_DEVICES", "")
        .env("WARPSPEC_ARCH", "sm_80")
        .env("WARPSPEC_CUDA_BACKEND", "ptx")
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

/// A flag or a pair of flags a check refuses stops the report with the check's usage error, and
/// flags only a CPU search takes are each a blocker
#[test]
fn flags_a_check_refuses_stop_the_report() {
    let out = report(ELIGIBLE, &["--compact", "64", "--fp128"]);
    let text = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("cannot be used with"), "{text}");

    let out = report(ELIGIBLE, &["--gpu-device", "one"]);
    let text = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("expected a CUDA device number"), "{text}");

    let v = report_json(ELIGIBLE, &["--continue", "--fp128"]);
    assert_eq!(flags(&v), ["--continue", "--fp128"], "{v}");
}

/// The names of the blockers' subjects
fn flags(v: &Value) -> Vec<&Value> {
    let blockers = v["blockers"].as_array().expect("blockers").iter();
    blockers.map(|b| &b["subject"]["name"]).collect()
}

/// The flags that size a GPU search leave the spec eligible, and each combination no GPU search
/// runs names the flag to change
#[test]
fn flags_that_size_a_gpu_search_leave_the_spec_eligible() {
    for sized in [
        &["--compact", "64"][..],
        &["--compact", "64", "--spill", "runs", "--spill-ram", "0"],
        &["--compact", "64", "--slots", "2^20", "--frontier", "2^10"],
        &["--slots", "2^20"],
        &["--frontier", "2^10"],
        &["--no-dense-bitmap"],
        &["--gpu-device", "1"],
        &["--threads", "1"],
        &["--threads", "8"],
    ] {
        let v = report_json(ELIGIBLE, sized);
        assert_eq!(
            (&v["eligible"], &v["blockers"]),
            (&json!(true), &json!([])),
            "{sized:?}: {v}"
        );
    }

    // --spill alone spills the CPU search's tables
    let v = report_json(ELIGIBLE, &["--spill", "runs"]);
    assert_eq!(flags(&v), ["--spill"], "{v}");
    assert_eq!(
        v["blockers"][0]["hint"], "add --compact to spill the GPU search's visited set",
        "{v}"
    );

    // the GPU liveness pass keeps its own graph
    let (live, cfg) = (
        "tests/specs/tlc/Counter.tla",
        "tests/specs/tlc/CounterLiveness.cfg",
    );
    let v = report_json(live, &[cfg, "--compact", "64"]);
    assert_eq!(v["eligible"], false, "{v}");
    assert_eq!(flags(&v), ["--compact"], "{v}");
    let hint = v["blockers"][0]["hint"].as_str().expect("a hint");
    assert!(hint.contains("--skip-liveness"), "{v}");
    let v = report_json(live, &[cfg, "--compact", "64", "--skip-liveness"]);
    assert_eq!(v["eligible"], true, "{v}");

    // a GPU search keeps the state of each view that one TLC worker meets first
    let (seen, cfg) = ("tests/specs/Countdown.tla", "tests/specs/CountdownView.cfg");
    let v = report_json(seen, &[cfg, "--threads", "1"]);
    assert_eq!(v["eligible"], true, "{v}");
}

/// The hint of a generation limit names the limit that admits the model
#[test]
fn a_limit_hint_names_the_limit_that_admits_the_model() {
    let v = report_json(ELIGIBLE, &["--max-temps", "1"]);
    assert_eq!(v["eligible"], false, "{v}");
    assert_eq!(v["blockers"][0]["kind"], "capacity", "{v}");
    let hint = v["blockers"][0]["hint"].as_str().expect("hint").to_owned();
    let needed = hint
        .strip_prefix("raise --max-temps to ")
        .unwrap_or_else(|| panic!("{v}"));
    let less = needed.parse::<u64>().expect("a count") - 1;
    let v = report_json(ELIGIBLE, &["--max-temps", &less.to_string()]);
    assert_eq!(v["blockers"][0]["hint"], hint, "{v}");
    let v = report_json(ELIGIBLE, &["--max-temps", needed]);
    assert_eq!(v["eligible"], true, "{v}");
}

/// Plain safety checks under a cfg's VIEW are eligible for the GPU, while temporal PROPERTIES,
/// `--simulate`, and `--compact` remain refused under VIEW
#[test]
fn a_view_is_eligible_for_safety_and_refused_for_liveness_and_walks() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = dir.path().join("Seen.tla");
    std::fs::write(
        &spec,
        "---- MODULE Seen ----\nEXTENDS Naturals\nVARIABLES x, h\nInit == x = 0 /\\ h = 0\n\
         Next == x' = (x + 1) % 3 /\\ h' \\in 0..1\nOnlyX == x\nLow == x < 3\n\
         Ends == <>(x = 2)\n====\n",
    )
    .expect("write the spec");
    let cfg = spec.with_extension("cfg");
    let (spec, cfg) = (spec.to_str().unwrap(), cfg.to_str().unwrap());
    let base = "INIT Init\nNEXT Next\nINVARIANT Low\n";

    std::fs::write(cfg, base).expect("write the cfg");
    let v = report_json(spec, &[cfg]);
    assert_eq!(v["eligible"], true, "{v}");

    // Plain safety BFS under VIEW is eligible on the GPU
    std::fs::write(cfg, format!("{base}VIEW OnlyX\n")).expect("write the cfg");
    let v = report_json(spec, &[cfg]);
    assert_eq!(
        (&v["eligible"], &v["blockers"]),
        (&json!(true), &json!([])),
        "{v}"
    );

    // Random walks under VIEW stay refused
    let v = report_json(spec, &[cfg, "--simulate", "--seed", "1"]);
    assert_eq!(v["eligible"], false, "{v}");
    let blockers = v["blockers"].as_array().expect("blockers");
    assert!(
        blockers.iter().any(|b| b["kind"] == "unsupported_construct"
            && b["reason"]
                .as_str()
                .is_some_and(|r| r.contains("--simulate under the cfg's VIEW"))),
        "{v}"
    );

    // Compact mode under VIEW stays refused
    let v = report_json(spec, &[cfg, "--compact", "64"]);
    assert_eq!(v["eligible"], false, "{v}");
    let blockers = v["blockers"].as_array().expect("blockers");
    assert!(
        blockers
            .iter()
            .any(|b| b["kind"] == "mode" && b["subject"]["name"] == "--compact"),
        "{v}"
    );

    // GPU liveness under VIEW stays refused
    std::fs::write(cfg, format!("{base}VIEW OnlyX\nPROPERTY Ends\n")).expect("write the cfg");
    let v = report_json(spec, &[cfg]);
    assert_eq!(v["eligible"], false, "{v}");
    let blockers = v["blockers"].as_array().expect("blockers");
    assert!(
        blockers.iter().any(|b| b["kind"] == "liveness"
            && b["reason"] == warpspec_lir::meta::ChecksRefusal::ViewLiveness.to_string()),
        "{v}"
    );
}

/// A spec whose cfg VIEW raises an error on an initial state is ineligible before touching the
/// device, so `--gpu-report`, `--gpu`, and automatic mode agree without compiling kernels
#[test]
fn a_view_error_on_an_initial_state_is_ineligible() {
    for cfg in [
        "specs/regress/ViewEvalErrorInit.cfg",
        "specs/regress/ViewEvalErrorInitInv.cfg",
    ] {
        let v = report_json("specs/regress/ViewEvalError.tla", &[cfg]);
        assert_eq!(v["eligible"], false, "{cfg}: {v}");
        let blockers = v["blockers"].as_array().expect("blockers");
        assert!(
            blockers.iter().any(|b| b["kind"] == "unsupported_construct"
                && b["reason"]
                    .as_str()
                    .is_some_and(|r| r.contains("VIEW fails on an initial state"))),
            "{cfg}: {v}"
        );
        assert_eq!(v["device"], no_device(), "{cfg}: {v}");
    }

    // forced --gpu refuses initial VIEW errors before probing hardware, even with WARPSPEC_NO_GPU=1
    let out = warpspec(&[
        "check",
        "specs/regress/ViewEvalError.tla",
        "specs/regress/ViewEvalErrorInit.cfg",
        "--gpu",
        "--json",
    ])
    .env("WARPSPEC_NO_GPU", "1")
    .env("CUDA_VISIBLE_DEVICES", "")
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_ne!(v["error"]["kind"], "gpu_unavailable", "{v}");
    let blockers = v["gpu_ineligible"]["blockers"]
        .as_array()
        .expect("gpu_ineligible blockers");
    assert!(
        blockers.iter().any(|b| b["kind"] == "unsupported_construct"
            && b["reason"]
                .as_str()
                .is_some_and(|r| r.contains("VIEW fails on an initial state"))),
        "{v}"
    );
}
