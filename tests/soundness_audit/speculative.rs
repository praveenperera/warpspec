//! The default backend generates the CPU's model beside its GPU probe, skipping the constants'
//! prints and file writes, as the check may not be the CPU's; whichever backend takes the
//! check, TLC's prints and writes happen once

use std::path::Path;
use std::process::{Command, Output, Stdio};

use crate::gen_error_class::{Answer, EVERY_BACKEND, forced};
use crate::harness::{json, stdout, warpspec};
use crate::support::{arg, write_spec};

/// A constant definition's print, which TLC computes at startup, and ASSUMEs that print,
/// append a CSV row, write a JSON file and read it back. TLC (2026.11.28, `-workers 1`) prints
/// `"said"` then `"assumed"`, leaves `rows.csv` one `"row"` line and `out.json` `[1,2]`, and
/// finds 1 distinct state
const EFFECTS: &str = "---- MODULE Effects ----
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
Said == PrintT(\"said\")
ASSUME PrintT(\"assumed\")
ASSUME CSVWrite(\"%1$s\", <<\"row\">>, \"rows.csv\")
ASSUME JsonSerialize(\"out.json\", <<1, 2>>)
ASSUME JsonDeserialize(\"out.json\") = <<1, 2>>
Init == x = 0
Next == x' = x
Shallow == TLCGet(\"level\") < 3
====
";

/// An ASSUME that fails after a print and a CSV row: TLC prints `"before"`, appends the row
/// once and stops with exit 10
const FAILS: &str = "---- MODULE Fails ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME PrintT(\"before\")
ASSUME CSVWrite(\"%1$s\", <<\"row\">>, \"rows.csv\")
ASSUME FALSE
Init == x = 0
Next == x' = x
Shallow == TLCGet(\"level\") < 3
====
";

/// Init's error after a print and a CSV row: TLC (2026.11.28, `-workers 1`) prints
/// `"before"`, appends the row once and stops with exit 75, as it computed the ASSUMEs first
const INIT_FAILS: &str = "---- MODULE InitFails ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME PrintT(\"before\")
ASSUME CSVWrite(\"%1$s\", <<\"row\">>, \"rows.csv\")
Init == x = 1 \\div 0
Next == x' = x
Shallow == TLCGet(\"level\") < 3
====
";

/// The CONSTRAINT reads the level, which no GPU kernel does, so a check the GPU takes hands
/// the model to the CPU before anything is built for the GPU
const CFG: &str = "INIT Init\nNEXT Next\nCONSTRAINT Shallow\n";

/// How the default backend reaches the CPU. A GPU route never reaches a GPU: the model goes
/// to the CPU for the CONSTRAINT before anything is built for it, and no device is visible
#[derive(Clone, Copy, Debug)]
enum Route {
    /// No GPU (`WARPSPEC_NO_GPU`): the CPU's generation beside the probe is the check's
    /// candidate
    NoGpu,
    /// A GPU taken at once, without a probe (`WARPSPEC_ARCH`), which drops the CPU's
    /// generation and generates for itself
    #[cfg_attr(all(target_os = "macos", feature = "metal"), allow(dead_code))]
    GpuAtOnce,
}

/// `warpspec check` of `spec` under the default backend in `dir`, where the spec's file names
/// resolve, as in TLC's working directory
fn check(dir: &Path, spec: &Path, route: Route, backend: &str, json_out: bool) -> Output {
    command(dir, spec, route, backend, json_out)
        .output()
        .expect("run warpspec")
}

/// The command [`check`] runs
fn command(dir: &Path, spec: &Path, route: Route, backend: &str, json_out: bool) -> Command {
    let mut argv = vec!["check", arg(spec), "--cpu-backend", backend, "--no-trace"];
    if json_out {
        argv.push("--json");
    }
    let mut cmd = warpspec(&argv);
    cmd.current_dir(dir)
        .stdin(Stdio::null())
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env_remove("WARPSPEC_INSTALL_NVRTC")
        .env("CUDA_VISIBLE_DEVICES", "");
    match route {
        Route::NoGpu => cmd.env("WARPSPEC_NO_GPU", "1").env_remove("WARPSPEC_ARCH"),
        Route::GpuAtOnce => cmd
            .env_remove("WARPSPEC_NO_GPU")
            .env("WARPSPEC_ARCH", "sm_120"),
    };
    cmd
}

/// Runs `spec` on every route, CPU backend and output mode from files the spec has not yet
/// written, asserting `verdict` of each JSON report, and that each run printed `prints` once
/// and appended one row. A compiled search asked for by name reads no level, so it declines a
/// check TLC passes, once startup has printed and written
fn effects_happen_once(spec_tla: &str, name: &str, code: i32, prints: &[&str]) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, _) = write_spec(dir.path(), name, spec_tla, CFG);
    let rows = dir.path().join("rows.csv");
    let out_json = dir.path().join("out.json");
    let mut routes = vec![Route::NoGpu];
    // a Metal build checks on Metal, which reads no WARPSPEC_ARCH
    if !cfg!(all(target_os = "macos", feature = "metal")) {
        routes.push(Route::GpuAtOnce);
    }
    for route in routes {
        for backend in EVERY_BACKEND {
            for json_out in [true, false] {
                let at = format!("{name} {route:?} {backend} json={json_out}");
                let _ = std::fs::remove_file(&rows);
                let _ = std::fs::remove_file(&out_json);
                let out = check(dir.path(), &spec, route, backend, json_out);
                let declines = code != 10 && forced(backend);
                assert_eq!(
                    out.status.code(),
                    Some(if declines { 1 } else { code }),
                    "{at}: {}\n{}",
                    stdout(&out),
                    String::from_utf8_lossy(&out.stderr)
                );
                assert_eq!(
                    std::fs::read_to_string(&rows).expect("rows.csv"),
                    "\"row\"\n",
                    "{at}"
                );
                if json_out {
                    let v = json(&out);
                    assert_eq!(v["prints"], serde_json::json!(prints), "{at}: {v}");
                    if declines {
                        let why = crate::evaluation_order::Decline::Generation(
                            r#"the named TLC register "level""#,
                        );
                        crate::evaluation_order::assert_declined_after(
                            &at,
                            out.status.code(),
                            &v,
                            why,
                            prints,
                        );
                    } else if code == 0 {
                        let answer = Answer::new(0, (1, 2, 1)).prints(prints);
                        answer.assert(&at, out.status.code(), &v);
                        assert_eq!(v["result"], "ok", "{at}: {v}");
                        assert_eq!(v["backend"], "cpu", "{at}: {v}");
                    }
                    if code == 0 && backend == "interp" {
                        assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
                        assert!(v["gpu_ineligible"].is_null(), "{at}: {v}");
                    } else if code == 0 && !declines && !matches!(route, Route::NoGpu) {
                        assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{at}: {v}");
                    }
                } else {
                    let all = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
                    for p in prints {
                        assert_eq!(all.matches(p).count(), 1, "{at}: {p} in {all}");
                    }
                }
                if code == 0 {
                    assert_eq!(
                        std::fs::read_to_string(&out_json).expect("out.json"),
                        "[1,2]",
                        "{at}"
                    );
                }
            }
        }
    }
}

#[test]
fn constant_prints_and_writes_happen_once() {
    effects_happen_once(EFFECTS, "Effects", 0, &["\"said\"", "\"assumed\""]);
}

#[test]
fn a_false_assume_keeps_one_print_and_one_write() {
    effects_happen_once(FAILS, "Fails", 10, &["\"before\""]);
}

#[test]
fn an_init_error_after_the_assumes_keeps_their_print_and_write() {
    effects_happen_once(INIT_FAILS, "InitFails", 75, &["\"before\""]);
}
