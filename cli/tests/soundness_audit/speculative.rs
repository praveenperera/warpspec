//! The default backend generates the CPU's model beside its GPU probe, skipping the constants'
//! prints and file writes, as the check may not be the CPU's; whichever backend takes the
//! check, TLC's prints and writes happen once

use std::path::Path;
use std::process::{Command, Output, Stdio};

use crate::harness::{json, stdout, warpspec};
use crate::support::{BACKENDS, arg, write_spec};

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
enum Route<'a> {
    /// No GPU (`WARPSPEC_NO_GPU`): the CPU's generation beside the probe is the check's
    /// candidate
    NoGpu,
    /// A GPU taken at once, without a probe (`WARPSPEC_ARCH`), which drops the CPU's
    /// generation and generates for itself
    #[cfg_attr(all(target_os = "macos", feature = "metal"), allow(dead_code))]
    GpuAtOnce,
    /// A GPU taken through cuda-oxide stand-ins whose toolchain probe outlasts the CPU's
    /// generation, which has finished when the GPU drops it
    #[cfg_attr(not(unix), allow(dead_code))]
    GpuAfterSlowProbe(&'a SlowOxide),
}

/// The cuda-oxide toolchain the backend probes, as stand-ins: a `rustc` whose pinned
/// toolchain answers its sysroot after a pause and runs the real one otherwise, a
/// `cargo-oxide` that fails, and the llc and libdevice files the probe looks for
#[derive(Debug)]
#[cfg_attr(not(unix), allow(dead_code))]
struct SlowOxide {
    _dir: tempfile::TempDir,
    path: std::ffi::OsString,
    cuda: std::path::PathBuf,
}

#[cfg(unix)]
impl SlowOxide {
    fn new() -> Self {
        use std::os::unix::fs::PermissionsExt;
        use std::process::Command;

        let dir = tempfile::tempdir().expect("temp dir");
        let (bin, sysroot, cuda) = (
            dir.path().join("bin"),
            dir.path().join("sysroot"),
            dir.path().join("cuda"),
        );
        let real_rustc = std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
            .map(|d| d.join("rustc"))
            .find(|p| p.is_file())
            .expect("rustc on PATH");
        let vv = Command::new(&real_rustc)
            .arg("-vV")
            .output()
            .expect("rustc -vV");
        let host = String::from_utf8_lossy(&vv.stdout)
            .lines()
            .find_map(|l| l.strip_prefix("host: ").map(str::to_string))
            .expect("a host triple");
        for d in [
            &bin,
            &sysroot.join(format!("lib/rustlib/{host}/bin")),
            &cuda.join("nvvm/libdevice"),
        ] {
            std::fs::create_dir_all(d).expect("create dir");
        }
        std::fs::write(sysroot.join(format!("lib/rustlib/{host}/bin/llc")), "").expect("llc");
        std::fs::write(cuda.join("nvvm/libdevice/libdevice.10.bc"), "").expect("libdevice");
        let pins =
            std::fs::read_to_string(crate::harness::repo().join("kernels/rust-toolchain.toml"))
                .expect("read kernels/rust-toolchain.toml");
        let pin = pins
            .lines()
            .find_map(|l| l.trim().strip_prefix("channel = "))
            .map(|v| format!("+{}", v.trim_matches('"')))
            .expect("a channel in kernels/rust-toolchain.toml");
        // a tiny spec generates in well under the pause
        let rustc = format!(
            "if [ \"$1\" = '{pin}' ]; then\n  case \"$2 $3\" in\n    '--print sysroot') sleep 3; echo '{}'; exit 0;;\n    '-vV ') echo 'host: {host}'; exit 0;;\n  esac\n  exit 1\nfi\nexec '{}' \"$@\"\n",
            sysroot.display(),
            real_rustc.display()
        );
        for (tool, body) in [("cargo-oxide", "exit 1\n".to_string()), ("rustc", rustc)] {
            let script = bin.join(tool);
            std::fs::write(&script, format!("#!/bin/sh\n{body}")).expect("write stand-in");
            std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755))
                .expect("chmod stand-in");
        }
        let path = std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(
            &std::env::var_os("PATH").unwrap_or_default(),
        )))
        .expect("PATH");
        SlowOxide {
            _dir: dir,
            path,
            cuda,
        }
    }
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
        Route::GpuAfterSlowProbe(oxide) => cmd
            .env_remove("WARPSPEC_NO_GPU")
            .env("WARPSPEC_ARCH", "sm_120")
            .env("WARPSPEC_CUDA_BACKEND", "oxide")
            .env("PATH", &oxide.path)
            .env("CUDA_HOME", &oxide.cuda),
    };
    cmd
}

/// Runs `spec` on every route, CPU backend and output mode from files the spec has not yet
/// written, asserting `verdict` of each JSON report, and that each run printed `prints` once
/// and appended one row
fn effects_happen_once(spec_tla: &str, name: &str, code: i32, prints: &[&str]) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, _) = write_spec(dir.path(), name, spec_tla, CFG);
    let rows = dir.path().join("rows.csv");
    let out_json = dir.path().join("out.json");
    #[cfg(unix)]
    let oxide = SlowOxide::new();
    let mut routes = vec![Route::NoGpu];
    // a Metal build checks on Metal, which reads neither WARPSPEC_ARCH nor the CUDA stand-ins
    if !cfg!(all(target_os = "macos", feature = "metal")) {
        routes.push(Route::GpuAtOnce);
        #[cfg(unix)]
        routes.push(Route::GpuAfterSlowProbe(&oxide));
    }
    for route in routes {
        for backend in BACKENDS {
            for json_out in [true, false] {
                let at = format!("{name} {route:?} {backend} json={json_out}");
                let _ = std::fs::remove_file(&rows);
                let _ = std::fs::remove_file(&out_json);
                let out = check(dir.path(), &spec, route, backend, json_out);
                assert_eq!(
                    out.status.code(),
                    Some(code),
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
                    if code == 0 {
                        assert_eq!(v["result"], "ok", "{at}: {v}");
                        assert_eq!(v["backend"], "cpu", "{at}: {v}");
                        assert_eq!(v["stats"]["distinct"], 1, "{at}: {v}");
                    }
                    if code == 0 && !matches!(route, Route::NoGpu) {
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

/// A generator whose `--meta-out` record names no effects, as one that stopped before naming
/// them leaves it, may have skipped some, so the CPU's generation beside the probe, which
/// skipped the print, cannot stand for the check: it generates again and prints `"before"`
/// once, as TLC does
#[cfg(unix)]
#[test]
fn a_generator_that_does_not_say_it_named_its_effects_runs_again() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().expect("temp dir");
    let old = dir.path().join("old-gen");
    std::fs::write(
        &old,
        format!(
            "#!/usr/bin/env bash\n'{}' \"$@\"\ncode=$?\nwhile [ \"$1\" != --meta-out ]; do shift; done\nsed -i 's/\"effects\":\\[[^]]*\\]/\"effects\":null/' \"$2\"\nexit $code\n",
            crate::harness::generator().display()
        ),
    )
    .expect("write the stand-in generator");
    std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    let (spec, _) = write_spec(dir.path(), "Fails", FAILS, CFG);
    let rows = dir.path().join("rows.csv");
    for backend in BACKENDS {
        let _ = std::fs::remove_file(&rows);
        let out = command(dir.path(), &spec, Route::NoGpu, backend, true)
            .env("WARPSPEC_GEN", &old)
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(10), "{backend}: {v}");
        assert_eq!(
            v["prints"],
            serde_json::json!(["\"before\""]),
            "{backend}: {v}"
        );
        assert_eq!(
            std::fs::read_to_string(&rows).expect("rows.csv"),
            "\"row\"\n",
            "{backend}"
        );
    }
}
