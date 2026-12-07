//! What the `warpspec` integration tests share: the checkout, a generator built from it, a
//! runner cache, and the JSON report's fields. Each test crate includes this file and uses
//! only part of it
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

use serde_json::Value;

/// The repository root
pub fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("cli/ sits in the repository root")
        .to_path_buf()
}

/// The workspace's target directory, where the tests keep their generator build and cache
pub fn target() -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("target"))
}

/// A release `tla-gpu-gen` built from this checkout, in a target directory of its own so the
/// nested cargo never waits on the one running the tests
pub fn generator() -> &'static Path {
    static GEN: OnceLock<PathBuf> = OnceLock::new();
    GEN.get_or_init(|| {
        let dir = target().join("cli-test-gen");
        let status = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
            .args([
                "build",
                "--release",
                "--quiet",
                "-p",
                "tla-gpu-gen",
                "--manifest-path",
            ])
            .arg(repo().join("Cargo.toml"))
            .env("CARGO_TARGET_DIR", &dir)
            .env("CARGO_BUILD_BUILD_DIR", &dir)
            .status()
            .expect("run cargo build for tla-gpu-gen");
        assert!(status.success(), "building tla-gpu-gen failed");
        dir.join("release")
            .join(format!("tla-gpu-gen{}", std::env::consts::EXE_SUFFIX))
    })
}

/// The cache every test shares, so the runner's dependencies compile once per checkout
///
/// CI sets `WARPSPEC_TEST_CACHE_DIR` outside `target/` so `Swatinem/rust-cache`'s target cleanup
/// never strips warpspec's markers and embedded modules while leaving empty directories behind
pub fn cache_dir() -> PathBuf {
    std::env::var_os("WARPSPEC_TEST_CACHE_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| target().join("cli-test-cache"))
}

/// The backend a test names for the default backend checked cold with tier 0 on, as a user's
/// first check runs: [`warpspec`] passes it as `--cpu-backend auto --no-cache` and leaves tier 0
/// on, so a suite looping over its backends checks tier 0's verdicts against TLC's too
pub const AUTO_COLD: &str = "auto-cold";

/// The `--cpu-backend` value of a backend a test names, which is [`AUTO_COLD`]'s `auto`
pub fn cpu_backend(backend: &str) -> &str {
    if backend == AUTO_COLD {
        "auto"
    } else {
        backend
    }
}

pub fn warpspec(args: &[&str]) -> Command {
    let cold = args
        .windows(2)
        .any(|w| w[0] == "--cpu-backend" && w[1] == AUTO_COLD);
    let mut args: Vec<&str> = args.iter().map(|a| cpu_backend(a)).collect();
    // a build-only run fills the cache and never runs tier 0, so it stays cached
    if cold && !args.contains(&"--no-cache") && !args.contains(&"--build-only") {
        args.push("--no-cache");
    }
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(&args)
        .arg("--cache-dir")
        .arg(cache_dir())
        .env("WARPSPEC_GEN", generator())
        // the shared test cache holds the rustc host target dir and every test's models
        .env("WARPSPEC_CACHE_MAX", "2G")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .current_dir(repo());
    if !cold {
        // the tests check the compiled pipeline, which tier 0 would stand in for on a cold
        // check; tests of tier 0 turn it back on with `tier0` or `AUTO_COLD`
        cmd.env("WARPSPEC_TIER0", "off");
    }
    cmd
}

/// `warpspec(args)` with tier 0 on, as a user's check runs
pub fn tier0(args: &[&str]) -> Command {
    let mut cmd = warpspec(args);
    cmd.env_remove("WARPSPEC_TIER0");
    cmd
}

/// Runs `cmd` under an address-space limit (`RLIMIT_AS`) of `bytes`, so a test can check
/// that a search too large for it stops with a report; only Linux, where the interpreter
/// reads the memory the process holds, bounds its search by it
#[cfg(target_os = "linux")]
pub fn limit_address_space(cmd: &mut Command, bytes: u64) -> &mut Command {
    use std::os::unix::process::CommandExt;
    // SAFETY: setrlimit is a plain system call, safe between fork and exec
    unsafe {
        cmd.pre_exec(move || {
            let limit = libc::rlimit {
                rlim_cur: bytes,
                rlim_max: bytes,
            };
            if libc::setrlimit(libc::RLIMIT_AS, &limit) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            // no core dump, should the process abort under the limit
            let none = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            libc::setrlimit(libc::RLIMIT_CORE, &none);
            Ok(())
        })
    }
}

pub fn run(args: &[&str]) -> Output {
    warpspec(args).output().expect("run warpspec")
}

pub fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

pub fn json(o: &Output) -> Value {
    serde_json::from_str(stdout(o).trim()).unwrap_or_else(|e| {
        panic!(
            "stdout is not one JSON object ({e}): {}\nstderr: {}",
            stdout(o),
            String::from_utf8_lossy(&o.stderr)
        )
    })
}

/// distinct, generated and depth from a JSON report
pub fn counts(v: &Value) -> (u64, u64, u64) {
    let s = &v["stats"];
    (
        s["distinct"].as_u64().expect("distinct"),
        s["generated"].as_u64().expect("generated"),
        s["depth"].as_u64().expect("depth"),
    )
}

/// Plants `path` as a check would leave it in a cache layout (`.../v1/...`): about `bytes` bytes
/// in the format warpspec writes in its area (a JSON object in `inputs/`, `<id>\n<digest>` in
/// `digests/`, whatever `bytes`, the `.wscode` magic in `code/`, PTX text or an ELF cubin in
/// `ptx/` and `cuda/`), with the ownership stamp of the `models/<key>/` or `tmp/<name>/`
/// directory it is in. Outside a layout, as releases before it wrote, it is `bytes` of `a`
pub fn plant_cache_file(path: &Path, bytes: usize) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let names: Vec<&str> = path
        .components()
        .filter_map(|c| c.as_os_str().to_str())
        .collect();
    let Some(v1) = names.iter().rposition(|n| *n == "v1") else {
        std::fs::write(path, vec![b'a'; bytes]).unwrap();
        return;
    };
    let rel = &names[v1 + 1..];
    let base = path.ancestors().nth(rel.len()).unwrap().to_path_buf();
    if let [top @ ("models" | "tmp"), entry, _, ..] = rel {
        let (marker, text) = match *top {
            "models" => (".warpspec-model", format!("warpspec-model\n{entry}\n")),
            _ => (".warpspec-scratch", format!("warpspec-scratch\n{entry}\n")),
        };
        let dir = base.join(top).join(entry);
        let marker = dir.join(marker);
        if !marker.exists() {
            std::fs::write(&marker, text).unwrap();
            // a stamp is older than anything in its directory, so it never makes an entry
            // look recently used
            std::fs::File::options()
                .write(true)
                .open(&marker)
                .unwrap()
                .set_modified(std::time::SystemTime::UNIX_EPOCH)
                .unwrap();
        }
    }
    let name = *rel.last().unwrap();
    let pad = |head: &[u8], fill: u8| {
        let mut out = head.to_vec();
        out.resize(bytes.max(head.len()), fill);
        out
    };
    let content = match rel {
        ["inputs", _] => {
            let record = format!(
                "{{\"warpspec_cache\":\"warpspec-inputs-v1\",\"generated\":{{\"digest\":\"{}\",\"notes\":[],\"summary\":null}}}}",
                "0".repeat(64)
            );
            pad(record.as_bytes(), b' ')
        }
        ["digests", _] => {
            let key = name.split(".partial-").next().unwrap();
            format!(
                "warpspec-digest-v1\n{key}{}\n{}\n",
                "0".repeat(64 - key.len()),
                "d".repeat(64)
            )
            .into_bytes()
        }
        ["code", _] if name != "write.lock" => pad(b"WSCODE\0\n", b'a'),
        ["ptx" | "cuda", _] if name.contains(".cubin") => pad(b"WSCUBIN1\x7fELF", b'a'),
        ["ptx" | "cuda", _] => pad(b"// warpspec-ptx-v1\n.version 8.0\n", b' '),
        _ => vec![b'a'; bytes],
    };
    std::fs::write(path, content).unwrap();
}

/// Writes the `.warpspec-nvrtc` manifest an NVRTC install leaves in `install`
/// (`<cache>/nvrtc/<version>-<platform>/`, or its `.<install>.replaced` copy), listing every
/// file by length and SHA-256 and every link by target as they are now, and dated as old as
/// the oldest of them so it never makes the install look recently used; the manifest's length.
/// Plant the install's files first
pub fn stamp_nvrtc(install: &Path) -> u64 {
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    use std::time::SystemTime;
    fn collect(
        dir: &Path,
        prefix: &str,
        lines: &mut BTreeMap<String, String>,
        oldest: &mut Option<SystemTime>,
    ) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name().into_string().unwrap();
            let rel = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}/{name}")
            };
            let ft = entry.file_type().unwrap();
            if ft.is_dir() {
                collect(&entry.path(), &rel, lines, oldest);
            } else if ft.is_symlink() {
                let target = std::fs::read_link(entry.path()).unwrap();
                let line = format!("link {} {rel}", target.to_str().unwrap());
                lines.insert(rel, line);
            } else if name != ".warpspec-nvrtc" {
                let mut hasher = Sha256::new();
                let len =
                    std::io::copy(&mut std::fs::File::open(entry.path()).unwrap(), &mut hasher)
                        .unwrap();
                let modified = entry.metadata().unwrap().modified().unwrap();
                *oldest = Some(oldest.map_or(modified, |o| o.min(modified)));
                let sha = format!("{:x}", hasher.finalize());
                lines.insert(rel.clone(), format!("{sha} {len} {rel}"));
            }
        }
    }
    let name = install.file_name().unwrap().to_str().unwrap();
    let name = name
        .strip_prefix('.')
        .and_then(|n| n.strip_suffix(".replaced"))
        .unwrap_or(name);
    let mut lines = BTreeMap::new();
    let mut oldest = None;
    collect(install, "", &mut lines, &mut oldest);
    let mut text = format!("warpspec-tree-v1\nnvrtc {name}\n");
    for line in lines.values() {
        text.push_str(line);
        text.push('\n');
    }
    let manifest = install.join(".warpspec-nvrtc");
    std::fs::write(&manifest, &text).unwrap();
    std::fs::File::options()
        .write(true)
        .open(&manifest)
        .unwrap()
        .set_modified(oldest.unwrap_or(SystemTime::UNIX_EPOCH))
        .unwrap();
    text.len() as u64
}
