//! `warpspec doctor`: whether this machine can check specs, and what to fix when it cannot.
//! A check needs `tla-gpu-gen`, the runtime sources embedded in this build and a writable
//! cache, so only those fail the doctor; the GPU, Cranelift and a Rust toolchain each only
//! widen what a check can do

use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Serialize;

use crate::cache::Cache;
use crate::cache_cmd::{Root, human_bytes};

#[derive(Debug, Serialize)]
pub struct Report {
    /// Whether a CPU check, which needs no rustc and no GPU, can run
    pub ok: bool,
    pub warpspec: Warpspec,
    pub generator: Generator,
    pub runtime: Runtime,
    pub cpu: Cpu,
    pub gpu: Gpu,
    pub rust: Rust,
    pub cache: CacheCheck,
    /// What to change, one sentence each
    pub hints: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct Warpspec {
    pub version: &'static str,
    pub path: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Generator {
    pub ok: bool,
    pub path: Option<String>,
    /// What `tla-gpu-gen --version` reports; None for a generator too old to say
    pub version: Option<String>,
    pub error: Option<String>,
}

/// The runtime sources a check writes into the cache, which a build from a packaged crate lacks
#[derive(Debug, Serialize)]
pub struct Runtime {
    pub embedded: bool,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Cpu {
    pub arch: &'static str,
    pub os: &'static str,
    pub cores: usize,
    pub cranelift: Cranelift,
}

#[derive(Debug, Serialize)]
pub struct Cranelift {
    pub ok: bool,
    /// The target Cranelift compiles models for
    pub target: Option<String>,
    pub error: Option<String>,
}

/// The GPU backend this platform has: Metal on macOS, CUDA elsewhere
#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum GpuKind {
    #[cfg(target_os = "macos")]
    Metal,
    #[cfg(not(target_os = "macos"))]
    Cuda,
    None,
}

#[derive(Debug, Serialize)]
pub struct Gpu {
    pub ok: bool,
    pub backend: GpuKind,
    pub device: Option<String>,
    /// The PTX target, such as `sm_120`, for an NVIDIA GPU
    pub arch: Option<String>,
    /// The CUDA driver's API version, for an NVIDIA GPU
    pub driver: Option<String>,
    /// NVRTC, which compiles a model the PTX emitter refuses on an NVIDIA GPU; None where
    /// there is no NVIDIA GPU
    pub nvrtc: Option<Nvrtc>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Nvrtc {
    pub ok: bool,
    pub version: Option<String>,
    pub path: Option<String>,
    pub source: Option<&'static str>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct Rust {
    pub cargo: Option<String>,
    pub rustc: Option<String>,
    pub note: &'static str,
}

#[derive(Debug, Serialize)]
pub struct CacheCheck {
    pub path: Option<String>,
    pub exists: bool,
    pub writable: bool,
    pub bytes: u64,
    pub error: Option<String>,
}

const RUST_NOTE: &str = "only needed for --cpu-backend rustc; the default backend never runs it";

/// Looks over this machine, with the cache at `cache_dir` or where checks put it
pub fn run(cache_dir: Option<&Path>) -> Report {
    run_with(cache_dir, crate::runtime::embedded())
}

/// [`run`], with `embedded` as whether this build has its runtime sources
fn run_with(cache_dir: Option<&Path>, embedded: Result<(), &'static str>) -> Report {
    let mut hints = Vec::new();
    let warpspec = Warpspec {
        version: env!("CARGO_PKG_VERSION"),
        path: std::env::current_exe().ok().map(|p| shown(&p)),
    };
    let generator = generator(&mut hints);
    let runtime = runtime(embedded, &mut hints);
    let cpu = cpu(&mut hints);
    let (cache, root) = cache(cache_dir, &mut hints);
    let gpu = gpu(root.as_deref(), &mut hints);
    let rust = Rust {
        cargo: tool_version("cargo"),
        rustc: tool_version("rustc"),
        note: RUST_NOTE,
    };
    Report {
        ok: generator.ok && runtime.embedded && cache.writable,
        warpspec,
        generator,
        runtime,
        cpu,
        gpu,
        rust,
        cache,
        hints,
    }
}

/// Whether a check can write its runtime sources, as `check` decides it
fn runtime(embedded: Result<(), &'static str>, hints: &mut Vec<String>) -> Runtime {
    match embedded {
        Ok(()) => Runtime {
            embedded: true,
            error: None,
        },
        Err(why) => {
            hints.push(
                "install a release binary (https://github.com/praveenperera/warpspec/releases), which embeds the runtime sources, or build warpspec from the repository".to_string(),
            );
            Runtime {
                embedded: false,
                error: Some(why.to_string()),
            }
        }
    }
}

fn generator(hints: &mut Vec<String>) -> Generator {
    let path = match crate::generator::locate() {
        Ok(p) => p,
        Err(stop) => {
            hints.extend(stop.hint.clone());
            return Generator {
                ok: false,
                path: None,
                version: None,
                error: Some(stop.message),
            };
        }
    };
    let run = |arg: &str| crate::proc::output(Command::new(&path).arg(arg));
    let not_gen = |what: String| {
        (
            false,
            None,
            Some(format!("{} is not tla-gpu-gen: {what}", path.display())),
        )
    };
    let (ok, version, error) = match run("--version") {
        Ok(o) if o.status.success() => match parse_version(&String::from_utf8_lossy(&o.stdout)) {
            Some(v) => (true, Some(v), None),
            None => not_gen("--version printed no `tla-gpu-gen <version>` line".to_string()),
        },
        // a generator from before `--version` still answers `--help` with its usage
        Ok(_) => match run("--help") {
            Ok(o) if o.status.success() && is_usage(&String::from_utf8_lossy(&o.stdout)) => {
                (true, None, None)
            }
            Ok(o) => not_gen(format!(
                "it answers neither --version nor --help as tla-gpu-gen does (exit {})",
                o.status
            )),
            Err(e) => (false, None, Some(format!("run {}: {e}", path.display()))),
        },
        Err(e) => (false, None, Some(format!("run {}: {e}", path.display()))),
    };
    if !ok {
        hints.push(
            "tla-gpu-gen does not run: reinstall warpspec, whose release ships both binaries, or set WARPSPEC_GEN to a working tla-gpu-gen".to_string(),
        );
    } else if version.as_deref() != Some(env!("CARGO_PKG_VERSION")) {
        hints.push(format!(
            "tla-gpu-gen is {}, not warpspec's {}: reinstall both from the same release",
            version.as_deref().unwrap_or("an older version"),
            env!("CARGO_PKG_VERSION")
        ));
    }
    Generator {
        ok,
        path: Some(shown(&path)),
        version,
        error,
    }
}

/// The version in `tla-gpu-gen <major>.<minor>.<patch>[-pre]`, the first line clap prints
fn parse_version(stdout: &str) -> Option<String> {
    let line = stdout.lines().next()?;
    let mut words = line.split_whitespace();
    let (name, version) = (words.next()?, words.next()?);
    let core = version.split(['-', '+']).next()?;
    let numbers: Vec<&str> = core.split('.').collect();
    let ok = name == "tla-gpu-gen"
        && words.next().is_none()
        && numbers.len() == 3
        && numbers
            .iter()
            .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
    ok.then(|| version.to_string())
}

/// Whether `stdout` is tla-gpu-gen's `--help`
fn is_usage(stdout: &str) -> bool {
    stdout.contains("Usage: tla-gpu-gen")
}

/// `path` for a report, which a path that is not UTF-8 must not stop
fn shown(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

fn cpu(hints: &mut Vec<String>) -> Cpu {
    let cranelift = match warpspec_cranelift::host_target() {
        Ok(target) => Cranelift {
            ok: true,
            target: Some(target),
            error: None,
        },
        Err(e) => {
            hints.push(
                "Cranelift cannot compile for this CPU, so CPU checks run on the tier-0 interpreter, or with --cpu-backend rustc and a Rust toolchain"
                    .to_string(),
            );
            Cranelift {
                ok: false,
                target: None,
                error: Some(e.to_string()),
            }
        }
    };
    Cpu {
        arch: std::env::consts::ARCH,
        os: std::env::consts::OS,
        cores: std::thread::available_parallelism().map_or(1, |n| n.get()),
        cranelift,
    }
}

/// The cache's report, and its root when one resolves
fn cache(flag: Option<&Path>, hints: &mut Vec<String>) -> (CacheCheck, Option<PathBuf>) {
    let path = match Cache::resolve(flag) {
        Ok(r) => r,
        Err(e) => {
            hints.push("set WARPSPEC_CACHE_DIR or pass --cache-dir".to_string());
            let check = CacheCheck {
                path: None,
                exists: false,
                writable: false,
                bytes: 0,
                error: Some(format!("{e:#}")),
            };
            return (check, None);
        }
    };
    let root = Root::open(path.clone());
    let (writable, error) = match root.as_ref().map_err(String::clone).and_then(writable) {
        Ok(()) => (true, None),
        Err(e) => {
            hints.push(format!(
                "the cache directory {} is not writable: fix it, or point WARPSPEC_CACHE_DIR or --cache-dir at a writable directory",
                path.display()
            ));
            (false, Some(e))
        }
    };
    let root = root.ok();
    let bytes = root
        .as_ref()
        .and_then(|r| crate::cache_cmd::status(r).ok())
        .map_or(0, |s| s.total_bytes);
    let check = CacheCheck {
        exists: matches!(root, Some(Root::Dir(_))),
        path: Some(shown(&path)),
        writable,
        bytes,
        error,
    };
    (check, Some(path))
}

/// Whether a file can be made in the cache, or, before it exists, in the nearest directory
/// above it, where a check would create it
fn writable(root: &Root) -> Result<(), String> {
    let dir = match root {
        Root::Dir(d) => d.as_path(),
        Root::Missing(p) => {
            // the nearest entry above that exists, a broken symlink included
            let above = p
                .ancestors()
                .skip(1)
                .find(|a| std::fs::symlink_metadata(a).is_ok())
                .ok_or_else(|| format!("no directory above {} exists", p.display()))?;
            if !above.is_dir() {
                return Err(format!(
                    "{} cannot be created: {} is not a directory",
                    p.display(),
                    above.display()
                ));
            }
            above
        }
    };
    let probe = dir.join(format!(".warpspec-doctor-{}", std::process::id()));
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe)
        .map_err(|e| format!("create a file in {}: {e}", dir.display()))?;
    let _ = std::fs::remove_file(&probe);
    Ok(())
}

fn gpu(cache_root: Option<&Path>, hints: &mut Vec<String>) -> Gpu {
    let none = |error: String| Gpu {
        ok: false,
        backend: GpuKind::None,
        device: None,
        arch: None,
        driver: None,
        nvrtc: None,
        error: Some(error),
    };
    if let Some(b) = crate::backend::no_gpu_env() {
        return none(b.reason);
    }
    #[cfg(all(feature = "metal", target_os = "macos"))]
    {
        let _ = cache_root;
        match crate::metal::detect() {
            Ok(device) => Gpu {
                ok: true,
                backend: GpuKind::Metal,
                device: Some(device),
                arch: None,
                driver: None,
                nvrtc: None,
                error: None,
            },
            Err(b) => {
                hints.push(b.hint);
                none(b.reason)
            }
        }
    }
    #[cfg(all(not(feature = "metal"), target_os = "macos"))]
    {
        let _ = (cache_root, hints);
        none("this warpspec was built without the metal feature".to_string())
    }
    #[cfg(not(target_os = "macos"))]
    {
        use crate::backend::NoGpu;
        let (device, arch) = match crate::backend::probe_gpu(0) {
            Ok(found) => found,
            Err(NoGpu::Absent(b)) => return none(b.reason),
            Err(NoGpu::Unusable(b)) => {
                hints.push(b.hint);
                return none(b.reason);
            }
        };
        let driver = warpspec_cuda::driver::Driver::load()
            .ok()
            .and_then(|d| d.version().ok())
            .map(|(major, minor)| format!("{major}.{minor}"));
        let nvrtc = cache_root.map(|root| nvrtc(root, &arch, hints));
        Gpu {
            ok: driver.is_some(),
            backend: GpuKind::Cuda,
            device: Some(device),
            arch: Some(arch),
            error: driver
                .is_none()
                .then(|| "the CUDA driver library does not load".to_string()),
            driver,
            nvrtc,
        }
    }
}

#[cfg(not(target_os = "macos"))]
fn nvrtc(root: &Path, arch: &str, hints: &mut Vec<String>) -> Nvrtc {
    use crate::download::Consent;
    match crate::nvrtc_install::find_or_install(root, arch, Consent::Refused, false) {
        Ok(found) => {
            let n = &found.nvrtc;
            let version = format!("{}.{}", n.version.0, n.version.1);
            // discovery hands over an NVRTC that does not compile for the GPU when it finds
            // no other, and one that cannot list its targets is left to the compile, as there
            let unfit = unfit_for(
                crate::nvrtc_install::capability(arch),
                n.supported_archs().ok(),
            );
            if let Some(c) = unfit {
                hints.push(format!(
                    "NVRTC {version} at {} does not compile for sm_{c}: run `warpspec install-nvrtc`, or install a CUDA toolkit whose NVRTC does",
                    n.path
                ));
            }
            Nvrtc {
                ok: unfit.is_none(),
                error: unfit.map(|c| format!("NVRTC {version} does not compile for sm_{c}")),
                version: Some(version),
                path: Some(n.path.clone()),
                source: Some(n.source.name()),
            }
        }
        Err(b) => {
            hints.push(
                "no NVRTC for this GPU: run `warpspec install-nvrtc` so models the PTX emitter refuses run on the GPU".to_string(),
            );
            Nvrtc {
                ok: false,
                version: None,
                path: None,
                source: None,
                error: Some(b.reason),
            }
        }
    }
}

/// The GPU's compute capability when NVRTC's targets (`archs`, None when it cannot list them)
/// leave it out
#[cfg(not(target_os = "macos"))]
fn unfit_for(capability: Option<u32>, archs: Option<Vec<u32>>) -> Option<u32> {
    capability.filter(|c| archs.is_some_and(|a| !a.contains(c)))
}

/// The first line `name --version` prints, when it runs
fn tool_version(name: &str) -> Option<String> {
    let o = crate::proc::output(Command::new(name).arg("--version")).ok()?;
    if !o.status.success() {
        return None;
    }
    let text = String::from_utf8_lossy(&o.stdout);
    Some(text.lines().next()?.trim().to_string()).filter(|s| !s.is_empty())
}

pub fn print(r: &Report) {
    let mark = |ok: bool| if ok { "ok  " } else { "FAIL" };
    let opt = |ok: bool| if ok { "ok  " } else { "--  " };
    let path = |p: &Option<String>| p.as_deref().unwrap_or("unknown path").to_string();
    println!(
        "[ok  ] warpspec {} ({})",
        r.warpspec.version,
        path(&r.warpspec.path)
    );

    let g = &r.generator;
    match &g.error {
        None => println!(
            "[{}] tla-gpu-gen {} ({})",
            mark(g.ok),
            g.version.as_deref().unwrap_or("(version unknown)"),
            path(&g.path)
        ),
        Some(e) => println!("[{}] tla-gpu-gen: {e}", mark(false)),
    }
    match &r.runtime.error {
        None => println!("[ok  ] runtime sources embedded"),
        Some(e) => println!("[{}] runtime: {e}", mark(false)),
    }

    let c = &r.cpu;
    let jit = match (&c.cranelift.target, &c.cranelift.error) {
        (Some(t), _) => format!("Cranelift JIT for {t}"),
        (None, e) => format!("no Cranelift JIT ({})", e.as_deref().unwrap_or("unknown")),
    };
    println!(
        "[{}] CPU: {} cores, {}-{}; {jit}",
        opt(c.cranelift.ok),
        c.cores,
        c.arch,
        c.os
    );

    let gpu = &r.gpu;
    match gpu.backend {
        #[cfg(target_os = "macos")]
        GpuKind::Metal => println!(
            "[ok  ] GPU: Metal, {}",
            gpu.device.as_deref().unwrap_or("unknown device")
        ),
        #[cfg(not(target_os = "macos"))]
        GpuKind::Cuda => {
            println!(
                "[{}] GPU: NVIDIA {} ({}), CUDA driver {}",
                opt(gpu.ok),
                gpu.device.as_deref().unwrap_or("unknown device"),
                gpu.arch.as_deref().unwrap_or("unknown arch"),
                gpu.driver.as_deref().unwrap_or("not loaded")
            );
            if let Some(n) = &gpu.nvrtc {
                match (&n.version, &n.error) {
                    (Some(v), None) => println!(
                        "[ok  ] NVRTC {v} ({}, {})",
                        n.path.as_deref().unwrap_or("?"),
                        n.source.unwrap_or("?")
                    ),
                    (_, e) => println!("[--  ] NVRTC: {}", e.as_deref().unwrap_or("not found")),
                }
            }
        }
        GpuKind::None => println!(
            "[--  ] GPU: none ({}); checks run on the CPU",
            gpu.error.as_deref().unwrap_or("not found")
        ),
    }

    let rust = &r.rust;
    let found = [rust.cargo.as_deref(), rust.rustc.as_deref()]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    if found.is_empty() {
        println!("[--  ] Rust: not found ({})", rust.note);
    } else {
        println!("[ok  ] Rust: {} ({})", found.join(", "), rust.note);
    }

    let cache = &r.cache;
    match &cache.path {
        Some(p) => println!(
            "[{}] cache: {} ({}, {})",
            mark(cache.writable),
            p,
            if cache.writable {
                "writable"
            } else {
                "not writable"
            },
            if cache.exists {
                human_bytes(cache.bytes)
            } else {
                "not created yet".to_string()
            }
        ),
        None => println!(
            "[FAIL] cache: {}",
            cache.error.as_deref().unwrap_or("no cache directory")
        ),
    }

    for h in &r.hints {
        println!("hint: {h}");
    }
    if r.ok {
        println!("ready: warpspec can check specs on this machine");
    } else {
        println!("not ready: fix the FAIL lines above");
    }
}

#[cfg(test)]
mod tests {
    use super::{parse_version, run_with};

    /// A build without the runtime sources, which `check` refuses, fails the doctor too and
    /// says to install a release binary
    #[test]
    fn missing_runtime_fails_the_doctor() {
        let t = tempfile::tempdir().unwrap();
        let report = run_with(Some(t.path()), Err(crate::runtime::NOT_EMBEDDED));
        assert!(!report.ok);
        assert!(!report.runtime.embedded);
        assert_eq!(
            report.runtime.error.as_deref(),
            Some(crate::runtime::NOT_EMBEDDED)
        );
        assert!(
            report
                .hints
                .iter()
                .any(|h| h.contains("https://github.com/praveenperera/warpspec/releases")),
            "{:?}",
            report.hints
        );
        let json = serde_json::to_value(&report).unwrap();
        assert_eq!(json["ok"], false);
        assert_eq!(json["runtime"]["embedded"], false);
        // the same cache, with the runtime there, is no reason to fail
        let report = run_with(Some(t.path()), Ok(()));
        assert!(report.runtime.embedded);
        assert_eq!(report.runtime.error, None);
    }

    #[test]
    fn only_tla_gpu_gen_s_version_line_is_a_version() {
        assert_eq!(
            parse_version("tla-gpu-gen 0.2.1\n").as_deref(),
            Some("0.2.1")
        );
        assert_eq!(
            parse_version("tla-gpu-gen 1.0.0-rc.1").as_deref(),
            Some("1.0.0-rc.1")
        );
        for bogus in [
            "",
            "\n",
            "true",
            "something 1.0.0",
            "tla-gpu-gen",
            "tla-gpu-gen 1.0",
            "tla-gpu-gen x.y.z",
        ] {
            assert_eq!(parse_version(bogus), None, "{bogus:?}");
        }
    }

    /// An NVRTC that lists its targets without the GPU's does not fit; one that cannot list
    /// them is left to the compile, as discovery leaves it
    #[cfg(not(target_os = "macos"))]
    #[test]
    fn an_nvrtc_without_the_gpu_s_target_does_not_fit() {
        use super::unfit_for;
        assert_eq!(unfit_for(Some(120), Some(vec![75, 80, 90])), Some(120));
        assert_eq!(unfit_for(Some(90), Some(vec![75, 80, 90])), None);
        assert_eq!(unfit_for(Some(120), None), None);
        assert_eq!(unfit_for(None, Some(vec![75])), None);
    }
}
