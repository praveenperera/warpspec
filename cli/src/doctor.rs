//! `warpspec doctor`: whether this machine can check specs, and what to fix when it cannot.
//! A check needs the runtime sources embedded in this build, a writable cache,
//! and valid cache cap settings, so only those fail the doctor; the generator is built in,
//! and the GPU, Cranelift and a Rust toolchain each only widen what a check can do

use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Serialize;

use crate::cache::{Cache, CachePolicy};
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
    pub builtin: bool,
    pub path: Option<String>,
    pub version: Option<String>,
    pub error: Option<String>,
}

/// The runtime sources a check writes into the cache, and whether they hold the cuda-oxide
/// kernel crate, which a build from crates.io lacks
#[derive(Debug, Serialize)]
pub struct Runtime {
    pub embedded: bool,
    pub error: Option<String>,
    /// Whether `WARPSPEC_CUDA_BACKEND=oxide` can build GPU runners; the default direct PTX and
    /// NVRTC GPU paths need no kernel crate
    pub cuda_oxide_kernels: bool,
    /// Why there is no cuda-oxide kernel crate
    pub cuda_oxide_error: Option<String>,
    /// Whether `WARPSPEC_CUDA_BACKEND=oxide` asks for cuda-oxide, the only case where a missing
    /// kernel crate matters enough to print
    #[serde(skip)]
    pub cuda_oxide_requested: bool,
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
    pub ok: bool,
    pub path: Option<String>,
    pub exists: bool,
    pub writable: bool,
    pub bytes: u64,
    /// Bytes releases before the cache's layout wrote directly in the cache directory, which
    /// no trim or prune removes
    pub legacy_bytes: u64,
    pub error: Option<String>,
}

const RUST_NOTE: &str = "only needed for --cpu-backend rustc; the default backend never runs it";

/// Looks over this machine, with the cache at `cache_dir` or where checks put it
pub fn run(cache_dir: Option<&Path>) -> Report {
    let mut report = run_with(
        cache_dir,
        crate::runtime::embedded(),
        crate::runtime::cuda_oxide_kernels(),
    );
    report.runtime.cuda_oxide_requested =
        std::env::var_os("WARPSPEC_CUDA_BACKEND").is_some_and(|v| v == "oxide");
    report
}

/// [`run`], with `embedded` as whether this build has its runtime sources and `kernels` as
/// whether they hold the cuda-oxide kernel crate
fn run_with(
    cache_dir: Option<&Path>,
    embedded: Result<(), &'static str>,
    kernels: Result<(), &'static str>,
) -> Report {
    let mut hints = Vec::new();
    let warpspec = Warpspec {
        version: env!("CARGO_PKG_VERSION"),
        path: std::env::current_exe().ok().map(|p| shown(&p)),
    };
    let generator = generator();
    let runtime = runtime(embedded, kernels, &mut hints);
    let cpu = cpu(&mut hints);
    let (cache, root) = cache(cache_dir, &mut hints);
    let gpu = gpu(root.as_deref(), &mut hints);
    let rust = Rust {
        cargo: tool_version("cargo"),
        rustc: tool_version("rustc"),
        note: RUST_NOTE,
    };
    Report {
        ok: generator.ok && runtime.embedded && cache.ok,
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

/// Whether a check can write its runtime sources, as `check` decides it, and whether they hold
/// the cuda-oxide kernel crate, which no check needs unless `WARPSPEC_CUDA_BACKEND=oxide`
fn runtime(
    embedded: Result<(), &'static str>,
    kernels: Result<(), &'static str>,
    hints: &mut Vec<String>,
) -> Runtime {
    let (embedded, error) = match embedded {
        Ok(()) => (true, None),
        Err(why) => {
            hints.push(
                "install a release binary (https://github.com/praveenperera/warpspec/releases), which embeds the runtime sources, or reinstall with `cargo install warpspec`".to_string(),
            );
            (false, Some(why.to_string()))
        }
    };
    Runtime {
        embedded,
        error,
        cuda_oxide_kernels: kernels.is_ok(),
        cuda_oxide_error: kernels.err().map(str::to_string),
        cuda_oxide_requested: false,
    }
}

fn generator() -> Generator {
    Generator {
        ok: true,
        builtin: true,
        path: std::env::current_exe().ok().map(|p| shown(&p)),
        version: Some(env!("CARGO_PKG_VERSION").to_string()),
        error: None,
    }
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
                "Cranelift cannot compile for this CPU, so CPU checks run on the interpreter, or with --cpu-backend rustc and a Rust toolchain"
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
    let mut config_errors = Vec::new();
    if let Err(e) = CachePolicy::resolve_total(None) {
        hints.push(format!(
            "invalid cache cap ({e}): set {} to a byte count (such as 128M, 2G, 0) or `unlimited`, or unset it",
            crate::cache::ENV_MAX
        ));
        config_errors.push(e);
    }
    if let Err(e) = CachePolicy::resolve_code() {
        hints.push(format!(
            "invalid code cache cap ({e}): set {} to a byte count (such as 128M, 2G, 0) or `unlimited`, or unset it",
            crate::zero_rustc::code_cache::ENV_MAX
        ));
        config_errors.push(e);
    }
    let path = match Cache::resolve(flag) {
        Ok(r) => r,
        Err(e) => {
            hints.push("set WARPSPEC_CACHE_DIR or pass --cache-dir".to_string());
            let mut errors = vec![format!("{e:#}")];
            errors.extend(config_errors);
            let check = CacheCheck {
                ok: false,
                path: None,
                exists: false,
                writable: false,
                bytes: 0,
                legacy_bytes: 0,
                error: Some(errors.join("; ")),
            };
            return (check, None);
        }
    };
    let root = Root::open(path.clone());
    let mut errors = Vec::new();
    let writable = match root.as_ref().map_err(String::clone).and_then(writable) {
        Ok(()) => true,
        Err(e) => {
            hints.push(format!(
                "the cache at {} cannot be used ({e}): fix it, or point WARPSPEC_CACHE_DIR or --cache-dir at a writable directory",
                path.display()
            ));
            errors.push(e);
            false
        }
    };
    errors.extend(config_errors);
    let root = root.ok();
    if writable && let Some(Root::Dir(dir)) = &root {
        for e in embedded_tree_errors(&dir.join(crate::cache::LAYOUT_DIR)) {
            hints.push(format!(
                "{e}: move what it holds elsewhere and remove the directory, and the next check \
                 installs it again"
            ));
            errors.push(e);
        }
    }
    let status = root.as_ref().and_then(|r| crate::cache_cmd::status(r).ok());
    let bytes = status.as_ref().map_or(0, |s| s.total_bytes);
    let legacy_bytes = status.as_ref().map_or(0, |s| s.legacy_bytes);
    if legacy_bytes > 0 {
        hints.push(format!(
            "{} in {} was written by a warpspec release before the cache layout: a check that \
             writes to the cache removes what has gone {} days unchanged, and once no older \
             warpspec is running, `warpspec cache clean --legacy` removes it all now",
            human_bytes(legacy_bytes),
            path.display(),
            crate::cache::LEGACY_GRACE.as_secs() / 86_400
        ));
    }
    let ok = writable && errors.is_empty();
    let check = CacheCheck {
        ok,
        exists: matches!(root, Some(Root::Dir(_))),
        path: Some(shown(&path)),
        writable,
        bytes,
        legacy_bytes,
        error: (!errors.is_empty()).then(|| errors.join("; ")),
    };
    (check, Some(path))
}

/// Whether a file can be made in the cache's layout (`<cache>/v1/`), or, before it exists, in
/// the cache directory or the nearest directory above it, where a check would create it. If
/// `<cache>/v1` already exists as a regular file, symlink or reparse point, or `<cache>/v1/cache.lock`
/// is not a regular file, this fails just as `warpspec check` fails
fn writable(root: &Root) -> Result<(), String> {
    let probe_dir: PathBuf = match root {
        Root::Dir(d) => {
            let layout = d.join(crate::cache::LAYOUT_DIR);
            match std::fs::symlink_metadata(&layout) {
                Ok(_) => {
                    warpspec_cachefile::verify_real_dir_under(
                        d,
                        Path::new(crate::cache::LAYOUT_DIR),
                    )
                    .map_err(|_| {
                        format!("cache layout {} is not a real directory", layout.display())
                    })?;
                    match warpspec_cachefile::open_existing_lock_under(
                        &layout,
                        Path::new(crate::cache::IN_USE_LOCK),
                    ) {
                        Ok(warpspec_cachefile::ExistingLock::Foreign) => {
                            return Err(format!(
                                "{} is not a regular file",
                                layout.join(crate::cache::IN_USE_LOCK).display()
                            ));
                        }
                        Err(e) => {
                            return Err(format!(
                                "open {}: {e}",
                                layout.join(crate::cache::IN_USE_LOCK).display()
                            ));
                        }
                        Ok(
                            warpspec_cachefile::ExistingLock::Absent
                            | warpspec_cachefile::ExistingLock::Opened(_),
                        ) => {}
                    }
                    layout_entries_usable(&layout)?;
                    layout_areas_writable(&layout)?;
                    layout
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => d.clone(),
                Err(e) => return Err(format!("read {}: {e}", layout.display())),
            }
        }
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
            above.to_path_buf()
        }
    };
    probe_write(&probe_dir)
}

/// Whether a file can be made in `dir`, by making one and removing it: permission bits alone
/// miss ACLs, read-only mounts and a superuser's override
fn probe_write(dir: &Path) -> Result<(), String> {
    let probe = dir.join(format!(".warpspec-doctor-{}", std::process::id()));
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe)
        .map_err(|e| format!("create a file in {}: {e}", dir.display()))?;
    let _ = std::fs::remove_file(&probe);
    Ok(())
}

/// Fails as a check would on the layout `layout` when an area directory it writes in exists
/// but cannot be written: a check creates its scratch, models, records and kernels inside
/// them, so a read-only `tmp/` or `models/` stops it although the layout itself is writable.
/// [`layout_entries_usable`] has already refused any that is not a real directory
fn layout_areas_writable(layout: &Path) -> Result<(), String> {
    use crate::cache::{self, Area};
    let areas = Area::ALL
        .iter()
        .flat_map(|a| a.dirs())
        .filter(|top| *top != cache::NVRTC && *top != cache::LEGACY_TARGET);
    for top in areas {
        let dir = layout.join(top);
        if std::fs::symlink_metadata(&dir).is_ok_and(|m| m.is_dir()) {
            probe_write(&dir).map_err(|e| format!("{e}, so a check cannot write there"))?;
        }
    }
    Ok(())
}

/// Why checks refuse this binary's embedded trees in the layout `layout`, read without changing
/// anything ([`crate::runtime::tree_health`]): every check installs `bundled/<hash>/`, and a
/// check that compiles a runner with rustc `runtime/<hash>/`. A missing or repairable tree is
/// no error, since the check installs it
fn embedded_tree_errors(layout: &Path) -> Vec<String> {
    use crate::runtime::{TreeHealth, tree_health};
    let mut errors = Vec::new();
    if std::fs::symlink_metadata(layout).is_err() {
        return errors;
    }
    for (top, who) in [
        (crate::cache::BUNDLED, "every check"),
        (
            crate::cache::RUNTIME,
            "a check that compiles a runner with rustc",
        ),
    ] {
        if let TreeHealth::Refused(why) = tree_health(layout, top) {
            errors.push(format!("{who} stops here: {why}"));
        }
    }
    errors
}

/// Fails as a check would on the layout `layout`: a check creates its area directories, and
/// opens its locks for reading and writing without following a symlink, so an area that is not
/// a real directory or a lock that is not a writable regular file stops it
fn layout_entries_usable(layout: &Path) -> Result<(), String> {
    use crate::cache::{self, FileKind};
    let areas = cache::Area::ALL
        .iter()
        .flat_map(|a| a.dirs())
        .filter(|top| *top != cache::NVRTC && *top != cache::LEGACY_TARGET);
    for name in areas {
        let path = layout.join(name);
        let kind = match std::fs::symlink_metadata(&path) {
            Ok(m) => FileKind::of(m.file_type()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("read {}: {e}", path.display())),
        };
        if kind != FileKind::Dir {
            return Err(format!(
                "{} is not a real directory, so a check cannot use it; remove it",
                path.display()
            ));
        }
    }
    let runtime_lock = cache::runtime_lock_name(crate::runtime::hash());
    let code_lock = Path::new(cache::CODE).join(crate::zero_rustc::code_cache::LOCK);
    let locks = [
        Path::new(cache::BUILD_LOCK),
        Path::new(runtime_lock.as_str()),
        code_lock.as_path(),
    ];
    for rel in locks {
        let path = layout.join(rel);
        match warpspec_cachefile::open_existing_lock_under(layout, rel) {
            Ok(
                warpspec_cachefile::ExistingLock::Absent
                | warpspec_cachefile::ExistingLock::Opened(_),
            ) => {}
            Ok(warpspec_cachefile::ExistingLock::Foreign) => {
                return Err(format!(
                    "{} is not a regular file, so a check cannot use it; remove it",
                    path.display()
                ));
            }
            Err(e) => return Err(format!("open {}: {e}", path.display())),
        }
    }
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
                    "NVRTC {version} at {} does not compile for sm_{c}, which matters only for models the PTX emitter refuses or a GPU older than sm_70: {}",
                    n.path,
                    nvrtc_remedy(Some(c), nvrtc_overridden()),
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
            // a WARPSPEC_NVRTC that does not load is never replaced by a download, so only
            // discovery's own hint, to fix or unset it, helps there
            hints.push(if nvrtc_overridden() {
                b.hint.clone()
            } else {
                format!(
                    "no NVRTC for this GPU, which only models the PTX emitter refuses and GPUs older than sm_70 need: {}",
                    nvrtc_remedy(crate::nvrtc_install::capability(arch), false),
                )
            });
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

/// Whether `WARPSPEC_NVRTC` names the NVRTC to use, which a check never replaces with a
/// download
#[cfg(not(target_os = "macos"))]
fn nvrtc_overridden() -> bool {
    std::env::var_os("WARPSPEC_NVRTC").is_some_and(|v| !v.is_empty())
}

/// What gets an NVRTC that compiles for compute capability `capability`: the download a check
/// makes with `--install-nvrtc`, offered only when no `WARPSPEC_NVRTC` (`overridden`) stands in
/// its way and a pinned release compiles for the GPU, or else a CUDA toolkit
#[cfg(not(target_os = "macos"))]
fn nvrtc_remedy(capability: Option<u32>, overridden: bool) -> &'static str {
    let download = capability.is_some_and(crate::nvrtc_install::offers);
    match (overridden, download) {
        (true, _) => {
            "point WARPSPEC_NVRTC at a CUDA toolkit's NVRTC that does, or unset it so a check can find or download one"
        }
        (false, true) => {
            "pass --install-nvrtc to `warpspec check`, or install a CUDA toolkit whose NVRTC compiles for it"
        }
        (false, false) => "install a CUDA toolkit whose NVRTC compiles for it",
    }
}

/// The GPU's compute capability when NVRTC's targets (`archs`, None when it cannot list them)
/// leave it out
#[cfg(not(target_os = "macos"))]
fn unfit_for(capability: Option<u32>, archs: Option<Vec<u32>>) -> Option<u32> {
    capability.filter(|c| archs.is_some_and(|a| !a.contains(c)))
}

/// The note that cuda-oxide is unavailable, shown only on Linux, where cuda-oxide builds run,
/// and only when `WARPSPEC_CUDA_BACKEND=oxide` asks for it, since no other check needs it
fn cuda_oxide_line(runtime: &Runtime) -> Option<String> {
    if !cfg!(target_os = "linux") || !runtime.cuda_oxide_requested {
        return None;
    }
    let e = runtime.cuda_oxide_error.as_ref()?;
    Some(format!(
        "[--  ] cuda-oxide kernels: {e}, so WARPSPEC_CUDA_BACKEND=oxide cannot build GPU checks; unset it to write the kernels as PTX"
    ))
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

    match &r.runtime.error {
        None => println!("[ok  ] runtime sources embedded"),
        Some(e) => println!("[{}] runtime: {e}", mark(false)),
    }
    if let Some(line) = cuda_oxide_line(&r.runtime) {
        println!("{line}");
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
        Some(p) => {
            println!(
                "[{}] cache: {} ({}, {})",
                mark(cache.ok),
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
            );
            if let Some(e) = &cache.error {
                println!("       {e}");
            }
        }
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
    use super::run_with;

    /// A build without the runtime sources, which `check` refuses, fails the doctor too and
    /// says to install a release binary
    #[test]
    fn missing_runtime_fails_the_doctor() {
        let t = tempfile::tempdir().unwrap();
        let report = run_with(Some(t.path()), Err(crate::runtime::NOT_EMBEDDED), Ok(()));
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
        let report = run_with(Some(t.path()), Ok(()), Ok(()));
        assert!(report.runtime.embedded);
        assert_eq!(report.runtime.error, None);
    }

    /// A build from crates.io has no cuda-oxide kernel crate, which only that one GPU path
    /// needs: the doctor reports it without failing
    #[test]
    fn missing_cuda_oxide_kernels_are_reported_but_do_not_fail_the_doctor() {
        let t = tempfile::tempdir().unwrap();
        let report = run_with(
            Some(t.path()),
            Ok(()),
            Err(crate::runtime::NO_CUDA_OXIDE_KERNELS),
        );
        assert!(report.ok, "{:?}", report.hints);
        assert!(report.runtime.embedded);
        assert!(!report.runtime.cuda_oxide_kernels);
        let json = serde_json::to_value(&report).unwrap();
        assert_eq!(json["runtime"]["cuda_oxide_kernels"], false);
        assert_eq!(
            json["runtime"]["cuda_oxide_error"],
            crate::runtime::NO_CUDA_OXIDE_KERNELS
        );
        let report = run_with(Some(t.path()), Ok(()), Ok(()));
        assert!(report.runtime.cuda_oxide_kernels);
        assert_eq!(report.runtime.cuda_oxide_error, None);
    }

    /// The text report names the missing cuda-oxide kernel crate only when
    /// `WARPSPEC_CUDA_BACKEND=oxide` asks for it, and `--json` reports it either way
    #[test]
    fn the_cuda_oxide_line_shows_only_when_oxide_is_asked_for() {
        use super::cuda_oxide_line;
        let t = tempfile::tempdir().unwrap();
        let mut report = run_with(
            Some(t.path()),
            Ok(()),
            Err(crate::runtime::NO_CUDA_OXIDE_KERNELS),
        );
        assert_eq!(cuda_oxide_line(&report.runtime), None);
        report.runtime.cuda_oxide_requested = true;
        let json = serde_json::to_value(&report).unwrap();
        assert!(
            json["runtime"].get("cuda_oxide_requested").is_none(),
            "{json}"
        );
        assert_eq!(json["runtime"]["cuda_oxide_kernels"], false);
        let line = cuda_oxide_line(&report.runtime);
        if cfg!(target_os = "linux") {
            assert_eq!(
                line,
                Some(format!(
                    "[--  ] cuda-oxide kernels: {}, so WARPSPEC_CUDA_BACKEND=oxide cannot build GPU checks; unset it to write the kernels as PTX",
                    crate::runtime::NO_CUDA_OXIDE_KERNELS
                ))
            );
        } else {
            assert_eq!(line, None);
        }
        // with the kernel crate there, there is nothing to say
        let mut report = run_with(Some(t.path()), Ok(()), Ok(()));
        report.runtime.cuda_oxide_requested = true;
        assert_eq!(cuda_oxide_line(&report.runtime), None);
    }

    #[test]
    fn generator_reports_builtin() {
        let t = tempfile::tempdir().unwrap();
        let report = run_with(Some(t.path()), Ok(()), Ok(()));
        assert!(report.generator.ok);
        assert!(report.generator.builtin);
        assert_eq!(
            report.generator.version.as_deref(),
            Some(env!("CARGO_PKG_VERSION"))
        );
        assert_eq!(report.generator.error, None);
    }

    /// An NVRTC that lists its targets without the GPU's does not fit; one that cannot list
    /// The doctor offers the download only where a check would make it: no WARPSPEC_NVRTC in
    /// its way and a pinned release that compiles for the GPU
    #[cfg(not(target_os = "macos"))]
    #[test]
    fn the_nvrtc_remedy_offers_only_a_download_a_check_would_make() {
        use super::nvrtc_remedy;
        let download = nvrtc_remedy(Some(120), false);
        if crate::nvrtc_install::offers(120) {
            assert!(download.contains("--install-nvrtc"), "{download}");
        }
        // no pinned release compiles for a Kepler card
        let kepler = nvrtc_remedy(Some(37), false);
        assert!(!kepler.contains("--install-nvrtc"), "{kepler}");
        assert!(kepler.contains("CUDA toolkit"), "{kepler}");
        // a check keeps WARPSPEC_NVRTC rather than download in its place
        let overridden = nvrtc_remedy(Some(120), true);
        assert!(!overridden.contains("--install-nvrtc"), "{overridden}");
        assert!(overridden.contains("WARPSPEC_NVRTC"), "{overridden}");
    }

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
