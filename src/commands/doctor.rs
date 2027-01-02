<<<<<<< HEAD
//! `warpspec doctor`: whether this machine can check specs, and what to fix when it cannot
//!
//! The search engines are built in, so only a cache that cannot be used and an invalid cache
//! limit fail the doctor. A GPU, the JIT and a Rust toolchain only widen what a check can do

mod gpu;

use super::cache::{Root, Status, human_bytes, print_json};
use crate::{
    cache::{self, Installs, eviction, health, limit_set},
    request::settings::Setting,
    runner::runtime::Tree,
};
use gpu::Gpu;
use serde::Serialize;
use std::{
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};
||||||| 3e86a7b80
use crate::{cache, runner::runtime::Tree};
use color_eyre::eyre::{Result, ensure};
use serde_json::json;
use std::{path::PathBuf, process::Command};
=======
use crate::cache;
use color_eyre::eyre::{Result, ensure};
use serde_json::json;
use std::path::PathBuf;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_cranelift::wscode::{Artifact, Compatibility};

#[derive(clap::Args)]
pub(crate) struct Doctor {
    /// Output JSON
    #[arg(long)]
    json: bool,
    /// Cache directory to check
    #[arg(long)]
    cache_dir: Option<PathBuf>,
}
<<<<<<< HEAD

#[derive(Serialize)]
struct Report {
    /// Whether a CPU check, which needs no rustc and no GPU, can run and keep what it compiled
    ok: bool,
    warpspec: Warpspec,
    generator: Generator,
    runtime: Runtime,
    cpu: Cpu,
    gpu: Gpu,
    rust: Rust,
    cache: CacheCheck,
    /// What to change, one sentence each
    hints: Vec<String>,
}

#[derive(Serialize)]
struct Warpspec {
    version: &'static str,
    path: Option<String>,
}

#[derive(Serialize)]
struct Generator {
    ok: bool,
    builtin: bool,
    path: Option<String>,
    version: &'static str,
    error: Option<String>,
}

/// The runtime sources `--cpu-backend rustc` builds a runner with
#[derive(Serialize)]
struct Runtime {
    embedded: bool,
    hash: &'static str,
    error: Option<&'static str>,
}

#[derive(Serialize)]
struct Cpu {
    arch: &'static str,
    os: &'static str,
    cores: usize,
    cranelift: Cranelift,
}

#[derive(Serialize)]
struct Cranelift {
    ok: bool,
    /// The target Cranelift compiles models for
    target: Option<String>,
    error: Option<String>,
}

#[derive(Serialize)]
struct Rust {
    cargo: Option<String>,
    rustc: Option<String>,
    /// Whether `--cpu-backend rustc` has all it needs
    available: bool,
    note: &'static str,
}

#[derive(Serialize)]
struct CacheCheck {
    ok: bool,
    path: Option<String>,
    exists: bool,
    writable: bool,
    bytes: u64,
    /// Bytes releases before the cache's layout wrote directly in the cache directory
    legacy_bytes: u64,
    /// Code images warpspec wrote that are damaged
    corrupt: Vec<String>,
    /// Code images of another CPU or build, which this one skips
    other_target: Vec<String>,
    error: Option<String>,
}

const RUST_NOTE: &str = "only needed for --cpu-backend rustc; the default backend never runs it";
const VERSION: &str = env!("CARGO_PKG_VERSION");

pub(crate) fn run(args: Doctor) -> ExitCode {
    let report = Report::new(args.cache_dir);
||||||| 3e86a7b80
fn version(tool: &str) -> Option<String> {
    let output = Command::new(tool).arg("--version").output().ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().to_string())
}
pub(crate) fn run(args: Doctor) -> Result<()> {
    let root = cache::root(args.cache_dir)?;
    cache::Limits::environment()?;
    let mut corrupt = vec![];
    let mut other_target = vec![];
    for entry in cache::eviction::scan(&root)? {
        if !entry.old
            && let Some(key) = entry.key
        {
            match cache::read(&root, &key).and_then(|bytes| {
                Artifact::inspect(&bytes, key.bytes()).map_err(|e| color_eyre::eyre::eyre!(e))
            }) {
                Ok(Compatibility::Native) => {}
                Ok(Compatibility::OtherTarget) => other_target.push(entry.path),
                Err(_) => corrupt.push(entry.path),
            }
        }
    }
    let cargo = version("cargo");
    let rustc = version("rustc");
    let jit = warpspec_cranelift::target_id();
    let ok = jit.is_ok() && corrupt.is_empty();
=======
pub(crate) fn run(args: Doctor) -> Result<()> {
    let root = cache::root(args.cache_dir)?;
    cache::Limits::environment()?;
    let mut corrupt = vec![];
    let mut other_target = vec![];
    for entry in cache::eviction::scan(&root)? {
        if !entry.old
            && let Some(key) = entry.key
        {
            match cache::read(&root, &key).and_then(|bytes| {
                Artifact::inspect(&bytes, key.bytes()).map_err(|e| color_eyre::eyre::eyre!(e))
            }) {
                Ok(Compatibility::Native) => {}
                Ok(Compatibility::OtherTarget) => other_target.push(entry.path),
                Err(_) => corrupt.push(entry.path),
            }
        }
    }
    let jit = warpspec_cranelift::target_id();
    let ok = jit.is_ok() && corrupt.is_empty();
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    if args.json {
<<<<<<< HEAD
        if let Err(e) = print_json(&report) {
            return super::finish(Err(e));
||||||| 3e86a7b80
        println!(
            "{}",
            json!({
                "ok":ok,
                "jit":{"available":jit.is_ok(),"error":jit.err().map(|e|e.to_string())},
                "runtime":{"hash":Tree::hash(),"available":Tree::embedded()},
                "rust":{"cargo":cargo,"rustc":rustc,"optional":true,"available":cargo.is_some() && rustc.is_some() && Tree::embedded()},
                "cache":{"cache_dir":root,"corrupt":corrupt,"other_target":other_target}
            })
        );
    } else {
        println!("CPU JIT: {}", jit.unwrap_or_else(|e| e.to_string()));
        println!("Optional --cpu-backend rustc:");
        println!(
            "Runtime: {}",
            if Tree::embedded() {
                Tree::hash()
            } else {
                "not embedded"
            }
        );
        println!("Cargo: {}", cargo.as_deref().unwrap_or("not found"));
        println!("Rust: {}", rustc.as_deref().unwrap_or("not found"));
        println!("Cache: {}", root.display());
        for path in other_target {
            println!("Skipped other target: {}", path.display());
=======
        println!(
            "{}",
            json!({
                "ok":ok,
                "jit":{"available":jit.is_ok(),"error":jit.err().map(|e|e.to_string())},
                "cache":{"cache_dir":root,"corrupt":corrupt,"other_target":other_target}
            })
        );
    } else {
        println!("CPU JIT: {}", jit.unwrap_or_else(|e| e.to_string()));
        println!("Cache: {}", root.display());
        for path in other_target {
            println!("Skipped other target: {}", path.display());
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    } else {
        report.print();
    }
    if report.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

impl Report {
    fn new(cache_dir: Option<PathBuf>) -> Self {
        let mut hints = vec![];
        let path = std::env::current_exe().ok().map(|p| shown(&p));
        let cpu = Cpu::here(&mut hints);
        let installs = cache::root(cache_dir.clone()).ok().map(Installs::under);
        let cache = CacheCheck::of(cache_dir, &mut hints);
        let gpu = Gpu::here(installs.as_ref(), &mut hints);
        Self {
            ok: cache.ok,
            warpspec: Warpspec {
                version: VERSION,
                path: path.clone(),
            },
            generator: Generator {
                ok: true,
                builtin: true,
                path,
                version: VERSION,
                error: None,
            },
            runtime: Runtime {
                embedded: Tree::embedded(),
                hash: Tree::hash(),
                error: (!Tree::embedded()).then_some("this build has no runtime sources"),
            },
            cpu,
            gpu,
            rust: Rust::here(),
            cache,
            hints,
        }
    }

    fn print(&self) {
        let path = |p: &Option<String>| p.clone().unwrap_or_else(|| "unknown path".to_owned());
        line(
            Mark::Ok,
            &format!("warpspec {VERSION} ({})", path(&self.warpspec.path)),
        );
        match self.runtime.error {
            None => line(Mark::Ok, "runtime sources embedded"),
            Some(e) => line(Mark::Without, &format!("runtime: {e} ({RUST_NOTE})")),
        }
        let cpu = &self.cpu;
        let jit = match (&cpu.cranelift.target, &cpu.cranelift.error) {
            (Some(target), _) => format!("Cranelift JIT for {target}"),
            (None, e) => format!("no Cranelift JIT ({})", e.as_deref().unwrap_or("unknown")),
        };
        line(
            Mark::optional(cpu.cranelift.ok),
            &format!("CPU: {} cores, {}-{}; {jit}", cpu.cores, cpu.arch, cpu.os),
        );
        self.gpu.print();
        let rust = &self.rust;
        let found: Vec<&str> = [&rust.cargo, &rust.rustc]
            .into_iter()
            .filter_map(Option::as_deref)
            .collect();
        if found.is_empty() {
            line(Mark::Without, &format!("Rust: not found ({})", rust.note));
        } else {
            let found = found.join(", ");
            line(Mark::Ok, &format!("Rust: {found} ({})", rust.note));
        }
        self.cache.print();
        for hint in &self.hints {
            println!("hint: {hint}");
        }
        if self.ok {
            println!("ready: warpspec can check specs on this machine");
        } else {
            println!("not ready: fix the FAIL lines above");
        }
    }
}

/// What a line says of its subject
#[derive(Clone, Copy)]
enum Mark {
    Ok,
    /// It is missing, and a check does without it
    Without,
    Fail,
}

impl Mark {
    fn optional(ok: bool) -> Self {
        if ok { Self::Ok } else { Self::Without }
    }
}

fn line(mark: Mark, text: &str) {
    let mark = match mark {
        Mark::Ok => "ok  ",
        Mark::Without => "--  ",
        Mark::Fail => "FAIL",
    };
    println!("[{mark}] {text}");
}

/// `path` for a report, which a path that is not UTF-8 must not stop
fn shown(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

impl Cpu {
    fn here(hints: &mut Vec<String>) -> Self {
        let cranelift = match warpspec_cranelift::host_target() {
            Ok(target) => Cranelift {
                ok: true,
                target: Some(target),
                error: None,
            },
            Err(e) => {
                hints.push(
                    "Cranelift cannot compile for this CPU, so CPU checks run on the interpreter"
                        .to_owned(),
                );
                Cranelift {
                    ok: false,
                    target: None,
                    error: Some(e.to_string()),
                }
            }
        };
        Self {
            arch: std::env::consts::ARCH,
            os: std::env::consts::OS,
            cores: std::thread::available_parallelism().map_or(1, |n| n.get()),
            cranelift,
        }
    }
}

impl Rust {
    fn here() -> Self {
        let (cargo, rustc) = (tool_version("cargo"), tool_version("rustc"));
        Self {
            available: cargo.is_some() && rustc.is_some() && Tree::embedded(),
            cargo,
            rustc,
            note: RUST_NOTE,
        }
    }
}

/// The first line `tool --version` prints, when it runs
fn tool_version(tool: &str) -> Option<String> {
    let output = Command::new(tool).arg("--version").output().ok()?;
    let text = String::from_utf8_lossy(&output.stdout);
    let first = text.lines().next()?.trim();
    (output.status.success() && !first.is_empty()).then(|| first.to_owned())
}

impl CacheCheck {
    fn of(dir: Option<PathBuf>, hints: &mut Vec<String>) -> Self {
        let mut errors = vec![];
        for setting in [Setting::CacheMax, Setting::CodeCacheMax] {
            if let Err(e) = limit_set(setting) {
                let key = setting.name();
                hints.push(format!(
                    "set {key} to a byte count (such as 128M, 2G, 0) or `unlimited`, or unset it"
                ));
                errors.push(format!("invalid cache limit: {e}"));
            }
        }
        let mut check = Self {
            ok: false,
            path: None,
            exists: false,
            writable: false,
            bytes: 0,
            legacy_bytes: 0,
            corrupt: vec![],
            other_target: vec![],
            error: None,
        };
        match cache::root(dir) {
            Ok(dir) => check.look_at(dir, &mut errors, hints),
            Err(e) => {
                hints.push("set WARPSPEC_CACHE_DIR or pass --cache-dir".to_owned());
                errors.push(format!("{e:#}"));
            }
        }
        check.ok = errors.is_empty() && check.corrupt.is_empty();
        check.error = (!errors.is_empty()).then(|| errors.join("; "));
        check
    }

    fn look_at(&mut self, dir: PathBuf, errors: &mut Vec<String>, hints: &mut Vec<String>) {
        let path = shown(&dir);
        self.path = Some(path.clone());
        let root = Root::open(dir.clone());
        self.exists = root.as_ref().is_ok_and(Root::exists);
        let usable = match &root {
            Ok(root) => health::usable(root.path()),
            Err(e) => Err(format!("{e:#}")),
        };
        match usable {
            Ok(()) => self.writable = true,
            Err(e) => {
                hints.push(format!(
                    "fix the cache directory {path}, or point WARPSPEC_CACHE_DIR or --cache-dir \
                     at a writable one; until then every check compiles its model again"
                ));
                errors.push(e);
                return;
            }
        }
        let Ok(root) = root else { return };
        let read = Status::of(&root).and_then(|status| {
            self.bytes = status.total_bytes;
            self.legacy_bytes = status.legacy_bytes;
            self.inspect_images(&dir)
        });
        if let Err(e) = read {
            errors.push(format!("read the cache: {e:#}"));
        }
        if !self.corrupt.is_empty() {
            hints.push(
                "a check that needs a damaged code image writes it again; `warpspec cache clean \
                 --code` removes them all now"
                    .to_owned(),
            );
        }
        if self.legacy_bytes > 0 {
            hints.push(format!(
                "{} in {path} was written by a warpspec release before the cache layout: a check \
                 that writes to the cache removes what has gone {} days unchanged, and once no \
                 older warpspec is running, `warpspec cache clean --old` removes it all now",
                human_bytes(self.legacy_bytes),
                eviction::OLD_GRACE.as_secs() / 86_400
            ));
        }
    }

    fn inspect_images(&mut self, root: &Path) -> color_eyre::Result<()> {
        for entry in eviction::scan(root)? {
            let Some(key) = entry.key.filter(|_| !entry.old) else {
                continue;
            };
            let found = cache::read(root, &key)
                .ok()
                .and_then(|bytes| Artifact::inspect(&bytes, key.bytes()).ok());
            match found {
                Some(Compatibility::Native) => {}
                Some(Compatibility::OtherTarget) => self.other_target.push(shown(&entry.path)),
                None => self.corrupt.push(shown(&entry.path)),
            }
        }
        Ok(())
    }

    fn print(&self) {
        let mark = if self.ok { Mark::Ok } else { Mark::Fail };
        let Some(path) = &self.path else {
            let why = self.error.as_deref().unwrap_or("no cache directory");
            return line(mark, &format!("cache: {why}"));
        };
        let access = if self.writable {
            "writable"
        } else {
            "not writable"
        };
        let size = if self.exists {
            human_bytes(self.bytes)
        } else {
            "not created yet".to_owned()
        };
        line(mark, &format!("cache: {path} ({access}, {size})"));
        if let Some(e) = &self.error {
            println!("       {e}");
        }
        for image in &self.corrupt {
            println!("       damaged code image: {image}");
        }
        if !self.other_target.is_empty() {
            println!(
                "       {} code images are for another CPU or build and are skipped",
                self.other_target.len()
            );
        }
    }
}
