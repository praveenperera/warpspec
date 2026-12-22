//! `cargo xtask package-smoke`: builds `warpspec` from the published crates' `.crate` files
//! alone, as `cargo install warpspec` does, and checks a spec with it on the rustc runner.
//!
//! Each crate is packaged as `cargo publish` would upload it, unpacked outside the checkout,
//! and the CLI is installed from its unpacked tarball with crates.io's copy of every warpspec
//! crate patched to its unpacked tarball. A packaged lock file names its sibling warpspec crates
//! from crates.io once they are published, which a lock written before they are cannot, so the
//! unpacked locks name them as crates.io would, with each `.crate` file's checksum; the CLI's
//! build script must turn host's back into path dependencies for the runner build's `--locked`.
//! The installed binary then reports its runtime through `doctor` and checks a spec with
//! `--cpu-backend rustc`, which builds a runner from the embedded tree, against TLC's counts

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use color_eyre::eyre::{Context, Result, bail, ensure, eyre};
use flate2::read::GzDecoder;
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::package_check::CRATES_IO_LIMIT;
use crate::publish::{self, Crate};
use crate::util;

/// crates.io's registry source, as a lock file names a crate from it
const CRATES_IO: &str = "registry+https://github.com/rust-lang/crates.io-index";

/// The spec the installed binary checks and TLC's answer for it: (distinct, generated, depth)
const SPEC: &str = "specs/regress/MapBagArith";
const SPEC_ARGS: &[&str] = &["--int-bits", "2"];
const TLC_COUNTS: (u64, u64, u64) = (36, 85, 9);

/// Runs the smoke test in `work` (a fresh temporary directory when None, removed afterwards
/// unless `keep`)
pub fn run(root: &Path, work: Option<PathBuf>, keep: bool) -> Result<()> {
    let started = Instant::now();
    let (temp, work) = match work {
        Some(dir) => {
            std::fs::create_dir_all(&dir)?;
            (None, util::absolute(&dir)?)
        }
        None => {
            let temp = tempfile::Builder::new()
                .prefix("warpspec-package-smoke-")
                .tempdir()?;
            let path = temp.path().to_path_buf();
            (Some(temp), path)
        }
    };
    ensure!(
        !work.starts_with(root),
        "the smoke test builds outside the checkout, not in {}",
        work.display()
    );
    println!("working in {}", work.display());

    let crates = publish::ordered(root)?;
    let archives = package_all(&crates, &work.join("package-target"))?;
    let unpacked = unpack_all(&crates, &archives, &work.join("crates"))?;
    let packaged = started.elapsed();

    let bin = install(&crates, &unpacked, &work)?;
    let installed = started.elapsed();

    let cache = work.join("cache");
    let hash = doctor(&bin, &cache)?;
    check(root, &bin, &cache, &work.join("specs"))?;
    runtime_tree(&cache, &hash)?;
    println!(
        "package-smoke passed: packaged in {:.0?}, installed in {:.0?}, checked in {:.0?}",
        packaged,
        installed - packaged,
        started.elapsed() - installed
    );
    if keep && let Some(temp) = temp {
        println!("kept {}", temp.keep().display());
    }
    Ok(())
}

/// Packages every crate, as `cargo publish` uploads it, into `target_dir`
fn package_all(crates: &[Crate], target_dir: &Path) -> Result<BTreeMap<String, PathBuf>> {
    let mut out = BTreeMap::new();
    for krate in crates {
        let archive = publish::package(krate, crates, target_dir, false)?;
        let bytes = std::fs::metadata(&archive)?.len();
        println!(
            "packaged {} {}: {} KiB",
            krate.name,
            krate.version,
            bytes.div_ceil(1024)
        );
        ensure!(
            bytes <= CRATES_IO_LIMIT,
            "{} packs to {bytes} bytes, over crates.io's {CRATES_IO_LIMIT}",
            krate.name
        );
        out.insert(krate.name.clone(), archive);
    }
    Ok(out)
}

/// Unpacks each `.crate` under `dir`, as cargo unpacks a registry's crates, and names the
/// warpspec crates in each lock file as crates.io would; returns each crate's directory
fn unpack_all(
    crates: &[Crate],
    archives: &BTreeMap<String, PathBuf>,
    dir: &Path,
) -> Result<BTreeMap<String, PathBuf>> {
    std::fs::create_dir_all(dir)?;
    let mut checksums = BTreeMap::new();
    let mut out = BTreeMap::new();
    for krate in crates {
        let archive = &archives[&krate.name];
        let bytes = std::fs::read(archive)?;
        checksums.insert(krate.name.clone(), format!("{:x}", Sha256::digest(&bytes)));
        tar::Archive::new(GzDecoder::new(bytes.as_slice()))
            .unpack(dir)
            .wrap_err_with(|| format!("unpacking {}", archive.display()))?;
        let unpacked = dir.join(format!("{}-{}", krate.name, krate.version));
        ensure!(
            unpacked.join("Cargo.toml.orig").is_file(),
            "{} holds no Cargo.toml.orig",
            archive.display()
        );
        out.insert(krate.name.clone(), unpacked);
    }
    for (name, unpacked) in &out {
        let lock = unpacked.join("Cargo.lock");
        if lock.is_file() {
            as_crates_io_would(&lock, name, &checksums)?;
        }
    }
    Ok(out)
}

/// Rewrites the lock file `lock` of the crate `own` so every other warpspec crate in it comes
/// from crates.io with its `.crate` file's checksum, as the lock `cargo publish` writes once
/// they are published does
fn as_crates_io_would(lock: &Path, own: &str, checksums: &BTreeMap<String, String>) -> Result<()> {
    let text = std::fs::read_to_string(lock)?;
    let mut parsed: toml::Table = toml::from_str(&text)?;
    let packages = parsed
        .get_mut("package")
        .and_then(toml::Value::as_array_mut)
        .ok_or_else(|| eyre!("{} lists no packages", lock.display()))?;
    for package in packages.iter_mut().filter_map(toml::Value::as_table_mut) {
        let Some(name) = package.get("name").and_then(toml::Value::as_str) else {
            continue;
        };
        if name == own {
            continue;
        }
        if let Some(sum) = checksums.get(name) {
            let sum = sum.clone();
            package.insert("source".to_owned(), CRATES_IO.into());
            package.insert("checksum".to_owned(), sum.into());
        }
    }
    std::fs::write(
        lock,
        format!(
            "# This file is automatically @generated by Cargo.\n# It is not intended for manual editing.\n{}",
            toml::to_string(&parsed)?
        ),
    )?;
    Ok(())
}

/// `cargo install` of the unpacked CLI into `work`/root, from `work` so no config in the
/// checkout applies, with crates.io's warpspec crates patched to the unpacked ones; returns
/// the installed binary
fn install(crates: &[Crate], unpacked: &BTreeMap<String, PathBuf>, work: &Path) -> Result<PathBuf> {
    let cli = crates
        .iter()
        .find(|c| c.name == "warpspec")
        .ok_or_else(|| eyre!("no warpspec crate is published"))?;
    let install_root = work.join("root");
    let status = util::cargo()
        .args(["install", "--quiet", "--path"])
        .arg(&unpacked[&cli.name])
        .arg("--root")
        .arg(&install_root)
        .arg("--target-dir")
        .arg(work.join("target"))
        .args(publish::patch_args(crates, |c| unpacked[&c.name].clone()))
        .env_remove("CARGO_TARGET_DIR")
        .env_remove("CARGO_BUILD_BUILD_DIR")
        .current_dir(work)
        .status()
        .wrap_err("running cargo install")?;
    ensure!(
        status.success(),
        "cargo install of the packaged warpspec failed"
    );
    let bin = install_root
        .join("bin")
        .join(format!("warpspec{}", std::env::consts::EXE_SUFFIX));
    ensure!(bin.is_file(), "cargo install wrote no {}", bin.display());
    Ok(bin)
}

/// Runs the installed `bin` and parses the JSON it prints
fn json(cmd: &mut Command) -> Result<(Option<i32>, Value)> {
    let output = cmd
        .env("WARPSPEC_TIER0", "off")
        .output()
        .wrap_err("running the installed warpspec")?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let value = serde_json::from_str(&stdout).wrap_err_with(|| {
        format!(
            "parsing warpspec's JSON:\n{stdout}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    })?;
    Ok((output.status.code(), value))
}

/// The doctor finds the runtime sources embedded and ready for standalone runner builds; returns
/// the hash that names them
fn doctor(bin: &Path, cache: &Path) -> Result<String> {
    let (_, v) = json(
        Command::new(bin)
            .args(["doctor", "--json", "--cache-dir"])
            .arg(cache),
    )?;
    println!("doctor: runtime {}", v["runtime"]);
    ensure!(v["ok"] == true, "doctor reported not ok: {v}");
    ensure!(
        v["runtime"]["available"] == true,
        "runtime not embedded: {v}"
    );
    v["runtime"]["hash"]
        .as_str()
        .filter(|hash| !hash.is_empty())
        .map(str::to_owned)
        .ok_or_else(|| eyre!("runtime hash missing: {v}"))
}

/// The installed binary checks the spec on the rustc runner, outside the checkout, with TLC's
/// verdict and counts
fn check(root: &Path, bin: &Path, cache: &Path, specs: &Path) -> Result<()> {
    std::fs::create_dir_all(specs)?;
    let name = Path::new(SPEC)
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| eyre!("{SPEC} names no file"))?;
    for ext in ["tla", "cfg"] {
        std::fs::copy(
            root.join(format!("{SPEC}.{ext}")),
            specs.join(format!("{name}.{ext}")),
        )?;
    }
    let started = Instant::now();
    let (code, v) = json(
        Command::new(bin)
            .args(["check", &format!("{name}.tla"), &format!("{name}.cfg")])
            .args(["--cpu", "--cpu-backend", "rustc", "--json"])
            .args(SPEC_ARGS)
            .arg("--cache-dir")
            .arg(cache)
            .current_dir(specs),
    )?;
    let counts = (
        v["stats"]["distinct"].as_u64(),
        v["stats"]["generated"].as_u64(),
        v["stats"]["depth"].as_u64(),
    );
    println!(
        "check {name} --cpu-backend rustc: {} {counts:?} in {:.0?}",
        v["result"],
        started.elapsed()
    );
    ensure!(code == Some(0), "exit code {code:?}: {v}");
    ensure!(v["result"] == "ok", "result: {v}");
    ensure!(v["cpu_backend"] == "rustc", "backend: {v}");
    let want = TLC_COUNTS;
    ensure!(
        counts == (Some(want.0), Some(want.1), Some(want.2)),
        "counts {counts:?}, TLC's are {want:?}: {v}"
    );
    Ok(())
}

/// The one entry of `dir`, which must be named `name`
fn only_entry(dir: &Path, name: &str) -> Result<PathBuf> {
    let entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .wrap_err_with(|| format!("reading {}", dir.display()))?
        .map(|e| e.map(|e| e.path()))
        .collect::<std::io::Result<_>>()?;
    match entries.as_slice() {
        [entry] if entry.file_name().is_some_and(|n| n == name) => Ok(entry.clone()),
        _ => bail!(
            "expected only {name} in {}, found {entries:?}",
            dir.display()
        ),
    }
}

/// The runtime tree the check built its runner from, named by the `hash` the doctor reports,
/// holds the published crates' sources, with no kernel crate
fn runtime_tree(cache: &Path, hash: &str) -> Result<()> {
    // each runtime's runners build in a target directory of their own, which holds the tree
    let work = only_entry(&cache.join("v1/targets"), hash)?;
    let tree = only_entry(&work.join("runtime"), hash)?;
    for file in [
        "abi/Cargo.toml",
        "abi/src/lib.rs",
        "host/Cargo.toml",
        "host/Cargo.lock",
        "host/build.rs",
        "intern/Cargo.toml",
        "store/Cargo.toml",
        "store/src/cset.rs",
        "tableau/src/product.rs",
        "trace/Cargo.toml",
        "trace/build.rs",
        "value/Cargo.toml",
        "value/build.rs",
        "value/src/canon.rs",
    ] {
        ensure!(tree.join(file).is_file(), "{} lacks {file}", tree.display());
    }
    // runners build on the value core alone, never on the TLC object model
    for dir in ["kernels", "tlc-value"] {
        ensure!(!tree.join(dir).exists(), "{} holds {dir}", tree.display());
    }
    let manifest: toml::Table =
        toml::from_str(&std::fs::read_to_string(tree.join("host/Cargo.toml"))?)?;
    for (dep, path) in [
        ("warpspec-abi", "../abi"),
        ("warpspec-intern", "../intern"),
        ("warpspec-store", "../store"),
        ("warpspec-tableau", "../tableau"),
        ("warpspec-trace", "../trace"),
    ] {
        let found = manifest
            .get("dependencies")
            .and_then(|d| d.get(dep))
            .and_then(|d| d.get("path"))
            .and_then(toml::Value::as_str);
        ensure!(
            found == Some(path),
            "host/Cargo.toml names {dep} at {found:?}, not by its path {path}"
        );
    }
    let intern: toml::Table =
        toml::from_str(&std::fs::read_to_string(tree.join("intern/Cargo.toml"))?)?;
    let found = intern
        .get("dependencies")
        .and_then(|d| d.get("warpspec-value"))
        .and_then(|d| d.get("path"))
        .and_then(toml::Value::as_str);
    ensure!(
        found == Some("../value"),
        "intern/Cargo.toml names warpspec-value at {found:?}, not by its path ../value"
    );
    let lock: toml::Table =
        toml::from_str(&std::fs::read_to_string(tree.join("host/Cargo.lock"))?)?;
    let sourced: Vec<&str> = lock
        .get("package")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter(|p| {
            p.get("name")
                .and_then(toml::Value::as_str)
                .is_some_and(|n| n.starts_with("warpspec-"))
                && p.get("source").is_some()
        })
        .filter_map(|p| p.get("name").and_then(toml::Value::as_str))
        .collect();
    ensure!(
        sourced.is_empty(),
        "host/Cargo.lock still names {sourced:?} from a registry"
    );
    println!(
        "runtime tree {} holds the published sources",
        tree.display()
    );
    Ok(())
}
