//! Hashes this crate's sources and reports the hash to the crates that depend on it directly,
//! as `DEP_WARPSPEC_LIR_SOURCES`: warpspec-ptx folds it into the identity that keys its cache
//! of emitted PTX, so a change here never serves PTX an older lowering wrote

use std::path::{Path, PathBuf};

/// FNV-1a over `bytes`, from `h`
fn fnv(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            files(&p, out);
        } else {
            out.push(p);
        }
    }
}

fn main() {
    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("set by cargo"));
    let src = manifest.join("src");
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-changed={}", src.display());
    let mut paths = Vec::new();
    files(&src, &mut paths);
    paths.sort();
    // two FNV streams from different offsets make a 128-bit identity
    let (mut a, mut b) = (0xcbf2_9ce4_8422_2325u64, 0x8422_2325_cbf2_9ce4u64);
    for p in &paths {
        let rel = p
            .strip_prefix(&manifest)
            .unwrap_or(p)
            .to_string_lossy()
            .replace('\\', "/");
        let bytes = std::fs::read(p).expect("read a source file");
        for part in [rel.as_bytes(), &(bytes.len() as u64).to_le_bytes(), &bytes] {
            a = fnv(a, part);
            b = fnv(b, part);
        }
        println!("cargo::rerun-if-changed={}", p.display());
    }
    println!("cargo::metadata=sources={a:016x}{b:016x}");
}
