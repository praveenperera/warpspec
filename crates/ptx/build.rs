//! Hashes the sources that decide what PTX a model gets, this crate's and warpspec-lir's, into
//! `$OUT_DIR/sources.txt`, so a cache of emitted PTX keyed by it never serves the output of
//! another version of the emitter. warpspec-lir hashes its own sources in its build script
//! and reports the hash as `DEP_WARPSPEC_LIR_SOURCES`, so the identity follows them both in the
//! repository and from packaged crates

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
    let lir = std::env::var("DEP_WARPSPEC_LIR_SOURCES")
        .expect("warpspec-lir's build script reports its sources' hash");
    let lir = format!("warpspec-lir {lir}");
    a = fnv(a, lir.as_bytes());
    b = fnv(b, lir.as_bytes());
    let abi = std::env::var("DEP_WARPSPEC_ABI_SOURCES")
        .expect("warpspec-abi's build script reports its sources' hash");
    let abi = format!("warpspec-abi {abi}");
    a = fnv(a, abi.as_bytes());
    b = fnv(b, abi.as_bytes());
    // a file, not rustc-env, which rustdoc's doctest builds do not get
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("set by cargo"));
    std::fs::write(out.join("sources.txt"), format!("{a:016x}{b:016x}"))
        .expect("write sources.txt");
}
