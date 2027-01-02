//! Reports this package's source hash to direct dependents as `DEP_WARPSPEC_ABI_SOURCES`, which
//! `warpspec-ptx` folds into its PTX cache key
//!
//! The hash covers every source file, so any edit here, `check_order.rs`'s rules included,
//! rebuilds every cached PTX module once. The PTX modules do not compile `check_order.rs` in, and
//! a change to the check order alone costs them one needless rebuild, which keeps the key a
//! plain hash of the directory

use std::path::{Path, PathBuf};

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
    let root = std::env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    println!("cargo::rerun-if-changed=build.rs");

    let manifest = PathBuf::from(&root);
    let src = manifest.join("src");
    println!("cargo::rerun-if-changed={}", src.display());
    let mut paths = Vec::new();
    files(&src, &mut paths);
    paths.sort();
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
