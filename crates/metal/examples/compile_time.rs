//! Times compiling a model's BFS program on Metal, as a check does at startup: `cargo run
//! --release -p warpspec-metal --example compile_time -- <model.metal | catalog name>
//! [archive dir] [nonce]`. The program is the MSL beside its `.json` metadata (the generator's
//! `--emit-msl` output) or a checked-in model lowered here; with an archive directory the
//! pipelines go through the binary archive cache there; a nonce folded into `fingerprint`
//! gives every kernel code no cache has seen. Prints one JSON line

#[cfg(target_os = "macos")]
#[path = "../tests/support/model.rs"]
mod model;

#[cfg(target_os = "macos")]
fn main() {
    use std::path::Path;
    use std::time::Instant;

    use warpspec_metal::runtime::Gpu;

    // the BFS program's kernels, as `bfs::run` builds them
    const KERNEL_NAMES: [&str; 6] = [
        "ws_seed",
        "ws_seed_ordered",
        "ws_expand",
        "ws_step",
        "ws_zero",
        "ws_rehash",
    ];
    use warpspec_metal::{KERNELS, ModelMeta, format_program_source};

    let args: Vec<String> = std::env::args().skip(1).collect();
    let what = args.first().expect("a .metal file or a catalog name");
    let (words, mut msl) = if what.ends_with(".metal") {
        let msl = std::fs::read_to_string(what).expect("read the MSL");
        let json = std::fs::read_to_string(Path::new(what).with_extension("json"))
            .expect("read the metadata");
        let meta = ModelMeta::parse(serde_json::from_str(&json).expect("JSON")).expect("metadata");
        (meta.words, msl)
    } else {
        let m = model::lowered(what);
        (m.meta().words, m.msl().to_owned())
    };
    let archive = args.get(1).filter(|a| !a.is_empty() && *a != "-");
    if let Some(nonce) = args.get(2) {
        let n: u64 = nonce.parse().expect("a number");
        msl = msl.replace(
            "ulong ws_ret = m_fingerprint(s, ws_trap);",
            &format!("ulong ws_ret = m_fingerprint(s, ws_trap) ^ {n}ul;"),
        );
    }

    let t = Instant::now();
    let gpu = Gpu::new().expect("a Metal device");
    let device_s = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let src = format_program_source(words, &msl, KERNELS);
    let cache = archive.map(warpspec_metal::CacheDir::root);
    let lib = gpu.compile_cached(&src, cache.as_ref()).expect("compile");
    let library_s = t.elapsed().as_secs_f64();
    for k in KERNEL_NAMES {
        gpu.kernel(&lib, k).expect("pipeline");
    }
    let pipelines_s = t.elapsed().as_secs_f64() - library_s;
    // writing the archive back is part of what a run pays, so the total counts it
    let flush = Instant::now();
    let used = lib.finish();
    let flush_s = flush.elapsed().as_secs_f64();
    let total_s = t.elapsed().as_secs_f64();
    println!(
        "{}",
        serde_json::json!({
            "model": what, "lines": src.lines().count(), "device_s": device_s,
            "library_s": library_s, "pipelines_s": pipelines_s, "flush_s": flush_s,
            "total_s": total_s, "archive": used.as_str(), "archive_use": format!("{used:?}"),
        })
    );
}

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("the Metal compile timing runs on macOS only");
}
