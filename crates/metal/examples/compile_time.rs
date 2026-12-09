//! Times compiling a model's BFS program on Metal, as a check does at startup: `cargo run
//! --release -p warpspec-metal --example compile_time -- <model.metal | model/gen name>
//! [archive dir] [nonce]`. The program is the MSL beside its `.json` metadata (the generator's
//! `--emit-msl` output) or a checked-in model lowered here; with an archive directory the
//! pipelines go through the binary archive cache there; a nonce folded into `fingerprint`
//! gives every kernel code no cache has seen. Prints one JSON line

#[cfg(target_os = "macos")]
fn main() {
    use std::path::Path;
    use std::time::Instant;

    use warpspec_lir::Dialect;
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
    use warpspec_metal::{Model, ModelMeta};

    let args: Vec<String> = std::env::args().skip(1).collect();
    let what = args.first().expect("a .metal file or a model/gen name");
    let mut model = if what.ends_with(".metal") {
        let msl = std::fs::read_to_string(what).expect("read the MSL");
        let json = std::fs::read_to_string(Path::new(what).with_extension("json"))
            .expect("read the metadata");
        let meta = ModelMeta::parse(serde_json::from_str(&json).expect("JSON")).expect("metadata");
        Model {
            meta,
            msl,
            defines: Vec::new(),
            pipeline_cache: None,
        }
    } else {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../model/gen/{what}.rs"));
        let src = std::fs::read_to_string(&path).expect("read the model");
        let low = warpspec_lir::lower_model(&src, what, Dialect::Msl).expect("lower");
        Model {
            meta: low.meta,
            msl: low.code,
            defines: Vec::new(),
            pipeline_cache: None,
        }
    };
    let archive = args.get(1).filter(|a| !a.is_empty() && *a != "-");
    if let Some(nonce) = args.get(2) {
        let n: u64 = nonce.parse().expect("a number");
        model.msl = model.msl.replace(
            "{ return m_fingerprint(s); }",
            &format!("{{ return m_fingerprint(s) ^ {n}ul; }}"),
        );
    }

    let t = Instant::now();
    let gpu = Gpu::new().expect("a Metal device");
    let device_s = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let src = model.source();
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
