//! Times the Metal compact search of a checked-in model (model/gen/<name>.rs):
//! `cargo run --release -p warpspec-metal --example compact -- <name> <buckets>
//! [cands] [level_slots_log2] [spill_dir] [spill_ram] [levels]`. `cands` defaults to 2^24 and
//! the chunk is an eighth of it; with `spill_dir` the search spills there, past `spill_ram`
//! bytes of host memory (default: half of what is available once the GPU's buffers are
//! taken). Prints one JSON line, with the process's peak resident memory

#[cfg(target_os = "macos")]
fn main() {
    use std::path::{Path, PathBuf};
    use warpspec_metal::Model;
    use warpspec_metal::compact::{self, Options, SpillOptions};

    let args: Vec<String> = std::env::args().skip(1).collect();
    let name = args.first().expect("a model name");
    let num = |i: usize, d: u64| {
        args.get(i)
            .filter(|s| !s.is_empty() && *s != "-")
            .map_or(d, |s| s.parse().expect("a number"))
    };
    let cands = num(2, 1 << 24);
    let opts = Options {
        buckets: num(1, 1 << 20),
        level_slots_log2: num(
            3,
            u64::from((cands * 4).next_power_of_two().trailing_zeros()),
        ) as u32,
        chunk: (cands / 8).max(1),
        cands,
        group: 256,
        levels: num(6, 0) != 0,
        spill: args
            .get(4)
            .filter(|s| !s.is_empty() && *s != "-")
            .map(|d| SpillOptions {
                dir: PathBuf::from(d),
                ram: args
                    .get(5)
                    .filter(|s| !s.is_empty() && *s != "-")
                    .map(|s| s.parse().expect("bytes")),
            }),
    };
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../model/gen/{name}.rs"));
    let src = std::fs::read_to_string(&path).expect("read the model");
    let low = warpspec_lir::lower_model(&src, name, warpspec_lir::Dialect::Msl).expect("lower");
    let model = Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    };
    let out = compact::run(&model, &opts).expect("search");
    let t = out.totals;
    println!(
        "{}",
        serde_json::json!({
            "model": name, "distinct": t.distinct, "generated": t.gen_all, "depth": t.depth,
            "stop": out.stop.map(|s| s.err), "search_s": out.seconds, "gpu_s": out.gpu_s,
            "setup_s": out.setup_s, "compile_s": out.compile_s, "buckets": opts.buckets,
            "compact_bytes": out.geo.bytes(), "device_bytes": opts.device_bytes(model.meta.words),
            "cands": opts.cands, "chunk": opts.chunk, "level_slots_log2": opts.level_slots_log2,
            "peak_rss": peak_rss(), "spill": out.spill, "levels": out.per_level,
        })
    );
}

/// The process's peak resident set in bytes, from `getrusage` (bytes on macOS)
#[cfg(target_os = "macos")]
fn peak_rss() -> u64 {
    /// `struct rusage`: two timevals, then fourteen longs, of which ru_maxrss is the first
    #[repr(C)]
    struct Rusage {
        times: [i64; 4],
        longs: [i64; 14],
    }
    unsafe extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    let mut r = Rusage {
        times: [0; 4],
        longs: [0; 14],
    };
    // SAFETY: RUSAGE_SELF into a struct rusage
    let ok = unsafe { getrusage(0, &mut r) } == 0;
    if ok { r.longs[0] as u64 } else { 0 }
}

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("the Metal compact bench runs on macOS only");
}
