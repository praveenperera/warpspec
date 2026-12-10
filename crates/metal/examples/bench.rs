//! Times the Metal search of a checked-in model (model/gen/<name>.rs) through warpspec-lir's
//! MSL lowering: `cargo run --release -p warpspec-metal --example bench -- <name> [slots_log2]
//! [frontier] [group] [runs] [levels] [batch] [max_slots_log2] [dense]`, a nonzero `dense`
//! keeping a dense bitmap where the model allows one; prints one JSON line per run

#[cfg(target_os = "macos")]
fn main() {
    use std::path::Path;
    use warpspec_lir::Dialect;
    use warpspec_metal::Model;
    use warpspec_metal::bfs::{self, Options};

    let args: Vec<String> = std::env::args().skip(1).collect();
    let name = args.first().expect("a model name");
    let arg = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().expect("a number"));
    let opts = Options {
        slots_log2: arg(1, 27) as u32,
        frontier: arg(2, 1 << 24),
        group: arg(3, 256) as usize,
        levels: arg(5, 0) != 0,
        batch: arg(6, u64::from(bfs::BATCH)) as u32,
        max_slots_log2: arg(7, arg(1, 27)) as u32,
        grow_load: 0.5,
        dense: arg(8, 0) != 0,
        progress: None,
    };
    let runs = arg(4, 3);
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../model/gen/{name}.rs"));
    let src = std::fs::read_to_string(&path).expect("read the model");
    let low = warpspec_lir::lower_model(&src, name, Dialect::Msl).expect("lower");
    let model = Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    };
    for _ in 0..runs {
        let out = bfs::run(&model, &opts).expect("search");
        let t = out.totals;
        println!(
            "{}",
            serde_json::json!({
                "model": name, "distinct": t.distinct, "generated": t.gen_all, "depth": t.depth,
                "stop": out.stop.map(|s| s.err), "search_s": out.seconds, "gpu_s": out.gpu_s,
                "setup_s": out.setup_s, "compile_s": out.compile_s,
                "slots_log2": opts.slots_log2, "frontier": opts.frontier, "group": opts.group,
                "batch": opts.batch, "final_slots_log2": out.slots_log2, "grows": out.grows,
            })
        );
    }
}

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("the Metal bench runs on macOS only");
}
