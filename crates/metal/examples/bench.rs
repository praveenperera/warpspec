//! Times the Metal search of a catalog model from its TLA+ source through warpspec-lir's
//! MSL lowering: `cargo run --release -p warpspec-metal --example bench -- <name> [slots_log2]
//! [frontier] [group] [runs] [levels] [batch] [max_slots_log2] [dense]`, a nonzero `dense`
//! keeping a dense bitmap where the model allows one; prints one JSON line per run

#[cfg(target_os = "macos")]
#[path = "../tests/support/model.rs"]
mod model;

#[cfg(target_os = "macos")]
fn main() {
    use warpspec_lir::admission::Admitted;
    use warpspec_metal::bfs::{self, Options};

    let args: Vec<String> = std::env::args().skip(1).collect();
    let name = args.first().expect("a model name");
    let arg = |i: usize, d: u64| args.get(i).map_or(d, |s| s.parse().expect("a number"));
    let opts = Options {
        slots_log2: arg(1, 27) as u32,
        frontier: arg(2, 1 << 24),
        max_frontier: arg(2, 1 << 24),
        group: args.get(3).map_or(warpspec_metal::DEFAULT_GROUP, |s| {
            s.parse().expect("a positive threadgroup size")
        }),
        levels: arg(5, 0) != 0,
        batch: arg(6, u64::from(bfs::BATCH)) as u32,
        max_slots_log2: arg(7, arg(1, 27)) as u32,
        grow_load: 0.5,
        dense: arg(8, 0) != 0,
        progress: None,
    };
    let runs = arg(4, 3);
    let model = model::lowered(name);
    for _ in 0..runs {
        let out = bfs::run(Admitted::check(&model).unwrap(), &opts).expect("search");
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
