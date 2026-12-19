//! Compiles lowered models with NVRTC, as a check would, without a GPU: `nvrtc_sweep ARCH
//! OUT_DIR MODEL.cu...` reads each MODEL.cu with its MODEL.json, writes OUT_DIR/MODEL.ptx,
//! and prints one line of JSON per model with the compile time, or NVRTC's first error

use std::path::Path;
use std::time::Instant;

use warpspec_cuda::nvrtc::Nvrtc;
use warpspec_cuda::{ModelMeta, Program, format_program_source};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [arch, out, models @ ..] = args.as_slice() else {
        eprintln!("usage: nvrtc_sweep ARCH OUT_DIR MODEL.cu...");
        std::process::exit(2);
    };
    let out = Path::new(out);
    std::fs::create_dir_all(out).expect("create the output directory");
    let nvrtc = Nvrtc::load().unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(1);
    });
    let opts = warpspec_cuda::compile::options(arch);
    let mut failed = 0;
    for m in models {
        let path = Path::new(m);
        let stem = path.file_stem().expect("a model file").to_string_lossy();
        let meta: ModelMeta = serde_json::from_str(
            &std::fs::read_to_string(path.with_extension("json")).expect("read the metadata"),
        )
        .expect("parse the metadata");
        let cu = std::fs::read_to_string(path).expect("read the model");
        let src = format_program_source(meta.words, meta.symmetry, &cu, Program::Search);
        let start = Instant::now();
        // no cache, so every compile is cold
        let line = match nvrtc.compile(&src, &format!("{}.cu", meta.name), &opts) {
            Ok(out_bin) => {
                let ptx = out_bin.ptx.as_deref().unwrap_or_default();
                std::fs::write(out.join(format!("{stem}.ptx")), ptx).expect("write the PTX");
                serde_json::json!({
                    "model": stem, "ok": true, "compile_s": start.elapsed().as_secs_f64(),
                    "ptx_bytes": ptx.len(), "cubin_bytes": out_bin.cubin.as_deref().map_or(0, <[u8]>::len),
                    "calls": ptx.lines().filter(|l| l.trim_start().starts_with("call")).count(),
                })
            }
            Err(e) => {
                failed += 1;
                let msg = e.to_string();
                let first = msg.lines().find(|l| l.contains("error")).unwrap_or(&msg);
                serde_json::json!({"model": stem, "ok": false, "error": first})
            }
        };
        println!("{line}");
    }
    if failed > 0 {
        std::process::exit(1);
    }
}
