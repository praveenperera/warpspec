//! Writes a generated model's kernels as PTX: `emit_ptx ARCH MODEL.rs > MODEL.ptx`, or the
//! blocker that keeps it off the direct PTX backend on stderr

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [arch, model] = args.as_slice() else {
        eprintln!("usage: emit_ptx ARCH MODEL.rs");
        std::process::exit(2);
    };
    let Some(target) = warpspec_ptx::Target::parse(arch) else {
        eprintln!("{arch}: not an arch the PTX emitter targets");
        std::process::exit(2);
    };
    let src = warpspec_lir::wire::read_gpu(std::path::Path::new(model)).unwrap_or_else(|e| {
        eprintln!("{model}: {e}");
        std::process::exit(2);
    });
    let emitted =
        warpspec_lir::GpuModule::try_from(src).and_then(|m| warpspec_ptx::emit(&m, target));
    match emitted {
        Ok(ptx) => print!("{ptx}"),
        Err(b) => {
            eprintln!("{}: {b}", b.kind_name());
            std::process::exit(1);
        }
    }
}
