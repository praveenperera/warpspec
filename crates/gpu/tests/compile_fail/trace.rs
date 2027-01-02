use warpspec_gpu::trace::{TraceDevice, Tracer};
use warpspec_lir::meta::ModelMeta;

fn launch<D: TraceDevice>(dev: D, meta: &ModelMeta) {
    let _ = Tracer::new(dev, meta, 1);
}

fn main() {}
