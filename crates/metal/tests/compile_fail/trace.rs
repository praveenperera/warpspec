use warpspec_metal::Model;
use warpspec_metal::trace::Tracer;

fn launch(model: &Model) {
    let _ = Tracer::new(model);
    let _ = Tracer::with_run(model, 1);
    let _ = Tracer::open(model, 1);
}

fn main() {}
