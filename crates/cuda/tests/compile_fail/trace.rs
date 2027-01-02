use warpspec_cuda::Kernels;
use warpspec_cuda::trace::Tracer;

fn launch(kernels: &Kernels) {
    let _ = Tracer::open(kernels, 0);
    let _ = Tracer::with_run(kernels, 0, 1);
}

fn main() {}
