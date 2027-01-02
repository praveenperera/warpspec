use warpspec_cuda::Kernels;
use warpspec_cuda::search::{Options, run};

fn launch(kernels: &Kernels, opts: &Options) {
    let _ = run(kernels, opts);
}

fn main() {}
