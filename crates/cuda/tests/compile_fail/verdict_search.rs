use warpspec_cuda::Kernels;
use warpspec_cuda::search::{Options, verdict};

fn launch(kernels: &Kernels, opts: &Options) {
    let _ = verdict(kernels, opts);
}

fn main() {}
