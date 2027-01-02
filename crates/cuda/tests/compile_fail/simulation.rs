use warpspec_cuda::Kernels;
use warpspec_cuda::sim::Simulator;

fn launch(kernels: &Kernels) {
    let _ = Simulator::open(kernels, 0);
}

fn main() {}
