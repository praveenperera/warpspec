use warpspec_cuda::driver::{Device, Image};

fn launch(dev: &Device, image: Image) {
    let _ = dev.load_module(image);
}

fn main() {}
