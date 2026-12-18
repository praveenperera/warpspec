// a probe image loads as a probe, never as a verdict model
use warpspec_cranelift::{CompiledModel, ProbeImage};

fn verdict(image: &ProbeImage) -> CompiledModel {
    image.load().unwrap()
}

fn main() {}
