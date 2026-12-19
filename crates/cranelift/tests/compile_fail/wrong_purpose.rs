use warpspec_lir::{Dialect, Lowered, ProbeModule, lower_module};

fn verdict(probe: ProbeModule) -> Lowered {
    lower_module(probe, "counter", Dialect::Cuda).unwrap()
}

fn main() {}
