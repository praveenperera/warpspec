use warpspec_lir::{Lowered, Probe, RunnableGpu};

fn verdict(probe: Lowered<Probe>) -> RunnableGpu {
    probe.into_runnable().unwrap()
}

fn main() {}
