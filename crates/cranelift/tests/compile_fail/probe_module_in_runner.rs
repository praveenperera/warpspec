// the runner's file reports a verdict, so a probe module, which may have left out the checks
// on pruned states, never becomes one
use warpspec_lir::{EmittedRust, ProbeModule, RunnerSource, emit_runner};

fn runner(p: &ProbeModule, src: &RunnerSource<'_>) -> EmittedRust {
    emit_runner(p, src).unwrap()
}

fn main() {}
