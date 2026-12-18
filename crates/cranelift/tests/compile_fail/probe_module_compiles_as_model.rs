// a probe module, which may have left out the checks on pruned states, compiles only as a
// probe
use warpspec_cranelift::CompiledModel;
use warpspec_lir::ProbeModule;

fn verdict(m: &ProbeModule) -> CompiledModel {
    CompiledModel::compile(m).unwrap()
}

fn main() {}
