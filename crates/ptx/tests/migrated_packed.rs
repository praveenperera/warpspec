//! PTX eligibility and kernels for packed models with pruned successors

#[path = "support/packed.rs"]
mod packed;

use warpspec_abi::walk::StepRule;
use warpspec_gen::pipeline::DeclineReason;
use warpspec_lir::GpuModule;
use warpspec_lir::meta::ChecksRefusal;
use warpspec_ptx::{Target, emit, emit_simulation};

#[test]
fn pruned_action_properties_cannot_use_the_invariant_only_trace() {
    let policies = packed::recorded_policies("pruned_checks_order").unwrap();
    assert!(matches!(
        policies.verdict,
        Err(packed::Refusal::Compiler(DeclineReason::DeviceLiveness(
            ChecksRefusal::PrunedLiveness
        )))
    ));
    assert!(!policies.probe.unwrap().meta.pruned_lowered);
}

#[test]
fn packed_walk_emits_search_and_simulation_kernels() {
    let (m, probe) = packed::pair(5, 3);
    assert_eq!(m.meta.words, 1);
    assert_eq!(m.meta.init, [0]);
    assert!(m.meta.pruned_lowered && !probe.meta.pruned_lowered);
    let gpu = GpuModule::try_from(m).unwrap();
    let target = Target::new(89).unwrap();
    let search = emit(&gpu, target).unwrap();
    let simulation = emit_simulation(&gpu, StepRule::Successor, target).unwrap();
    assert!(search.contains(".target sm_89\n"));
    for entry in [
        "ws_seed",
        "ws_expand",
        "ws_tr_eval",
        "ws_tr_count",
        "ws_tr_emit",
        "ws_tr_ordered",
    ] {
        assert!(search.contains(&format!(".entry {entry}(")), "{entry}");
    }
    for entry in [
        "ws_sim_start",
        "ws_sim_walk",
        "ws_sim_replay",
        "ws_sim_init",
    ] {
        assert!(simulation.contains(&format!(".entry {entry}(")), "{entry}");
    }
}

#[test]
fn raw_union_growth_reaches_the_gpu_fault_table() {
    let (model, _) = packed::recorded("raw_set_union").unwrap();
    assert!(
        model
            .meta
            .sites
            .iter()
            .any(|site| site.fault.cause() == warpspec_abi::FaultCause::EvalError)
    );
    let gpu = GpuModule::try_from(model).unwrap();
    emit(&gpu, Target::new(89).unwrap()).unwrap();
}
