//! Adversarial soundness regressions checked against TLC 2.19's verdicts, on the Cranelift JIT
//! and the `rustc` CPU backends: each module holds one bug class that once let a check finish
//! with a wrong answer or a duplicated effect, so the class cannot return unnoticed

#[path = "support/harness.rs"]
mod harness;

#[path = "soundness_audit/support.rs"]
mod support;

#[path = "soundness_audit/multiplicity.rs"]
mod multiplicity;

#[path = "soundness_audit/shadowing.rs"]
mod shadowing;

#[path = "soundness_audit/hostile_text.rs"]
mod hostile_text;

#[path = "soundness_audit/speculative.rs"]
mod speculative;

#[path = "soundness_audit/maps.rs"]
mod maps;

#[path = "soundness_audit/first_failure.rs"]
mod first_failure;

#[path = "soundness_audit/assigned.rs"]
mod assigned;

#[path = "soundness_audit/startup_checks.rs"]
mod startup_checks;

#[path = "soundness_audit/liveness_atoms.rs"]
mod liveness_atoms;

#[path = "soundness_audit/init_effects.rs"]
mod init_effects;
#[path = "soundness_audit/same_level.rs"]
mod same_level;

#[path = "soundness_audit/stop_counts.rs"]
mod stop_counts;

#[path = "soundness_audit/init_order.rs"]
mod init_order;

#[path = "soundness_audit/property_setup.rs"]
mod property_setup;

#[path = "soundness_audit/view_liveness.rs"]
mod view_liveness;

#[path = "soundness_audit/successor_order.rs"]
mod successor_order;

#[path = "soundness_audit/primed_split.rs"]
mod primed_split;

#[path = "soundness_audit/composition.rs"]
mod composition;

#[path = "soundness_audit/property_names.rs"]
mod property_names;
