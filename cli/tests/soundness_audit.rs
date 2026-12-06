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

#[path = "soundness_audit/same_level.rs"]
mod same_level;

#[path = "soundness_audit/generator_record.rs"]
mod generator_record;

#[path = "soundness_audit/widths.rs"]
mod widths;

#[path = "soundness_audit/startup_effects.rs"]
mod startup_effects;

#[path = "soundness_audit/constraint_errors.rs"]
mod constraint_errors;

#[path = "soundness_audit/allocation.rs"]
mod allocation;

#[path = "soundness_audit/init_order.rs"]
mod init_order;

#[path = "soundness_audit/stop_totals.rs"]
mod stop_totals;

#[path = "soundness_audit/view_liveness.rs"]
mod view_liveness;

#[path = "soundness_audit/successor_order.rs"]
mod successor_order;

#[path = "soundness_audit/primed_split.rs"]
mod primed_split;

#[path = "soundness_audit/stop_cause.rs"]
mod stop_cause;

#[path = "soundness_audit/exit_codes.rs"]
mod exit_codes;
