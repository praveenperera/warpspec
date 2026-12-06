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

#[path = "soundness_audit/after_run.rs"]
mod after_run;

#[path = "soundness_audit/same_level.rs"]
mod same_level;

#[path = "soundness_audit/first_stop.rs"]
mod first_stop;

#[path = "soundness_audit/sim_stats.rs"]
mod sim_stats;

#[path = "soundness_audit/stop_totals.rs"]
mod stop_totals;

#[path = "soundness_audit/sim_order.rs"]
mod sim_order;

#[path = "soundness_audit/view.rs"]
mod view;

#[path = "soundness_audit/view_liveness.rs"]
mod view_liveness;

#[path = "soundness_audit/successor_order.rs"]
mod successor_order;

#[path = "soundness_audit/primed_split.rs"]
mod primed_split;

#[path = "soundness_audit/tlc_seed.rs"]
mod tlc_seed;

#[path = "soundness_audit/sim_effects.rs"]
mod sim_effects;

#[path = "soundness_audit/possible_dump.rs"]
mod possible_dump;

#[path = "soundness_audit/trace_rebuild.rs"]
mod trace_rebuild;
