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

#[path = "soundness_audit/invariant_order.rs"]
mod invariant_order;

#[path = "soundness_audit/hostile_text.rs"]
mod hostile_text;

#[path = "soundness_audit/speculative.rs"]
mod speculative;

#[path = "soundness_audit/maps.rs"]
mod maps;

#[path = "soundness_audit/jvm_properties.rs"]
mod jvm_properties;
#[path = "soundness_audit/same_level.rs"]
mod same_level;

#[path = "soundness_audit/lazy_union.rs"]
mod lazy_union;

#[path = "soundness_audit/lazy_fingerprint.rs"]
mod lazy_fingerprint;

#[path = "soundness_audit/print_order.rs"]
mod print_order;

#[path = "soundness_audit/symmetry_storage.rs"]
mod symmetry_storage;

#[path = "soundness_audit/continue_invariants.rs"]
mod continue_invariants;

#[path = "soundness_audit/init_order.rs"]
mod init_order;

#[path = "soundness_audit/full_table.rs"]
mod full_table;

#[path = "soundness_audit/view_liveness.rs"]
mod view_liveness;

#[path = "soundness_audit/successor_order.rs"]
mod successor_order;

#[path = "soundness_audit/primed_split.rs"]
mod primed_split;

#[path = "soundness_audit/pruned_invariant.rs"]
mod pruned_invariant;
