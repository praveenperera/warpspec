//! Adversarial soundness regressions checked against TLC 2.19's verdicts, on the Cranelift JIT,
//! the `rustc` CPU backend and the default backend on a cold check with tier 0 on
//! (`AUTO_COLD`), which gives tier 0's verdict wherever tier 0 checks the spec, and for the
//! local modules of `shadowing` and the tier-0
//! fixtures of the modules from `let_effects` on, on the default backend cold and warm, the
//! interpreter, and for the later ones the JIT's `--compact` and `--spill` too: each
//! module holds one bug class that once let a check finish with a wrong answer or a duplicated
//! effect, so the class cannot return unnoticed

#[path = "support/harness.rs"]
mod harness;

#[path = "soundness_audit/support.rs"]
mod support;

#[path = "soundness_audit/conformance.rs"]
mod conformance;

#[path = "soundness_audit/evaluation_order.rs"]
mod evaluation_order;

#[path = "soundness_audit/fixed_lengths.rs"]
mod fixed_lengths;

#[path = "soundness_audit/value_order.rs"]
mod value_order;

#[path = "soundness_audit/unlike_values.rs"]
mod unlike_values;

#[path = "soundness_audit/made_strings.rs"]
mod made_strings;

#[path = "soundness_audit/cbor.rs"]
mod cbor;

#[path = "soundness_audit/runtime_effects.rs"]
mod runtime_effects;

#[path = "soundness_audit/local_instance.rs"]
mod local_instance;

#[path = "soundness_audit/multiplicity.rs"]
mod multiplicity;

#[path = "soundness_audit/nested_parts.rs"]
mod nested_parts;

#[path = "soundness_audit/shadowing.rs"]
mod shadowing;

#[path = "soundness_audit/bag_dispatch.rs"]
mod bag_dispatch;

#[path = "soundness_audit/invariant_order.rs"]
mod invariant_order;

#[path = "soundness_audit/hostile_text.rs"]
mod hostile_text;

#[path = "soundness_audit/speculative.rs"]
mod speculative;

#[path = "soundness_audit/maps.rs"]
mod maps;

#[path = "soundness_audit/let_effects.rs"]
mod let_effects;

#[path = "soundness_audit/surrogates.rs"]
mod surrogates;

#[path = "soundness_audit/startup_errors.rs"]
mod startup_errors;

#[path = "soundness_audit/temporal_shape.rs"]
mod temporal_shape;

#[path = "soundness_audit/operator_scope.rs"]
mod operator_scope;

#[path = "soundness_audit/copied_operators.rs"]
mod copied_operators;

#[path = "soundness_audit/check_order.rs"]
mod check_order;

#[path = "soundness_audit/skipped_liveness.rs"]
mod skipped_liveness;

#[path = "soundness_audit/lasso_recovery.rs"]
mod lasso_recovery;

#[path = "soundness_audit/function_sets.rs"]
mod function_sets;

#[path = "soundness_audit/symmetry_sets.rs"]
mod symmetry_sets;

#[path = "soundness_audit/symmetry_factors.rs"]
mod symmetry_factors;

#[path = "soundness_audit/fixed_table.rs"]
mod fixed_table;

#[path = "soundness_audit/dense_bitmap.rs"]
mod dense_bitmap;

#[path = "soundness_audit/dfid.rs"]
mod dfid;

#[path = "soundness_audit/after_run.rs"]
mod after_run;

#[path = "soundness_audit/first_failure.rs"]
mod first_failure;
#[path = "soundness_audit/jvm_properties.rs"]
mod jvm_properties;

#[path = "soundness_audit/assigned.rs"]
mod assigned;

#[path = "soundness_audit/startup_checks.rs"]
mod startup_checks;

#[path = "soundness_audit/tool_answers.rs"]
mod tool_answers;

#[path = "soundness_audit/tlc_eval.rs"]
mod tlc_eval;

#[path = "soundness_audit/liveness_after_stop.rs"]
mod liveness_after_stop;
#[path = "soundness_audit/liveness_atoms.rs"]
mod liveness_atoms;

#[path = "soundness_audit/init_effects.rs"]
mod init_effects;

#[path = "soundness_audit/same_level.rs"]
mod same_level;

#[path = "soundness_audit/cfg_reading.rs"]
mod cfg_reading;

#[path = "soundness_audit/tier0_values.rs"]
mod tier0_values;

#[path = "soundness_audit/sorted_domains.rs"]
mod sorted_domains;

#[path = "soundness_audit/argument_order.rs"]
mod argument_order;

#[path = "soundness_audit/strict_text.rs"]
mod strict_text;

#[path = "soundness_audit/observed_sizes.rs"]
mod observed_sizes;

#[path = "soundness_audit/membership_kinds.rs"]
mod membership_kinds;

#[path = "soundness_audit/interval_sizes.rs"]
mod interval_sizes;

#[path = "soundness_audit/tlc_module_errors.rs"]
mod tlc_module_errors;

#[path = "soundness_audit/domain_forms.rs"]
mod domain_forms;

#[path = "soundness_audit/action_split.rs"]
mod action_split;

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

#[path = "soundness_audit/lazy_union.rs"]
mod lazy_union;

#[path = "soundness_audit/runtime_class_sets.rs"]
mod runtime_class_sets;

#[path = "soundness_audit/lazy_fingerprint.rs"]
mod lazy_fingerprint;

#[path = "soundness_audit/stop_counts.rs"]
mod stop_counts;

#[path = "soundness_audit/property_setup.rs"]
mod property_setup;

#[path = "soundness_audit/startup.rs"]
mod startup;

#[path = "soundness_audit/instance_refs.rs"]
mod instance_refs;

#[path = "soundness_audit/fingerprint.rs"]
mod fingerprint;

#[path = "soundness_audit/membership_eval.rs"]
mod membership_eval;

#[path = "soundness_audit/config_props.rs"]
mod config_props;

#[path = "soundness_audit/empty_forms.rs"]
mod empty_forms;

#[path = "soundness_audit/membership.rs"]
mod membership;

#[path = "soundness_audit/lazy_apply.rs"]
mod lazy_apply;

#[path = "soundness_audit/stored_sets.rs"]
mod stored_sets;

#[path = "soundness_audit/print_order.rs"]
mod print_order;

#[path = "soundness_audit/keyed_masks.rs"]
mod keyed_masks;

#[path = "soundness_audit/product_keys.rs"]
mod product_keys;

#[path = "soundness_audit/symmetry_storage.rs"]
mod symmetry_storage;

#[path = "soundness_audit/continue_invariants.rs"]
mod continue_invariants;

#[path = "soundness_audit/init_order.rs"]
mod init_order;

#[path = "soundness_audit/full_table.rs"]
mod full_table;

#[path = "soundness_audit/union_staging.rs"]
mod union_staging;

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

#[path = "soundness_audit/init_check_order.rs"]
mod init_check_order;

#[path = "soundness_audit/stop_order_totals.rs"]
mod stop_order_totals;

#[path = "soundness_audit/view_liveness.rs"]
mod view_liveness;

#[path = "soundness_audit/symmetry_liveness.rs"]
mod symmetry_liveness;

#[path = "soundness_audit/successor_order.rs"]
mod successor_order;

#[path = "soundness_audit/primed_split.rs"]
mod primed_split;

#[path = "soundness_audit/record_order.rs"]
mod record_order;

#[path = "soundness_audit/tlc_seed.rs"]
mod tlc_seed;

#[path = "soundness_audit/sim_effects.rs"]
mod sim_effects;

#[path = "soundness_audit/possible_dump.rs"]
mod possible_dump;

#[path = "soundness_audit/trace_rebuild.rs"]
mod trace_rebuild;

#[path = "soundness_audit/pruned_invariant.rs"]
mod pruned_invariant;

#[path = "soundness_audit/composition.rs"]
mod composition;
#[path = "soundness_audit/composition_places.rs"]
mod composition_places;

#[path = "soundness_audit/property_names.rs"]
mod property_names;

#[path = "soundness_audit/table_growth_order.rs"]
mod table_growth_order;

#[path = "soundness_audit/effect_order.rs"]
mod effect_order;

#[path = "soundness_audit/init_tlc_order.rs"]
mod init_tlc_order;
#[path = "soundness_audit/intern_order.rs"]
mod intern_order;
#[path = "soundness_audit/intern_unlift.rs"]
mod intern_unlift;

#[path = "soundness_audit/lazy_sets.rs"]
mod lazy_sets;

#[path = "soundness_audit/lazy_filter_errors.rs"]
mod lazy_filter_errors;

#[path = "soundness_audit/fresh_constants.rs"]
mod fresh_constants;

#[path = "soundness_audit/spec_conjuncts.rs"]
mod spec_conjuncts;

#[path = "soundness_audit/invariant_replay.rs"]
mod invariant_replay;

#[path = "soundness_audit/java_folds.rs"]
mod java_folds;

#[path = "soundness_audit/emitted_stop.rs"]
mod emitted_stop;

#[path = "soundness_audit/stop_cause.rs"]
mod stop_cause;

#[path = "soundness_audit/exit_codes.rs"]
mod exit_codes;

#[path = "soundness_audit/enabled_overflow.rs"]
mod enabled_overflow;

#[path = "soundness_audit/connected_components.rs"]
mod connected_components;

#[path = "soundness_audit/standard_replacement.rs"]
mod standard_replacement;

#[path = "soundness_audit/chi_square_boundary.rs"]
mod chi_square_boundary;

#[path = "soundness_audit/fuzztla.rs"]
mod fuzztla;

#[path = "soundness_audit/constant_subscript.rs"]
mod constant_subscript;

#[path = "soundness_audit/tableau_constants.rs"]
mod tableau_constants;

#[path = "soundness_audit/interval_set_rep.rs"]
mod interval_set_rep;
#[path = "soundness_audit/startup_scope.rs"]
mod startup_scope;

#[path = "soundness_audit/tier0_race.rs"]
mod tier0_race;

#[path = "soundness_audit/instance_enabled.rs"]
mod instance_enabled;
#[path = "soundness_audit/parameterized_enabled.rs"]
mod parameterized_enabled;

#[path = "soundness_audit/trace_validation.rs"]
mod trace_validation;

#[path = "soundness_audit/filtered_init.rs"]
mod filtered_init;
#[path = "soundness_audit/tlcget_keys.rs"]
mod tlcget_keys;

#[path = "soundness_audit/shared_draws.rs"]
mod shared_draws;

#[path = "soundness_audit/assert_error_text.rs"]
mod assert_error_text;

#[path = "soundness_audit/value_fingerprints.rs"]
mod value_fingerprints;

#[path = "soundness_audit/seq_emptiness.rs"]
mod seq_emptiness;

#[path = "soundness_audit/view_symmetry_cmp.rs"]
mod view_symmetry_cmp;

#[path = "soundness_audit/level_bounds.rs"]
mod level_bounds;

#[path = "soundness_audit/unfiltered_guard.rs"]
mod unfiltered_guard;

#[path = "soundness_audit/check_order_table.rs"]
mod check_order_table;

#[path = "soundness_audit/pruned_encoding.rs"]
mod pruned_encoding;

#[path = "soundness_audit/quantifier_bounds.rs"]
mod quantifier_bounds;

#[path = "soundness_audit/interp_recursion_ops.rs"]
mod interp_recursion_ops;
#[path = "soundness_audit/replay_raise.rs"]
mod replay_raise;

#[path = "soundness_audit/gen_error_class.rs"]
mod gen_error_class;

#[path = "soundness_audit/let_instance_java.rs"]
mod let_instance_java;

#[path = "soundness_audit/let_instance_params.rs"]
mod let_instance_params;

#[path = "soundness_audit/overrides.rs"]
mod overrides;

#[path = "soundness_audit/isfiniteset_order.rs"]
mod isfiniteset_order;

#[path = "soundness_audit/tlcget_modes.rs"]
mod tlcget_modes;

#[path = "soundness_audit/lazy_subset_nonset.rs"]
mod lazy_subset_nonset;

#[path = "soundness_audit/interacting_failures.rs"]
mod interacting_failures;

#[path = "soundness_audit/property_instances.rs"]
mod property_instances;

#[path = "soundness_audit/liveness_schedule.rs"]
mod liveness_schedule;

#[path = "soundness_audit/op_error_class.rs"]
mod op_error_class;

#[path = "soundness_audit/lazy_set_ops.rs"]
mod lazy_set_ops;

#[path = "soundness_audit/layout_register_forms.rs"]
mod layout_register_forms;

#[path = "soundness_audit/lazy_state_text.rs"]
mod lazy_state_text;

#[path = "soundness_audit/warm_cache.rs"]
mod warm_cache;

#[path = "soundness_audit/runtime_kinds.rs"]
mod runtime_kinds;

#[path = "soundness_audit/known_sets.rs"]
mod known_sets;
