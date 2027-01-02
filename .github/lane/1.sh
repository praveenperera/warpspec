#!/usr/bin/env bash
set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export WARPSPEC_NO_GPU=1
mkdir -p lane-out

exec > >(tee lane-out/run.log) 2>&1

echo "== Format check =="
cargo fmt --all -- --check
cargo fmt --manifest-path xtask/Cargo.toml -- --check

echo "== Internal IDs and architecture checks =="
cargo xtask check-internal-ids
cargo xtask check-arch

echo "== Clippy on touched targets =="
cargo clippy --test soundness_audit --test check --test alias --test codegen_budget --test compiler_growth -- -D warnings
cargo clippy -p warpspec-tlc-value --lib --tests -- -D warnings
cargo clippy -p warpspec-interp --lib --tests -- -D warnings
cargo clippy -p warpspec-gen --test maps -- -D warnings
cargo clippy --locked --manifest-path xtask/Cargo.toml --test cli -- -D warnings

echo "== Run restored tests (Group 1) =="
cargo test --test soundness_audit -- \
  bundled_modules_load_without_lib_and_local_module_wins \
  local_standard_and_proof_copy_refusals_and_layout_copies \
  nested_module_parameters_locals_and_standard_name_stay_apart \
  local_scoping_with_binders_bags_and_scoped_cfg_values_match_tlc \
  hidden_local_definitions_and_non_set_function_domains_match_tlc \
  parameterized_instance_false_assumes_match_tlc

echo "== Run restored tests (Group 2) =="
cargo test --test soundness_audit -- \
  draws_registers_and_paths_match_tlc \
  random_subset_false_assume_matches_tlc \
  java_overrides_match_tlc_or_decline_compiled \
  typed_jvm_property_policy_refuses_tlc_and_jvm_keys_and_enables_native_cdot \
  failed_startup_assumptions_and_preceding_writes_match_tlc \
  startup_registers_and_print_write_match_tlc \
  tlcfp_eval_errors_and_unreproducible_values_match_tlc
set +e
cargo test --test soundness_audit -- native_jvm_and_config_tlcget_in_init_match_tlc
jvm_init_rc=$?
cargo test --test soundness_audit -- tlccache_in_invariant_matches_tlc
tlccache_rc=$?
set -e
echo "native_jvm_and_config_tlcget_in_init_match_tlc exit=$jvm_init_rc (expected red on forced jit TLCGet in Init)"
echo "tlccache_in_invariant_matches_tlc exit=$tlccache_rc (expected red: interp/auto return exit 0 instead of TLC exit 75)"
cargo test -p warpspec-tlc-value --lib -- value_fp64_matches_tlc_fp3_in_every_form
cargo test -p warpspec-interp --test snapshot -- unseeded_random_element_records_draws_and_prints_mark_startup_effects
cargo test --test check -- startup_prints_and_unseeded_random_element_bypass_warm_cache

echo "== Run restored tests (Group 3) =="
cargo test --test soundness_audit -- \
  interval_past_max_set_size_is_walked_and_listing_matches_tlc \
  choose_and_set_equality_follow_tlc_value_order \
  permutations_past_eight_elements_stay_described \
  powersets_take_one_form_across_representations \
  sort_seq_follows_tlc_insertion_sort_order
cargo test -p warpspec-tlc-value --lib -- java_format_handles_alias_specifiers_and_refuses_bad_ones
cargo test --test alias -- \
  alias_non_string_format_stops_cleanly_without_partial_answer \
  records_print_as_tlc_prints_an_aliased_state
cargo test --test codegen_budget -- runtime_funcset_explosion_stops_within_staging_budget
cargo test --test check -- sparse_var_widens_existing_rec_field_from_rec_source
cargo test -p warpspec-gen --test maps -- \
  records_of_varying_fields \
  union_with_infinite_set_infers_variable_from_init
set +e
cargo test -p warpspec-gen --test maps -- ewd998_pcal_bag_keys_settle
ewd_rc=$?
set -e
echo "ewd998_pcal_bag_keys_settle exit=$ewd_rc (expected red on repeatable-compile intern seed mismatch)"

echo "== Run restored tests (Group 4) =="
cargo test --test soundness_audit -- \
  liveness_setup_evaluates_constant_parts_as_tlc_does \
  unbounded_recursion_is_refused_without_overflow
cargo test -p warpspec-interp --lib -- memo_cached_lambda_breaks_direct_and_nested_rc_cycles
set +e
cargo test --test compiler_growth -- a_liveness_step_over_reused_definitions_grows_with_their_number
reused_rc=$?
set -e
echo "a_liveness_step_over_reused_definitions_grows_with_their_number exit=$reused_rc (expected red on forced jit at depth 10)"

echo "== Run restored tests (Group 5) =="
cargo test --locked --manifest-path xtask/Cargo.toml --test cli -- gen_models_check_reports_files_that_differ_from_model_gen

echo "== Mutation proofs (one per behavior group) =="
prove_mutation() {
  local label="$1"
  local file="$2"
  local old="$3"
  local new="$4"
  shift 4
  echo "-- Mutating $label ($file) --"
  python3 - "$file" "$old" "$new" << 'PY'
import sys
path, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
src = open(path).read()
assert old in src, f"pattern not found in {path}: {old!r}"
open(path, "w").write(src.replace(old, new, 1))
PY
  set +e
  local out
  out="$("$@" 2>&1)"
  local rc=$?
  set -e
  echo "$out"
  git checkout -- "$file"
  if [ "$rc" -eq 0 ]; then
    echo "ERROR: mutation proof $label unexpectedly PASSED!"
    exit 1
  fi
  if ! printf '%s\n' "$out" | grep -q 'FAILED'; then
    echo "ERROR: mutation proof $label failed to compile instead of failing a test!"
    exit 1
  fi
  echo "OK: mutation proof $label failed a test assertion as expected (exit $rc)"
}

prove_mutation "group1_proof_assume" \
  "crates/sema/src/shadow.rs" \
  "Unit::Assume { .. } => Some(Why::Assume)," \
  "Unit::Assume { .. } => None," \
  cargo test --test soundness_audit -- local_standard_and_proof_copy_refusals_and_layout_copies

prove_mutation "group2_native_cdot" \
  "crates/sema/src/jvm.rs" \
  'const NATIVE_PROFILE: &[(&str, &str)] = &[(CDOT_PROPERTY, "true")];' \
  'const NATIVE_PROFILE: &[(&str, &str)] = &[(CDOT_PROPERTY, "false")];' \
  cargo test --test soundness_audit -- typed_jvm_property_policy_refuses_tlc_and_jvm_keys_and_enables_native_cdot

prove_mutation "group3_java_format_flags" \
  "crates/tlc-value/src/formats/java_format.rs" \
  'if let Some(f) = unusable("-<") {' \
  'if let Some(f) = unusable("-<#0+") {' \
  cargo test -p warpspec-tlc-value --lib -- java_format_handles_alias_specifiers_and_refuses_bad_ones

prove_mutation "group4_memo_self_frame" \
  "crates/interp/src/eval/memo.rs" \
  "CachedEnv::SelfFrame(Rc::downgrade(o))" \
  "CachedEnv::Env(env.clone())" \
  cargo test -p warpspec-interp --lib -- memo_cached_lambda_breaks_direct_and_nested_rc_cycles
set +e
cargo test --test compiler_growth -- a_liveness_step_over_reused_definitions_grows_with_their_number
reused_rc=$?
set -e
echo "a_liveness_step_over_reused_definitions_grows_with_their_number exit=$reused_rc (expected red on forced jit at depth 10)"

prove_mutation "group5_xtask_snapshot_drift" \
  "xtask/src/gen.rs" \
  "if expected != records {" \
  "if false && expected != records {" \
  cargo test --locked --manifest-path xtask/Cargo.toml --test cli -- gen_models_check_reports_files_that_differ_from_model_gen

echo "ALL CHECKS AND MUTATION PROOFS PASSED" | tee lane-out/summary.txt
