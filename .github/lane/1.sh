set -uo pipefail
mkdir -p lane-out; export CARGO_PROFILE_DEV_DEBUG=0 WARPSPEC_TEST_RUSTC=1
cargo test --locked --no-run --test soundness_audit 2>&1 | tail -5
cargo test --locked --test soundness_audit -- nested_parts:: maps:: layout_register_forms:: liveness_atoms:: record_order:: domain_forms:: empty_forms:: value_order:: dense_bitmap:: interval_sizes:: generator_record:: 2>&1 | tee lane-out/audit.log
exit ${PIPESTATUS[0]}
