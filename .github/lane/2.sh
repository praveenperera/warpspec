git log --oneline -1
export RUST_TEST_THREADS=4
cargo test --locked --no-fail-fast --test soundness_audit -- copied_operators fingerprint gen_error_class init_effects instance_constants instance_enabled instance_refs let_effects let_instance local_instance made_strings membership print_order property_instances property_setup runtime_effects shared_draws sim_effects startup_checks startup_effects startup_errors startup_scope tlc_seed > lane-out/tests.txt 2>&1 && rc=0 || rc=$?
grep -E "^test result|FAILED|panicked at|^error" -A6 lane-out/tests.txt | head -n 200 || true
exit $rc
