cargo test --locked --bin warpspec --no-fail-fast && a=0 || a=1
cargo test --locked --test tool_frames --test eval_errors --test dfid --test init_constraint --test pruned_init --test duplicate_init --test tlc --test alias --test finalize_fixtures --test function_domain_error_parity --test invariant_startup --no-fail-fast && b=0 || b=1
cargo test --locked --test soundness_audit --no-fail-fast -- --skip _on_rustc stop_ dfid after_run first_ sim_ trace_ tlcget lazy_union lazy_sets lazy_filter lazy_state_text lazy_set_ops function_sets warm_cache tlc_eval print_order domain_forms java_folds exit_codes check_order && d=0 || d=1
echo "command $a tests $b audit $d"; [ $a$b$d = 000 ]
