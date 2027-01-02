. /tmp/claude-0/s/506028366276/scratchpad/env.sh
cd /home/user/warpspec
export CARGO_TARGET_DIR=$S/devt
cargo clippy --locked -p warpspec-gen --all-targets -- -D warnings > $S/clip.log 2>&1; echo "exit $?" >> $S/clip.log
cargo test --locked --no-fail-fast -p warpspec-gen --test pipeline_parity --test pipeline_specialize --test pipeline_sparse_core --test pipeline_e2e --test maps > $S/lg.log 2>&1; echo "exit $?" >> $S/lg.log
cargo test --locked --no-fail-fast --test large_values --test wide_functions --test inferred_layouts > $S/lc.log 2>&1; echo "exit $?" >> $S/lc.log
