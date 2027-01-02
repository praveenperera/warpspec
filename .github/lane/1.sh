git log --oneline -3
export RUST_TEST_THREADS=4 CARGO_PROFILE_DEV_OPT_LEVEL=1
cargo fmt --all --check && cargo xtask check-arch && cargo xtask check-internal-ids && gates=0 || gates=1
cargo clippy --locked -p warpspec-syntax -p warpspec-sema -p warpspec-interp --all-targets -- -D warnings > lane-out/clippy.txt 2>&1 && lint=0 || lint=$?
cargo test --locked --no-fail-fast -p warpspec-syntax -p warpspec-sema -p warpspec-interp --lib --tests > lane-out/tests.txt 2>&1 && rc=0 || rc=$?
echo "gates $gates, clippy $lint, tests $rc"; grep -E "^test result|FAILED|panicked at|^error" -A3 lane-out/tests.txt | head -n 120 || true
exit $((rc | lint | gates))
