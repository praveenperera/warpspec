#!/usr/bin/env bash
# suites and lints of the crates that list sets
set -uo pipefail
rc=0
cargo test --locked --no-fail-fast -p warpspec-interp -p warpspec-tlc-value -p warpspec-gen > lane-out/crates.log 2>&1 || rc=1
grep -E "^test result|FAILED|panicked|^error" lane-out/crates.log | tail -60
cargo clippy --locked -p warpspec-interp -p warpspec-tlc-value -p warpspec-gen --all-targets -- -D warnings > lane-out/clippy.log 2>&1 || rc=1
grep -A12 '^error' lane-out/clippy.log | head -80
exit $rc
