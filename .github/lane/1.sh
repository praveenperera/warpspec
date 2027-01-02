#!/usr/bin/env bash
# lints of every target, then the generator's own tests
set -uo pipefail
rc=0
cargo clippy --locked --workspace --exclude warpspec-cuda --all-targets -- -D warnings > lane-out/clippy.log 2>&1 || rc=1
grep -A12 '^error' lane-out/clippy.log | head -80
cargo test --locked --no-fail-fast -p warpspec-gen > lane-out/gen.log 2>&1 || rc=1
grep -E "^error|FAILED|test result" lane-out/gen.log | tail -80
exit $rc
