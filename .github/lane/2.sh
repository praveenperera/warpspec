#!/usr/bin/env bash
# the value and interpreter crates, and the fuzz templates with their lists
set -uo pipefail
rc=0
cargo build --locked -p warpspec > lane-out/build.log 2>&1 || rc=1
cargo test --locked --no-fail-fast --manifest-path xtask/Cargo.toml --lib --test workflows --test fuzz_diff > lane-out/xtask.log 2>&1 || rc=1
grep -E "^error|FAILED|test result" lane-out/xtask.log | tail -60
cargo test --locked --no-fail-fast -p warpspec-tlc-value -p warpspec-interp > lane-out/crates.log 2>&1 || rc=1
grep -E "^error|FAILED|test result" lane-out/crates.log | tail -60
exit $rc
