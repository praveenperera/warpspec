#!/usr/bin/env bash
# members of a lazy set tested one by one, and the lazy set tests beside them
set -uo pipefail
rc=0
cargo build --locked --bin warpspec > lane-out/build.log 2>&1 || { grep -A12 '^error' lane-out/build.log | head -150; exit 1; }
strip -o lane-out/warpspec target/debug/warpspec
cargo test --locked --no-fail-fast --test soundness_audit -- --skip _on_rustc lazy_ union_staging function_sets interval_set_rep isfiniteset_order runtime_class_sets stored_sets > lane-out/audit.log 2>&1 || rc=1
tail -60 lane-out/audit.log
exit $rc
