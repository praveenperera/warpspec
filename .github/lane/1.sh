#!/usr/bin/env bash
set -uo pipefail
bad=0; mkdir -p lane-out
run(){ echo "== $*"; "$@" || { echo "FAILED: $*"; echo "$*" >> lane-out/failed.txt; bad=1; }; }
run cargo clippy --locked --manifest-path crates/host/Cargo.toml --features lean --lib --test auto --test chaos --test checkpoint --test fp128 --test perf_worker_liveness --test spill --test stops -- -D warnings
run cargo test --locked --no-fail-fast --release --manifest-path crates/host/Cargo.toml --features lean --lib
run cargo test --locked --no-fail-fast -p warpspec-cranelift --test live
run cargo test --locked --no-fail-fast -p warpspec --test soundness_audit first_failure -- --skip _on_rustc
run cargo test --locked --no-fail-fast -p warpspec --test soundness_audit liveness_atoms -- --skip _on_rustc
run cargo test --locked --no-fail-fast -p warpspec --test soundness_audit init_order -- --skip _on_rustc
exit $bad
