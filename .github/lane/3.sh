#!/usr/bin/env bash
# the audit modules that read lazy sets, unbuilt functions and finite sets
set -uo pipefail
rc=0
cargo test --locked --no-fail-fast -p warpspec --test soundness_audit -- --skip _on_rustc lazy_ isfiniteset_order maps:: empty_forms liveness_atoms strict_text domain_forms function_ stored_sets runtime_ random_ startup_ op_error_class let_ > lane-out/audit.log 2>&1 || rc=1
grep -E "^error|FAILED|test result" lane-out/audit.log | tail -100
exit $rc
