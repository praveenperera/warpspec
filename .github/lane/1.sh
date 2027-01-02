set -uo pipefail
out=$PWD/lane-out; mkdir -p "$out"
git worktree add -q --detach /tmp/line-sets HEAD
cd /tmp/line-sets; export CARGO_TARGET_DIR=/tmp/line-sets/target
cargo test --locked --test check -- prints_require_all wide_inits_and_runtime unprintable > "$out/run.txt" 2>&1
grep -E "^test |panicked|^error" "$out/run.txt"; grep -q "^test result: ok" "$out/run.txt"
