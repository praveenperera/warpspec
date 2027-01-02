. /tmp/claude-0/s/506028366276/scratchpad/env.sh
cargo fmt --all; CARGO_TARGET_DIR=$S/devt cargo build --locked > $S/b.log 2>&1 || { grep -E "^(warning|error)" -A12 $S/b.log | head -70; exit 1; }
grep -E "^warning" -A8 $S/b.log | head -30; exit 0
