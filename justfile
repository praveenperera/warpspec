# Common local workflows mirroring CI lint and pre-push checks

# Format workspace and xtask crates
fmt:
    cargo fmt --all
    cargo fmt --manifest-path xtask/Cargo.toml
    cargo fmt --manifest-path xtask/fetch-corpus/Cargo.toml
    cargo fmt --manifest-path xtask/modal/Cargo.toml

# Verify formatting matches CI
fmt-check:
    cargo fmt --all -- --check
    cargo fmt --manifest-path xtask/Cargo.toml -- --check
    cargo fmt --manifest-path xtask/fetch-corpus/Cargo.toml -- --check
    cargo fmt --manifest-path xtask/modal/Cargo.toml -- --check

# Run workspace and xtask clippy with warnings denied
clippy:
    cargo clippy --locked --workspace --all-targets -- -D warnings
    cargo clippy --locked --manifest-path xtask/Cargo.toml --all-targets -- -D warnings
    cargo clippy --locked --manifest-path xtask/fetch-corpus/Cargo.toml --all-targets -- -D warnings
    cargo clippy --locked --manifest-path xtask/modal/Cargo.toml --all-targets -- -D warnings

# Run fast static and script gates (mirrors CI lint job)
gates:
    #!/usr/bin/env bash
    set -euo pipefail
    cargo xtask check-internal-ids
    PYTHONPATH=scripts python3 -m unittest discover -s scripts
    if command -v actionlint >/dev/null 2>&1; then
      actionlint .github/workflows/ci.yml
    fi

# Run affected soundness_audit modules relative to base ref
audit base="origin/master":
    #!/usr/bin/env bash
    set -euo pipefail
    tmp=$(mktemp)
    trap 'rm -f "$tmp"' EXIT
    cargo xtask select-audit --base "{{base}}" > "$tmp"
    if [ -s "$tmp" ]; then
      python3 scripts/ci_tests.py affected-audit "$tmp"
    else
      echo "no affected soundness_audit modules"
    fi

# Single local pre-push gate (fmt, clippy, static gates, affected audit)
pre-push base="origin/master": fmt-check clippy gates (audit base)

# Run a quick TLC oracle probe against tools/tla2tools.jar
[positional-arguments]
tlc-probe *args:
    cargo xtask tlc probe "$@"
