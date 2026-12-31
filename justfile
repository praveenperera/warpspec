# Common local workflows mirroring CI lint and pre-push checks

# Format workspace and xtask crates
fmt:
    cargo fmt --all
    cargo fmt --manifest-path xtask/Cargo.toml
    cargo fmt --manifest-path xtask/fetch-corpus/Cargo.toml

# Verify formatting matches CI
fmt-check:
    cargo fmt --all -- --check
    cargo fmt --manifest-path xtask/Cargo.toml -- --check
    cargo fmt --manifest-path xtask/fetch-corpus/Cargo.toml -- --check

# Run workspace and xtask clippy with warnings denied
clippy:
    cargo clippy --locked --workspace --all-targets -- -D warnings
    cargo clippy --locked --manifest-path xtask/Cargo.toml --all-targets -- -D warnings
    cargo clippy --locked --manifest-path xtask/fetch-corpus/Cargo.toml --all-targets -- -D warnings

# Run incremental checks for the current diff
[positional-arguments]
fast-check *args:
    python3 scripts/ci_tests.py fast-local "$@"

# Run fast static and script gates (mirrors CI lint job)
gates base="origin/master":
    #!/usr/bin/env bash
    set -euo pipefail
    cargo xtask check-arch
    cargo xtask check-internal-ids
    PYTHONPATH=scripts python3 -m unittest discover -s scripts
    workflows_changed=$(
      { git diff --name-only "{{base}}...HEAD" -- .github/workflows/ || true
        git diff --cached --name-only -- .github/workflows/ || true
        git diff --name-only -- .github/workflows/ || true
        git ls-files --others --exclude-standard -- .github/workflows/ || true; } | sort -u
    )
    existing_workflows=()
    while IFS= read -r wf; do
      [ -n "$wf" ] && [ -f "$wf" ] && existing_workflows+=("$wf")
    done <<< "$workflows_changed"
    if [ "${#existing_workflows[@]}" -gt 0 ]; then
      if ! command -v actionlint >/dev/null 2>&1; then
        echo "error: .github/workflows changed vs {{base}} but actionlint is not installed" >&2
        exit 1
      fi
      actionlint "${existing_workflows[@]}"
    fi

# Run library unit tests for touched crates and xtask vs base ref
touched-crates base="origin/master":
    #!/usr/bin/env bash
    set -euo pipefail
    # pre-push already holds a private target for its entire run.
    if [[ -z "${WARPSPEC_PRE_PUSH_TARGET:-}" ]]; then
      parent="${CARGO_TARGET_DIR:-$PWD/target}"
      mkdir -p "$parent"
      target=$(mktemp -d "$parent/touched.XXXXXXXX")
      trap 'rm -rf -- "$target"' EXIT
      export CARGO_TARGET_DIR="$target" CARGO_BUILD_BUILD_DIR="$target"
    fi
    changed=$(
      git diff --name-only "{{base}}...HEAD"
      git diff --cached --name-only
      git diff --name-only
      git ls-files --others --exclude-standard
    )
    pkgs=()
    while IFS= read -r crate_dir; do
      [ -z "$crate_dir" ] && continue
      toml="${crate_dir}/Cargo.toml"
      [ -f "$toml" ] || continue
      name=$(awk -F'"' '/^name[[:space:]]*=/ { print $2; exit }' "$toml")
      if [ "$name" = warpspec-host ]; then
        cargo test --locked --manifest-path "$toml" --features dynamic,lean --lib
        continue
      fi
      [ -n "$name" ] && pkgs+=("-p" "$name")
    done < <(printf '%s\n' "$changed" | sed -n 's|^\(crates/[^/]*\)/.*|\1|p' | sort -u)
    if [ "${#pkgs[@]}" -gt 0 ]; then
      cargo test --locked "${pkgs[@]}" --lib
    fi
    if printf '%s\n' "$changed" | grep -q '^src/'; then
      cargo test --locked -p warpspec --bins
    fi
    if printf '%s\n' "$changed" | grep -q '^xtask/'; then
      cargo test --locked --manifest-path xtask/Cargo.toml --lib
    fi

# Run affected soundness_audit modules relative to base ref
[positional-arguments]
audit base="origin/master":
    python3 scripts/ci_tests.py audit "$1"

# Preflight the audit before fmt, clippy, static checks, touched crates and affected tests
[positional-arguments]
pre-push base="origin/master":
    python3 scripts/ci_tests.py pre-push "$1"

# Run a quick TLC oracle probe against tools/tla2tools.jar
[positional-arguments]
tlc-probe *args:
    cargo xtask tlc probe "$@"
