#!/usr/bin/env bash
# Build warpspec for release from one of several checkouts that share a target folder
#
#   build_checkout.sh SOURCES TARGET OUTPUT
#
# The crates of two checkouts have the same names in TARGET, and cargo decides by file times which
# are current, so it can link crates of one checkout into the program of the other. Only the
# dependencies may come from an earlier build: the crates in SOURCES are removed first, and the
# build fails when cargo reuses one.
set -euo pipefail
sources=$(realpath "$1") output=$(realpath -m "$3")
CARGO_TARGET_DIR=$(realpath -m "$2")
export CARGO_TARGET_DIR
cd "$sources"
crates=$(cargo metadata --locked --format-version 1 | jq -r '.packages[] | select(.source == null) | "--package=" + .name')
mapfile -t crates <<< "$crates"
cargo clean --locked --release "${crates[@]}"
built=$(cargo build --locked --release --bin warpspec --message-format=json-render-diagnostics |
  jq -c --arg home "$sources/" 'select(.reason == "compiler-artifact" and (.manifest_path | startswith($home)))')
reused=$(jq -r 'select(.fresh) | .target.name' <<< "$built")
if [[ -n $reused ]]; then
  echo "error: cargo reused crates of another build for $sources: ${reused//$'\n'/, }" >&2
  exit 1
fi
program=$(jq -er --arg manifest "$sources/Cargo.toml" \
  'select(.manifest_path == $manifest and .target.name == "warpspec") | .executable // empty' <<< "$built")
cp "$program" "$output"
