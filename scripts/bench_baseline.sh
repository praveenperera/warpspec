#!/usr/bin/env bash
# The merge base binary cli-benchmark.yml compares a pull request against. Its cache key is the
# hash of `identity`, which names everything that decides the binary's bytes.
#
#   bench_baseline.sh identity COMMIT      print COMMIT's build identity in this environment
#   bench_baseline.sh build COMMIT DIR     write DIR/{warpspec,version,identity,sha256}
#   bench_baseline.sh verify COMMIT DIR    fail unless DIR holds what `build` would write here
set -euo pipefail
export LC_ALL=C

command=(cargo build --locked --release --bin warpspec)
# panic messages embed source paths, so every build uses one directory
tree="$RUNNER_TEMP/merge-base"

# cargo reads the config of every directory above the build, then CARGO_HOME's
outside_config() {
  local dir=$RUNNER_TEMP
  while cat "$dir"/.cargo/config{,.toml} 2>/dev/null || true; [ "$dir" != / ]; do
    dir=$(dirname "$dir")
  done
  cat "${CARGO_HOME:-$HOME/.cargo}"/config{,.toml} 2>/dev/null || true
}

identity() {
  echo "image ${ImageOS:-unset} ${ImageVersion:-unset} $(uname -sm)"
  rustc -vV
  cargo -V
  cc --version | sed -n 1p
  echo "command ${command[*]}"
  echo "directory $tree"
  env | grep -E '^(CARGO|RUST|CC|CXX|CFLAGS|CXXFLAGS|LDFLAGS)' |
    grep -vE '^(CARGO_HOME|CARGO_TERM_[A-Z_]*|RUSTUP_HOME)=' | sort || true
  echo "cargo config $(outside_config | sha256sum)"
  echo "commit $(git rev-parse --verify "$1^{commit}")"
  echo "lockfile $(git rev-parse --verify "$1:Cargo.lock")"
  git show "$1:Cargo.toml" | sed -n '/^\[profile\.release\]/,/^$/p'
}

case "${1:-} $#" in
  "identity 2") identity "$2" ;;
  "build 3")
    out=$(realpath -m "$3")
    mkdir "$tree"
    mkdir -p "$out"
    git archive "$2" | tar -x -C "$tree"
    (cd "$tree" && "${command[@]}")
    cp "$tree/target/release/warpspec" "$out/warpspec"
    (cd "$tree" && cargo metadata --locked --no-deps --format-version 1) |
      jq -er '.packages[] | select(.name == "warpspec") | .version' > "$out/version"
    identity "$2" > "$out/identity"
    (cd "$out" && sha256sum warpspec version > sha256)
    ;;
  "verify 3")
    diff -u "$3/identity" <(identity "$2")
    (cd "$3" && sha256sum --check --strict sha256)
    ;;
  *) sed -n '2,8s/^# \{0,1\}//p' "$0" >&2; exit 2 ;;
esac
