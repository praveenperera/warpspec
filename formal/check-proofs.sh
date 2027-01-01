#!/usr/bin/env bash
# Build every proof, audit its axioms and compare the boundary vectors with vectors/
set -euo pipefail
cd "$(dirname "$0")"
lake build
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake env lean --run CheckAxioms.lean &
jobs=($!)
while read -r proof vectors; do
    lean --run "$proof" >"$tmp/$vectors" && diff "vectors/$vectors" "$tmp/$vectors" && echo "$vectors matches" &
    jobs+=($!)
done <<'LIST'
packed-abi/lean/PackedAbi.lean packed-abi.json
lir-trap-parity/lean/LirTrapParity.lean lir-arithmetic.json
state-layout/lean/StateLayout.lean state-layout.json
temporal-attribution/lean/TemporalAttribution.lean temporal-numbering.json
LIST
for job in "${jobs[@]}"; do wait "$job"; done
