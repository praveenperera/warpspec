# Compiled values and packed states

These Lean models cover checked arithmetic, value order, the packed build result,
state fields and indexing. They use only `Init` in Lean 4.37.1. Run the checks
from the repository root with the pinned toolchain installed.

```bash
(
  set -eu
  cd formal/compiled-subset/lean
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp"
  for m in Values PackedAbi Layout Check; do
    lean -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean"
  done
  lean -DwarningAsError=true --run Check.lean
)
```

## Proof index

Paths start at the repository root. The declarations are in `WarpSpec.Compiled`.

| [Values.lean](lean/Values.lean) | Rust |
| --- | --- |
| `IntPolicy.checked_exact`, `checked_out_of_range` | `crates/sema/src/startup.rs:149–182` |
| `add_exact`, `sub_exact`, `mul_exact`, `neg_exact` | `crates/sema/src/startup.rs:184–199` |
| `div_exact`, `mod_exact`, `div_mod_laws` | `crates/sema/src/startup.rs:201–212`, `crates/value/src/integer.rs:38–78` |
| `Val`, `tlcCmp_irrefl`, `tlcCmp_asymm`, `tlcCmp_trans` | `crates/trace/src/value.rs:10`, `crates/value/src/canon/order.rs:284–340`, `crates/trace/src/layout/reader.rs:517–571` |
| `Exit`, `Answer`, `Site`, `EffectEvent` | `src/report.rs:38`, `crates/gen/src/pipeline/types.rs:662–695`, `crates/gen/src/pipeline/core_ir.rs:59–101` |

A model error carries its stage and site. A stop carries no answer. An internal
fault cannot satisfy `Exit.soundFor`. The floor and remainder theorems use a
positive divisor. The evaluator also handles negative divisors for division.
Comparison assumes canonical member and key lists and a common rank assignment.
It compares function size, then all keys, then all values. A kind mismatch at
the point of comparison gives `none`.

| [PackedAbi.lean](lean/PackedAbi.lean) | Rust |
| --- | --- |
| ABI constants and build tags | `crates/abi/src/lib.rs:50–96`, `crates/abi/src/packed.rs:6–173` |
| `join_lt`, `split_join`, `pack_decode_in_range`, `pack_decode_fork_overflow`, `pack_decode_disabled` | `crates/abi/src/packed.rs:175–276` |
| `multiply_copies_exact_or_sentinel` | `crates/abi/src/packed.rs:285–294`, `crates/gen/src/pipeline/lower/walk.rs:1092–1114` |
| `pruned_codes_disjoint` | `crates/abi/src/packed.rs:57–116` and `:475–505` |
| `sentinels_disjoint` | `crates/abi/src/packed.rs:29–46` and `:644` |
| `MAX_INVARIANTS`, `MANY`, `LOOPED` | `crates/gen/src/pipeline/core_ir/verify.rs:39`, `crates/gen/src/pipeline/core_ir.rs:162`, `crates/gen/src/pipeline/specialize/action.rs:51` |

A disabled slot has zero copies. A zero count on an enabled slot means one
copy and fork overflow. An explicit overflow keeps the fault site in word zero.
The invariant mask excludes the two error flags and trap details. The property
index has its own narrower mask.

| [Layout.lean](lean/Layout.lean) | Rust |
| --- | --- |
| `pos_read_write_same`, `pos_non_overlapping_frame` | `crates/lir/src/build/state.rs:110–181`, `crates/trace/src/layout/reader.rs:291–302` and `:346` |
| `layout_checked_implies_disjoint` | `crates/trace/src/layout.rs:108–151`, `crates/trace/src/layout/reader.rs:258–277` |
| `layout_encode_decode_roundtrip`, `layout_canonical_unique` | `crates/gen/src/pipeline/lower/state.rs:1167`, `crates/trace/src/layout/reader.rs:382–458` and `:581–656` |
| `layout_fits_fail_closed`, `layout_width_overflow` | `crates/gen/src/pipeline/lower/state.rs:1353–1405`, `crates/trace/src/layout/reader.rs:198–214` |
| `sparse_keypart_inverse`, `sparse_keypart_order_iso`, `sparse_scalar_order_iso` | `crates/trace/src/layout/reader.rs:99–108`, `:542–546` and `:658–673` |
| `placement_geometry`, `repetitions_disjoint`, `run_compression_equiv` | `crates/gen/src/pipeline/schema/repr.rs:523–562`, `:606–655` and `:744–800` |
| `seek_product_enumeration`, `seek_product_domain`, `seek_product_bijection`, `full_width_digit` | `crates/gen/src/pipeline/lower/walk.rs:842` and `:997–1077` |

`Lay α` pairs a tree of positions with the type of its payload. Each `Ty α`
includes a proof that decoding recovers every accepted value. The layout proof
uses induction over the placed fields and preserves neighboring bits in an
arbitrary buffer. Canonical uniqueness applies to encodings from a zero buffer.
The codecs use ranks, bitsets, pairs and active fields. They require zeroes in
unused slots. A sparse bitset key reverses and complements the membership bits.
This preserves TLC order within one cardinality. TLC compares size first.

Run lookup checks a proposed positive period and a repeated offset modulo 64.
The proof covers every index after any initial segment. Product lookup uses
natural number widths, including the full signed interval of width 2⁶⁴.
The first axis changes fastest.

## Checks and limits

[Check.lean](lean/Check.lean) prints the axioms of every public theorem and
two codecs. Only `propext` and `Quot.sound` occur. CI rejects other dependencies.
The executable checks numeric vectors and the declarations in both ABI source
files. Changes to the spelling of a Rust expression can require a fixture update.
The layout cases include `crates/trace/proofs/layout.rs:26–134`,
`crates/trace/src/layout.rs:1123` and `crates/gen/src/pipeline/schema/repr.rs:885`.

The proofs cover the Lean models. They exclude Rust extraction and memory safety,
arena resolution, JVM behavior, cycle discovery, compiler lowering, backend
execution and whole-search correctness. They do not establish that every Rust
descriptor translates to a checked Lean layout.
