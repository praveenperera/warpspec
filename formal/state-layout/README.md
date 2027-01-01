# Packed states and checked integers

[StateLayout.lean](lean/StateLayout.lean) covers checked integer arithmetic, TLC's value order, the
bit layout of a packed state and the two ways generated code finds the nth choice.

```sh
lean -DwarningAsError=true formal/state-layout/lean/StateLayout.lean
```

| Theorem | Owner |
| --- | --- |
| `IntPolicy.checked_exact`, `checked_out_of_range`, `add_exact`, `sub_exact`, `neg_exact`, `mul_exact` | `IntegerPolicy` in [startup.rs](../../crates/sema/src/startup.rs) |
| `div_exact`, `mod_exact`, `div_mod_laws` | `Division::eval`, `floor_quotient` in [integer.rs](../../crates/value/src/integer.rs) |
| `tlcCmp_irrefl`, `tlcCmp_asymm`, `tlcCmp_trans` | `cmp_nodes`, `cmp_fcn` in [order.rs](../../crates/value/src/canon/order.rs), `compare` in [reader.rs](../../crates/trace/src/layout/reader.rs) |
| `pos_read_write_same`, `pos_non_overlapping_frame` | `read`, `write` in [build/state.rs](../../crates/lir/src/build/state.rs), `leaf` in [reader.rs](../../crates/trace/src/layout/reader.rs) |
| `layout_checked_implies_disjoint` | the layout checks in [layout.rs](../../crates/trace/src/layout.rs) |
| `layout_encode_decode_roundtrip`, `layout_canonical_unique` | `store` in [lower/state.rs](../../crates/gen/src/pipeline/lower/state.rs), `lay` in [reader.rs](../../crates/trace/src/layout/reader.rs) |
| `layout_fits_fail_closed`, `layout_width_overflow` | `fits` in [lower/state.rs](../../crates/gen/src/pipeline/lower/state.rs) |
| `sparse_keypart_inverse`, `sparse_keypart_order_iso`, `sparse_scalar_order_iso` | `member_bits` in [reader.rs](../../crates/trace/src/layout/reader.rs) |
| `placement_geometry`, `repetitions_disjoint`, `run_compression_equiv` | `placement` in [repr.rs](../../crates/gen/src/pipeline/schema/repr.rs) |
| `seek_product_enumeration`, `seek_product_domain`, `seek_product_bijection`, `full_width_digit` | `seek_product` in [walk.rs](../../crates/gen/src/pipeline/lower/walk.rs) |

The default policy stops with no answer when a result leaves the signed 64-bit range. `--tlc-ints`
raises TLC's overflow error outside the signed 32-bit range. Division rounds down.

A layout is a tree of fields, each with a codec that is proved to recover every value it accepts. The
round trip holds in any buffer and leaves neighboring bits alone. Equal values have equal words when
encoding starts from a zero buffer, which a fingerprint needs. A sparse set's order key reverses and
complements the membership bits. That keeps TLC's order among sets of one size. TLC compares sizes
first, so the key alone cannot order sets of different sizes.

Product lookup covers every box of integer intervals, including one of width 2⁶⁴. The first interval
changes fastest.

The `Examples` section states expected results by hand, so a wrong definition fails the build even when
its theorems still hold.

## Limits

- The proofs do not show that every layout the compiler builds satisfies `layoutChecked`, or that
  emitted code runs the modeled writes.
- Comparison assumes canonical member lists and one rank for each name. A kind mismatch has no order.
- Placement lookup checks a period it is given. How the compiler finds one is outside the model.
- [state-layout.json](../vectors/state-layout.json) gives a test the boundary cases. Kani checks
  [integers](../../crates/sema/proofs/integer.rs) and [fields](../../crates/trace/proofs/layout.rs) in
  the Rust code.
