# Packed build results

A generated model's `build` returns one `u32`: `(count << 2) | outcome`. The count is the number of
equal successors the call stands for. [PackedAbi.lean](lean/PackedAbi.lean) proves that
[packed.rs](../../crates/abi/src/packed.rs) can always tell what was packed, for every `u32`.

```sh
lean -DwarningAsError=true formal/packed-abi/lean/PackedAbi.lean
```

## The rule

- `Disabled` and `Intermediate` carry no copies. Their packed value ignores the count.
- A count from 1 through 2³⁰ − 1 comes back unchanged.
- A larger count packs as 0. So does a count of 0, which no enabled build may have. Decoding a zero
  count gives one copy and `fork_overflow`, and the search stops.
- The outcome survives either way. An `Overflow` build keeps its own fault site in word 0 even when
  its count is also lost, so the fault is reported before the fork.

| Theorem | Owner |
| --- | --- |
| `decode_join`, `pack_in_range`, `pack_fork`, `pack_disabled`, `zero_count`, `copies_zero` | `pack_build`, `decode_build` in [packed.rs](../../crates/abi/src/packed.rs) |
| `stops_iff`, `fault_precedes_fork`, `fork_site` | `stops_search`, `overflow_site` in the same file |
| `multiply_copies`, `pack_product`, `total_zero` | `multiply_copies` |
| `saturating_add_exact` | `saturating_copies_add` |
| `invariant_roundtrip`, `property_roundtrip`, `empty_codes`, `refused_codes` | `check_code`, `decode_inv_code`, `decode_pruned_code` |
| `code_fields_apart` | `INV_EVAL_ERROR` through `PRUNED_PROPERTY_INDEX_MASK`, and `PRUNED_TAG` in [model_abi.rs](../../crates/host/src/model_abi.rs) |
| `sentinels_apart` | `NO_SITE` through `GENERATED_SITE`, and `classify_site` |

`pack_product` covers a family of independent choices. Capping the product at 2³⁰ after each factor
gives the packed value of the exact product, even when a later factor is empty.

## Who reads it

[Slot lowering](../../crates/gen/src/pipeline/lower/walk.rs) emits the packing through the builder in
[build.rs](../../crates/lir/src/build.rs). The [traced walks](../../crates/lir/src/traced.rs) decode
it once for Cranelift, PTX, CUDA and Metal. No backend decodes it again, and
`cargo xtask check-arch` enforces that.

## Limits

The model restates the functions by hand. [kani_proofs.rs](../../crates/abi/src/kani_proofs.rs)
checks the Rust functions, and [packed-abi.json](../vectors/packed-abi.json) gives a test the same
boundary cases. The proof does not cover the emitted packing code or custom flag masks read from
older models.
