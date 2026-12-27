# Compiler soundness

Run the standalone model from the repository root with Lean 4.37.1.
It uses only `Init`.

```sh
lean -DwarningAsError=true formal/compiler-soundness/lean/CompilerSoundness.lean
cargo kani -p warpspec-abi --no-default-features --harness packed_count_preserves_outcome
```

- **Expansion.** `Reach` separates a candidate from a parent that the search
  expands. State constraints restrict parents and action constraints restrict
  edges. `until_violation` and `continued` prove which assumptions
  [range inference](../../crates/gen/src/pipeline/analysis/infer.rs) may use.
  A path can still end at the first violation. On the path 0 → 1 → 2 → 3,
  using `x # 2` to restrict parents during a continued search hides 3.
  `false_bound` shows why a check or encoding based on `x ≤ 2` is then unsound.
- **Ordered union.** `union_counterexample` compares a lazy concatenation
  with a canonical enumeration of the same members. A witness becomes an
  error when the error moves first. Removing a duplicate also changes the
  number of generated candidates. `same_walk` gives a sufficient condition:
  preserve the length and the visit at each position.
- **Repeated emissions.** [Slot lowering](../../crates/gen/src/pipeline/lower/walk.rs)
  counts independent integer factors only when all successes emit the same
  kept state without intervening effects. `cursor_step` and `once_per_ordinal`
  show that the family cursor visits remaining ordinals once, in order.
  `single_draw` proves each build below 2³⁰ returns one choice and advances
  the cursor or finishes. This preserves the prefix needed for random draws.
  `fits_wide` and `capped_product` justify capping the cursor's product after
  each factor, even if a later factor is empty. Zero disables the slot.
  `wide_fork` and `checked_sentinel` show that a wider family ends with
  a zero count field without changing the two outcome bits.
  Streaming search does not pack the count. It rules out empty factors
  before multiplying, then emits each copy. `stream_limit` proves the
  division check rejects exactly products outside the unsigned 64-bit range.

The Lean proofs model these rules, not the translation from TLA+ or a
backend's machine code. The [Kani harness](../../crates/abi/src/packed.rs)
checks the Rust count operations and packing for arbitrary `u32` inputs,
including the disabled tag. The ordinary ABI tests cover the boundaries.
