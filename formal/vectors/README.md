# Boundary vectors

Each file holds the exact result a proof gives at the edges of its rule. A Rust test can read a file,
call the production function on each row and compare. Then a change to either side fails.

| File | Proof | Rust functions to call |
| --- | --- | --- |
| [packed-abi.json](packed-abi.json) | [PackedAbi.lean](../packed-abi/lean/PackedAbi.lean) | `pack_build`, `decode_build`, `multiply_copies`, `saturating_copies_add`, `check_code`, `decode_inv_code`, `decode_pruned_code` in [packed.rs](../../crates/abi/src/packed.rs) |
| [lir-arithmetic.json](lir-arithmetic.json) | [LirTrapParity.lean](../lir-trap-parity/lean/LirTrapParity.lean) | One LIR function for each operation and type, through [the arithmetic rules' test](../../crates/lir/src/analysis/arith/vectors.rs), and [the trap cases](../../crates/lir/tests/support/trap_cases.rs) on every backend |
| [state-layout.json](state-layout.json) | [StateLayout.lean](../state-layout/lean/StateLayout.lean) | `IntegerPolicy` in [startup.rs](../../crates/sema/src/startup.rs), `try_decode_var` in [reader.rs](../../crates/trace/src/layout/reader.rs), a compiled `\E` over intervals for `product` |
| [temporal-numbering.json](temporal-numbering.json) | [TemporalAttribution.lean](../temporal-attribution/lean/TemporalAttribution.lean) | `assemble` in [frontend.rs](../../crates/tableau/src/frontend.rs), and `build_solutions` in [tlc_schedule.rs](../../crates/tableau/src/tlc_schedule.rs) for `weak_fairness_check` |

`crates/lir/src/analysis/arith/vectors.rs` checks every row of `lir-arithmetic.json`. No Rust test
reads the other files yet.

## Format

Numbers that can pass 2⁵³ are strings, so a JSON reader that uses doubles keeps them exact. All
numbers in `lir-arithmetic.json` are strings. An operation gives `{"value": v}`, or `{"trap": cause}`
with the cause `zero`, `overflow` or `bounds`. Integer policies give `value`, `fault` for TLC's error
or `stopped` for no answer.

- `packed-abi.json`: `constant` lists every Rust constant the proof restates. `raw` is the packed `u32`. `site_if_word0_is_7` is the site a stopped search
  reports when word 0 holds 7, or null when it goes on. An invariant or property `index` starts at 0.
  Each code in `refused_pruned_code` must decode to nothing.
- `lir-arithmetic.json`: for ten integer types, every pair of selected operands. `amount` is the shift
  amount before masking, and -1 stands for an amount of a signed type.
- `state-layout.json`: a `position` row writes `value` into two words of alternating bits. A
  `sparse_key_part` row pairs a member's bits with the order key its slot holds. `cardinality` is null
  for a scalar part. A `product` row lists the choices in order, the first axis fastest.
- `temporal-numbering.json`: `atom_guard[k]` is the ENABLED atom that step atom `k` tests first, by
  the translation's numbers. `step_guards` holds the plan's numbers, which are positions in
  `state_order` and `step_order`.

## Regenerate

`formal/check-proofs.sh` fails if a file differs from its proof. To rewrite one, run the proof.

```sh
lean --run formal/packed-abi/lean/PackedAbi.lean > formal/vectors/packed-abi.json
```
