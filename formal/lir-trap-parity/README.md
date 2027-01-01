# LIR trap parity

LIR integer operations have one contract. Every backend must give the same value or the same trap.
[LirTrapParity.lean](lean/LirTrapParity.lean) proves that each backend's lowering rule follows it, at
every width from 8 to 128 bits.

```sh
lean -DwarningAsError=true formal/lir-trap-parity/lean/LirTrapParity.lean
```

## The contract

| Operation | Traps when | Otherwise |
| --- | --- | --- |
| Index `i` of any integer type into `n` elements | Not `0 ≤ i < n`, compared at full width | Element `i` |
| `Div`, `Rem`, `DivEuclid`, `RemEuclid` | The divisor is 0, or a signed `MIN` is divided by -1 | The exact result |
| `Add`, `Sub`, `Mul`, `Neg`, `Abs` | Never | The result wraps, so the absolute value of `MIN` is `MIN` |
| `Shl`, `Shr` and their wrapping forms | Never | The amount is masked to the width |

`Div` and `Rem` round toward zero. The Euclidean forms give a remainder that is never negative.
`MIN % -1` traps although its exact result is 0, because Rust traps there too.

## Where each rule lives

[analysis.rs](../../crates/lir/src/analysis.rs) owns the two questions that let an emitter drop a
check: `index_in_bounds` with `index_below`, and `safe_divisor`.

| Backend | Code | Theorem |
| --- | --- | --- |
| Interpreter | `bounded`, `arith`, `divisible`, `shift` in [interp.rs](../../crates/lir/src/interp.rs) | `interp_index`, `arith_refines`, `shift_refines` |
| Rust | `index` and division in [rust_emit.rs](../../crates/lir/src/rust_emit.rs) | `rust_index`, `rust_refines` |
| CUDA and Metal source | `Guard`, `guarded`, `index` in [c.rs](../../crates/lir/src/c.rs) | `c_index`, `guarded_refines` |
| Cranelift | `index_src`, `divide` in [lower.rs](../../crates/cranelift/src/lower.rs) | `native_index`, `cranelift_refines` |
| PTX | `index_value`, `divide` in [lower.rs](../../crates/ptx/src/lower.rs) | `native_index`, `guarded_refines` |

One list of [cases](../../crates/lir/tests/support/trap_cases.rs) runs on every backend, in the tests
for [the interpreter, Rust, CUDA and MSL](../../crates/lir/tests/trap_parity.rs),
[Cranelift](../../crates/cranelift/tests/trap_parity.rs) and
[PTX](../../crates/ptx/src/tests/trap_parity.rs).

## What is proved

- **Indexing.** Each rule equals the contract for all ten types and for 32-bit and 64-bit pointers.
  `index_total` shows that a check always selects an element or traps. `index_injective` shows that
  two indices reach one element only if they are the same integer.
- **Division.** `guarded_refines` covers any register at least as wide as the type. A guard on the
  operands at their LIR width is enough, whatever the hardware does with bad operands.
  `rust_refines` needs no guard, and `cranelift_refines` needs one only for remainders.
- **Promotion.** C++ and MSL compute 8-bit and 16-bit operands as `int`.
  `promoted_overflow_is_silent` shows that without a guard `MIN / -1` gives `MIN` and `MIN % -1`
  gives 0. `wide_overflow_is_undefined` and `zero_is_undefined` cover what C++ leaves undefined.
- **Programs.** `programs_agree` runs typed programs with nested arrays, short-circuit conditions,
  assignments, stores and loops. Every backend finishes with the same values or the same trap.
  `programs_defined` shows that none reaches undefined behavior.

`wide_index_aliases` and `pointer_index_aliases` show why `i as usize` is not a bounds check. The
`u128` value 2⁶⁴ becomes index 0, and so does the `u64` value 2³² on a 32-bit target.
`cranelift_needs_guard` shows that `srem` alone gives 0 for `MIN % -1`.

## Limits

- The lowering rules were written out by hand. The proofs do not read the emitters or check machine
  code, Cranelift's optimizer, NVRTC or the Metal compiler.
  [lir-arithmetic.json](../vectors/lir-arithmetic.json) gives a test the boundary cases.
- A trap ends the model at once. MSL has no trap instruction, so Metal code sets a flag, skips the
  rest and lets the host refuse the result. The proofs do not cover that path.
- Arrays are no longer than the pointer width's largest signed value.
- Division by 128-bit helpers is one exact operation.
- The program model has scalars and arrays. It omits tuples, calls, references, labeled blocks and
  the sink.
