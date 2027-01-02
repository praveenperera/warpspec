# Typed model IR

`warpspec-gen` lowers staged expressions to `ir::Module` with `build::ModuleBuilder`.
The interpreter, Cranelift JIT, PTX compiler, and MSL and CUDA C++ emitters take
this typed module as input. The Rust emitter is an output backend.

## Finding your way

A module is built, verified, then handed to a backend:

```text
build::ModuleBuilder ─┐                     ┌─ interp::Interp
                      ├─ verify::verify ────┼─ rust_emit::emit_rust, emit_runner
wire::from_str ───────┘  (Verified<P>)      ├─ lower_cpu_module ── opt ── Cranelift
                                            └─ lower_module ─┬─ c::emit ── MSL, CUDA C++
                                               (GpuModule<P>) └─ opt ── direct PTX
```

| To change | Start at |
| --- | --- |
| The IR's types, statements and expressions | `src/ir.rs` |
| How a lowering builds IR | `src/build.rs` |
| What a well-formed module is | `src/verify.rs` |
| How a module is stored and read back | `src/wire.rs` |
| What the host knows about a model | `src/meta.rs` |
| What the IR means | `src/interp.rs` |
| The optimizer | `src/opt.rs` (`src/opt/masks.rs`, `src/opt/table.rs`) |
| MSL and CUDA C++ | `src/c.rs` |
| Generated Rust | `src/rust_emit.rs` |
| Which models a GPU takes, and why not | `src/gpu.rs` |
| The CPU drivers' model | `src/cpu.rs` |

`build.rs`, `c.rs` and `rust_emit.rs` hold the public entry points. Their private
modules each own one part:

- `src/build/`: `module.rs` and `function.rs` (constants, signatures, scopes),
  `block.rs` and `switch.rs` (statements and control flow), `typed.rs` and
  `staged.rs` (values whose type is fixed in Rust or chosen while generating),
  `enclosing.rs` (what a statement sees and which jumps it may make),
  `owner.rs` (which function a value belongs to), `names.rs` (reserved and valid
  names), `metadata.rs` (constants that repeat the metadata), `flow.rs` (what
  control reaches) and `error.rs`. The public `abi.rs`, `state.rs` and `words.rs`
  pack build results, state leaves and wide values. `growth_proofs.rs` holds the
  Kani proofs
- `src/c/`: `dialect.rs` (every difference between MSL and CUDA), `module.rs`
  (module text and the entry points), `function.rs` (statements), `expr.rs`,
  `exits.rs` (labels and breaks), `guard.rs` (the trap helpers) and `head.rs`
  (the words and shared constants a kernel program starts with)
- `src/rust_emit/`: `module.rs`, `metadata.rs`, `liveness.rs` and `pruned.rs`
  (items), `function.rs`, `place.rs`, `expr.rs` and `literal.rs` (code),
  `scope.rs`, `inline.rs` and `borrow.rs` (bindings, inlining and reference
  conflicts), and `runner.rs` with `decode.rs` (the standalone model file)

Each rule below has one owner. Read it there and do not restate it in a backend:

| Rule | Owner | Tests |
| --- | --- | --- |
| Which operation traps, what proves it cannot, and the value otherwise | `src/analysis/arith.rs`: `Division`, `Shift`, `Bounds`, `may_trap` | `src/analysis/arith/vectors.rs`, `tests/trap_parity.rs`, `tests/support/trap_cases.rs` |
| The order and kinds of trace events | `src/traced.rs`: `walks`, `Event`, `SlotShape` | `tests/trace_walks.rs` |
| What metadata may refer to | `src/verify/checked.rs`: `CheckedMeta`, `MetaFault` | `tests/checked_meta.rs` |
| The runner's entry points and check order | `src/verify/runner.rs` | `tests/verify.rs` |
| The liveness entry points and tables | `src/meta/live.rs`: `LiveEntry`, `LiveMeta` | `tests/checked_meta.rs`, `tests/verify.rs` |
| Which locals a statement sees and which jumps it may make | `src/build/enclosing.rs`: `Frame`, `Enclosing` | unit tests in `src/build/enclosing.rs`, `tests/build_api.rs` |
| Visiting every statement, expression and place | `src/walk.rs`: `Walk`, `Node` | unit tests in `src/walk.rs` |
| What a GPU entry point needs | `src/gpu.rs`: `Capabilities` | `tests/gpu_contract.rs` |

For example, `Division::of_binary` decides whether `/` is a division, and
`Division::trap_tests` lists the operands it traps on. `interp` and Cranelift's
128-bit helper compute with `Division::apply`. Cranelift, PTX and the helpers in
`guard.rs` emit one check for each of those tests, except where Cranelift's own
instruction traps (`instruction_traps` in `crates/cranelift/src/lower.rs`). `c`
skips the helper when `Division::proven_by` holds, `rust_emit` calls Rust's own
panicking operator unless it does, and `opt` keeps any expression for which
`may_trap` is true. `src/analysis/arith/vectors.rs` compares the rules with the
proven results in `formal/vectors/lir-arithmetic.json`, and `trap_cases.rs` holds
every backend to the same answers.

## Walking a module

Read-only analyses share a preorder walk. Choose `Walk::All` for structural
checks, `Walk::Reachable` to skip unreachable statement tails in each block,
or `Walk::Operands` to leave nested statement scopes to the caller. A place
appears once with its access kind, followed by its indices from base to tip.
Analyses that need a different evaluation order can visit individual children.

## Emitting Rust

For Rust emission, `RustOptions::emit_pruned_trace` (the default) writes the
pruned trace decoders in a `trace` module. Add `detach_pruned_trace` to take them
from `EmittedRust::pruned_trace` instead, or clear `emit_pruned_trace` to skip
them. Asking for decoders either way rejects a model whose decoder is
unsupported, even when the caller supplies its own trace module.

## Verification

Every backend takes a module only after `verify` or `verify_probe` checks it.
`verify` returns a `VerifiedModule`, which a verdict can rest on: it keeps every
active `INVARIANT` and `PROPERTY` check (refusing `dropped_checks`) as well as
the checks on the states a CONSTRAINT or ACTION_CONSTRAINT discards whenever the
model makes them. `verify_probe` returns a `ProbeModule` for a run that gives no
verdict. Verification type-checks every function, refuses control flow a
C-family backend cannot express, and writes the model's trace walks
(`traced_successors`, `traced_builds` and `traced_ordered`, `traced.rs`) into the
module. Every backend compiles these walks, so the interpreter, Cranelift, the
Rust emitter, MSL, CUDA C++ and direct PTX report a state's successors, overflows
and pruned failures from the same code. The ordered walk reports every enabled
build once, in order, with its cursor and its outcome (kept, pruned with its
check code, a failed check with its fault and site, or a count past `MULT_MAX`),
which is what the GPU's ordered trace records carry. `GpuModule::try_from`
further refuses a module that calls a host or arena function only the CPU
provides. The MSL, CUDA C++ and PTX emitters take only that type.

Verification also checks the metadata against the functions it describes.
`Verified::checked` returns it as `CheckedMeta`, whose typed slot, action and
invariant IDs always name something in the module. Initial states that do not
divide into whole states, slots without an action, invariant codes out of range
and temporal nodes that name a missing atom are refused first with a
`MetaFault`, whether a builder or `wire` made the module.

Use `lower_cpu_module` to check CPU eligibility and `lower_module` to emit GPU
code with its metadata as a sealed `Lowered<VerdictReady>` whose fields are
private so code and host tables cannot be swapped, then call `into_runnable` to
produce a `RunnableGpu` for backend constructors (`warpspec_cuda::Model::from_runnable`,
`warpspec_metal::Model::from_runnable`), which keep the sealed artifact intact
through compilation and direct PTX emission (`compile_direct`, `compile_direct_program`,
`live::compile_direct_live`). Both take a `VerifiedModule`. Models
whose required liveness pass is unsupported (`Liveness::Unsupported`) or
incompatible with GPU liveness (`SYMMETRY` with a lowered liveness pass, or
checked pruned states with a lowered liveness pass on verdict runs) are refused
outright rather than falling back to safety-only checking. Use
`lower_module_skipping_pruned_checks` with a `ProbeModule` only for a probe
(`Lowered<Probe>`) that gives no verdict and may omit pruned-state checks while
still keeping every active `INVARIANT` and `PROPERTY` check and refusing
unsupported or `SYMMETRY`-paired liveness passes.

## Traps

An operation that Rust panics on traps in every backend: an index that is not
`0 <= i < n`, whatever its integer type and at its full width, a zero divisor,
`MIN / -1` and `MIN % -1` (`/`, `%`, `div_euclid` and `rem_euclid` alike), and the
end of a function, block or switch that owes a value. The absolute value of
`MIN` wraps and a shift masks its amount, so neither traps. A trap in code that
is not reached never fires, and a literal operand that rules it out needs no
check. The interpreter reports a trap as an error, `rust_emit` output panics, and
Cranelift uses a trap instruction, which ends the process.

On a GPU (MSL, CUDA C++ and PTX) a trap sets a flag instead, as it must not take
the rest of the launch with it. After it loops end and nothing reaches the sink,
and the functions the kernels call answer with a code the host refuses, so the
check stops without a verdict: an encoding overflow from `successors`, a
saturated count from the trace walks, a code that names no check
from `invariants_hold`, and `meta::LIVE_TRAPPED` from the liveness atoms.

## Serialization

`wire` serializes the module, including liveness tables, arena seeds and trace
decoders, without the trace walks. A reader rejects an incompatible IR version
or a different companion Rust output, and verifies what it reads as a verdict
module. It does not recover code from source text.

## Tests

Run `cargo test --locked -p warpspec-lir` for builder, interpreter, optimizer,
wire and emitter checks. The differential tests compare typed programs with
independent native Rust functions and host builds of both GPU dialects.
`tests/diff_fuzz/traces.rs` compares the trace walks' events and order across the
interpreter, the optimizer, generated Rust and both dialects.
`tests/support/trap_cases.rs` is the catalog of calls that must trap, beside
neighbors that must not, which the tests of every backend run.

## Backend limits

Cranelift and direct PTX compile recursive and large shared helpers as private
functions. Small helpers and mutable references stay inline. A recursive cycle
that requires inline calls throughout is rejected. PTX uses per-thread local
memory for large arrays. Metal and CUDA C++ compare nested arrays and tuples
in field order and preserve the evaluation order of operands.

Cranelift passes shared arrays in memory by address and probes large stack
frames inline. Recursion still consumes stack space on the host and device.
Deep recursion can exceed the CUDA thread stack and fail the kernel launch.
