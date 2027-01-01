# Typed model IR

`warpspec-gen` lowers staged expressions to `ir::Module` with `build::ModuleBuilder`.
The interpreter, Cranelift JIT, PTX compiler, and MSL and CUDA C++ emitters take
this typed module as input. The Rust emitter is an output backend.

Read-only analyses share a preorder walk. Choose `Walk::All` for structural
checks, `Walk::Reachable` to skip unreachable statement tails in each block,
or `Walk::Operands` to leave nested statement scopes to the caller. A place
appears once with its access kind, followed by its indices from base to tip.
Analyses that need a different evaluation order can visit individual children.

For Rust emission, `RustOptions::emit_pruned_trace` (the default) writes the
pruned trace decoders in a `trace` module. Add `detach_pruned_trace` to take them
from `EmittedRust::pruned_trace` instead, or clear `emit_pruned_trace` to skip
them. Asking for decoders either way rejects a model whose decoder is
unsupported, even when the caller supplies its own trace module.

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
which is what the GPU's ordered trace records carry. `GpuModule::try_from` further refuses a module
that calls a host or arena function only the CPU provides. The MSL, CUDA C++
and PTX emitters take only that type.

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

An operation that Rust panics on traps in every backend: an index that is not
`0 <= i < n`, whatever its integer type and at its full width, a zero divisor,
`MIN / -1` and `MIN % -1` (`/`, `%`, `div_euclid` and `rem_euclid` alike), and the
end of a function, block or switch that owes a value. The absolute value of
`MIN` wraps and a shift masks its amount, so neither traps. A trap in code that
is not reached never fires, and a literal operand that rules it out needs no
check. The interpreter reports a trap as an error, `rust_emit` output panics, and
Cranelift, PTX and CUDA C++ use a trap instruction, which ends the process or
fails the kernel launch.

MSL has no trap instruction. Its functions set a flag instead, after which loops
end and nothing reaches the sink, and the functions the kernels call answer with
a code the host refuses, so the check stops without a verdict: an encoding
overflow from `successors`, a saturated count from the trace walks, a code that
names no check from `invariants_hold`, and `meta::LIVE_TRAPPED` from the liveness
atoms.

`wire` serializes the module, including liveness tables, arena seeds and trace
decoders, without the trace walks. A reader rejects an incompatible IR version
or a different companion Rust output, and verifies what it reads as a verdict
module. It does not recover code from source text.

Run `cargo test --locked -p warpspec-lir` for builder, interpreter, optimizer,
wire and emitter checks. The differential tests compare typed programs with
independent native Rust functions and host builds of both GPU dialects. `tests/support/trap_cases.rs` is the catalog of calls that must trap, beside
neighbors that must not, which the tests of every backend run.

Cranelift and direct PTX compile recursive and large shared helpers as private
functions. Small helpers and mutable references stay inline. A recursive cycle
that requires inline calls throughout is rejected. PTX uses per-thread local
memory for large arrays. Metal and CUDA C++ compare nested arrays and tuples
in field order and preserve the evaluation order of operands.

Cranelift passes shared arrays in memory by address and probes large stack
frames inline. Recursion still consumes stack space on the host and device.
Deep recursion can exceed the CUDA thread stack and fail the kernel launch.
