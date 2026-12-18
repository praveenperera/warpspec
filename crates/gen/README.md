# Staged model lowering

The generator stages the specification and configuration once. It produces Rust for
the rustc runner and builds a typed module directly for the interpreter, Cranelift,
Metal and CUDA. A backend never needs to parse generated Rust.
Scalar operations, loop bindings and guards share one expression tree. A wide
operation in a conditional branch runs only when the model takes that branch.

Constants use `warpspec_value::Value` in both the generator and the interpreter.
The generator keeps universe bounds and layout information in `univ.rs`.
A set literal retains its written order for membership tests. Operations such
as `Cardinality` force comparisons before the generator removes duplicates.
If the size of a constant interval exceeds TLC's integer range, an
unconditional startup error includes the bounds. During search the check
applies only when evaluation reaches the expression.
Function application, `@@` and comparisons call the value crate through
`TlcOrder::tlc`, the only way the generator gets a comparison budget. That
call refuses when it compared names whose interning order is still unknown,
and sorts each set it compares as TLC would from any order it
might hold it in, refusing where that order decides. A universe never gives one
code to two equal values that TLC holds apart: it hands out codes only through
`Univ::code_of`, and two universes are the same only when each pair of members
shares a runtime identity, so no bitset or enum moves between them unchecked.
An `IF` joins function images only when the generator can preserve both
branches' receiver class, domain form, key identities and order. Otherwise
it selects whole values. `EXCEPT` checks the same properties after replacing
images. `DOMAIN` normalizes the selected function even if nothing reads
the resulting set. A failed sort stops only the branch that selects it.
Set equality compares
each pair of members TLC pairs up, even a value with itself, and only when the
sizes agree; placing members in a universe to compare them raises nothing. The
interned arena holds a function by its keys and sorts a set as it builds it, so
it refuses interval functions, functions in construction order, values
equal to a stored value with a different runtime identity, and any set or
function domain whose sort may stop TLC.
Finite sets compare by size and then by their members, including when one
set is stored as a description. If the generator cannot reproduce TLC’s order, it
stops without a verdict.

- `direct_lir::lower` keeps the checks on states that constraints discard. It keeps
  the original positions of discarded initial states and the visitor operations
  that decode a discarded successor from its parent, slot and family cursor.
- `direct_lir::lower_skipping_pruned_checks` is for probes only. Verdict backends
  reject a module that omits required checks.
- Packed sequence updates map interned enum and set members back to their first
  matching universe index. An unknown member triggers the encoding limit check.
- Runtime calls require a CPU host. An interpreter sink can implement `runtime` to
  supply the calls. Without that hook, the interpreter returns an error on the first call.

`--emit-lir model.lir` writes the optimized CPU module and `model.json`.
`--emit-msl model.metal` or `--emit-cuda model.cu` writes the kernel source,
`model.json` and `model.gpu.lir`. The GPU module supplies direct PTX and trace
decoding. Each module includes the digest of its companion Rust output.
Use different file stems for different targets so their metadata and modules
do not overwrite each other. The CLI uses the same stem for the GPU output
and its companion Rust file.

Run `cargo test --locked -p warpspec-gen --test direct_lir_parity` to compare
raw and optimized execution. Add `regression_corpus -- --ignored --nocapture`
to check all same-name regression pairs. Staging failures and lowering refusals
are reported separately.
