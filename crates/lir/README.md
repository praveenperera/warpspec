# Typed model IR

`warpspec-gen` lowers staged expressions to `ir::Module` with `build::ModuleBuilder`.
The interpreter, Cranelift JIT, PTX compiler, and MSL and CUDA C++ emitters take
this typed module as input. The Rust emitter is an output backend.

Use `lower_cpu_module` to check CPU eligibility and `lower_module` to emit GPU
code with its metadata. Both require all checks on discarded states. Use
`lower_module_skipping_pruned_checks` only for a probe that gives no verdict.

`wire` serializes the module, including liveness tables, arena seeds and trace
decoders. A reader rejects an incompatible IR version or a different companion
Rust output. It does not recover code from source text.

Run `cargo test --locked -p warpspec-lir` for builder, interpreter, optimizer,
wire and emitter checks. The differential tests compare typed programs with
independent native Rust functions and host builds of both GPU dialects.
