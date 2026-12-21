# Compile a model to LIR

Run `warpspec check Spec.tla Spec.cfg` to check a specification. The interpreter
loads the modules and runs startup once. The compiler reads that run's resolved
expressions, bindings, checks and actions.

The CPU compiler supports packed integer and Boolean states, constraints on
states and actions, named invariants and state invariants from `PROPERTY`.
It checks invariants on discarded successors too. The default CPU backend uses
Cranelift for supported models. If compilation declines, the interpreter
continues on the same run.

Use `--cpu-backend jit` or `--cpu-backend rustc` to require compiled execution.
The Rust backend needs `rustc` on the command path. An unsupported explicit
request, including `--gpu`, stops with exit code 1. Use `--cpu-backend interp`
to run the interpreter directly.

The library entry point is `warpspec_gen::pipeline::compile`. It takes a
`CompilerInput` and `CompileOptions`. Analysis, layout, specialization, Core
verification and lowering share one input. Only verdict packages expose an
executable verdict module through `lir()`. Check its layout identity before
decoding states.

Lowering accepts a `VerifiedCore` with the layout used during specialization.
The `fixtures` feature lets tests check a damaged copy of that layout. The
check returns no program or layout that a caller could pass to lowering.
