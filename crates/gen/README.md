# Staged model lowering

The CLI still uses the generated Rust model. The library can also lower a staged model
directly to LIR without writing a file or running its effects.

- `direct_lir::lower` matches `warpspec_lir::lower`. Both mark omitted checks on
  states that constraints discard. A checker must not use that result for a verdict
  when `meta.pruned_checks` is true.
- `direct_lir::lower_checking_pruned` retains those checks, the original positions of
  discarded initial states, and the visitor operations for their values. It does not
  provide a decoder for discarded successors.
- Runtime calls require a CPU host. An interpreter sink can implement `runtime` to
  supply the calls. Without that hook, the interpreter returns an error on the first call.

Run the backend comparisons with
`cargo test --locked -p warpspec-gen --test direct_lir_parity`.
To compare all same-name regression pairs, add `regression_corpus -- --ignored --nocapture`.
The corpus test compares metadata, arena seeds, and calls on the first initial state.
It reports staging failures separately from refusals by either lowering.
