# Cranelift CPU backend

- `crates/cranelift/src/lib.rs` checks export signatures and separates verdict images from counting probes. Only a compiled verdict model exposes the search entry points. `crates/cranelift/tests/compile_fail.rs` tests that boundary.
- `crates/cranelift/src/lower.rs` lowers verified LIR. `crates/cranelift/src/image.rs` places code, constants and imports. `crates/cranelift/src/exec.rs` owns executable mappings and `crates/cranelift/src/wscode.rs` checks serialized images.
- `crates/cranelift/src/live.rs` checks the liveness exports. `crates/cranelift/src/traced.rs` consumes the shared walks in `crates/lir/src/traced.rs`. Missing required functions fail compilation. The live and trace tests are `crates/cranelift/tests/live.rs` and `crates/cranelift/tests/traced.rs`.
- `crates/cranelift/src/intern.rs` binds immutable values to one arena. `crates/cranelift/src/intern/memo.rs` reuses successful calls only on an exact match within that arena. Misses and large literals use the shared intern operations. `crates/cranelift/tests/arena_identity.rs` checks binding across images.
- `src/runner/jit.rs` supplies the host model table. `src/runner/native.rs` runs it under the admitted storage policy. `src/runner.rs` checks in-process and child replies against the request. `tests/runner_wire.rs` exercises that contract.
