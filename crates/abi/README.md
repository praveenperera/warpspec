# Shared ABI rules

Every engine reports faults, counts, stops and claims through this crate. It is
`no_std` and has no dependencies, except for the JSON protocol behind the `wire`
feature. Change a rule in its owner below, never in a consumer.

## Owners

| Rule | Owner | Entry points |
| --- | --- | --- |
| Packed `build` results, `(count << 2) \| outcome` | `crates/abi/src/packed.rs` | `pack_build`, `decode_build`, `multiply_copies` |
| Invariant and pruned-state codes | `crates/abi/src/packed.rs` | `FaultCause::check_code`, `decode_inv_code`, `decode_pruned_code` |
| Fault codes, trap reasons and their stop class | `crates/abi/src/fault.rs` | `FaultKind`, `FaultCause`, `TrapReason::class` |
| Stop kinds and reasons | `crates/abi/src/stop.rs` | `StopKind`, `StopReason`, `CapacityKind` |
| Check order in each search mode | `crates/abi/src/check_order.rs` | `CheckMode`, `SuccStep`, `check_init_props` |
| Counts a search may claim | `crates/abi/src/search_counts.rs` | `ExpansionDelta`, `Progress`, `ClosingTotals` |
| Who may make a check's external effects | `crates/abi/src/effect_gate.rs` | `EffectGate`, `can_reuse_speculative` |
| What follows the end of a search | `crates/abi/src/finalization.rs` | `CheckEnd`, `finalizers_follow` |
| Trace recovery | `crates/abi/src/trace_recovery.rs` | `plan_trace_recovery`, `decide_recovery` |
| Width and keys of state fingerprints | `crates/abi/src/fp.rs` | `FpWidth::key`, `StateKey`, `FpKey` |
| Contract fingerprint | `crates/abi/src/hash.rs` | `ABI_SCHEMA_HASH`, `derive_contract_hash` |

`wire_tags!` in `crates/abi/src/lib.rs` writes the `as_wire` and `from_wire` pair
of each tag enum from one list. A variant missing from the list does not compile.

## Runner protocol

`crates/abi/src/wire.rs` is the facade. Consumers import from `warpspec_abi::wire`
and `warpspec_abi::wire::claim`, not from the private modules.

- `crates/abi/src/wire/claim.rs` defines the versioned claim. `ExitClaim::new` and
  `ExitClaim::decode` are its only constructors.
- `crates/abi/src/wire/claim/admission.rs` is private and decides whether a claim's
  counts, history, check order and stop agree. Both constructors call it.
- `crates/abi/src/wire/canonical.rs` rejects JSON that parses but is not spelled the
  way the record writes itself.
- `crates/abi/src/wire/stop.rs` holds `RunnerStop`, `StopTag` and the JSON codec of
  the tag enums.
- `crates/abi/src/wire/summary.rs` decodes the flat terminal record into one
  `RunnerStatus`.
- `crates/abi/src/wire/checkpoint.rs` holds checkpoint reports and manifests.
- `crates/abi/src/wire/envelope.rs` and `crates/abi/src/wire/observe.rs` hold the host
  envelope and the `warpspec conform` log.

`Stop::from_trap_at` turns a compiled trap into a claim stop. `TrapReason::class`
picks the variant, which keeps the reason and the `TrapStage`. Admission refuses a
trap of another class.

## Failures

- A count past `MULT_MAX` packs as `0`. `decode_build` reads that as
  `fork_overflow`, which stops the search at `FORK_SITE`.
- Fault, invariant and pruned decoders return `None` for undefined bits, unknown trap
  numbers and misplaced details. Callers must stop, not guess. `NextFault::from_build`
  does this itself by reading such a code as an encoding limit.
- `ClaimError` separates truncated, malformed, other-version and inconsistent claims.
  None of them gives an answer.

## Consumers

| Change | Also check |
| --- | --- |
| Build results, faults or check codes | `crates/gen/src/pipeline/lower/walk.rs`, `crates/lir/src/traced.rs`, `crates/cranelift/src/traced.rs`, `crates/ptx/src/trace.rs`, `crates/gpu/src/trace.rs`, `crates/ptx/fixtures/` |
| Claims, trap stages or stops | `crates/host/src/search/row.rs`, `crates/host/src/check_order/walk.rs`, `src/runner.rs`, `src/device/result.rs`, `src/report/stop.rs` |
| Effect or finalization rules | `src/tier0.rs`, `src/dispatch/policy.rs`, `src/report/draft.rs` |

Any edit here changes the source hash from `crates/abi/build.rs`, so cached runners
and PTX modules rebuild once.

## Tests

- `cargo test -p warpspec-abi --all-features` covers code layouts, tags and claims.
  Without `--all-features` the `wire` tests do not run.
- `crates/abi/src/wire/claim/tests.rs` covers every trap reason at every stage and
  malformed stops. `crates/abi/tests/claim_roundtrip.rs` covers admission.
- `tests/trap_reasons.rs`, `tests/runner_wire.rs` and `tests/schema.rs` cover the same
  rules through the CLI.
- `cargo kani -p warpspec-abi --no-default-features` runs the proofs in
  `crates/abi/src/kani_proofs.rs` and `crates/abi/src/kani_stop_isolation.rs`. The
  stop-report and manifest proofs check models of the CLI code, not the code itself.
