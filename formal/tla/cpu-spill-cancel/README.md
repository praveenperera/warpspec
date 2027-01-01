# CPU admission and cancellation

In [CpuSpillAdmission](CpuSpillAdmission.tla), two workers
each request the same key and then one more key each. Both can miss the first
lookup. One owner checks again before it adds a request to the frontier.
A full one-key buffer can stop the search or flush to a disk run. Readers must
still see every admitted key during the flush. The model represents the logical
contents of the index. An exclusive writer can move keys to a private buffer
while it blocks readers. The model omits file layout, merging and hash collisions.

[Tier0SpeculativeGate](Tier0SpeculativeGate.tla) lets a probe
finish before or after the main run is ready. It tries each of print, write and
random draw at most once. Only a complete probe that skipped no effects can
supply the answer. Otherwise the main run starts, cancels any unfinished probe
and keeps its startup print even if it stops. This checks the selection rule
under concurrent schedules. It does not require the CLI to launch a probe.

Run either model from the repository root. Set `model` and `config` to the same
name for a baseline. For a fault, use the configuration in the table.
Both checkers return 0 for a baseline and 12 for a fault.

```sh
dir=formal/tla/cpu-spill-cancel
model=CpuSpillAdmission
config=ClearBeforePublish
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```

| Model | Configuration | First failed invariant |
| --- | --- | --- |
| CpuSpillAdmission | ClearBeforePublish | Retained |
| CpuSpillAdmission | IgnoreFlushError | FailClosed |
| Tier0SpeculativeGate | ReuseSkippedEffect | CleanReuse |
| Tier0SpeculativeGate | LeakProbePrint | Private |

## What the models follow

| Model | Source |
| --- | --- |
| `CpuSpillAdmission` | [visited.rs](../../../crates/host/src/search/visited.rs) looks keys up and adds them in turns, and [spill.rs](../../../crates/store/src/spill.rs) moves keys to disk runs |
| `Tier0SpeculativeGate` | `can_reuse_speculative` in the [effect gate](../../../crates/abi/src/effect_gate.rs) and `settle` in [tier0.rs](../../../src/tier0.rs) |

[ProbeOwnership](../speculation-adoption/) goes further on the second rule. It races two probes and
checks the ledger's gate, the input and the cache entry too. `cargo test --test protocol_models`
checks every configuration here. [receipts.tsv](../../receipts.tsv) holds TLC's counts.
