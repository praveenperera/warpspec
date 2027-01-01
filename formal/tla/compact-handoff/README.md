# Compact publication and ordered handoff

[CompactHandoff](CompactHandoff.tla) joins three rules that other models check
alone: lookups wait for the writers, a spilled key stays visible, and new
states reach the next level in parent order.

| Step | Owner |
| --- | --- |
| Reserve a slot, then write its fragments | `cs_claim`, `cs_or` in [compact.metal](../../../crates/metal/msl/compact.metal), `CSet` in [generated.rs](../../../crates/host/src/generated.rs) |
| Compare the placement tag and the remainder | `cs_find` in [compact.metal](../../../crates/metal/msl/compact.metal), [cset.rs](../../../crates/store/src/cset.rs) |
| Write runs before clearing the hot bucket | `flush_hot`, `push_run` in [spill.rs](../../../crates/store/src/spill.rs) |
| Commit rows in parent order | [ordered.rs](../../../crates/host/src/search/ordered.rs) |

The model leaves out word packing and device memory ordering. It assumes
successful spill writes. [CompactSetPublish](../compact-set-publish/) covers
the bits of one bucket.

Two writers reserve slots by incrementing a shared count and publish keys
1 and 6 in fragments. Readers wait for both writers and, on a flush, for
both keys to reach disk. Key 5 shares key 1's remainder in this bucket
but has a different placement tag.

One to three workers complete four rows with targets 1, 5, 3 and 5.
After the join, parent 1 hits the table and parent 2 owns the first new
key. A clean level hands off parents 2 and 3 in order. When new keys
violate the invariant, the visitor must stop at parent 2 even if parent 3
finished earlier. The two arrival-order faults exercise these outcomes
with two workers.

| Configuration | Result | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| CompactHandoff | Pass | 1816 | 1504 | 17 |
| SkipDispatchBarrier | VisibleBeforeRead | 10 | 10 | 4 |
| MatchRemainderOnly | NoFalseDuplicate | 27 | 20 | 7 |
| EarlyClear | SpillRetained | 26 | 19 | 7 |
| ArrivalOrder | FirstFailure | 88 | 81 | 12 |
| UnorderedFrontier | OrderedFrontier | 120 | 113 | 14 |

Run from the repository root with any configuration above. The baseline exits
with 0 and each fault exits with 12.

```sh
dir=formal/tla/compact-handoff
model=CompactHandoff
config=$model
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```
