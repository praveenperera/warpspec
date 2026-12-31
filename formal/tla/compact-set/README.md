# Compact publication and ordered handoff

`CompactHandoff` combines the dispatch boundary in `crates/metal/msl/compact.metal`,
the hot bucket and spill runs in `crates/store/src/{cset,spill}.rs`, and the
parent-order visitor of the parallel CPU search. The model abstracts word
packing and device memory ordering. It assumes successful spill writes.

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

Run from this directory with any configuration above. The baseline exits
with 0 and each fault exits with 12.

```sh
cfg=CompactHandoff.cfg
warpspec check CompactHandoff.tla "$cfg" --cpu --cpu-backend interp --json
java -cp ../../../tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$cfg" CompactHandoff.tla
```
