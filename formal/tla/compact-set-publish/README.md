# Compact set publication

[CompactSetPublish](CompactSetPublish.tla) filters keys 1, 3, 1, 2 against
a visited set containing 3 and a temporary level table. An abandoned
expansion must clear that table before retrying. Only representatives
1 and 2 should reach the invariant check, once each, in that order.

The model reduces the [bucket layout](../../../crates/store/src/cset.rs)
to two words. The first entry has a marker in the low word and two bits
in the high word. The second has two more bits in the high word. The count
starts at bit four. As in [CSet::add](../../../crates/host/src/generated.rs),
reservation increments the count while preserving neighboring bits.
Writes to disjoint zero fields use addition to model atomic OR. Either key
may reserve first and writes can interleave with the next reservation.

The placement window has one or two free slots. Exhaustion drains writes
and stops without a lookup. A successful lookup requires completion and
both intact entries. Hash geometry, resizing and hardware memory ordering
are outside this model.

## Reproduce the checks

From the repository root, set `config` to a name in the table. Both checkers
return 0 on success and 12 on an invariant violation. Counts describe the
protocol graph. Fault depth counts states in the shortest counterexample.

```sh
dir=formal/tla/compact-set-publish
model=CompactSetPublish
config=$model
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```

| Configuration | Pass or failed invariant | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| CompactSetPublish | Pass | 88 | 54 | 15 |
| CheckInvariantBeforeFilter | AfterFilter | 2 | 2 | 2 |
| EarlyReadBeforeComplete | Published | 31 | 23 | 10 |
| StaleKeyAfterAbandonedExpand | ExactlyOnce | 53 | 38 | 9 |
