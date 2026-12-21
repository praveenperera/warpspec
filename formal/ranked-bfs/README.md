# Ranked breadth-first search

WarpSpec does not yet implement ranked BFS. Runtime support is planned for a future release ([#362](https://github.com/praveenperera/warpspec/issues/362)).

## When can a search discard old layers?

If all roots have the same rank and each admitted edge increases rank by one, a state can occur at only one depth. The Lean proof shows that removing duplicates within each layer gives the same ordered frontiers, distinct counts, raw emissions and first failing depth as a global visited set. Symmetry requires rank preservation under canonicalization. The trace proofs check parent records and show when a shortest witness can be recovered, including a final edge removed by pruning.

Counterexamples cover a shortcut in an acyclic graph, unequal initial ranks and a symmetry that changes rank. `Examples.bounded_steps_insufficient` disproves the general rule that increments from 1 to *k* permit a sliding window of *k* layers. For *k* = 2, two paths reach state 6 at depths 3 and 6. The two-layer window forgets the first visit and counts the state again.

Run from this directory with Lean 4.37.1.

```sh
lean -DwarningAsError=true lean/RankedBfs.lean
```

## Check the protocol

The TLA+ model compares layer search with global BFS on 23 bounded cases. It checks counts, rank checks before discard, mode restrictions, invariant checks before pruning and concrete trace recovery. A rank fault or an unreadable parent chain must prevent an unsupported answer.

Run from this directory. The first command should exit with code 0. Each remaining command should exit with code 12.

```sh
warpspec check tla/RankedLayerBfs.tla --cpu --cpu-backend interp --json
warpspec check tla/RankedLayerBfs.tla tla/SkipRankCheckBeforeDiscard.cfg --cpu --cpu-backend interp --json
warpspec check tla/RankedLayerBfs.tla tla/SkipSymCanonRankCheck.cfg --cpu --cpu-backend interp --json
warpspec check tla/RankedLayerBfs.tla tla/LeakVerdictOnRankFault.cfg --cpu --cpu-backend interp --json
warpspec check tla/RankedLayerBfs.tla tla/PruneBeforeInvariantCheck.cfg --cpu --cpu-backend interp --json
warpspec check tla/RankedLayerBfs.tla tla/DropParentStreamWithoutFailClosed.cfg --cpu --cpu-backend interp --json
```

| Fault | First invariant violated |
| --- | --- |
| Discard a layer without checking the rank increment | `ExactCountsMatchGlobal` |
| Skip the rank check on a canonical state | `ExactCountsMatchGlobal` |
| Return a verdict after a rank fault | `FailClosedOnRankFault` |
| Prune a successor before checking its invariant | `PrunedInvariantChecked` |
| Report a violation without the required parent records | `ValidTraceOrFailClosed` |
