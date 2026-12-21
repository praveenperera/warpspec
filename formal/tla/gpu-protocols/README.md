# GPU search protocols

These bounded models check how parallel operations affect a breadth-first search.

- [Symmetry retry](GpuSymmetryRetry.tla) splits four parents into two spans.
  Two pairs of states share orbits but have different invariant results and successor counts.
  The minimum serial key must win each orbit. A table retry must retain each successful
  insertion and its position. The next level must contain all three winners in order.
- [Metal fingerprint publication](MetalSplitFpPublish.tla) races keys 1, 1 and 3 at the
  same home slot. Any thread with the same high word can claim the low word.
  Key 5 then exhausts the two-slot probe window. Each admitted key must win once.
  Rehash must recover the same set as whole-key insertion at each successful low-word claim.
  The model checks for stranded claims and bounds execution at 32 steps. It assumes
  eventual completion of each atomic operation and uses smaller words than the device.
- [Failure replay](GpuFailureReplay.tla) reduces two invariant failures and a deadlock.
  A missing candidate must be recovered before replay. Code 7 occurs before code 1.
  The replay must follow the correct occurrence from the initial state to state 5.
  The cut has seven generated states, five distinct states, two queued states and depth three.

## Results

WarpSpec's CPU interpreter and single-worker TLC agreed on every row.
A pass exits with 0. Each injected fault exits with 12 and reports the invariant shown.
Trace length counts states, including the initial state. Some faults fix the arrival order
to show a specific error. The bounds do not cover all table sizes or hardware memory models.

| Configuration | Result | Generated | Distinct | Depth | Trace |
| --- | --- | ---: | ---: | ---: | ---: |
| GpuSymmetryRetry | Pass | 67 | 49 | 15 | 0 |
| FirstArrivingWinner | SerialOrder | 6 | 6 | 6 | 6 |
| ClearInsertionsKeepPositions | UniqueInsertion | 12 | 12 | 9 | 9 |
| AdvanceOffsetByLastRetryOnly | SerialOrder | 23 | 20 | 14 | 14 |
| MetalSplitFpPublish | Pass | 313 | 152 | 25 | 0 |
| MatchHighWordOnly | NoFalseDuplicate | 4 | 4 | 4 | 4 |
| AdvancePastUnpublishedLow | UniqueWinner | 7 | 7 | 7 | 7 |
| DropLowBitOnRehash | Preserved | 298 | 141 | 21 | 21 |
| GpuFailureReplay | Pass | 51 | 31 | 13 | 0 |
| PublishMinCodeAsFirst | FirstFailure | 5 | 5 | 5 | 5 |
| AcceptDeadlockAfterLostCandidate | CompleteEvidence | 5 | 5 | 5 | 5 |
| ReconstructBySlotOnly | ValidPath | 10 | 10 | 10 | 10 |

Run `cargo test --locked --test protocol_models` from the repository root.
To compare one fault with TLC, select its model and configuration.

```sh
dir=formal/tla/gpu-protocols
warpspec check "$dir/GpuFailureReplay.tla" "$dir/ReconstructBySlotOnly.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/ReconstructBySlotOnly.cfg" "$dir/GpuFailureReplay.tla"
```
