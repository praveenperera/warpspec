# Speculative runs

A check may race its own run against a speculative probe. Two models cover the
race. [ProbeOwnership](ProbeOwnership.tla) shows who may own a check and what
makes a probe fit to adopt.
[SpeculativeSnapshotAdoption](SpeculativeSnapshotAdoption.tla) shows which
input an answer is for.

## One owner

`ProbeOwnership` races the live run with two probes. A probe has no right to
cause an effect. Its ledger records each one it skipped or was denied. A probe
is adopted whole or discarded whole, and its invariants are:

- `OneOwner`: a live run or one probe owns the check, for its whole life.
- `NothingLost`: an adopted probe reached no effect. This holds even when
  evaluation caught the denial and returned a value.
- `CausedOnce`: an effect happens once, and only the live run causes it.
- `AdoptedInput`, `AdoptedGate`: the probe read the input this check loaded,
  and this check's gate issued its ledger.
- `OwnerPublishes`: a discarded probe leaves no cache entry.

| Model | Source |
| --- | --- |
| `Reach` | `ProbeLedger::deny` in the [effect gate](../../../crates/abi/src/effect_gate.rs) |
| `Adopt`, `Clean`, `OwnGate` | `can_reuse_speculative`, `GateId` and `LiveExecutionPhase` in the same file |
| `SameInput`, `Discard` | `settle` in [tier0.rs](../../../src/tier0.rs) |
| `cached` | `write_warm_startup` in [cache.rs](../../../src/cache.rs) |

Each probe causes each of two kinds of effect at most once, the input changes
at most once, and probe 2 alone may hold a ledger from another gate. Evaluation
and search are single steps.

## One input

`SpeculativeSnapshotAdoption` follows one check from its warm-cache lookup to its report. A warm entry can answer
before startup. Otherwise a probe may load and check the spec beside
startup, and its answer can be adopted only when it skipped no effect and
the sources still match the digest taken before either run loaded them.
The invariants are:

- `PipeOpenedOnce`: a root input that is a pipe is opened at most once.
- `AdoptedInputMatches`: an answer is for the input this check loaded. A
  warm answer is for a version the disk held during the check.
- `InternerComplete`: no answer uses an interner that lost its names.
- `SpeculativeEffectsPrivate`: no print a probe skipped reaches a report,
  and no probe that skipped an effect gives the answer.
- `StopCarriesNoAnswer`: a stopped report holds only the evidence and
  prints its cause allows.
- `PublishedAtOnce`: nothing is reported until the check ends.

The model follows these parts of the program:

| Model | Source |
| --- | --- |
| `Warm` | `load_warm_startup` in [cache.rs](../../../src/cache.rs) |
| `Snapshot`, `MayOpen` | `is_rereadable` in [snapshot.rs](../../../crates/syntax/src/snapshot.rs) |
| `Adopt` | `settle` in [tier0.rs](../../../src/tier0.rs) and the [effect gate](../../../crates/abi/src/effect_gate.rs) |
| `Intern` | the interner built in [modules.rs](../../../crates/interp/src/load/modules.rs) |
| `Hook` | `write_warm_startup` in [cache.rs](../../../src/cache.rs) |
| `CloseStop` | `close_stop` in [draft.rs](../../../src/report/draft.rs) |

It states what these steps must do, so the passing configuration is not a
claim that the program does it. The model asks more of the program in two
places. `Intern` stops the check when the text cannot be read again or has
changed, and the manifest covers the trace-support modules and operator
overrides.

### Bounds

- One dependency changes, at most once. An edit that is later undone is
  outside the model.
- Six dependencies stand for the root, the cfg, an imported module,
  `_Possible`, `_TLCTrace` and an override. Creating a file that shadows
  a built-in module counts as changing it.
- Only the root input can be a pipe. `is_rereadable` covers the spec and
  cfg, so the program can open an imported module that is a pipe more than
  once, and this model does not show it.
- A digest compares versions exactly, so hash collisions are outside the
  model.
- Search, compilation and the final checks are single steps. The model
  has no states, workers or files of its own.

## Reproduce the checks

Run these commands from the repository root with a configuration from the
table and its model. The first eight rows belong to `ProbeOwnership`. Both checkers return 0 for a pass and 12 for an invariant violation.
The table counts states of the protocol model. For each fault, the depth is
also the shortest trace length.

```sh
dir=formal/tla/speculation-adoption
model=SpeculativeSnapshotAdoption
config=SpeculativeSnapshotAdoption
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```

| Configuration | Pass or failed invariant | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| ProbeOwnership | Pass | 6091 | 3531 | 15 |
| AdoptAfterLiveStart | OneOwner | 904 | 558 | 6 |
| ForgiveCaughtDenial | NothingLost | 1193 | 730 | 6 |
| ProbeCausesEffect | CausedOnce | 58 | 52 | 3 |
| AdoptChangedInput | AdoptedInput | 928 | 573 | 6 |
| AdoptForeignGate | AdoptedGate | 405 | 278 | 5 |
| KeepLoserCache | OwnerPublishes | 386 | 265 | 5 |
| ReachAdoption | NeverAdopted | 387 | 266 | 5 |
| SpeculativeSnapshotAdoption | Pass | 43806 | 26406 | 13 |
| DoubleReadNonRereadable | PipeOpenedOnce | 247 | 205 | 3 |
| DoubleReadProbe | PipeOpenedOnce | 512 | 410 | 4 |
| DoubleReadInterner | PipeOpenedOnce | 961 | 801 | 5 |
| DoubleReadHook | PipeOpenedOnce | 9436 | 6133 | 8 |
| AdoptAcrossMissingDep | AdoptedInputMatches | 479 | 374 | 4 |
| AdoptAcrossPossible | AdoptedInputMatches | 513 | 408 | 4 |
| AdoptAcrossTlcTrace | AdoptedInputMatches | 513 | 408 | 4 |
| AdoptAcrossOverride | AdoptedInputMatches | 513 | 408 | 4 |
| SilentEmptyInterner | InternerComplete | 23416 | 17155 | 10 |
| LeakSpeculativeEffect | SpeculativeEffectsPrivate | 27600 | 18172 | 11 |
| LeakPartialAnswerOnStop | StopCarriesNoAnswer | 390 | 294 | 4 |
| ReachWarmAnswer | NoWarmAnswer | 383 | 293 | 4 |
| ReachProbeAnswer | NoProbeAnswer | 18481 | 12496 | 10 |
| ReachPipeAnswer | NoPipeAnswer | 25714 | 17179 | 10 |
| ReachStopAfterAdoption | NoStopAfterAdoption | 18488 | 12497 | 10 |

The configurations whose names start with `Reach` inject no fault. Each one asserts that a kind
of ending never happens, and its violation shows that the passing
configuration covers that ending.

`formal/check-models.sh` runs every row with TLC. In the code,
[rereadable_inputs.rs](../../../tests/rereadable_inputs.rs) tests the input rules,
and the tests in [effect_gate.rs](../../../crates/abi/src/effect_gate.rs) cover the
ledger.
