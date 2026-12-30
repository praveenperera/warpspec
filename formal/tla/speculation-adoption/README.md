# Snapshot adoption

[SpeculativeSnapshotAdoption](SpeculativeSnapshotAdoption.tla) follows one
check from its warm-cache lookup to its report. A warm entry can answer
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
| `Snapshot`, `MayOpen` | `read_rereadable` and `is_rereadable` in [key.rs](../../../src/cache/key.rs) |
| `Adopt` | `settle` in [tier0.rs](../../../src/tier0.rs) and the [effect gate](../../../crates/abi/src/effect_gate.rs) |
| `Intern` | the interner built in [modules.rs](../../../crates/interp/src/load/modules.rs) |
| `Hook` | `write_warm_startup` in [cache.rs](../../../src/cache.rs) |
| `CloseStop` | `close_stop` in [draft.rs](../../../src/report/draft.rs) |

It states what these steps must do, so the passing configuration is not a
claim that the program does it. The model asks more of the program in two
places. `Intern` stops the check when the text cannot be read again or has
changed, and the manifest covers the trace-support modules and operator
overrides.

## Bounds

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
table. Both checkers return 0 for a pass and 12 for an invariant violation.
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

The last four configurations inject no fault. Each one asserts that a kind
of ending never happens, and its violation shows that the passing
configuration covers that ending.

[fv_speculation_adoption.rs](../../../tests/fv_speculation_adoption.rs) runs
every configuration and checks the report of a real full-table stop:

```sh
cargo test --locked --test fv_speculation_adoption
```

## Kani proofs

[kani_stop_isolation.rs](../../../crates/abi/src/kani_stop_isolation.rs) checks
the same rules in Rust:

```sh
cargo kani -p warpspec-abi --no-default-features --harness kani_stop_isolation
```

Three proofs run the effect gate itself:

- `a_denied_probe_is_never_reused`: up to three refusals, for every run,
  startup outcome and kind of refused effect.
- `reuse_needs_every_effect_kept`: every sequence of up to four effects
  against an independent count of what was kept and skipped.
- `only_an_unclaimed_check_adopts`: a check adopts one answer, from its own
  gate, before any live run owns it.

The other three check models written beside the proofs, because Kani cannot
follow the JSON, hashing and file reads of the real functions. A change to
those functions does not fail these proofs:

- `a_stop_carries_no_answer`: a model of `close_stop`, for every stop kind,
  search ending and kind of evidence. The match on each enum has no
  wildcard, so a new stop kind must be placed before the proof compiles.
- `a_full_manifest_admits_only_its_disk`: a model of `load_warm_startup`
  that probes every dependency and shadow.
- `an_unprobed_slot_admits_a_changed_disk`: leaving out any one probe lets
  a changed input through.
