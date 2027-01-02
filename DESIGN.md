# A storage option must not take away an answer: design

Base: `7e32ce302`. No product code is written yet. Everything here was measured with `--cpu --threads 1` on Linux
unless it says otherwise. Scripts and data are in `measure/`.

## The owner's answers

The design is approved with these changes, which win over the text below where the two differ:

1. The 64 MiB floor is only for `--spill`, `--spill-ram`, `--auto-ram`, and `--compact` with `--spill`. `--compact B` alone counts states.
2. `WideFan` stays an open loss for the compiler, not an accepted one.
3. `--compact` answers specs that print or write registers.
4. `--compact` with liveness keeps v0.4.0's refusal where the compiler gives no answer.
5. A recovered compiled search starts again from Init only for a reason of the spec, and says so at once. For room it stops and leaves the checkpoint.
6. Memory limits come first, checkpoints second. The release needs both.

## The proposal in short

1. The compiled search still runs first under a storage option. When it gives no answer, for any reason, the
   interpreter takes over **inside a limit that comes from the option**.
2. That limit is part of the permission: `MayInterpret` holds a `Room`. No caller can start the interpreter
   without it. `NeedsCompiled` stays only for the refusals that remain.
3. Past the limit the check stops with exit 1 and no part of an answer.
4. The report says which engine answered, that it kept whole states, and which limit it held. It never says a
   table was compact or a file was written when that is not so.
5. Checkpoints come second, as their own group of commits: the interpreter saves and resumes for real. Until
   that is in, `--checkpoint` and `--recover` keep stopping where they stop today.

By the measurements below, points 1 to 4 bring back every lost memory-option row whose plain check answers, except
`WideFan`. Point 5 brings back the checkpoint rows. Five questions are at the end, each with what I do if nobody answers it.

## Measurements

The corpus is 1147 models of `specs/regress` and `tests/specs`. The compiler does not finish 287 of them: 166 declined,
47 unsettled, 40 trapped, 20 unsupported, 8 at a limit, 6 past an encoding. So the brief's 226 declined specs are
most of it, but the rule must cover traps, unsettled runs, encodings and limits too.

"Lost" means v0.4.0 answers and the base does not. "Same" means the base's plain answer has v0.4.0's exit, counts,
depth, violation and trace length under that option.

| Option, on the 287 | v0.4.0 answers | Base answers | Lost | Lost, plain check answers | Same |
| --- | --- | --- | --- | --- | --- |
| `--compact 64` | 164 | 0 | 164 | 158 | 152 |
| `--compact 4096` | 169 | 0 | 169 | 163 | 157 |
| `--compact 4096 --spill` (64M) | 171 | 0 | 171 | 165 | 159 |
| `--spill` (64M) | 30 | 0 | 30 | 27 | 15 |
| `--auto-ram 256M` | 244 | 0 | 244 | 235 | 216 |
| `--checkpoint`, run to the end | 211 | 0 | 211 | 205 | 199 |
| `--checkpoint`, pause at depth 2, `--recover` | 200 | 0 | 200 | 194 | 188 |
| `--slots 1048576` | 263 | 265 | 11 | 0 | – |
| `tlc -checkpoint 1` | 207 | 1 | 206 | – | 194 |
| `tlc -checkpoint 1`, then `-recover` | 42 | 1 | 41 | – | 41 |

- `--slots` already falls back. Its 11 losses are the plain check's and belong to other sessions.
- `warpspec tlc` has no form of `--compact`, `--spill` or `--slots`. `-fpmem`, `-fpbits` and `-gzip` only warn.
- v0.4.0 refused `--frontier` with `--cpu`, so that option has no comparison.
- On the 860 specs the compiler does finish, the options give the plain check's result wherever both answer. There a
  second kind of loss shows: `StatelessSpec`, `StatelessSpecError`, `StatelessSpecErrorProp`, `StatelessSpecDiv`,
  `StatelessInit` and `BagsOverride` have no search at all, and the options still stop them.

### What the compiler said about the lost rows

| Compiler | `--compact 64` | `--spill` | `--auto-ram` | `--checkpoint` | pause, recover |
| --- | --- | --- | --- | --- | --- |
| declined: identity_sensitive | 42 | 0 | 46 | 46 | 46 |
| unsettled | 40 | 0 | 40 | 40 | 40 |
| declined: unsupported_feature | 31 | 10 | 43 | 32 | 32 |
| declined: unsupported_effect | 5 | 9 | 52 | 43 | 32 |
| trapped: mixed_kinds | 12 | 2 | 14 | 12 | 12 |
| trapped: unsupported | 11 | 3 | 15 | 12 | 12 |
| limit or encoding | 10 | 0 | 14 | 13 | 13 |
| trapped: recursion_depth or set_order | 6 | 0 | 7 | 7 | 7 |
| anything else | 7 | 6 | 13 | 6 | 6 |

`measure/lost.tsv` names every row.

### TLC and v0.4.0 against the interpreter's answer

TLC ran on the 244 distinct lost specs. 217 agree with the interpreter on exit, generated, distinct and depth. 16 use
`\cdot`, which TLC cannot run; `DeepRecursion` overflows Java's stack; `IntOverflow` is the documented integer policy; 9 have
no plain answer on the base yet. Trace contents were not compared with TLC.

Four rows (`CdotAFailEnabled`, `MapCmpErrInSeq`, `MapStopUnionStop`, `SubsetBaseCheck`) have v0.4.0's exit 75 but no trace state
where v0.4.0 printed one. The plain check differs from v0.4.0 in the same way with no option, on every engine, so the
options do not cause it.

### Memory

Peak RSS of `measure/Grow.tla` with a limit on growth, from a throwaway build (`measure/room-prototype.patch`):

| Limit on growth | 1 worker, 17,640 states | 1 worker, 585,640 states | 4 workers, 585,640 states |
| --- | --- | --- | --- |
| none | answers, 21 MiB | answers, 95 MiB | answers, 97 MiB |
| 4 MiB | stops, 21 MiB | stops, 21 MiB | stops, 22 MiB |
| 16 MiB | answers, 21 MiB | stops at 30 MiB | stops at 30 MiB |
| 32 MiB | answers, 21 MiB | stops at 46 MiB | stops at 38 MiB |
| 64 MiB | answers, 21 MiB | stops at 74 MiB | stops at 74 MiB |
| 128 MiB | answers, 21 MiB | answers, 95 MiB | answers, 98 MiB |

- The process holds 15 to 19 MiB before the search. Growth never passed the limit in these runs.
- **Setting today's limit alone would not work.** The interpreter charges its whole 256 MiB stack to the limit before it
  starts, so at 128 MiB and below every check stopped with "no room for the interpreter's 256 MiB stack". The stack
  is reserved, not resident. The table above is with the stack counted only as it is touched.
- Of the lost rows with a plain answer, the interpreter's peak is at most 74 MiB for all but two specs: `SparseOverflow`
  (79, and it answers inside a 64 MiB limit) and `WideFan` (341: 20,001 states of 1,024 entries each). `WideFan` stops at
  64, 128 and 256 MiB and answers at 384.
- v0.4.0 did not hold such limits either: `WideFan` took 311 MiB under `--compact 4096`, and `CompactFullNoInv` 757 MiB
  under `--compact 4096 --spill` with a 64 MiB budget.

### Saving an interpreted search

- Of the 200 lost pause-and-recover rows, 46 really pause and resume. The others end before the pause.
- I looked at all states kept at the start of each level in the 211 specs lost under `--checkpoint`. **None held a value that
  cannot be written out** (a function or filter tied to one machine, or a value TLC has yet to normalize).
- v0.4.0 publishes a paused run's prints with the pause. The resumed run prints what startup prints, then only what
  is new.
- `AliasCfgValued` compiles, and is lost under pause and recover for another reason: the base refuses to checkpoint a
  spec that inspects seen states, and v0.4.0 did not. The interpreter keeps whole states, so part 4 can answer it.
- v0.4.0 saved specs that use `TLCSet` and then refused to recover them (9 specs).
- v0.4.0 refused `--cpu-backend interp` with each of these options except `--slots`, on all 48 specs I sampled.

## 1. The rule and its types

One owner: `src/dispatch/plan.rs`. On `simplify/local-reasoning` the decision already sits in one function,
`needs_compiled(&Asked)`, which the probe rule (`Unprobed`) also reads. I change that function rather than add one.

```rust
/// What the interpreter may hold in a compiled search's place
pub(crate) struct Room {
    states: Option<Bound<StateLimit>>,  // --slots, --compact
    level: Option<Bound<NonZeroU64>>,   // --frontier
    bytes: Option<Bound<u64>>,          // --compact, --spill, --auto-ram
}
/// A limit and the option that set it, for the stop and the report
struct Bound<T> { most: T, set_by: StorageOption }
/// Counted over the search, one level, or one expanded state
enum StateLimit { Search(NonZeroU64), Level(NonZeroU64), Expansion(NonZeroU64) }

/// Proof that the interpreter may search, and within what. Made only in `plan.rs`
pub(crate) struct MayInterpret { room: Room }
```

- **`MayInterpret`** stays the only way to start the interpreter. Its limits are read from the `Room`. The separate
  `Options::slots` and `tier0::search_limits()` go, so there is one source.
- **`NeedsCompiled`** loses `Storage` and `GraphSpill`. It keeps one variant per refusal that remains: `Checkpoint` until
  part 5 is in and then `Unsavable(reason)`, `CompactLiveness`, and `Asked` for a forced interpreter.
- **`Policy`** does not change. `Policy::decide` already handles every way a compiled attempt ends, so traps and limits
  are covered by the same value.
- **The cold probe stays off** under a storage option. Otherwise it could win the race and the option would rarely
  take effect. `Unprobed::Barred` becomes `Unprobed::Storage(option)`.
- Specs with no search (the `Stateless` group) go to the startup machine whatever the storage option. Today
  `interpreter_route` asks `self.interpreter.is_ok()`, which is the wrong question for them.

Refusals that stay, all decided in `Plan::load`: `--compact` under a `VIEW`; compact storage with liveness once the
compiler gives no answer; `--checkpoint` with liveness; `--cpu-backend interp` with any of these options
except `--slots`. Where the compiler does answer `--compact` with liveness today (139 specs), that answer stays.

`--spill` without `--compact` on a safety check was refused by v0.4.0 (228 of the 287), but the base's compiler
accepts it. The interpreter follows the base here, or the same option would depend on the engine.

## 2. How the limit is counted

| Option | States | Bytes of growth |
| --- | --- | --- |
| `--compact B` | as many as `B` buckets hold (64 buckets: 512). Stops with `compact_set_full` | the larger of 64·B and the floor |
| `--compact B --spill` | no bound, since the full table spills | the larger of the budget and the floor |
| `--spill`, `--spill-ram R` | no bound | the larger of R and the floor; half of available memory with no R |
| `--auto-ram R` | no bound | the larger of R and the floor |
| `--slots N` | N, as today. Per level with `--compact`, per expanded state with `--spill` too. Stops with `table_full` | the plain check's limit |
| `--frontier N` | N per level. Stops with `frontier_full` | the plain check's limit |

- **Growth** is the resident memory the process adds from the moment the interpreter takes over. All workers share
  one starting point. Today each makes its own, so each could use the limit again.
- **The gate** is the existing one in `crates/tlc-value/src/memory.rs`. It reads what the process really holds and stops
  an eighth early. The stack counts as it is touched.
- **The floor is 64 MiB.** Tests and users pass `--spill-ram 0` and `--compact 64`, and every engine takes 20 to 37 MiB
  before it keeps a state. The floor is documented, and the report shows the limit that applied.
- **`--slots` sets no byte limit.** v0.4.0's interpreter already counted only states, so a byte limit could take an
  answer away. The report shows the peak instead.
- **macOS and Windows:** `held()` returns nothing there, so a byte limit would be silent. I add it for both
  (`task_info`, `GetProcessMemoryInfo`). If a reading fails, the check stops with a typed reason instead of running
  without a limit. I can compile those two here at best, not run them.
- **A stop** is exit 1 with the limit, the option that set it and what to raise. It carries no counts, trace or
  verdict. Only the prints made before a full table stay, as `AGENTS.md` allows.

What this costs: the interpreter needs about 135 bytes a state where a compact table needs 8. A large search that
v0.4.0 finished with `--compact` can stop here if the compiler declines it. The stop says so.

## 3. The report

`--json` gets one typed object, present only when a storage option was given:

```json
"storage": {
  "asked": ["--compact"],
  "engine": "interp",
  "table": "whole_states",
  "limits": [{ "option": "--compact", "counts": "states", "most": 512 },
             { "option": "--compact", "counts": "bytes", "most": 67108864 }],
  "peak_growth": 5242880,
  "files": false
}
```

- A compiled answer fills the same object from the index it already reports (`compact`, `spill` and so on), so a reader
  checks one field for both engines.
- The text report and `notes` say it once, for example: "The interpreter answered and kept whole states. --spill wrote
  no file; memory was limited to 64 MiB."
- For a spec with no search the table is `none`, and the note says the option had nothing to store.

## 4. Checkpoints

**When the interpreter must save:** whenever it answers in the compiled search's place under `--checkpoint`. That is
the 211 specs above, of which 46 get far enough in the test to pause.

**How:**
- `Session` in `crates/host/src/checkpoint.rs` keeps the directory, lock, manifest, atomic rename, interval and pause on a
  signal. Its data part becomes one of two kinds: a model's words, or an interpreter's bytes.
- It saves at the top of the level loop (`expand_levels`), where no successor is half done and workers are idle.
- A compiled search that refuses a checkpoint for the spec, as with seen states, hands over like any other decline.
- Saved: strings in the order they were interned, each kept state with its parent, action and level, `VIEW` or
  `SYMMETRY` keys, the next level, totals, registers and the random stream. The worker wire format already writes the
  values. With the registers saved, the 9 specs v0.4.0 could not recover resume too.
- The identity names the engine, the text of every module and the cfg, the options that change the search, the
  integer policy and a format version. Anything else is refused on `--recover`.

**What cannot be saved:** a state holding a value tied to one machine, or a constant TLC may still normalize. No
corpus spec has one. This is the question "can a worker take this over", which the interpreter already answers,
so that owner decides it. If it shows at a save, the check stops and names the reason; it never goes on unsaved.

**Which engine resumes:** the one the manifest names. If a compiled search traps after it saved, the interpreter
starts at Init and its first save replaces the compiled one in a single rename. If a *recovered* compiled search
traps, the interpreter also starts at Init: `recovered_from` is then null and a note says the saved states were not used.

**Specs with no search:** v0.4.0 answered with `saves: 0`. I answer too, and a note says there was no search to save.

## 5. Order of work

1. `Room` in `MayInterpret`, the interpreter's limits read from it, and `--compact`, `--spill`, `--auto-ram`, `--frontier`.
2. The `storage` object, the schema, `docs/cli.md`, `docs/architecture.md` and the changelog.
3. Specs with no search.
4. `held()` on macOS and Windows.
5. Checkpoints.

Each part has tests on each option for exit code, counts, trace and prints, plus one for a limit that is too small
and a neighbor just inside it. The six v0.4.0 tests this task owns come back with parts 1 and 5.

**Other branches.** `cloud/cli-losses` already removes `GraphSpill` and lets a temporal check under `--spill` fall back, with
no byte limit. I keep its behavior and put the limit on it. It also lists `--compact` and `--frontier` on specs that read
`TLCGet("level")` as a loss for the owner; part 1 answers those. `simplify/local-reasoning` rewrote the function part 1 changes,
so part 1 should start from it or expect a conflict in `src/dispatch/plan.rs`. `cloud/one-owner` adds
`Plan::search_storage` for `--slots`, which I leave alone.

## Questions for the owner

Each has my recommendation and what I do without an answer.

1. **Is a 64 MiB floor right?** Recommended: yes. `WideFan` then stays lost under `--compact 4096`, with and without
   `--spill`, and under `--auto-ram 256M`, until the compiler takes it back. A 384 MiB floor would answer the first two
   but lets `--spill-ram 64M` use six times what was asked. Without an answer: 64 MiB, and `WideFan` is reported as
   an open loss, not an accepted one.
2. **May the interpreter answer `--compact` for specs that print or write registers?** v0.4.0 refused these because its
   compact search checked states out of TLC's order. The interpreter keeps TLC's order. Recommended: answer.
   Without an answer: keep the refusal, as the brief says.
3. **May it answer `--compact` with liveness?** Recommended: keep the refusal, as the brief says. Same without an answer.
4. **When a recovered compiled search cannot go on, start again from Init or stop?** Recommended: start again, with the
   note above. Same without an answer.
5. **Are the memory limits first and checkpoints second?** Recommended: yes. They are independent, and the first
   part is smaller and brings back more kinds of option.
