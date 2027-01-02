WORKING
Mode: 1 "permissionMode":"auto"

A new session continues here. `cloud/storage-options` is still at its starting commit
`7e32ce302792ae7a87953215552dada455f66dd8`, with no product code. Next: the short measurements that are left, then
`DESIGN.md`. Everything below is the handover it starts from.


# A storage option must not take away an answer: handover

Written for a reader with no memory of the first session. Times are UTC, 2027-01-02.

## Where it stands
- The task has two steps. Step 1 is a design with measurements and **no product code**: push `DESIGN.md`
  next to this file, then stop for an answer. Step 2 is the code, only after that answer.
- **Step 1 is not finished. `DESIGN.md` does not exist yet.** The measurements for it are done except
  those under "Not measured". The design decisions are in "Design so far"; they are proposals that nobody
  has answered.
- `cloud/storage-options` is at `7e32ce302792ae7a87953215552dada455f66dd8`, its starting commit. There is
  no work in progress on it: the checkout was clean, so there was nothing to commit.
- `cloud/storage-options-report` holds this report, and the scripts and data in `measure/`.
- Nothing was still running at the handover. A build of a throwaway prototype was stopped before it
  finished (see "Not measured").

## Messages after the brief
One, the handover request. An automated sender using the owner's account sent it. Full text:

> [SCHEDULED TASK - AUTOMATED FIRING OF A CONFIGURED PROMPT]
> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

No answer to the design has been given, because the design has not been pushed.

## The brief, condensed
- `--compact`, `--spill`, a fixed `--slots`, `--checkpoint` and `--recover` need a compiled search. Where
  the compiler declines, the plain check falls back to the interpreter, but with these options it stops.
  v0.4.0 answered. TLC decides what is right; v0.4.0 decides what must still be answered.
- `DESIGN.md` must cover:
  - measurements first: the same specs under each of the five options and `warpspec tlc`'s forms, against
    v0.4.0 and TLC, with the stops grouped by option and by the compiler's reason;
  - letting the interpreter answer inside the same limit for the options that only limit memory
    (`--compact`, `--spill`, `--slots`), and stopping with no part of an answer when it would pass the limit;
  - how the limit is counted. A run never silently uses much more memory than the option asks for;
  - a report that says which engine and which kind of table answered. An option that had no effect must
    not look as if it had;
  - what an interpreted search needs to save and resume, and which specs need it. "Never accept the
    option and save nothing";
  - refusals v0.4.0 also had stay, such as `--compact` under a `VIEW` and compact storage with liveness;
  - one owner for the rule, in the types of `src/dispatch/plan.rs`, and what becomes of `NeedsCompiled`
    and `MayInterpret`.
- Step 2 needs tests that assert exit code, counts and trace on each option, and for a limit that is too
  small. Each new test must be shown failing without the fix.
- Limits on the work:
  - push only to `cloud/storage-options` and `cloud/storage-options-report`; never force-push, open a pull
    request, start workflow runs, or touch other branches, issues or releases;
  - commits are small, with a subject of at most 50 characters and the author and committer of
    `git log -1`, with no AI credit, trailers or planning labels;
  - do not edit `results/release-inventory.json`, only say what it needs;
  - never turn an expected answer into an expected stop, delete a test or weaken an assertion; only the
    owner approves a loss, by name;
  - never run the unfiltered `soundness_audit`, or two cargo commands in one checkout;
  - push at least every 30 minutes.
- Each test in `origin/cloud/data:storage-options.tsv` is this task's: bring its assertion back or name
  the current test that would fail.

## Measurements
All with `--cpu --threads 1`. "Base" is a release build without LTO of `7e32ce302`; "v0.4.0" is the release
binary. The corpus is the 1147 models of `specs/regress` and `tests/specs` whose module shares a name that
could be found; 16 configurations had none and were skipped. An "answer" is a pass, violation, deadlock
or evaluation error, not a stop.

On base, a forced JIT stops on 287 of the 1147 (`measure/decl.tsv`): 166 declined, 47 unsettled, 40 trapped,
20 unsupported, 8 limit, 6 encoding. The other 860 are in `measure/rest.tsv`.

### The 287 specs the compiler does not finish
| Option | Base answers | v0.4.0 answers | Lost | Lost, base answers the plain check | Of those, plain answer has v0.4.0's exit, counts, depth, violation and trace length under the option |
| --- | --- | --- | --- | --- | --- |
| none | 265 | 268 | 11 | – | – |
| `--compact 64` | 0 | 164 | 164 | 158 | 152 |
| `--compact 4096` | 0 | 169 | 169 | 163 | 157 |
| `--compact 4096 --spill` (64M) | 0 | 171 | 171 | 165 | 159 |
| `--spill` (64M) | 0 | 30 | 30 | 27 | 15 |
| `--auto-ram 256M` | 0 | 244 | 244 | 235 | 216 |
| `--checkpoint`, run to the end | 0 | 211 | 211 | 205 | 199 |
| `--checkpoint`, pause at depth 2, `--recover` | 0 | 200 | 200 | 194 | 188 |
| `--slots 1048576` | 265 | 263 | 11 | 0 | – |
| `--frontier 65536` | 0 | 0 | 0 | – | – |

- So the interpreter's existing answer would bring back nearly every lost row, with the same result as v0.4.0.
- `--slots` alone already falls back. Its 11 losses are the plain check's: `MapClashExceptKey`,
  `MapTupleModelConst`, `RecRunaway`, `ViewMixedAtoms`, `MapClashCmpModel`, `RuntimeTupleModelKey`,
  `MapClashCmpKeys`, `ViewPass`, `MapTupleModelTuple`, `RecCacheGuard`, `ViewMixedAtomsRecurring`. They
  belong to other sessions.
- v0.4.0 refused `--frontier` with `--cpu` as a usage error, so it gives no comparison.

### Lost rows by what the compiler said
| Compiler | `--compact 64` | `--spill` | `--auto-ram` | `--checkpoint` | pause and recover |
| --- | --- | --- | --- | --- | --- |
| declined, identity_sensitive | 42 | 0 | 46 | 46 | 46 |
| unsettled | 40 | 0 | 40 | 40 | 40 |
| declined, unsupported_feature | 31 | 10 | 43 | 32 | 32 |
| declined, unsupported_effect | 5 | 9 | 52 | 43 | 32 |
| trapped, mixed_kinds | 12 | 2 | 14 | 12 | 12 |
| trapped, unsupported | 11 | 3 | 15 | 12 | 12 |
| limit, resource_limit | 5 | 0 | 8 | 8 | 8 |
| encoding | 5 | 0 | 6 | 5 | 5 |
| trapped, recursion_depth | 4 | 0 | 4 | 4 | 4 |
| trapped, set_order | 2 | 0 | 3 | 3 | 3 |
| declined, action_split | 2 | 1 | 3 | 2 | 2 |
| declined, startup_admission | 2 | 0 | 2 | 2 | 2 |
| unsupported | 0 | 5 | 5 | 0 | 0 |
| trapped unsupported_builtin, trapped capacity, declined unbounded_recursion | 1 each | 0 | 1 each | 1, 0, 1 | 1, 0, 1 |

The rule must therefore cover traps, unsettled runs, encodings and limits as well as declines.
`measure/lost.tsv` names every lost row, its option and its reason.

### Rows whose plain answer is not v0.4.0's (`--compact 64`, 12 rows)
- No plain answer on base: `MapClashExceptKey`, `MapClashCmpModel`, `MapClashCmpKeys`, `RuntimeTupleModelKey`,
  `RecRunaway`, `RecCacheGuard`.
- `IntOverflow`: the documented 64-bit integer policy.
- `ChooseOrderMixed`: TLC agrees with base's pass; v0.4.0 was wrong.
- `CdotAFailEnabled`, `MapCmpErrInSeq`, `SubsetBaseCheck`, `MapStopUnionStop`: same exit 75, but v0.4.0
  printed one trace state and base prints none. Not looked into further.

### TLC against the interpreter's plain answer
244 distinct specs are lost under at least one option. TLC was run on them:
- 217 agree on exit, generated, distinct and depth. Trace contents were not compared with TLC.
- 18 differ: 16 use `\cdot`, which TLC cannot run; `DeepRecursion` is a Java stack overflow; `IntOverflow`
  is the integer policy.
- 9 have no plain answer on base: the six above, `ViewMixedAtoms`, `ViewMixedAtomsRecurring`, `ViewPass`.

### `warpspec tlc` on the 287
Its only storage forms are `-checkpoint MIN` (0 means none), `-metadir` and `-recover DIR`.
`-fpbits`, `-fpmem` and `-gzip` are ignored with a warning.

| Form | Base answers | v0.4.0 answers | Lost | Lost, base's plain `tlc` form equals v0.4.0 |
| --- | --- | --- | --- | --- |
| plain | 264 | 267 | 12 | – |
| `-checkpoint 1` | 1 | 207 | 206 | 194 |
| `-checkpoint 1`, pause requested at depth 2 | 0, and 9 paused (exit 3) | 154, and 56 paused | 154 | 142 |
| `-recover` | 1 | 42 | 41 | 41 |

### v0.4.0's checkpoints
Of the 200 lost pause rows, 46 really paused and resumed (`measure/pl.tsv`); the others ended before depth 2.
Over all 287, 59 runs paused: 42 resumed to exit 0, 4 to exit 12, and 13 stopped at `--recover` with exit 1.

### v0.4.0's own refusals among the 287
- `--compact`: `TLCSet` registers (24), `Print`/`PrintT` on one worker (22), `VIEW` (22), liveness without
  `--skip-liveness` (21), and encoding overflows.
- `--spill` without `--compact` on a safety run (228).
- `--checkpoint` with liveness (33), and `--recover` with `TLCSet` registers (9).

### The other 860 specs
| Option | Base answers | v0.4.0 answers | Lost | Lost, base answers the plain check | Gained |
| --- | --- | --- | --- | --- | --- |
| none | 832 | 825 | 10 | – | 17 |
| `--compact 4096` | 777 | 618 | 17 | 7 | 176 |
| `--compact 4096 --spill` | 784 | 624 | 17 | 7 | 177 |
| `--slots 1048576` | 833 | 825 | 9 | 0 | 17 |
| pause and recover | 706 | 609 | 18 | 8 | 115 |

- Wherever base answers both with and without an option, the results are equal: compact 777 of 777,
  compact with spill 784 of 784, slots 832 of 832, pause and recover 706 of 706.
- **A second source of losses:** specs with no next-state action or no initial predicate never reach a compiled
  search, so the options stop them: `StatelessSpec`, `StatelessSpecError`, `StatelessSpecErrorProp`,
  `StatelessSpecDiv`, `StatelessInit`, `BagsOverride`. They need no state storage at all.
- `AliasCfgValued` is lost under pause and recover only, and its stop was not read. `RuntimeFcnTrace` passed the
  10 s limit of the sweep on base under compact and pause; whether it only needs more time is unknown.
- **Base already answers `--compact` with liveness** where the compiler succeeds: for 139 of the 176 gained rows
  v0.4.0 said "--compact needs --skip-liveness". The brief lists this as a refusal that may stay. The design
  must not take the compiled answer away; only the interpreter's side is open.
- Base still refuses `--compact` under a `VIEW` (40 rows that answer plainly) and a checkpoint with temporal
  PROPERTIES (117 rows that answer plainly).

### Memory
`measure/Grow.tla`, peak RSS:
- Interpreter: 21, 38 and 95 MiB for 17,640, 148,840 and 585,640 states, about 135 bytes a state over a fixed
  cost of about 20 MiB.
- Compiled: 20 to 48 MiB, with a fixed cost of about 19 to 37 MiB even for `--compact 65536` or `--spill-ram 1M`.
  So no engine can meet a limit of a few MiB for the whole process.
- `--compact 65536` stops with `compact_set_full` at 585,640 states; its capacity is 524,288.

### Not measured
- How far peak RSS passes a limit when the interpreter's gate stops it. `measure/room-prototype.patch` sets
  the limit from `PROTO_RAM` (bytes). Its build was stopped for the handover, so it has never run. Try 32, 64
  and 128 MiB with `G120.cfg`. Never commit the patch to the product branch.
- v0.4.0 with `--cpu-backend interp` and a storage option together: answered or refused is unknown.
- Which of the 46 pause rows could be saved by an interpreter. One hint: of the 194 lost pause rows that base
  answers plainly, the interpreter accepts 4 threads on 162 and falls back to one on 32, 20 of which print.
  Its parallel rule (`can_parallelize`) asks nearly the same question as "can this state be written out".
- Anything on macOS, Windows or a GPU.

## What the code does not show at a glance
- `Policy::decide` in `src/dispatch/policy.rs` is the one place that says whether the interpreter takes over,
  for traps, unsettled runs, encodings and limits as well as declines. `MayInterpret(())` cannot be made
  outside `plan.rs`, except by `walks()`.
- The interpreter's memory `Gate` (`crates/tlc-value/src/memory.rs`) reads `/proc/self/statm`, stops at 7/8 of a
  limit and gives `Stop::Memory` with no part of an answer. It looks after each 1 MiB of admitted growth,
  every 1024 kept states and before a table grows. **`held()` is `None` on macOS and Windows, so there is no
  such bound there.** Each parallel worker makes its own gate with its own starting point.
- `tier0::search_limits()` gives the fallback 3/4 of available memory, whatever the options say.
- The interpreter already honours `--slots` as a count of states, with `Stop::TableFull`.
- A compact table of `B` buckets holds exactly `Geo::new(B).per * B` states: 64 buckets hold 512.
- With `--compact`, `--slots N` is per level, and per expanded state with `--spill` too.
- `--spill` without `--spill-ram` takes half of available memory.
- The cold interpreter probe is on only when the interpreter may answer and there is no storage option.
- Checkpoints (`crates/host/src/checkpoint.rs`): `Session` owns the lock, manifest, atomic rename, interval and
  pause on a signal (exit 3). Its data are `u64` words tied to the compiled model. `TLAGPU_PAUSE_AT_DEPTH` is
  the test hook.
- The interpreter searches level by level, so a safe saving point exists at the top of its loop. Its worker
  wire format (`crates/interp/src/par/wire.rs`) already writes every value except `LazyFun` and `Lazy::Filter`
  handles and strings interned after startup.

## Design so far (proposals, not answered)
1. **The compiled search runs first; the interpreter only takes over.** The cold probe stays off under a storage
   option, so the requested storage is really used whenever the compiler can.
2. **The permission carries its limit.** `MayInterpret` holds the room it may use: a count of states, per-level
   and per-row bounds, and a byte limit with the option that set it. The interpreter takes its limits from
   that value, so no caller can start it without them. `NeedsCompiled::Storage` and `GraphSpill` go.
   `Checkpoint` stays until an interpreted search can save and resume; then `NeedsCompiled` goes, or stays only
   for a search whose state cannot be saved. Refusals are decided in `Plan::load`.
3. **How limits are counted.**
   - `--compact B`: stop with `compact_set_full` once more distinct states are kept than `B` buckets hold. This is
     exact and refuses nothing v0.4.0's table could hold. Process growth is also bounded, by the larger of
     64·B bytes and a documented floor. 64 MiB is proposed, because every engine has a fixed cost of 20 to
     37 MiB.
   - `--slots N`: stays a count, per level with `--compact`, and per row with `--spill` too.
   - `--frontier N`: per level, `frontier_full`.
   - `--spill-ram`, `--auto-ram` and the default half of memory: the interpreter writes no file, and answers
     while its growth stays under the larger of the budget and the floor. Otherwise it stops with no answer.
   - Workers share one starting point. Implement `held()` on macOS and Windows, or refuse the fallback there,
     because without it the limit would be silent.
4. **The report** gets a typed field: the engine, the kind of table (whole states), the option that set the limit,
   the limit and the peak. A note says, for example, that `--spill` wrote no file.
5. **Checkpoints: save and resume in the interpreter**, as a separate group of commits after the memory rule.
   Reuse `Session`'s directory protocol with bytes in place of model words, and an identity that names the
   engine, the spec and configuration text, the options, the integer policy and a format version. Save at a
   level boundary: states, parents, actions, levels, keys under VIEW or SYMMETRY, the next level, totals,
   atoms interned since startup, and random state. One typed predicate says what cannot be saved (lazy
   handles, registers as in v0.4.0, liveness) and refuses before the search. `--recover` uses the engine the
   manifest names. A compiled checkpoint whose search then traps stops with a clear message.
6. **Specs with no search to store** (the `Stateless*` group): answer them, and say that the option had nothing to
   do. New from the last sweep, so check that a checkpoint is never claimed to be saved.

Questions to put to the owner in `DESIGN.md`:
- Is a 64 MiB floor acceptable?
- v0.4.0 refused `--compact` with `TLCSet` registers and with printing on one worker. May the interpreter answer
  those? Recommended: yes, since it follows TLC's order.
- With `--compact` and liveness where the compiler declines: refuse as v0.4.0 did, or let the interpreter answer
  inside the limit?
- Is the order memory limits first, checkpoints second acceptable?
- Is stopping right when a compiled checkpoint cannot go on?

## The six tests this task owns
All six are marked "covered in part" in the list. None has been brought back yet. All use `--compact` or `--spill`
on specs with Init prints, level reads or lazy unions that now decline, so the fallback should answer them.
File lines are v0.4.0's.

| Test | Was in |
| --- | --- |
| `a_table_short_of_room_keeps_tlcs_print_order` | `effect_order.rs:229-328` |
| `a_union_keeps_a_lazy_operand_until_its_fingerprint` | `lazy_fingerprint.rs:493-611` |
| `compact_and_spill_print_init_invariants_once` | `print_order.rs:846-898` |
| `init_only_prints_run_compact_and_spill_in_init_order` | `init_order.rs:119-177` |
| `init_prints_run_compact_and_spill_and_a_refusal_prints_nothing` | `effect_order.rs:154-227` |
| `read_only_tlcget_runs_under_compact_and_spill_on_one_worker` | `print_order.rs:768-844` |

## Overlap with other branches
- `cloud/cli-losses` (reported done at `5e7762be3`) already removes `NeedsCompiled::GraphSpill` and lets a temporal
  check under `--spill` alone fall back, with a `GraphInMemory` note but **no memory limit**. Take its change
  in and put the budget on it. Its list of losses for the owner names `--compact`, `--compact --spill` and
  `--frontier` on specs that read `TLCGet("level")`, which this task's rule would answer.
- `ci/one-search-path`, `cloud/cranelift-only`, `cloud/close-seams` and `cloud/one-owner` also edit `src/dispatch/**`.
  When last read, none changed the `NeedsCompiled` and `MayInterpret` rule. Fetch them again before step 2.
- `feat/compiled-effects` has compiled counterparts for some of the six tests.

## Checks
| Check | Result |
| --- | --- |
| `cargo check --locked -p warpspec --tests` | passes, 52 s from an empty target |
| Release build of base without LTO | passes, 2m44s |
| TLC from tlaplus `faafd1753` (Ant 1.10.15, Java 21), CommunityModules | built, checksums match |
| v0.4.0 binary | runs, SHA-256 matches |
| Sweeps above | complete |

Not run, because no product code changed: `cargo fmt`, clippy for the workspace and `xtask`, every test suite,
filtered `soundness_audit` modules, `cargo xtask check-arch`, `cargo xtask check-internal-ids`. All are due before
step 2 is reported done.

`results/release-inventory.json` was not edited or examined for what it needs. Say that in step 2.

## Files in `measure/`
- `results.tsv.gz`: every sweep row (15,201) with exit, result, counts, depth, trace length, engine and peak RSS.
  The set `declined` is the 287 and `rest` is the 860. Mode `jit` is the forced JIT, and `pause` is pause and recover.
- `lost.tsv`, `decl.tsv`, `rest.tsv`, `pl.tsv`: the lists named above.
- `sweep.py`, `tlc.py`, `tlcform.py`, `next.sh` make the raw data. `load.py`, `a1.py` to `a8.py` and `thr.py` read it. They
  expect `S` (a scratch folder with `bin/base`, `v040/warpspec`, `m/`, `tmp/`) and the checkout at
  `/home/user/warpspec`. The raw JSON lines and the TLC and `warpspec tlc` rows are not saved here; only the
  tables above keep those.
- `rss.py`, `Grow.tla`, `G*.cfg`: the memory measurement. `room-prototype.patch`: see "Not measured".

## Remaining steps, in order
1. Set up again: the local git author from `git log -1`, both worktrees, the base build, the v0.4.0 binary and TLC.
2. Do the short measurements under "Not measured": the gate's overshoot, v0.4.0's interpreter with storage
   options, and the 46 pause rows.
3. Read the stops of `AliasCfgValued` and `RuntimeFcnTrace`, and the four rows that differ only in trace length.
4. Write `DESIGN.md` from "Measurements" and "Design so far", with the questions. Push it, set this report's first
   line to `BLOCKED: waiting for the answer to DESIGN.md`, and stop.
5. After the answer: fetch the other branches, then implement the memory rule with its tests, the report field,
   the documentation (`docs/cli.md`, `docs/schema/check-v1.json`) and the changelog.
6. Implement checkpoints for the interpreter, if the answer agrees.
7. Bring back the six tests, run every check in "Checks", run the sweeps again and report.
