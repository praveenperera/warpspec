WORKING
Mode: 1 "permissionMode":"auto"

# A storage option must not take away an answer

- **The design is approved and step 2 has started.** The owner's changes are in the list below.
- **The three ordered branches are merged** into `cloud/storage-options`: `simplify/local-reasoning` (`d152f26d5`),
  `cloud/one-owner` (`53abcfd48`) and `cloud/cli-losses` (`bd59ad712`). The merge builds; its tests are running.
- **Nothing is READY yet.** Every loss listed in `DESIGN.md` is still open.

## What the owner decided

1. The floor of 64 MiB is only for options that state bytes: `--spill`, `--spill-ram`, `--auto-ram`, and `--compact`
   with `--spill`. `--compact B` alone counts states, and has the plain check's byte limit.
2. `WideFan` under `--spill` and `--auto-ram 256M` is an **open loss**. The compiler has to take it back.
3. `--compact` answers specs that print or write registers.
4. `--compact` with liveness refuses where the compiler gives no answer, and keeps the answers the compiler gives.
5. A recovered search starts again from Init only where the reason belongs to the spec. Where it is room, it stops and
   the checkpoint stays.
6. Memory limits come first, checkpoints second. The release needs both.

## What this session did

- Measured how well the interpreter's memory gate keeps a small limit. It does, but only once its 256 MiB stack is
  no longer charged in full before the start. With today's code, a limit of 128 MiB or less stops every check.
- Found that one lost spec, `WideFan`, does not fit the proposed 64 MiB floor. It needs between 256 and 384 MiB.
- Checked the kept states of the 211 specs lost under `--checkpoint`: none holds a value that cannot be saved.
- Established that v0.4.0 refused a forced interpreter with each of these options except `--slots` (48 specs).
- Read the stops left open. `AliasCfgValued` is refused because it inspects seen states. `RuntimeFcnTrace` is an ordinary
  decline that takes the compiler 9.8 s, so it belongs to the same rule.
- The four rows with one trace state fewer than v0.4.0 differ the same way with no option. They are not this task's.

## Open problem found on the way

`--slots 3` on `specs/regress/SnapshotFold` (a temporal check with 860 states): v0.4.0 answers with exit 0, the base stops with
`table_full`. The sweeps used 1,048,576 slots and could not see it. I have not traced it. `cloud/one-owner` changes
which searches `--slots` bounds and may already settle it; check there first.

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
| `cargo check --locked -p warpspec --tests` (first session) | passes, 52 s from an empty target |
| Release build of the base plus the throwaway patch, without LTO | passes, 3m33s |
| v0.4.0 binary | runs; SHA-256 `ef6fe733…` matches the release |
| TLC source `faafd1753`, Ant 1.10.15, CommunityModules | downloaded, checksums match; the jar is not rebuilt on this machine yet |
| Sweeps over 1147 models (first session) | complete; not repeated here |

Not run, because there is no product code: `cargo fmt`, clippy for the workspace and `xtask`, every test suite, filtered
`soundness_audit` modules, `cargo xtask check-arch`, `cargo xtask check-internal-ids`. All are due in step 2.
`results/release-inventory.json` was not edited, and what it needs is not known yet.

## Files in `measure/`

- `results.tsv.gz`: every sweep row (15,201). `lost.tsv`, `decl.tsv`, `rest.tsv` and `pl.tsv` name the rows in `DESIGN.md`'s tables.
- `sweep.py`, `tlc.py`, `tlcform.py`, `next.sh`, `load.py`, `a1.py` to `a8.py`, `thr.py`, `rss.py`: the first session's scripts.
- `gate.py` (memory limits), `save.py` (what a save would hold), `v4interp.py` (v0.4.0's forced interpreter), `fit.py` (which lost
  rows fit a limit), `pausepar.py` (which pause rows take 4 workers): this session's.
- `room-prototype.patch`: the throwaway build both probes use. Never commit it to the product branch.

## Next steps

1. After the answer, follow "Order of work" in `DESIGN.md`. Read the other branches again first.
2. Build TLC's jar into `tools/` and confirm each new expectation with `cargo xtask tlc probe`.
3. Bring back the six tests, run every check, run the sweeps again and report.
