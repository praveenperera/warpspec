WORKING
Mode: 1 "permissionMode":"auto"

This session continues from 6e95057b. Setup repeated in a new VM: clone, fetch, push, Rust 1.100.1, TLC `faafd1753` and the v0.4.0 binary all work, 60 GB free. Everything below the line is the handover text and is replaced part by part.

---

# One owner for four rules: handover

Written for a session that remembers nothing. Work is on `cloud/one-owner`, this file alone on `cloud/one-owner-report`. Nothing is running. The branch head builds (`cargo build -p warpspec`, and the test binaries `check` and `live_spill`).

## Where each part stands

| Part of the brief | State |
|---|---|
| Undo `Document where GPU checks keep their states` | Done, `b3c5b0d2`. The five documents equal those before that commit. |
| 1. `NextWitness` fails on forced `jit` | Settled, no code change. A regained answer, and the test demands it. The audit test itself has not been run. |
| 2. Where spilled files go | Code and tests written, `6e95057b` (subject starts with WIP). Documents, changelog, wider tests and the memory comparison are missing. |
| 3. Prove the first three commits | Not started, apart from what part 2 re-tested of graph storage. |
| Final gates | None run. |

Commits on the branch over the base `7e32ce302`: `efcd6f98` (graph storage), `66a1cfd8` (warm start fields), `e68873ba` (active symmetry), `2cca48c5` (GPU documents, reverted), the merge `569cb827`, then mine: `b3c5b0d2`, `6e95057b`.

## Part 1: result

Spec `SquareWitness` (in `tests/soundness_audit/liveness_atoms.rs`), TLC `faafd1753`, run by hand with `--threads 1`:

| Config | TLC | v0.4.0 | base `7e32ce302` | head `569cb827` + revert |
|---|---|---|---|---|
| `NextWitness` | exit 0, 3 generated, 2 distinct, depth 2 | the same on interp, jit, auto | the same on interp, jit, auto, and jit with `--compact 128`, and with `--spill --spill-ram 0` | the same as base |
| `NextNoWitness` | exit 255, `\div` by 0, 1 generated, 1 distinct | interp 255; jit and auto 75 (wrong exit code) | 255 on all of those | 255 on all of those |

Decision: this is a regained answer, not a wrong pass. `ENABLED [A]_v` is true when `A` has a witness, whatever `v` does, so it is also right mathematically. The expectation "exit 1" was the older text of the test. `6458c4d7` ("Hold ENABLED [A]_v to TLC on every backend") replaced it and is in the base; the earlier session's commits were made before it (`6458c4d7` is not an ancestor of `efcd6f98`), and the merge `569cb827` brought it in. The test at the head already demands exit 0, `ok` and 2 distinct / 3 generated on `jit`, `rustc` and a cold `auto`, in all three storage modes.
Still to do: run `cargo test --test soundness_audit liveness_atoms` at the final head.

## Part 2: what was wrong and what is written

Reproduced with a spec of 512,000 states and `--auto-ram 64K --cache-dir C`:

| Run | v0.4.0 | before the fix | now |
|---|---|---|---|
| `--auto-ram 64K --cache-dir C` | `C/v1/spill` | `$TMPDIR` | `C/v1/spill` |
| `--auto-ram 64K --no-cache` | `~/.cache/warpspec/v1/spill` | not measured | `~/.cache/warpspec/v1/spill` |
| `--auto-ram 64K --no-cache --cache-dir C` | `C/v1/spill` | not measured | `C/v1/spill` |
| same, an invariant fails (exit 12) | `C/v1/spill` | not measured | `C/v1/spill` |
| `--compact 4096 --spill D --spill-ram 64K --cache-dir C` | `D` | not measured | `D` |
| small model, default budget | nothing made | a directory in `$TMPDIR` in the one run seen | nothing made |
| graph, `WARPSPEC_LIVE_SPILL_RAM=0 --cache-dir C` | `C/v1/spill` | `$HOME/.cache/warpspec/spill` | `C/v1/spill` (by the new test) |

Exit codes agreed between v0.4.0 and now in every row. No directory was left behind in the rows whose leftovers were printed. The row "`--auto-ram 64K`, default cache" ran beside the first row in one shared folder by a fault of my script, so its place was not seen cleanly for "now"; the new test covers it. Counts were not compared in this table.

What `6e95057b` does:
- `crates/host/src/storage.rs`: new `spill_dir(cache)` is the one rule for a run with no `--spill`. `Storage::place` picks one directory for the index, the states, the lineage log and the temporal graph: `--spill DIR`, else `spill_dir`. New field `Storage.cache`, passed to the rustc child as `--cache-dir` by `configure` and read by `from_args`. `default_spill_root` in `liveness.rs` is gone; the standalone drivers (`bfs.rs` `--auto-spill-dir`, `LiveSpill::standalone`) call `spill_dir(None)`.
- `crates/store/src/spill/pages.rs`: a `Pages` array makes its directory when its first page leaves memory, not when it is created.
- `src/request.rs` `Storage.cache_dir` (the flag), `src/dispatch/plan.rs` one line (`crate::cache::root(..).ok()`), `src/dispatch/warm.rs` one field marked as changing no answer, `src/tlc.rs` one field.
- `Storage::resolve` creates a user's `--spill` directory at once, so a bad one still stops the run at the start as in v0.4.0.

Decisions and reasons:
- `--no-cache` uses the same place as without it, because v0.4.0 does, even with `--cache-dir`. Only the empty `v1/spill` directory stays; the test checks nothing else is kept.
- A link or a file at `v1` or `v1/spill` sends files to the system's temporary directory. v0.4.0 does this for `v1/spill` (seen with a regular file); for a bad `v1` it stops with a usage error, so answering there is no loss.
- A cache directory that cannot be made stops the run only if it must spill. v0.4.0 stopped such a compiled check at its start. I chose no silent fall back to the temporary directory, since that may be memory.
- Creating directories late was necessary: otherwise every check, however small, would need a writable cache.
- The error text of a failed directory in `SpillDir::new` is now `no spill directory in DIR: ...`, as the directory need not come from `--spill`.

Changed tests, and what protects what moved:
- `tests/live_spill.rs`: new `files_go_to_the_cache_where_no_spill_directory_is_named` (flag, `WARPSPEC_CACHE_DIR`, `XDG_CACHE_HOME`, `HOME`, with and without `--no-cache`; a pass, a violation, an evaluation error and a temporal graph; `TMPDIR` is a regular file). Its exit codes 0, 12, 76 and the count 8065/4096/127 come from TLC.
- `a_compact_search_spills_its_graph_where_the_user_says`: it used to block `<WARPSPEC_CACHE_DIR>/spill` and expect a stop without `--spill`, which relied on `--cache-dir` being ignored. Now that run must pass and spill in the cache. On `jit` a private cache proves each run's place. On `rustc` the place is no longer proved end to end, because a private cache would recompile the runner's dependencies; `storage::tests::every_store_has_the_graph_s_directory_for_every_request` and `generated_child_round_trips_every_storage_option` protect it. Branch `cloud/cranelift-only` removes that backend.
- `tests/check.rs`: `symmetry_copies_of_visited_states_pass_unchecked_after_a_spill` and `a_spilling_check_in_process_killed_by_a_signal_leaves_no_spill_directory` now cover the cache directory (the signals alternate between `--spill` and the cache).
- Host unit tests: `each_store_makes_its_files_where_the_run_s_go`, `files_go_to_the_cache_unless_something_else_stands_there`, `a_spill_directory_that_cannot_be_made_ends_the_run_at_once`.

## Checks so far

| Check | Result |
|---|---|
| `cargo check --locked -p warpspec --tests`, cold | passes, 39 s (before my changes) |
| `tests/live_spill.rs`, all 6 tests | pass, 42 s |
| host `--lib` filter `storage:: each_store liveness::store` | 10 of 11 passed. `generated_child_round_trips_every_storage_option` failed because my edit skipped the checkpoint check there; I restored the call to `Storage::child` and have not run it again |
| `tests/check.rs` | builds, none of it run since the change |
| New tests fail without the fix | not shown. Only the old behavior by hand, in the table above |

Not run: fmt check, clippy (workspace and `xtask`), full `--lib` and integration tests of `warpspec-host` and `warpspec-store`, any root suite but `live_spill`, any `soundness_audit` module, `check-arch`, `check-internal-ids`.

## Remaining steps, in order

1. Run the host `--lib` tests, `warpspec-store`'s tests, and in `tests/check.rs`: `symmetry_copies a_small_memory a_view_run_spills in_process_killed checkpointing_spill_killed`.
2. Show each new test failing without the fix (put the temporary directory back in `Storage::place`, and the eager directory back in `Pages::new`).
3. Correct the documents, then add a follow-up commit (no force-push, so the WIP subject stays):
   - `docs/cli.md` line 149 ("Automatic liveness spill ignores `--cache-dir`", the `spill/` subdirectory), line 323 (`--auto-ram` "use the system temporary directory"), line 341 (say where files go under `--no-cache`).
   - `docs/architecture.md` line 75 ("Must hold"), line 1139 ("under `spill/`"), the table at 1296-1300 (`--auto-ram N` row) and line 1302 ("Graph files in the cache ignore `--cache-dir`").
   - `crates/store/README.md` if its storage lines need it, and a `CHANGELOG.md` line by line 83.
   - The comment on `--no-cache` in `src/request.rs` says it builds "without reading or writing the cache".
4. Compare peak memory with v0.4.0 for `--auto-ram 64K` on about 500,000 states, and for the temporal graph. Not measured yet; the brief forbids silently using more.
5. Part 3, graph storage: every combination of storage options (table, `--slots`, `--spill`, `--spill-ram`, `--auto-ram`, `WARPSPEC_LIVE_SPILL_RAM`), with files seen under `DIR`.
6. Part 3, warm starts: cold and warm runs agree for every option (`src/dispatch/warm.rs`, `tests/code_cache.rs`). `--cache-dir` is now also a storage field there.
7. Part 3, `VIEW` with `SYMMETRY`: TLC on at least four fixtures, then `interp`, `jit` and `auto` (`tests/soundness_audit/view_liveness.rs`).
8. Run every suite the whole branch reaches, in parts of at most 20 minutes, pushing this report after each, and `soundness_audit` by module only.
9. Final gates from the brief, then the DONE line.

## Learned, not visible in the code

- v0.4.0's `cache clean` also knew `v1/spill`; today's `src/cache/eviction.rs` has no such area. After SIGKILL an empty `warpspec-spill-*` directory can stay (the files are unlinked when made, so no space is held). Not handled; worth a decision or a line to the cache session (`cloud/cli-reports`).
- `crates/host/src/simulate.rs` still calls `LiveSpill::standalone(None)`. From reading, only the standalone host driver reaches it, not `warpspec check`.
- Tests that share `target/cli-test-cache` run at once, so counting entries in its `v1/spill` is a race. Use a private `--cache-dir`.
- A directory is seen reliably after the run by checking that `v1/spill` now exists, not by polling.
- `origin/cloud/data` has no `one-owner.tsv`: no listed lost tests for this session. `storage-options.tsv` (print order under `--compact` and `--spill`) belongs to `cloud/storage-options`.
- At the time of reading, `cloud/storage-options` had no commits of its own, `cloud/cranelift-only` changes `src/request.rs`, `src/cache.rs`, `docs/cli.md` and `crates/store/build.rs`, and `cloud/gpu-maps` changes three lines of `docs/cli.md`. I read no other branch's report.
- `results/release-inventory.json` was not touched. New and renamed tests will probably need a refresh there; not checked.

## Setup in this VM

Clone, fetch and push work; about 60 GB was free at the start; Rust 1.100.1 preinstalled. TLC built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, CommunityModules 202612012002, both downloads matching the workflow's checksums, both jars in `tools/`. The v0.4.0 binary matches its published checksum (fetched with `gh api repos/praveenperera/warpspec/releases/assets/ID`). A new VM has to repeat this. A base worktree at `7e32ce302` was built outside the checkout.
Commits use the author of `git log -1` on the branch and no AI credit or session trailers, as the brief says. The session's system settings name another branch (`claude/warpspec-v0.5.0-compat-h1nl67`); the brief's branch names were followed.

The spec used for the spill runs (`CHECK_DEADLOCK FALSE`, `SPECIFICATION Spec`, `INVARIANT Inv`, or `Bad` for the violation; `PROPERTY Done` for the graph, with 79 replaced by 3):

```tla
---- MODULE Big ----
EXTENDS Naturals
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == \/ x < 79 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
        \/ y < 79 /\ y' = y + 1 /\ UNCHANGED <<x, z>>
        \/ z < 79 /\ z' = z + 1 /\ UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y, z>> /\ WF_<<x, y, z>>(Next)
Inv == x + y + z <= 237
Bad == x + y + z < 200
Done == <>(x = 79 /\ y = 79 /\ z = 79)
====
```

## Messages after the brief

One, marked as a scheduled task, in full:

> [SCHEDULED TASK - AUTOMATED FIRING OF A CONFIGURED PROMPT]
> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

The harness also asked that slow commands be made quicker by running independent parts side by side, without skipping checks or overloading the machine.
