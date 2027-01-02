READY: 42175417012dc0573afecedc22ef15cf8e89bd3b
Mode: 2 "permissionMode":"auto"

# A storage option must not take away an answer

## READY

| Part | State | What it closes |
| --- | --- | --- |
| 1. Limits for the interpreter under `--compact`, `--spill`, `--auto-ram`, `--slots`, `--frontier` | **READY: `421754170`** | Every model the compiler does not finish answers under each option as it does without one, within that option's limit. `WideFan` is the one open loss, below |
| 2. The typed `storage` report object, its schema, `docs/cli.md`, `docs/architecture.md`, changelog | **READY: `421754170`** | The report names the limit, the peak, and that whole states were kept |
| 3. Specs with no search | **READY: `421754170`** | `StatelessSpec`, `StatelessSpecError`, `StatelessSpecErrorProp`, `StatelessSpecDiv`, `StatelessInit`, `BagsOverride` |
| 4. `held()` on macOS and Windows | **Written, not proven**: `421754170` | It was never compiled or run here. Its test allocates a known amount and reads it back, and passes on Linux. CI in the integration branch has to run it on macOS and Windows |
| 5. Checkpoints | **Open** | It saves and resumes, but its checks are not finished. See "Part 5" |

## Open losses against v0.4.0

- **`WideFan`, for the compiler to take back.** It stops under `--spill`, `--auto-ram 256M` and `--compact` with `--spill`.
  The interpreter needs 256 to 384 MiB for it. It answers under `--compact 4096`. This is open, not accepted.
- These lose their answer with no option too, so they are not this task's: `MapClashCmpKeys`, `MapClashCmpModel`,
  `MapClashCmpBool`, `MapClashExceptKey`, `MapTupleModelConst`, `MapTupleModelTuple`, `RuntimeTupleModelKey`, `RecCacheGuard`,
  `RecRunaway`, `ViewMixedAtoms`, `ViewMixedAtomsRecurring`, `ViewPass`.
- `CompactFullNoInv` under `--frontier 65536` stops, and v0.4.0 answered. v0.4.0 ignored `--frontier` on the CPU. The limit
  is now real and documented, and a larger value answers. **The owner has to confirm this one.**
- `LiveSlots` under `--compact 4096` is past the table's true size. v0.4.0 stopped too.

## Decisions

1. The 64 MiB floor is only for options that state bytes: `--spill`, `--spill-ram`, `--auto-ram`, and `--compact` with
   `--spill`. `--compact B` alone counts states and has the plain check's byte limit.
2. `--compact` answers specs that print or write registers. Prints and registers were compared with TLC, with one worker
   and with four.
3. `--compact` with liveness refuses where the compiler gives no answer, and keeps the compiler's answers.
4. All workers share one starting point for memory growth. A test has four workers that cannot each use the limit.
5. **`--slots` bounds no temporal check's graph**, which is v0.4.0's rule and was decided after the merge. `SnapshotFold --slots 3`
   answers again (1763 generated, 860 distinct, depth 9, as TLC).
6. The cold probe stays off under a storage option. Measured below: no cost.

## Comparison with TLC and v0.4.0

287 models the compiler does not finish, one worker, each option:

| Option | Gained over v0.4.0 | Lost against v0.4.0, beyond the plain check's losses |
| --- | --- | --- |
| `--compact 64` | 70 | none |
| `--compact 4096` | 75 | none |
| `--compact 4096 --spill` | 75 | `WideFan` |
| `--spill` | 237 | `WideFan` |
| `--auto-ram 256M` | 31 | `WideFan` |
| `--slots` | 13 | none |
| `--frontier 65536` | 13 | `CompactFullNoInv` |

- **TLC ran on all 287.** Exit, generated, distinct and every violation's trace agree, except in three models that differ
  the same way with no option: `DeepRecursion` (Java's stack overflows), `IntOverflow` (the documented integer policy) and
  `MapSortShapesMixed` (TLC exits 75 with an unexpected exception, both our versions pass with 6 and 4). The last one is not
  recorded in `docs/tlc-compatibility.md`, and someone has to classify it.
- **Four workers** under `--compact`, `--spill` and `--slots`: no difference from one worker on the 287.
- **A random 110 of the 860 models the compiler finishes**, seven modes: the options change no answer, except for the kept
  refusal of `--compact` under `VIEW`. The other 750 were not run on this build.

## What the switched-off probe costs small specs

20 models the compiler finishes and 7 it does not, 5 alternating runs against v0.4.0 with the same option, a cold cache
each time, on an idle machine. Medians over the models where both give the same answer:

| Option | v0.4.0 | This build | Slowest ratio |
| --- | --- | --- | --- |
| `--compact 65536` | 183 ms | 27 ms | 0.77 |
| `--auto-ram 1G` | 189 ms | 27 ms | 0.75 |
| `--slots 65536` (probe stays on) | 22 ms | 18 ms | 1.47 |

- No model is slower where the probe is off.
- Under `--slots`, `SubsetNested` went from 21 to 31 ms and `SeqInfer` from 41 to 56 ms. The interpreter answers both in both
  versions, so the probe rule is not the reason. I did not look further.
- v0.4.0 refuses `--spill` without `--compact` for a safety check, so only 3 of 20 models compare there. None is slower.

## The six v0.4.0 tests

| Test | State |
| --- | --- |
| `compact_and_spill_print_init_invariants_once` | back |
| `init_only_prints_run_compact_and_spill_in_init_order` | back |
| `init_prints_run_compact_and_spill_and_a_refusal_prints_nothing` | back |
| `read_only_tlcget_runs_under_compact_and_spill_on_one_worker` | back |
| `a_union_keeps_a_lazy_operand_until_its_fingerprint` | back as two tests, `…_in_init` and `…_in_membership`, over the same modes |
| `a_table_short_of_room_keeps_tlcs_print_order` | needs part 5 for its `--checkpoint` rows. Today `each_successor_prints_in_order_or_compilation_stops_before_init` holds its other rows |

## Checks at `421754170`

| Check | Result |
| --- | --- |
| `cargo fmt --all -- --check` | passes |
| clippy `-D warnings`, workspace with all targets | passes |
| clippy `-D warnings`, `xtask` | passes |
| `cargo xtask check-arch` | passes |
| `cargo xtask check-internal-ids` | passes |
| `scripts/ci_tests.py validate` | passes |
| `warpspec` unit tests | 209 pass |
| `soundness_audit storage_options full_table init_order` | 51 pass |
| `schema`, `tier0_liveness`, `live_spill` | 28, 7 and 7 pass |
| `check` | 223 pass, 5 fail (below) |
| `warpspec-interp`, lib and 28 integration suites | all pass but 8 tests, which read the absent corpus (below) |

Run on an earlier commit of these parts and not repeated after the `--slots` change:

- `warpspec-host --lib` 234 pass, `warpspec-tlc-value` passes, `cli_surface` 45, `tool_frames` 72, `conform` 47, and
  `cross_product` 18 with its rustc rows left out.
- The `soundness_audit` modules that use dumps: 245 pass, 2 need the corpus.
- About 30 more root suites, all passing.

Failures that are not this task's:

- They fail the same on the merge commit: `a_model_value_key_on_an_initial_tuple_is_tlcs_error`,
  `independent_evaluations_do_not_share_normalization`, `random_walks_check_several_temporal_properties`,
  `startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`,
  `value_order::excessive_format_precision_is_a_refusal`,
  `made_strings::traces_preserve_order_for_members_and_field_names`.
- They read `corpus/`, which this machine does not have: `dump_dot_and_coverage_match_tlc`,
  `interned_corpus_models_check_without_a_rust_toolchain`, two `view_liveness` tests, four in the interpreter's `scoped_corpus`,
  three in its `parity`, and `trace_n_and_vector_clocks_use_the_log_read_at_startup`.

Not run: every `_on_rustc` test and rustc row (`WARPSPEC_TEST_RUSTC=1`), the unfiltered `soundness_audit`, the corpus, macOS,
Windows and any GPU, `kept-answers check`, and clippy for `fetch-corpus`.

`results/release-inventory.json` was not edited. It names none of these tests, so parts 1 to 4 need nothing there.

## Part 5: checkpoints (open)

The interpreter saves between two levels and goes on from there. On the 287 models, paused at each of the first four
levels with one worker and resumed with four, 350 interpreter and 58 JIT resumes gave the plain run's answer.
Two models repeat their startup prints in the resumed run, as v0.4.0 did.

Left to do: run its new tests, rebase it onto the commit above, and run every check on it. It is not in the commit above.

## Changed on this machine

Local git config `user.name` and `user.email`, set to the branch's author. Only worktrees and files I made were removed.
