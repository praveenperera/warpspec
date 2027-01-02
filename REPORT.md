READY: 53abcfd48afe0e59c731ae0757fdaa0e51ca54b6
Mode: 1 "permissionMode":"auto"

# One owner for four rules

## Ready to merge

**Closes:** all three parts. Graph storage, warm starts, the `VIEW` with `SYMMETRY` rule and the place of spilled files each have one owner. `NextWitness` is settled. Lost answers this branch makes: none.

**Merge now:** the tip above. No product change is half done.

**Ran on this tip or on the same product code:** see Checks. Every failure seen is a test that needs the missing `corpus/examples` files.

**Missing:** READY and not DONE, because the brief asks for every suite the branch reaches and 65 root suites, most of `check.rs` and 46 audit modules did not finish here. The root session asked to stop, so they are listed under Left open and need a run elsewhere. No known wrong answer, and no answer lost by this branch. One speed row is open: `--auto-ram 64K`.

## Setup

Clone, fetch and push work. Rust 1.100.1. TLC built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, CommunityModules 202612012002, both with the workflow's checksums. The v0.4.0 binary has its published checksum. 60 GB free at the start. `cargo check --locked -p warpspec --tests` cold: 39 s in the first session.

## What changed

| Commit | What |
|---|---|
| `efcd6f98`, `66a1cfd8`, `e68873ba` | Graph storage settled once, every warm-start field named, one rule for active symmetry (given) |
| `b3c5b0d2` | Undoes `Document where GPU checks keep their states`. The five documents equal those before it |
| `6e95057b` | One owner for every spill directory: `Storage::place` and `spill_dir` in `crates/host/src/storage.rs` |
| `7dc12467` | `docs/cli.md` has a section on spill files; `docs/architecture.md`, the store README and the `--no-cache` help agree with it |
| `ad32c36d` | A host test asked for a spill directory that is a file. `resolve` now refuses that at once, so the test settles its storage without that step. Its assertion is the same |
| `1628be56` | The warm-start test tries every option `check --help` lists, and fails on an option nobody placed |
| `a49138cb` | Two more identity symmetries in the `VIEW` audit, so six fixtures |
| `c0834ace`, `07047d24` | 180 storage combinations as one test, and a changelog line that was wrong. With the default budgets a run may or may not write files, depending on free memory, so those rows check only the place |
| `4859301f` | `docs/cli.md` says what a search that fits leaves alone |
| `53abcfd4` | A closure in `xtask/src/sentinel.rs` gets its type. Without it `xtask` tests do not compile on Rust 1.100.1. The fault was there before; other branches carry the same fix |

## 1. `NextWitness` on forced `jit`: a regained answer, no fault

TLC gives exit 0, 3 generated, 2 distinct, depth 2. So do v0.4.0, the base `7e32ce302` and this branch on `interp`, `jit` and `auto`, and `jit` with `--compact` and with `--spill`. `ENABLED [A]_v` is true when `A` has a witness, whatever `v` does, so the answer is also right mathematically. "Exit 1 expected" was the older text of the test; the base's `6458c4d7` already demands TLC's answer, and the merge `569cb827` brought that in. `NextNoWitness`: TLC, base and branch exit 255; v0.4.0 exits 75 on `jit`.

## 2. Spilled files

One rule: `--spill DIR`, else `v1/spill` in the cache directory (`--cache-dir`, `WARPSPEC_CACHE_DIR`, `XDG_CACHE_HOME`, `~/.cache`), for the index, the states, the trace log and the temporal graph.

| 512,000 states | v0.4.0 | base | now |
|---|---|---|---|
| `--auto-ram 64K --cache-dir C` | `C/v1/spill` | `$TMPDIR` | `C/v1/spill` |
| `--auto-ram 64K --no-cache` | `~/.cache/warpspec/v1/spill` | not measured | the same as v0.4.0 |
| `--auto-ram 64K --no-cache --cache-dir C` | `C/v1/spill` | not measured | `C/v1/spill` |
| an invariant fails, exit 12 | `C/v1/spill` | not measured | `C/v1/spill` |
| graph, `WARPSPEC_LIVE_SPILL_RAM=0 --cache-dir C` | `C/v1/spill` | `~/.cache/warpspec/spill` | `C/v1/spill` |

Peak resident memory and best wall time of three runs, release builds, `jit`, 4 threads, every row 1,516,801 generated, 512,000 distinct, depth 238 on both:

| Run | v0.4.0 | now |
|---|---|---|
| `--auto-ram 64K`, timed again on an idle machine, best of five | 119 MiB, 0.61 s | 33 MiB, 1.21 s |
| `--auto-ram 8M`, the same | 119 MiB, 0.36 s | 32 MiB, 0.08 s |
| default | 119 MiB, 0.33 s | 33 MiB, 0.04 s |
| graph, `WARPSPEC_LIVE_SPILL_RAM=0` | 119 MiB, 16.55 s | 82 MiB, 0.67 s |
| graph, `WARPSPEC_LIVE_SPILL_RAM=16M` | 119 MiB, 1.30 s | 86 MiB, 0.62 s |
| graph, `--spill D --spill-ram 16M` | 119 MiB, 1.21 s | 74 MiB, 0.72 s |
| graph, default | 119 MiB, 1.14 s | 89 MiB, 0.59 s |
| graph, `--auto-ram 16M` | 119 MiB, 0.88 s | 75 MiB, 0.70 s |

Decisions:
- `--no-cache` uses the same place as without it, as v0.4.0 does. Only the empty `v1/spill` stays.
- A link or a file at `v1` or `v1/spill` sends files to the system's temporary directory, as in v0.4.0 for `v1/spill`. For a bad `v1`, v0.4.0 stopped; answering there is no loss.
- A cache directory that cannot be made stops the run only if it must spill. There is no silent fall back to the temporary directory, which may be memory.
- A directory is made when the first page leaves memory, so a check that fits needs no writable cache. A user's `--spill` directory that cannot be made still stops the run at its start.
- After SIGKILL an empty `warpspec-spill-*` directory can stay in `v1/spill`. v0.4.0's `cache clean` removed it. `cloud/cli-reports` decided that `cache` shows `v1/spill` as `other` and keeps it, because nothing in it proves who wrote it, so I left that alone. It holds no bytes.

## 3. The first three commits

**Graph storage.** 126 combinations: six tables (growing, `--no-dense-bitmap`, `--fp128`, `--slots`, `--compact`, both) with no memory option, `--spill`, `--spill-ram` and `--auto-ram`, `WARPSPEC_LIVE_SPILL_RAM` unset and 0, and a pass, a violation and no property. TLC's exit code, counts and depth in all of them, files only in the one right directory, none left. Where v0.4.0 answered it agrees, lasso included. It refused all 24 temporal combinations with `--compact`, the 16 with `--spill` on a safety check without `--compact`, and 2 with `--fp128 --auto-ram 8K`.

**Warm starts.** `a_warm_cache_answers_every_option_as_a_cold_run_does` compares the exit code, the report and every written file of a cold run and two warm ones for 42 option sets on `jit`. An option added to `Features` does not compile (tried), and one in `--help` that no command tries fails the test.

**`VIEW` with `SYMMETRY`.** One spec, 21 configurations with TLC (`-workers 1 -fp 0`), on `interp`, `jit` and `auto`:

| Reduction | TLC | now | v0.4.0 |
|---|---|---|---|
| `VIEW` | 26/6/3, three properties | the same | the same |
| `SYMMETRY` of two values | 26/6/4 | the same | the same |
| `VIEW`, `Permutations({a})` | 7/3/3 | the same | the same |
| `VIEW`, the identity of two values | 26/6/3 | the same | the same |
| `VIEW`, two identities | 26/6/3 | the same | `jit` refused |
| `VIEW`, moving `SYMMETRY`, temporal | 14/3/3 | stops with exit 1, as `AGENTS.md` demands | stopped |
| the same, `[][A]_v` and initial-state properties, or safety | 14/3/3, 11/3/3 for a violation | the same | `jit` refused |
| `VIEW`, `SYMMETRY {}` | crash, exit 255 | stops with exit 1, as the base does | answered |

## New tests fail without the fix

- Temporary directory put back: both `tests/live_spill.rs` tests fail.
- Directory made at once again: the storage matrix fails on its first case.
- New field in `Features`: two compile errors, in `warm.rs` and `plan.rs`.
- `SYMMETRY` counted as active when it only names the identity: `a_verdict_is_refused_where_an_active_check_is_not_compiled` (`crates/gen/tests/pipeline_analysis.rs`) fails.

## Checks

| Check | Result |
|---|---|
| fmt (workspace, `xtask`), `check-arch`, `check-internal-ids` on the tip | pass |
| clippy `-D warnings`: workspace, host, `xtask`. Run before the last two commits, which change one line of documentation and one type in `xtask/src/sentinel.rs`; `xtask` again after that | pass |
| host `--lib` with `dynamic,lean` | 251 of 251 |
| host `stops`, `fp128`, `checkpoint`, `model_abi`, `chaos`, `perf_worker_liveness`, `auto`, `spill` | 27, 5, 11, 11, 8, 1, 7, 5, all pass. `auto` and `spill` with optimization level 1, as the release build of the host needs 8 to 12 GB |
| `store`, `abi` | 44 and 102, all pass |
| `live_spill`, `code_cache`, `fp128`, `dfid`, `alias`, `backend_contract` | 7, 19, 17, 41, 15, 19, all pass |
| `action_plan_parity`, `applied_actions`, `applied_values`, `baseline_wide_quant_lowering` | 3, 4, 5, 7, all pass |
| `tests/check.rs`, the five spill and signal tests | 5 of 5 |
| `gen`, all targets | 549 pass, 4 ignored by their own mark |
| `interp`, all targets | 631 pass, 8 fail for the missing corpus (named below) |
| `bag_bounds_parity`, `bitwise_jit`, `cache_doctor`, `cache_eviction`, `claim_decode_and_view_replay`, `cli_surface` | 12, 9, 3, 16, 17, 44, all pass |
| `codegen_budget`, `cold_selection`, `compiled_admission`, `compiled_stop`, `compiler_growth`, `composite_lazy_eq_parity`, `conform` | 4, 5, 28, 1, 2, 8, 44, all pass |
| `device_capabilities`, `device_capacity_mock`, `device_emission`, `device_result`, `device_walks`, `cuda_package`, `dispatch_faults` | 9, 7, 4, 29, 19, 1, 4, all pass |
| `cuda_matrix` | 27 ignored, no GPU |
| `cross_product`, stopped by me | 12 pass, among them all the JIT and cold default cells of packed, interned and nullable values that ran; `packed_on_rustc` and later ones did not finish |
| `check.rs` | 32 more run one by one, all pass; 36 different ones of 227 in all |
| audit, whole modules | `skipped_liveness` 1, `symmetry_liveness` 7, `symmetry_storage` 7, `property_setup` 3, `fixed_table` 7, `full_table` 3, `table_growth_order` 3, `dense_bitmap` 3, `check_order` 4, `init_check_order` 16, `check_order_table` 26, `tier0_race` 3, all pass |
| audit `view_liveness` | 13 of 15 pass, 2 need the corpus |
| audit `liveness_atoms` | 28 pass, then my time limit of one hour; the `NextWitness` test passes alone |
| audit `liveness_after_stop` | 2 pass, 4 not reached |

These need `corpus/examples`, the `tlaplus/Examples` repository, which this session may not read. Each fails at once with "No such file or directory", so they say nothing about this branch:

- `crates/interp/tests/community.rs`: `trace_n_and_vector_clocks_use_the_log_read_at_startup`
- `crates/interp/tests/parity.rs`: `lazy_subset_and_funset_membership_and_filtered_iteration`, `mc_inner_serial_matches_tlc_counts_and_verdict`, `parallel_bfs_matches_single_worker_deterministically`
- `crates/interp/tests/scoped_corpus.rs`: both `least_circular_substring_*` and both `paxos_*` tests
- `tests/corpus_gap.rs`: 8 tests
- audit `view_liveness`: `liveness_under_a_view_with_a_constraint_checks_on_tier_0` and `unbounded_sequences_under_a_view_require_concrete_closure`. Run these two first: they reach the `VIEW` rule

An earlier round ran beside a release build of `crates/host`. About thirty tests stopped for lack of memory. That round is void and was started again.

## Left open

| Case | TLC | v0.4.0 | now |
|---|---|---|---|
| `VIEW` with `SYMMETRY {}`, `(x = 0) ~> (x = 2)` and `[]<>(x = 0)` | crash, exit 255 | exit 0, 26/6/3 | stops with exit 1 |
| the same, `<>[](x = 0)` | crash, exit 255 | exit 13, 26/6/3 | stops with exit 1 |
| `VIEW` with a `SYMMETRY` that moves values, temporal property | 14/3/3 | stops | stops with exit 1, as `AGENTS.md` demands |
| `auto --no-cache` on a small spec while almost no memory was free | not asked | not asked | stopped once: "the search held 0 MiB more resident memory than it started with". With free memory it answers as TLC does |

- `SYMMETRY {}`: v0.4.0 gave the mathematically right answer, and the base `7e32ce302` refuses it on purpose (`crates/interp/src/check/symmetry.rs`, test in `crates/interp/tests/review.rs`). This branch did not cause it or change it. It is a lost answer that only the owner can accept.
- The low-memory stop is not one of this brief's rules. I saw it once and did not look for the cause.
- **Slower than v0.4.0:** `--auto-ram 64K` on 512,000 states takes 1.21 s against 0.61 s, with 33 MiB against 119 MiB and the same answer. v0.4.0 never went below 119 MiB, so it probably wrote far less to disk; I did not measure that. The base was not timed, so I cannot say whether this branch or the base caused it. With `--auto-ram 8M` and in every other row the branch is faster.

**Checks that did not run.** Each test with the `rustc` backend compiles several programs, one to three minutes each here.

- `tests/check.rs`: 191 of 227 tests, and all of `tests/tlc.rs`.
- Rest of `cross_product`.
- Root suites: `dispatch_soundness`, `display_matrix`, `duplicate_init`, `effect_grants`, `emission_order`, `eval_errors`, `everystate_cli_parity`, `finalize_fixtures`, `fixture_startup`, `forced_backends`, `function_domain_error_parity`, `fv_parallel_interp_liveness`, `fv_speculation_adoption`, `gen_outputs`, `generate_mode`, `gpu_report`, `handles`, `init_constraint`, `instance`, `integer_policy`, `invariant_startup`, `lazy_product_read_ahead`, `metal_matrix`, `metal_package`, `metamorphic`, `native_package`, `nested_temporal`, `parallel_cdot_count_parity`, `parallel_search`, `parity_modes_and_determinism`, `pcal`, `perf_interp_scaling`, `perf_packed_queues_cli`, `perf_temp_set_masks_cli`, `pre_freeze_soundness`, `print_order`, `progress`, `protocol_models`, `pruned_init`, `pruned_sim_and_rep_join`, `rereadable_inputs`, `runner_wire`, `rustc_package`, `sany`, `schema`, `seq_errors`, `shape_union_soundness`, `single_binary`, `sparse_limits`, `symmetry`, `symmetry_generated`, `syntax_pcal_lowering`, `tier0`, `tier0_io`, `tier0_liveness`, `tlc_ints`, `tool_frames`, `trap_reasons`, the unit tests of `src`, `upgrade`, `v050_boundary_parity`, `varying_maps`, `view_identity`, `warm_traced_cache`, `widen`.
- Audit modules: `evaluation_order`, 15 tests of `liveness_atoms`, 4 of `liveness_after_stop`, `allocation`, `continue_invariants`, `dfid`, `effect_order`, `emitted_stop`, `exit_codes`, `first_failure`, `first_stop`, `gen_error_class`, `generator_record`, `init_effects`, `intern_order`, `interp_recursion_ops`, `invariant_order`, `invariant_replay`, `lasso_recovery`, `lazy_filter_errors`, `let_effects`, `possible_dump`, `print_order`, `pruned_invariant`, `record_order`, `replay_raise`, `runtime_effects`, `same_level`, `sim_effects`, `sim_order`, `sim_stats`, `speculative`, `startup_checks`, `startup_effects`, `startup_errors`, `stop_counts`, `stop_totals`, `tier0_values`, `tlc_seed`, `tlcget_keys`, `tlcget_modes`, `tool_answers`, `trace_rebuild`, `value_order`, `view_symmetry_cmp`, `widths`.
- `xtask` tests (they compile), and clippy for the workspace again after the last two commits.
- Anything on a GPU.

## For the merge

- `results/release-inventory.json` needs a refresh: new tests in `tests/live_spill.rs`, `crates/host/src/storage.rs` and `crates/host/src/search/tests.rs`.
- `origin/cloud/data` has no `one-owner.tsv`. `lost-tests.tsv` lists `the_cache_spill_dir_and_auto_ram_reach_every_auto_sized_table_and_the_cpu_liveness_pass`; the two new `tests/live_spill.rs` tests and `every_store_has_the_graph_s_directory_for_every_request` protect that now.
- `cloud/cli-losses` and `cloud/graph-recording-b` change `Storage` in the same file from an older form. Keep `live_ram` and `cache` of this branch and take their `graph: Option<GraphDetail>`.
