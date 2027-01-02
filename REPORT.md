READY: 7ceeb5d8e53400daa854d3432c2194a121d88a61
Mode: 1 "permissionMode":"auto"

## Ready for integration
**What it closes.** On `2eca4f09`, every row of the brief (17 models) gives TLC's exit, counts and depth on `jit`, `interp`, `auto`, `--compact` and `--spill`. The retry with a wider
layout has one owner (`src/dispatch/widen.rs`) and covers breadth-first search, `--continue`, `--dfid`, tier 0, `--fp128`, `--compact` and `--spill`. Its last step keeps a set no
list holds whole in the arena (`2fff2b67`). `--simulate` and `--generate` still need `patches/random-walks.patch`, which their owner applies.

**For whoever merges.**
- New fields: `CompileOptions.wider` and `CompileOptions.max_listed`. New `ArenaOp::Interval` and `ArenaOp::SetSize`. A match on `ArenaOp` needs their arms.
- `src/dispatch/simulate.rs` calls `Widening::search_again` once the patch is in.
- I did not merge the base or any other branch.

**Checks.** The code is that of `0ddc41d7`. The commits after it change tests and the place of one comment.
| Check | Result |
| --- | --- |
| `cargo fmt --all -- --check`, `check-arch`, `check-internal-ids` | pass on the tip |
| clippy `-D warnings`, workspace and host | pass on `e4274b9f` |
| clippy `-D warnings`, `xtask` | fails here with E0282 in `xtask/src/sentinel.rs:518`, a file this branch does not touch. This machine has Rust 1.100.1; the base's CI lint passes with 1.101.0 |
| `warpspec-gen`, 21 suites: `lib` 89, `maps` 20, `pipeline_sparse_core` 12, `pipeline_actions` 6, `pipeline_layout` 16, `pipeline_maps` 11, `pipeline_placement` 11, `pipeline_values` 3, `pipeline_entries` 4, `set_builtins` 2, `finite_domains` 13, `let_provenance` 12, `layout_register_forms` 6, `set_vectors` 12, `hostile_text` 6, `pipeline_init` 21, `pipeline_parity` 53, `pipeline_e2e` 18, `pipeline_analysis` 16, `pipeline_specialize` 46, `context_matrix` 10 | pass. Most ran on binaries built just before `0ddc41d7`. One test each of the last two failed on an old expectation, was changed and passed alone |
| Root: unit tests 200, `widen` 28, `set_room` 6, `set_widths` 7, `slot_widths` 9, `large_values` 14, `wide_functions` 4, `inferred_layouts` 2, `schema` 26 | pass before `0ddc41d7`, not repeated after it |
| Root `tier0` | all 42 passed, in two parts: 27 before `0ddc41d7`, 15 after |
| `soundness_audit`: `same_level` 7, `enabled_overflow` 2 | pass. Two tests of `same_level` were changed (below) and passed alone |
| The 17 rows in five modes | TLC's answers on `2eca4f09`, not repeated on the tip |
| Neighbour specs, 8 directories | `auto`: all equal TLC. `jit`, `--compact` and `--spill` with `jit`: equal but for the rows under "Left open" and `VIEW` with `--compact`, which is refused by design |

### New since the last report
| Commit | What it does |
| --- | --- |
| `2fff2b67` Keep a set that outgrows every list whole | The last step of the retry. 20 specs in `scratch/specs/op` equal TLC; v0.4.0's `jit` answers 4 of them |
| `546ac650` Give the interval trap test an open length | The compiler answers the old spec of this test, which needs a trap. The new one still traps on a cold and on a cached run |
| `0ddc41d7` Bound what the compiler lists by its memory | **A defect I had made.** With lists of up to 4,194,304 members, `ConcatBig` aborted (exit 134) under `ulimit -v`, where the base stopped. The compiler now lists one member for each KiB of the limit, never fewer than 4,096. `tier0` tests it, now on `jit` too |
| `e322886d` Expect one stored entry of a wide function | `WideFan` stores only the entry that varies, 1 word. The 3 KiB states the spill test is for are those of `WideSpan`, still required |
| `740a9374` Expect TLC's violation past a wide sequence | `same_level::an_overflow_no_layout_holds_…` expected a stop where TLC reports `A`. It requires TLC's answer, counts and trace now and is named `an_overflow_beside_a_violation_widens_to_tlcs_or_stops_the_check`. `--no-auto-widen` must still stop |
| `e4274b9f` Hand over a state no layout holds | The test of the hand-over to the interpreter needs a model `jit` refuses: 601 words, past the 512 |
| `55428ca7` Put a comment back on its function | A comment only |
| `7ceeb5d8` Expect TLC's error for a product of no set | Seven cells of `context_matrix` were listed as stops. They give TLC's error now, so the list is shorter. No cell is wrong |

## Left open
I stopped here on the release owner's message. Nothing below is accepted as a loss, and nothing was marked as an expected stop.

### Answers still lost against v0.4.0 on forced `jit`
Exit code, then generated/distinct/depth. TLC, v0.4.0 and this branch were run again today for every row. In each of these rows this branch stops with exit 1.
| Spec | TLC | v0.4.0 `jit` | Why this branch stops |
| --- | --- | --- | --- |
| **`Big5000`**: `Init == x = 1..5000`, `x' = x \ {j}` | 0, 25/8/4 | 0, 25/8/4 | **Of this task's class.** See below |
| `bg5/A3`, `bg5/A4` (`1..40000`) | 0, 25/8/4 | 0, 25/8/4 | same |
| `bg5/A6`, a function of two such sets | 0, 9/4/3 | 0, 9/4/3 | same |
| `bg5/A8`, 3,000 pairs | 0, 25/8/4 | 0, 25/8/4 | same: a state of 1,201 words, past 512 |
| `bg5/A7`, such a set in a record | 0, 25/8/4 | 0, 25/8/4 | "an Init value known only at run time" |
| `bg5/A9`, a set of such sets | 0, 25/8/4 | 0, 25/8/4 | "a set temporary of 5000 members" |
| `iv3/TwoKeyEx`, `EXCEPT` on a function of two bounds, 4,160 keys | 0, 4/4/4 | 0, 4/4/4 | "EXCEPT on a multi-bound lazy function", at the base too |
| `ListedSeqOps` | 0, 3213/1802/13 | 0, 3213/1802/13 | a set's lazy TLC form (identity rules) |
| `ListedSubSeqAlwaysError` | 255, 1/1/1 | 255, 1/1/1 | same |
| `ListedSubSeqEdgeCases` | 0, 44/10/4 | 0, 44/10/4 | same |
| `ListedSubSeqError` | 255, 7/6/3 | 255, 7/6/3 | same |
| `SubsetFilterForms` | 0, 2/1/1 | 0, 2/1/1 | same |
| `RuntimeTupleModelKey` | 75, 2/1/1 | 75, 1/1/1 | "an EXCEPT whose key's kind depends on the function's form"; on `auto` and `interp` too, and at the base |
| `RecDataWalk` | 0, 469/36/3 | 0, 469/36/3 | recursion depth, at the base too |
| `RecTreeSplit` | 0, 38/27/16 | 0, 38/27/16 | same |
| `DeepRecursion` | 0, 2/1/1 | 0, 2/1/1 | same |
| `RecRunaway`, `RecCacheGuard` | 255 (Java stack overflow), 2/2/2 | 76, 2/2/2 | same |
| `IntOverflow` | 76, 129/129/129 | 76, 129/129/129 | default 64-bit integers. With `--tlc-ints` this branch gives 76 |

**`Big5000` and its kind, found today.** A set of more than 4,096 members in `Init` stops at compile time. The compiler cannot count such an interval, guesses room for 16 members,
and the initial state does not fit. The retry is never asked, since no search ran. `auto` gives TLC's answer through the interpreter. The base stopped too ("an interval of 5000 is too
large"). The fix I had planned and **not written**:
- In `src/dispatch/attempt.rs`, `generate`: on `DeclineReason::LayoutLimit`, ask `Widening` once for the layout with `set_whole`, and keep the first reason if that does not compile.
- In `whole_sets` (`crates/gen/src/pipeline/schema.rs`): move a bounded set too where its list is longer than 64 members. That is for `A8`.
- `A7` and `A9` need a look of their own. The error message should also not print the whole set.

**From the first session, not run again today.** Each stops on `jit`. TLC and v0.4.0 agree on all of them:
`((1..3) \ {id}) \cap @` 55/27/5; `x \cap S` with `S` read from the state 142/51/5; `{f} \subseteq {g, <<2>>}` 38/21/7; `FixInSet` 25/20; `QOne` 13/4; `[g EXCEPT ![1] = g[2]]` with
run-time domains 49/20/7. `SnapshotFold` (TLC 1763/860/9) stops on mixed kinds too. v0.4.0's `rustc` also answered a state of more than 512 words, which this branch refuses.

### TLC answers, v0.4.0's `jit` does not either
| Spec | TLC | v0.4.0 `jit` | This branch |
| --- | --- | --- | --- |
| `iv3/Cons` | 0, 76/10/6 | stop | stop: "an Init value known only at run time" |
| `sq/Rng1000` | 0, 4/4/4 | stop | stop: 250,001 nodes, past 250,000 |
| `nr/Sets` | 0, 13/4/3 | stop | stop: 1,650 words |
| `nr/Flip` | 0, 3/2/2 | no answer in 60 s | stop: 541 words |
| `bs/SetPairs` | 0, 25/8/4 | stop | stop: a set's lazy TLC form |
| `ini/Wide4kFn` | 0, 13/13/13 | stop | stop: "a value conversion that needs the runner's arena" |
| `bg5/A5` | 0, 46/15/5 | stop | stop: as `Big5000` |

### Work not done
- `--simulate` and `--generate` do not widen until the owner of `src/dispatch/simulate.rs` applies `patches/random-walks.patch`.
- Forced `jit` takes 1.5 to 8 s (release) to build a set of 100,000 members in an action. The base stopped there; `interp` takes 0.1 s.
- **Compile time and peak memory against the base were never compared.** The brief forbids growth, and I cannot say that there is none. State sizes were last compared on `322a4bd9`.
- Not every new test was shown failing without its fix (step 9 of the old list below). The corpus was not searched for more models hit by the `LockHS` bug.
- `results/release-inventory.json`: not edited, and I have not worked out what it needs.

### Checks that did not run
- Root `check`: 96 of 228 tests passed (93 on `d84e07f8`, 3 on the tip) and 131 never ran. The other one, `a_model_value_key_on_an_initial_tuple_is_tlcs_error`, fails here and in the base's CI.
- Root `bag_bounds_parity`: 6 of 12 passed before my time limit, none failed. Root `dfid`, `metamorphic`, `compiled_admission`, `compiled_stop`, `sparse_limits`, `handles`, `trap_reasons`,
  `varying_maps`, `shape_union_soundness`, `integer_policy`, `view_identity` and `tlc`: not run. `tests/tlc.rs`, near line 7382, expects "interval of 1000001 is too large" and may need a look.
- `soundness_audit`: `interval_set_rep` was stopped after 5 of 90 passed. `bounded_next_disj_guard` shows as failed there because I stopped its process; alone it passes. Not run: `interval_sizes`,
  `tier0_values`, `filtered_init`, `full_table`, `startup_effects`, `evaluation_order`, `multiplicity`, `lazy_union`, `observed_sizes`, `continue_invariants`, `overrides`. The first three
  hold "is too large" expectations that may have to become answers.
- The other `warpspec-gen` suites (`perf_*`, `symmetry`, `pipeline_liveness`, `pipeline_application`, `analysis_models`, `corpus_coverage`, `stack_budget`, `io_replay`, `jit_perf_parity` and
  others), and the suites of `host`, `sema`, `lir`, `cranelift` and `ptx`, which this branch changes.
- `rustc` with sets kept whole. `Ind`, `IndInt` and the ninety-step sequence in all five modes on the tip.
- No GPU, Metal (with 4 tests of v0.4.0's `tests/widen.rs`) or Kani check can run on this machine.

**Failures of the base `7e32ce302` in its own CI**, so not of this branch: `a_model_value_key_on_an_initial_tuple_is_tlcs_error`, `random_walks_check_several_temporal_properties`,
`startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`, `operator_scope::unchanged_enabled_tuple_order_and_indirections_match_tlc`,
`a_view_search_holds_each_set_its_states_repeat_once`.

## Second session: setup
Continues `47dba732`. Clone and push work, `rustc` 1.100.1, TLC built from `faafd1753` with Java 21, CommunityModules jar and the v0.4.0 binary in place,
60 GB free disk, 16 GB RAM, 4 CPUs. `cargo check --locked -p warpspec --tests` from nothing: under 100 s. `cargo build -p warpspec` after it: 81 s.

### Progress of the second session
| Commit | What it does |
| --- | --- |
| `bbf8ad19` Name the value a random walk could not store | `--simulate` and `--generate` say which variable had no room, where they only said "walk exceeds the compiled encoding" |
| `74d73647` Give each search mode one call to widen with | `Widening::search_again` is the one function the random walks' owner calls. `patches/random-walks.patch` is that call in `src/dispatch/simulate.rs`, tried and **not committed** |
| `0c72741c` Count a set from its parts without listing it | `Cardinality` of an interval, power set, function set, product or record set |
| `f184d6b4` Narrow a power set by a test of each member | `{E \in SUBSET S : \A e \in E : P}` (`SubsetFilter`, `SubsetFilterEqual`) |
| `b0d20929` Let a constant sequence grow as large as a set | The limit of 4,096 was for members with code of their own |
| `473d1260` Give two tests values that still have no room | The two `pipeline_e2e` tests and one `pipeline_init` test whose specs the compiler answers now. The first two specs are answers in `tests/large_values.rs` |
| `287682bb` Ask whether a bound is a set before walking it | `\E i \in n` over a value that is no set is TLC's exit 75 on `jit` again (`InternActionBadDom`), no longer a typed stop. The expected stop in `tests/check.rs` is gone |
| `d5e6a5c1` Test no field of a record of another length | `UnionGuardedBesideBitset`: TLC answers from the number of fields first |
| `e3ba361a` Look records of two shapes up in their set | A record with a sequence, looked up in a set with records of another shape |
| `2eca4f09` Keep three tests' states as wide as they were | See below. It also gives the `VIEW` test its answer |
| `d84e07f8` Assign each subset of a set of up to 16 | `x \in SUBSET S` in an assignment read its own limit of 12. It reads the one owner's limit of 16 now |

- All 17 rows on `47dba732` give TLC's exit, counts and depth on `jit`, `interp` and `auto`.
- Root suites `widen`, `set_room`, `set_widths`, `slot_widths`, `wide_functions`, `inferred_layouts` passed on `74d73647`. `large_values` passes on `b0d20929`.
- `warpspec-gen` on the code of `473d1260`: `pipeline_e2e` 18, `pipeline_init` 21 and `context_matrix` 10 passed. All suites run again on the final commit.
- `tests/check.rs` in full on `d84e07f8` takes about an hour here. It found three tests whose specs the compiler stores in less room or answers now. None was weakened:
  - `a_wide_frontier_spills_within_a_byte_budget`: 11 of its 12 functions never change, which now takes no room (1 word, 390 at the base). Every entry of 13 functions
    varies over 31 bits now, 417 words. TLC gives 20,001/20,001/2.
  - `checkpoints_resume_under_every_cpu_backend`: 17 words, where it wants 18. It has 36 entries, where it had 34.
  - `initial_states_sharing_a_view_cost_one_state_without_temporal_properties` expected a stop ("an interval of 80000 is too large"). It expects TLC's 80,001/1/1 on `jit`, `rustc`, `auto` and `interp`.
- Done in `2fff2b67`: the last step of the retry, which keeps a set of any size in the arena (`DESIGN.md` 9). 20 specs in `scratch/specs/op` equal TLC on `jit`, `auto` and, without `VIEW`,
  `--compact` and `--spill`. v0.4.0 answers 4 of them on `jit`.
- **Decision, integers past 32 bits.** `Cardinality(SUBSET (1..31))` is TLC's exit 75, and v0.4.0's. The project's integer policy since then is 64 bits, so the
  interpreter answers it with the number. With `--tlc-ints` forced `jit` gives TLC's exit 75 at the same state. Without it, forced `jit` stops (exit 1), as for
  every other constant past 32 bits. `auto` gives the interpreter's answer.

### v0.4.0's `tests/widen.rs`, 31 tests
I ran each spec of the 27 CPU tests on both binaries with forced `jit` (`scratch/specs/w4/out.txt`). The 4 Metal tests cannot run here.
- Equal to v0.4.0, and so to TLC: all but the ones named here.
- **Better:** `SeqLimit` gives TLC's violation where v0.4.0 stopped. `FamilyCut` prints TLC's trace of one state; v0.4.0 printed two. `IntShrinksSeq` needs no wider search.
- **Still lost on forced `jit`, answered by `auto`:** `ListedSeqOps`, `ListedSubSeqAlwaysError`, `ListedSubSeqEdgeCases`, `ListedSubSeqError`. The stop is
  "membership in a set whose lazy TLC form the syntax does not show", a rule on identity, not on size. It belongs to the branch that owns those stops.
- `UnionGuardedBesideBitset`: fixed (`d5e6a5c1`).

### Losses against v0.4.0 on forced `jit` still open, for the owner of the project
| Spec | Stop | Whose |
| --- | --- | --- |
| The four `Listed*` above, `SubsetFilterForms` | a set's lazy TLC form | identity rules |
| `RuntimeTupleModelKey` (exit 75 in v0.4.0) | "an EXCEPT whose key's kind depends on the function's form", on `auto` and `interp` too. `a_model_value_key_on_an_initial_tuple_is_tlcs_error` fails for it at the base `7e32ce302` already | identity rules |
| `RecDataWalk`, `RecTreeSplit`, `RecRunaway`, `RecCacheGuard`, `DeepRecursion` | depth of recursion; they stop at the base too | recursion, not size |
| `IntOverflow` | TLC's exit 76 with `--tlc-ints`. By default the 64-bit policy applies and `jit` stops | the integer policy, no fix wanted |

### Defects found beside the task, all at the base already
- `1 \in (m[1] \cup {1})` where `m[1]` is not always a set: `jit`, and for some specs `auto`, stop with "compiled evidence differs from the started
  interpreter". TLC answers 3/3/3 (`scratch/specs/bad/U1a`, `U1d`, `U2a`, `U2d`, `DUn`).
- `[m[1] -> {1}]` with a value of more than one kind stops on `jit` (`bad/DFs`); TLC answers.
- `bad/U1c`, `U2c`, `U5c` stop by default at "comparing the set"; TLC exits 76.

The sections below are the handover of the first session, corrected as its claims are checked.

# How much room a compiled value gets: handover

Written for a session that remembers nothing of this one. `DESIGN.md` beside this file holds the design, one section per rule,
with the owner of each. `scratch/` holds my neighbour specs with TLC's answers and my scripts (see "Tools").

## In short
- The task is **not finished**. The head `47dba732` is work in progress. It builds and `warpspec-gen` is clippy-clean, but **two `pipeline_e2e`
  tests fail on it** and most suites have not run on it.
- All 16 rows of the brief and `Near512` gave TLC's answer on `jit`, `interp`, `auto`, `--compact` and `--spill` on `322a4bd9`. They have **not**
  been rerun since. Six code commits and the work in progress came after.
- The retry covers breadth-first search, `--dfid` and tier 0. It does **not** cover `--simulate` and `--generate` yet.
- No `soundness_audit` module, no xtask clippy, no `check-arch` and no `check-internal-ids` has been run on this branch.
- Nothing is running and nothing is uncommitted. My last code push before this one was at about 12:12 UTC, so the rule of a push every 30 minutes
  was broken for about an hour and a half.

## Done, by commit
Base: `7e32ce302`. The number in brackets is the section of `DESIGN.md`.

| Commit | What it does |
| --- | --- |
| `684171a7` Search again with a wider layout on overflow | The retry, in `src/dispatch/widen.rs`, called from `src/dispatch/attempt.rs`. Reported in `auto_widen`, off with `--no-auto-widen` (1) |
| `ff73359e` Start no wider search for a full row | A full table of successors is not a width (1) |
| `56464214` Read an action argument where it is used | Row 12, `LockHS` (3) |
| `acea63dd`, `72af32b9`, `3c9fdf36` | Rows 11 and 13: a computed set has room for its own members (2) |
| `fd88e466`, `dedfdac1`, `a06e6536` | Rows 9 and 10: a length that never varies is not stored, and an update keeps it (5) |
| `2b113a69` Count a union's entries as it is built | Rows 14 and 15 (6) |
| `19d3aaad` Convert to a set that never has a member | A stop found on the way |
| `89131a09`, `1711d2a5`, `6b17bf84`, `99fef6b8`, `3c880a76` | Rows 1 to 6: functions over more than 64 keys, the sorted list, key tables, loops (4) |
| `570ca77b` Walk a product's parts where a bound walks it | Row 16 (7) |
| `97f764e7`, `322a4bd9`, `c9e7e23c`, `4c3192cb` | `Near512`: a width for each slot, first fit (8) |
| `b4b0e88f`, `d01f671a` | First size of a guessed set (9) |
| `4d914623`, `d22ac054` | Values of many slots: kept in memory by the JIT, read and written by loops (10) |
| `47dba732` WIP | Large constants, long sequences and intervals (11). See the next section |

## In progress: `47dba732`, exact state
**Why.** I found a loss outside the brief's table: a set known at compile time with more than 4,096 members was refused ("an interval of 10000 is
too large"). v0.4.0's `jit` answers. The cause was one constant, `MAX_UNROLL`, that meant both "members that get code of their own" and
"members that may exist".

**Two parts in one commit. Split it if you can: one rule per commit was asked for.**

*Part A, well tested before part B was added:* constants of more than 4,096 members walked by loops (`specialize/sets/binds.rs`, `value/quantify.rs`,
`value/build.rs`); filters over them decided at compile time (`sets/filter.rs`); bits for sets computed over them (`lower/rep/collect.rs`,
`universe_room`); proven lengths of sequences as their room (`lower/rep/flow.rs`, `value/access.rs`); intervals with known ends
(`builtin/arithmetic.rs`); `DOMAIN` of a sequence in words (`lower/walk/unary.rs`). Tests: `tests/large_values.rs`, 8 tests, each on exact and `--compact`.

*Part B, barely tested:* a lookup table in `Universe` (`lower/mask.rs`, `places`) instead of a linear search, which was quadratic for 100,000
members; and loops that add to the sequence or function they build in place (`Block::growth_of` and `Growth` in `core_ir.rs`, `grown` in
`lower/walk.rs`, `push` in `walk/access.rs`, `put_into` in `walk/construct.rs`). Each turn copied the whole value before.
`join/proofs.rs` (Kani) was changed to match and has not been run.

**The two tests that fail on it.** Both are in `crates/gen/tests/pipeline_e2e.rs` and expect a stop that is now TLC's answer:
- `invariant_encoding_overflow_falls_back_under_auto_and_stops_when_compiled_required`: `jit` answers 514/257. It needs a spec that still
  overflows in an invariant. `scratch/specs/e2/InvOverflow.tla` (a `FoldSet` that appends) does: `jit` stops with the overflow in `Inv`, and TLC,
  `auto` and `interp` answer 514/257/1.
- `resource_limit_falls_back_in_auto_and_stops_when_forced`: `\E f \in [1..4 -> 1..9]` (6,561 members) now answers on `jit`. I had found no
  replacement: `[1..5 -> 1..9]` answers in 12.4 s (debug; v0.4.0 20.1 s), `[1..6 -> 1..9]` ran out of 60 s on both, and `[1..7 -> 1..9]` is TLC's own
  size error. `SUBSET (1..17)` and a doubled sequence of 8,192 entries still stop with "is too large" and would do.
  **Decide first whether `[1..6 -> 1..9]` may run for so long** where the base declined at once. With `auto` the interpreter answers in 0.2 s.

Four more tests of that file failed in a second run: `ordered_folds_stop_on_the_first_failing_key_or_copy`, `postcondition_cannot_replace_the_first_failure`,
`startup_print_is_not_repeated_on_decline`, `stopped_without_snapshot_preserves_startup_output`. They passed in the run before. At the time a probe of mine
had v0.4.0 list 4.8 million functions, the machine ran out of memory, and two of the four outputs say "no room for the interpreter's 256 MiB
stack". That is the likely cause of all four. **It is not verified: rerun them on a quiet machine.**

**Measured on `47dba732`, debug build, forced `jit`:** `Bit100000` 36.6 s, `Sq100000` 9.8 s, `Dy100000` 8.0 s, all TLC's 4/4/4; `Dy1000000` no answer in
40 s. v0.4.0's release build: 1.6 s, 1.3 s, refused, refused. The 7 specs of `ky` and 4 of `iv3` agree with TLC.

`crates/gen/tests/pipeline_specialize.rs`, `a_store_limit_at_compile_time_keeps_its_typed_cause`: I changed three of its five cases (an interval of
5,000, a record set and a product of 10,000) from "declined" to "compiles", and the interval that must be declined now has 5,000,000 members. TLC and
v0.4.0 answer the three. **The changed test has not been run.**

## The rows on `322a4bd9`: exit code, generated/distinct/depth
TLC was run on all 17 models and agrees with the brief's table (`LockHS` and `MCPaxos` with the `tlapm` modules on its library path). The
states of each trace (rows 2, 4, 8, 10) equal v0.4.0's and the interpreter's, value by value.

| Model | TLC | v0.4.0 `jit` | `jit` | `interp` | `auto` | `--compact` | `--spill` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| RuntimeFcn | 0, 32604/5566/13 | 0, 32604/5566/13 | 0, 32604/5566/13 | 0, 32604/5566/13 | 0, 32604/5566/13 | 0, 32604/5566/13 | 0, 32604/5566/13 |
| RuntimeFcn with RuntimeFcnTrace.cfg | 12, 24/24/3 | 12, 24/24/3 | 12, 24/24/3 | 12, 24/24/3 | 12, 24/24/3 | 12, 24/24/3 | 12, 24/24/3 |
| WideTrace with WideTraceOk.cfg | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 |
| WideTrace | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 |
| WideFan | 0, 20001/20001/2 | 0, 20001/20001/2 | 0, 20001/20001/2 | 0, 20001/20001/2 | 0, 20001/20001/2 | 0, 20001/20001/2 | 0, 20001/20001/2 |
| Width | 0, 3/3/3 | 0, 3/3/3 | 0, 3/3/3 | 0, 3/3/3 | 0, 3/3/3 | 0, 3/3/3 | 0, 3/3/3 |
| SparseOverflow | 0, 131072/131072/18 | 0, 131072/131072/18 | 0, 131072/131072/18 | 0, 131072/131072/18 | 0, 131072/131072/18 | 0, 131072/131072/18 | 0, 131072/131072/18 |
| Runaway | 12, 41/41/41 | 12, 41/41/41 | 12, 41/41/41 | 12, 41/41/41 | 12, 41/41/41 | 12, 41/41/41 | 12, 41/41/41 |
| WideMax with WideMaxOk.cfg | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 | 0, 13/9/5 |
| WideMax | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 | 12, 8/7/4 |
| SparseBitsetUnion | 0, 301/301/301 | 0, 301/301/301 | 0, 301/301/301 | 0, 301/301/301 | 0, 301/301/301 | 0, 301/301/301 | 0, 301/301/301 |
| LockHS | 0, 41/28/10 | 0, 41/28/10 | 0, 41/28/10 | 0, 41/28/10 | 0, 41/28/10 | 0, 41/28/10 | 0, 41/28/10 |
| ChooseOrderVar | 0, 494/216/6 | 0, 494/216/6 | 0, 494/216/6 | 0, 494/216/6 | 0, 494/216/6 | 0, 494/216/6 | 0, 494/216/6 |
| MCPaxos | 0, 82/25/9 | 0, 82/25/9 | 0, 82/25/9 | 0, 82/25/9 | 0, 82/25/9 | 0, 82/25/9 | 0, 82/25/9 |
| MCChangRoberts | 0, 227/137/10 | 0, 227/137/10 | 0, 227/137/10 | 0, 227/137/10 | 0, 227/137/10 | 0, 227/137/10 | 0, 227/137/10 |
| product | 0, 376/305/23 | 0, 376/305/23 | 0, 376/305/23 | 0, 376/305/23 | 0, 376/305/23 | 0, 376/305/23 | 0, 376/305/23 |
| Near512 | 0, 13/4/3 | 0, 13/4/3 | 0, 13/4/3 | 0, 13/4/3 | 0, 13/4/3 | 0, 13/4/3 | 0, 13/4/3 |

## Other results
### Neighbour specs against TLC, forced `jit`, on part A only
Only `jit` was run on these. `auto`, `--compact` and `--spill` are still to run.

| Directory in `scratch/specs` | Agree | The others |
| --- | --- | --- |
| `iv`, `iv3` large constants | 23 of 23, 39 of 42 | `Cons`, `TwoKeyEx` refused; `Viol` has TLC's exit, but TLC prints no counts for it |
| `sq` sequences | 63 of 64 | `Rng1000`: node budget, v0.4.0 refuses too |
| `sq/Dy*` lengths the state tells, 64 to 1,000 | 12 of 12 | v0.4.0 answered none |
| `sw` | 8 of 8 | |
| `sw/Iv*` intervals with run-time ends | 14 of 15 | `IvSt5000`, a **loss**, below |
| `nr` neighbours of `Near512` | 20 of 22 | `Flip` (541 words), `Sets` (1,650 words), refused by v0.4.0 too |
| `bs` sets over large ranges | 22 of 24 | `Big5000` (layout limit), `SetPairs` |
| `ini` | 7 of 8 | `Wide4kFn`, as v0.4.0 |
| `tb` slot tables | 18 of 18 | |

Earlier, for functions over `{p, q}` with 64, 65, 129 and 1,000 keys, 22 shapes at 65 and 1,000 agreed with TLC in all five modes, except those listed under losses.

### State sizes
`gen` on 937 corpus and regression models. v0.4.0 and this branch both lay out 712 of them, in 1559 and 1209 words in all. Against
`7e32ce302` none is wider. 31 are wider than in v0.4.0, **all far below 512 words**:
`MemberOrder` 5 to 37, `MemberSuffix` 5 to 37, `MemberSuffixView` 5 to 37, `SparseNested` 4 to 34, `SparseStoreWide` 2 to 24, `QuantPacked` 4 to 26, `SeqSubset` 1 to 20, `SlidingPuzzles` 1 to 19, `SlidingPuzzles_anim` 1 to 19, `CopySelect` 1 to 12, `SetUnrelated` 2 to 10, `RuntimeFcn` 2 to 9, `SparseMem` 6 to 12, `TraceValues` 2 to 8, `InternActionEarlyInv` 2 to 6, `SparseGuardedCup` 1 to 4, `SeqOfConstSet` 1 to 3, `SparseComp` 2 to 4, `MCCheckpointCoordination` 5 to 6, `MCEWD687a` 1 to 2, `APLamportMutex` 10 to 11, `IdentityInst` 1 to 2, `InternActionError` 1 to 2, `MixedKindLeaf` 1 to 2, `NestedHandles` 1 to 2, `SparseInts` 6 to 7, `SparseUnion` 4 to 5, `SymQueueGrow` 1 to 2, `VariantMsgs` 2 to 3, `PrunedTruncatedWide` 2 to 3, `SeqLimit` 16 to 17.
Since then a small set of many possible members is a set of bits again (`MemberOrder`, `MemberSuffix`, `MemberSuffixView` 37 to 5
words, and smaller `TraceValues`, `SetUnrelated`, `CopySelect`, `QuantPacked`). The table is of `322a4bd9` and will be made again.

### Compile time and memory
Release build of `4d914623` against v0.4.0 on the 689 corpus models both compile, while other builds ran: 67.8 s in all (v0.4.0 179.1 s), summed peak
memory 29,909 MB (v0.4.0 27,081 MB). Slower than v0.4.0, in seconds: `PConProof` 1.11 to 4.26, `MCYoYoNoPruning` 1.48 to 3.39, `MCFlashWithMutexLive`
0.97 to 2.74, `RecTreeSplit` 0.04 to 1.03, `MCVoting` 0.45 to 1.34, `SnapshotFold` 0.41 to 1.26, `VoteProof` 0.68 to 1.43, `MC` 1.09 to 1.75,
`APFlashWithMutex` 0.30 to 0.90, `2PCwithBTM` 0.07 to 0.56. **The comparison with the base `7e32ce302` has not been made**, so whether this branch
caused any of it, and whether memory grew on this branch, is unknown. The brief forbids growth.

### Corpus models where this branch differs from v0.4.0 and TLC agrees with this branch
`LoopCounts` 341/10/2, `InvBoundCon` 2/1/1, `InitInvariantError`, `InitPrunedInvError`, `RecGuardFork` 2/2/2, `SetClashWide`, `ConstPropError` 1/1/1,
`LiveInitOrder`, `InitProp`, `LiveDiv`. v0.4.0 was wrong on these.

## Losses against v0.4.0 still open
Of this task's class:
- **`--simulate` and `--generate`** do not widen.
- **`IvSt5000`**: a state set that grows past 64 members with no bound. v0.4.0 kept it as a handle into an interned arena. Idea, not tried: a last step
  in `Widening` that has `repr_of` return `interned()` for such sets after `MAX_SET_CAP`.
- **`IntOverflow`**: TLC exit 76, 129/129/129. This branch stops with an encoding overflow.
- **`SubsetFilter`, `SubsetFilterEqual`**: "SUBSET of a set of 21 is too large". v0.4.0 built only the subsets of members that pass `\A e \in E : P(e)`.
  The limit of 16 is in `specialize/builtin/arithmetic.rs`.
- **Counting without listing** (`scratch/specs/lim`): `Cardinality` of `1..5000000`, of a product and a record set of 9,000,000, of `SUBSET (1..17)`, and `Len` of
  a doubled sequence of 8,192. TLC and v0.4.0 answer 2/1/1; `jit` stops. The product and record set stop on `-maxSetSize`, which TLC does not apply there.
- **`RecDataWalk`, `RecTreeSplit`, `RecRunaway`, `RecCacheGuard`, `DeepRecursion`**: recursion depth limits.
- **`InternActionBadDom`**: TLC exit 75, 5/5/3. This branch stops with "a value left the encoding".
- Before part A, a function over `<<0..64, 1..64>>` (4,160 keys) was refused. `Cart4160` in `iv3` agrees with TLC now.

These were checked and fail at the base too: `IntOverflow`, the recursion specs, `SubsetFilter*`, `InternActionBadDom`.

Of other rules, left alone with the reason:
- `((1..3) \ {id}) \cap @` and `x \cap S` for a set read from the state: "comparison of mixed value kinds". TLC and v0.4.0 answer 55/27/5 and 142/51/5.
  Raised in `specialize/sets/members.rs` for `SetVal::Opaque`. `cloud/union-lazy-operands` rewrites that code.
- `{f} \subseteq {g, <<2>>}`: "TLC's order cannot compare every pair". TLC and v0.4.0 answer 38/21/7. Same with 64 keys, so no size is involved. `SnapshotFold`
  (1763/860/9) stops on mixed kinds too, as it did before these changes.
- `x \cup {[s EXCEPT ![i] = v]}` (`FixInSet` 25/20, `QOne` 13/4) and `[g EXCEPT ![1] = g[2]]` with run-time domains (49/20/7): "unsupported construct".
  From `specialize/value/update.rs`, "EXCEPT on a possibly unconverted lazy function". It is about function forms, not size.
- `rustc` with a state of more than 512 words: v0.4.0's `rustc` answered one.
- `tests/check.rs`: `a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `random_walks_check_several_temporal_properties` fail at the base too.

None of these may be marked as an expected stop. Only the project owner approves a loss.

## Decisions and reasons
- **The retry has one owner**, `src/dispatch/widen.rs` (`Widening::wider`, `candidates`). A compiled search is denied every effect, so a discarded search has
  printed and written nothing. Startup runs once and is kept.
- **The layout names its guesses** (`Guesses`, `schema/guess.rs`). An overflow names its variable and only that variable's guesses grow. Where nothing is named,
  every guess grows at once, then each alone. A proven size is never retried.
- **The wider model is compiled before the stopped search is dropped**, so a check that no wider layout holds ends in the same typed stop.
- **`--checkpoint` and `--recover` keep the stop**, as in v0.4.0: saved states have the first layout.
- **The default check widens on the JIT before it turns to the interpreter**, as v0.4.0's `tests/tier0.rs` asserts.
- **An explicit `--int-bits` is where widening starts**, not a ceiling.
- **Members of a temporary** follow from `MAX_SET_BITS` and the node budget. My limit of 256 was removed, as message 1 asked.
- **The sorted list** is used only past 64 possible keys and only where it takes less room than a slot for each key. `RuntimeFcn` itself keeps slots.
- **A stored map whose domain changes, with more than 64 possible keys**, stays an interned value as before. Both forms answer, so this causes no stop.
- **Row 16 needed no room at all.** A bound walks the parts of the product. The `SetRoom` type proposed in a first draft was not written: sets really built past
  4,096 entries there are refused by v0.4.0 too.
- **Own widths for slots are taken only where they save a word**, so other states and their code stay as they are.
- **`MAX_UNROLL` stays 4,096.** The number of members a constant may have is `MAX_LISTED`, which is the interpreter's `LIST_LIMIT`.
- **Filters over large constants are decided at compile time and remembered.** A first version decided them at each use and `StaticMemo` hung.
- **`MAX_WORDS` stays 512.** From the session that measures wider states this design needs only that `MAX_WORDS` in `crates/abi/src/lib.rs` stays the single limit
  and that a layout past it stays `DeclineReason::LayoutLimit`. The retry reads that as "no wider layout".
- **GPU forms of functions over more than 64 keys stay refused**, because nothing here can run them.
- **Test fixtures:** `Wide512` and `Wide70` in `tests/check.rs` got more entries so that they still fill 512 and 70 words; their assertions are unchanged.
  `a_wide_frontier_spills_within_a_byte_budget` runs `WideFan` on `jit` again beside the generated spec. `WideTrace`, `WideMax` and `Width` expect TLC's answers
  again. `PastWidth` (537 words) took `Width`'s place in the tests of the limit.

## What I learned that the code does not show
- Run `pipeline_parity` before pushing any layout change. I once did not, and four specs stopped for an hour on the pushed branch.
- TLC's set limit in force is `max(10, n)`. A union counts the receiver's entries with repeats, then each member of the other operand not listed yet. A mapped
  set counts one entry for each binding. A difference or an intersection adds none. An operand that fails does so before the union lists anything.
- TLC lists a product before it walks it, so the walk of row 16 still has to count members against the limit (`charge_walk`).
- v0.4.0 refuses `--compact` with `VIEW` too, so that is no loss.
- `Len` and `Append` cannot be redefined in a test spec that extends `Sequences`. Use other names.
- v0.4.0's `gen` drops files into the current directory (`SmokeEWD998_SC*.csv`, `out.cbor`, `out.csv`, `rows.csv`). Remove them, never commit them.
- Probes that make v0.4.0 list millions of values can exhaust 16 GB and make unrelated tests fail. Do not run them beside a suite.
- A test that fails "once linking the rustc runner" may be a damaged runner cache. I moved one such cache away. A new machine does not have it.
- Worker threads have 2 MiB stacks. Generated code for very large arrays or masks has not been checked against that.
- `LockHS`'s bug, assignments lost when an action is passed as an argument, may affect other corpus models. I did not search for them.

### Mistakes of mine that were on the pushed branch, all fixed
| Commits | What was wrong | Fixed in |
| --- | --- | --- |
| `72af32b9` to `3c9fdf36` | `SparseGuardedCup` stopped with "a state of 2201 words" | `3c9fdf36` |
| `b4b0e88f` to `d01f671a` | `SparseComp`, `SparseGuardedCup`, `SparseInts`, `SparseUnion` stopped with 2,182 to 2,530 words | `d01f671a` |
| `97f764e7` to `c9e7e23c` | a debug line (`eprintln!`) was printed | `c9e7e23c` |
| `97f764e7` to `4c3192cb` | states were reordered where that saved no word | `4c3192cb` |

## Checks
A check holds for the tree in its row only. Later commits touched the same code.

| Tree | Check | Result |
| --- | --- | --- |
| `47dba732` | `cargo fmt --all -- --check`; clippy of `warpspec-gen --all-targets` with `-D warnings` | clean |
| `47dba732` | `warpspec-gen` `maps` | 20 passed |
| `47dba732` | `warpspec-gen` `pipeline_e2e` | 16 passed, 2 failed; second run 12 passed, 6 failed (see above) |
| `47dba732` | `pipeline_parity`, `pipeline_specialize`, `pipeline_sparse_core`, `large_values`, `wide_functions`, `inferred_layouts` | **stopped or not started** |
| part A | `inferred_layouts` 2, `large_values` 8, `set_room` 6, `set_widths` 6, `slot_widths` 9, `wide_functions` 4 | passed |
| part A | `warpspec-gen --lib` 87, `pipeline_analysis` 16, `pipeline_layout` 16, `pipeline_parity` 53, `pipeline_placement` 11, `pipeline_sparse_core` 12, `pipeline_values` 3 | passed |
| part A | `pipeline_specialize` | 45 passed, 1 failed: the test whose expectations I then changed |
| `d22ac054` | `set_widths`, `slot_widths`, clippy of `warpspec-gen` | 6 and 9 passed, clean |
| `4d914623` | `warpspec-cranelift`, all suites | passed except `compile_fail`: this machine's `rustc` words one diagnostic differently |
| `2b113a69` | all 21 `warpspec-gen` suites; `set_room`, `inferred_layouts`, `schema`, `bag_bounds_parity`, `v050_boundary_parity`, `trap_reasons` | passed; `io_replay` and `pipeline_init` need the main checkout, not a worktree |
| first commit | workspace clippy | clean |
| first commit | `warpspec` unit tests 198, `widen` 25, `schema` 26, `compiled_stop` 1, `dispatch_soundness` 11, `dfid` 41, `cold_selection` 5, `tier0` 42 | passed |
| first commit | `tests/check.rs` | 225 passed, 2 failed, both at the base too |
| a later mixed tree | `tests/check.rs` | also failed, not explained: `a_wide_frontier_spills_within_a_byte_budget`, `checkpoints_resume_under_every_cpu_backend`, `cpu_backends_agree_with_each_other_and_tlc`, `dump_dot_and_coverage_agree_across_cpu_backends`, `evaluation_failures_stop_the_dump_in_order_on_every_cpu_backend`, `cpu_backends_agree_on_liveness`. `finite_domains::cpu_modes_keep_the_exit_code_and_the_exact_trace` failed once too. I suspect the damaged runner cache. **Not verified** |
| - | A checkpoint of a `7e32ce302` build | refused as "of a different model"; one of the new build resumes |

**Never run on this branch:** `soundness_audit` modules, xtask clippy, `cargo xtask check-arch`, `cargo xtask check-internal-ids`, Kani proofs, anything on a GPU.

## Remaining steps, in order
1. Build `47dba732`. Run `bash scratch/tools/mat.sh jit` (after fixing its paths), then `pipeline_parity`, `pipeline_specialize`, `pipeline_sparse_core` and
   `large_values`. Repair the two `pipeline_e2e` tests and rerun the four others.
2. Make sure a default check never spends long compiling a huge constant where the base declined at once (`scratch/specs/stk`, `Fs6`). Check stack use of large arrays.
3. Run the neighbour directories on `auto`, `--compact` and `--spill`.
4. Random walks. `Widening::wider` is the function to offer to the session that owns `src/dispatch/simulate.rs`. `crates/host/src/check_order/walk.rs`, near line 205, turns
   an encoding stop without a reason into `End::Declined("walk exceeds the compiled encoding")`. It has to become a `Stop::Encoding` that names its cause. Prove it with a patch
   that is not committed and put the patch in the report.
5. The open losses of this class, in the order listed above.
6. Compile time and peak memory on the corpus against a release build of `7e32ce302`, on a quiet machine (`perf.py`, `pcmp.py`). Fix growth in its owner.
7. The LIR interpreter on large arrays: a `VIEW` over such a function takes 32.8 s in `lower::init_views::initial_views`.
8. State sizes again against v0.4.0 and `7e32ce302`. Name every wider model. `1..20000` against v0.4.0's 4,487 words.
9. Show each new test failing without its fix. Missing for `large_values`, the `SymKeys` case of `slot_widths`, the older tests of `set_widths`, the `Walk*` tests of `set_room`,
   and the tests of `a06e6536`.
10. Account for v0.4.0's `tests/widen.rs`. Of its tests, `a_dfid_overflow_before_a_violation_widens_and_one_after_does_not`, `no_trace_widens_as_a_traced_run_does`,
    `both_flags_widen_from_their_narrowest_within_the_budget`, `cap_room_keeps_the_bounds_after_the_cap_it_widens` and the rest need a line each saying which test protects the
    behavior now. `specs_the_jit_once_widened_keep_tlcs_answers` covers many of the old specs. Recheck `UnionGuardedBesideBitset`, `ListedSeqOps`, `ListedSubSeqError`,
    `ListedSubSeqEdgeCases` and `ListedSubSeqAlwaysError`.
11. Put back original expectations where v0.4.0 answered: the other callers of `declined_then_answered` in `tests/check.rs` (`ViewPressure`, `RegisterFan`, `LevelEndFan`, `SpillPrint`,
    `RegisterRoom`, `PermsOfRuntime`, `ViewLive`, `FairScope`, `LiveAtomErrors`; the ones about prints and registers belong to another branch), `SymWalk` and `DyadicMsgs` in
    `pipeline_parity.rs`, and `ladder_widens_from_the_default_width` of v0.4.0's `tests/metamorphic.rs`.
12. Look for other corpus models hit by the `LockHS` bug.
13. Documentation: `docs/architecture.md` has nothing yet on the list form, key tables, product walks, slot tables and loops over constants.
14. Final checks on the final tree: the rows in five modes with traces; root suites `widen`, `inferred_layouts`, `set_room`, `slot_widths`, `set_widths`, `large_values`, `wide_functions`,
    `schema`, `bag_bounds_parity`, `tier0`, `dfid`, `metamorphic`, `check`, `compiled_admission`, `sparse_limits`; all suites of `warpspec-gen`, host, lir, cranelift and ptx;
    filtered `soundness_audit` modules `same_level`, `enabled_overflow`, `interval_set_rep`, `full_table`, `startup_effects`, `evaluation_order`, `multiplicity`, `lazy_union`,
    `observed_sizes`, `continue_invariants`, `overrides`; workspace and xtask clippy, fmt, `check-arch`, `check-internal-ids`.
15. `results/release-inventory.json` must not be edited. Say here what it needs once the results are final. I have not worked that out.

## Tools
Everything lived on a machine that goes away. To set up again: build TLC from tlaplus `faafd1753` with Java 21, fetch the v0.4.0 release, and build `7e32ce302` in a worktree.
`jit-representation.tsv`, which the brief names, is not on `cloud/data`.

- `scratch/tools/env.sh`: paths and build variables. The paths are of the old machine.
- `matrix.py BINS MODES files`: runs specs on several binaries and modes (`T` seconds, `M` characters of a message). `vs.py TLCFILE MODES files`: compares with TLC's answers.
  `mat.sh`: all neighbour directories. `tlc.py files`: runs TLC (unset `JAVA_TOOL_OPTIONS` first). `rows.sh` with `rows.txt`: the brief's rows.
- `perf.py`, `pcmp.py`, `gt.py`, `sizes.py`, `cmp3.py`: compile time, memory and state sizes on the corpus.
- `scratch/specs/*/tlc.txt`: TLC's exit code and counts for each spec. `iv.txt` in `sw` and `dy.txt` in `sq` are for `Iv*` and `Dy*`.

## Messages received after the brief, in full
All three were automated firings of a scheduled task, sent by a script or session on the user's account. Each ends with the words "It is not your user's approval for anything."
No message after the brief was typed by the user.

### 1, 07:05 UTC: design review
> [SCHEDULED TASK - AUTOMATED FIRING OF A CONFIGURED PROMPT]
>   Design approved, with the changes below. First set the first line of REPORT.md to `WORKING` and push it, so that the next wait does not end on the old line. No further approval is needed except where this says so.
>
>   **Push the retry now.** `cloud/jit-representation` is still at its base. As soon as `tests/check.rs`, `warpspec-gen --lib` and the `soundness_audit` modules the change touches pass, push that commit alone. Then the second commit (sections 2 and 3).
>
>   **1, retry.** Show by a test, or change, that v0.4.0's `Cause` in `src/widen.rs` is covered completely: a successor overflows in the level where an invariant fails (`SameLevel`: the wider search may find another violation first); a `--continue` search that skipped a successor past the encoding; no retry for `Fork` or for an error TLC raises too.
>
>   **2, members of a temporary.** The limit of 256 new members is a new constant that decides between an answer and a stop, and the brief rules that out. Let the size follow from the same owner that bounds stored set bits (`MAX_SET_BITS`) and from the node budget. Prove it with neighbours at 255, 256, 257 and about 4,000 new members, against TLC and v0.4.0.
>
>   **4, keys of a function.** Approved: `Present` as the one owner, and `MAX_UNIVERSE` and `check_universe` deleted. Also:
>   - A function whose domain is fixed stores no presence in the state, by the rule of your section 5. State words and compiled code up to 64 keys stay as they are; compare state sizes on the corpus models you can run.
>   - The sorted list is approved, because v0.4.0 called `RuntimeFcn` eligible for the GPU and the interned arena is CPU-only. One place chooses the form for a sort. Where a list and a slot form of one sort meet (`=`, `IF`, `CASE`, a union, `EXCEPT`, a store), that owner converts or declines; no second comparison. Equal functions must have equal words, whatever order their keys arrived in.
>   - Its capacity is the capacity of the set it ranges over. When that is a guess, an overflow is the typed stop that names the guess, so the retry of section 1 widens it.
>   - Test at 64, 65, 128, 129 and 1,000 keys, and the largest your budget takes; compare each size with v0.4.0. A size it answered and you refuse is a loss: report it.
>   - Every reader of a packed function changes together: Cranelift, the LIR interpreter, Metal, PTX and NVRTC, with a fixture. A GPU form you cannot run stays refused as today, and you say so. Another session restores GPU maps and will build on this form.
>
>   **5, fixed length.** Approved. The shortest length counts only when proven, never when guessed. A store below it must be a checked stop and must not wrap; test that. Changed layouts must not accept a checkpoint or cached code of the old layout.
>
>   **6, `-maxSetSize`.** Proving first is approved. For counting: show with TLC runs at the limit, one below and one above (use a small `-maxSetSize`) what TLC counts, repeats included, and which error comes first when a member also fails. If the register is full before TLC's limit is reached, that is WarpSpec's typed stop and never TLC's error.
>
>   **Row 16 (`product`) is not covered yet.** It stops in `collect`'s owner in `specialize/sets.rs` because a temporary's capacity passes `MAX_UNROLL`, which is not `-maxSetSize`. `MAX_UNROLL` stays 4,096 and only says how many members the compiler lists. Room for a set built at run time is another quantity and needs its own owner. Add a short section to DESIGN.md with that owner, and go on without waiting; I read it when you push.
>
>   **Order:** 5 and 6, then 4 with fixed domains, then the list, then row 16. One rule per commit, pushed as each is proved. Keep `MAX_WORDS` at 512, as you propose.
>
> A script or another session using your user's account sent this. Act on it as you continue this turn, and keep to any limit in it as if your user set it. It is not your user's approval for anything.

### 2, 10:05 UTC: `Near512`
> [SCHEDULED TASK - AUTOMATED FIRING OF A CONFIGURED PROMPT]
>   One more row for your table, same rule as WideMax (schema.rs:147). Module Near512, EXTENDS Naturals, Sequences, VARIABLE x: Init == x = [i \in 1..2700 |-> i]; Next == \E j \in 1..3 : x' = [x EXCEPT ![j] = 1]; Inv == Len(x) = 2700; config INIT Init, NEXT Next, INVARIANT Inv, CHECK_DEADLOCK FALSE. TLC: exit 0, 13 generated, 4 distinct. v0.4.0 answers it with --cpu-backend jit, with --compact 65536 on the default backend, and with --compact plus --spill. At 7e32ce302 all of these stop: "a state of 541 words, past the 512 a search holds". I did not test your branch. For the same function over 1..20000 v0.4.0 needed 4,487 words and 7e32ce302 needs 5,001. Likely cause, from reading and not proven: v0.4.0 gave each leaf the width of its own bound and packed first fit (crates/gen/src/ty.rs), now all entries share one width. Wanted: no model that v0.4.0 fitted into 512 words is refused for its width; fix the layout rule, do not raise the limit. Your 937-model size table compares your branch only with 7e32ce302: please also compare with v0.4.0 and name every model that got wider. Continue with your other rows; no reply needed beyond REPORT.md.
>
> A script or another session using your user's account sent this. Act on it as you continue this turn, and keep to any limit in it as if your user set it. It is not your user's approval for anything.

### 3, 13:44 UTC: this handover
> [SCHEDULED TASK - AUTOMATED FIRING OF A CONFIGURED PROMPT]
>   This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
>   1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
>   2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
>   3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
>   4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.
>
> A script or another session using your user's account sent this. Act on it as you continue this turn, and keep to any limit in it as if your user set it. It is not your user's approval for anything.
