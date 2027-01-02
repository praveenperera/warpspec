WORKING

# Setup

- Clone and push: work (this commit is the push test).
- Toolchain: rustc 1.100.1 stable, preinstalled.
- TLC: built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Ant 1.10.15 and Java 21, as in `fuzztla-nightly.yml`. CommunityModules 202612012002, checksum verified.
- WarpSpec v0.4.0 release binary: runs, prints `warpspec 0.4.0`.
- Example specs: tlaplus/Examples at `286420be198d38e1b61c5d55b6d7a912b6386642`.
- Free disk: 59 GB at the time of writing.
- `cargo check --locked -p warpspec --tests`: 60 s from a cold target directory.

# Baseline

Forced `--cpu-backend jit`, 2 threads, release build. Counts are distinct / generated.

| Model | TLC | v0.4.0 JIT | Branch before the work |
| --- | --- | --- | --- |
| LeastCircularSubstring Small | 8,554 / 8,681 | same, 1.2 s, 122 MB | stops: node budget |
| SDP_Attack_Spec | exit 12, 526 / 1,103, depth 11 | same, 8.8 s, 853 MB | stops: node budget |
| SDP_Attack_New_Solution_Spec | 2,881 / 6,826 | same, 24.2 s, 1,299 MB | stops: node budget |
| BufferedRandomAccessFile | 3,316 / 128,581 | same, 63.6 s, 1,584 MB | stops: node budget |
| AnomaliesCosmosDB | 32 / 38 | stops | stops: node budget |
| RecDataWalk | 36 / 469 | same | stops at run time: recursion limit |
| RecTreeSplit | 27 / 38 | same | stops at run time: encoding |
| RecFaultOrder | exit 14, 2 / 2 | exit 14 | stops at run time: recursion limit |
| DeepRecursion | Java stack overflow here | answers 1 / 2 | stops: 256 nested calls |

# Changed so far

| Commit subject | Rule | Test that fails without it |
| --- | --- | --- |
| Copy unchanged variables of a successor once | a successor starts as one copy of the state; only what an action changes is written | `crates/gen/tests/unchanged_variables.rs` |
| Move large values as bytes in the JIT | a value of more than 64 leaves stays in memory and moves in a loop | `crates/cranelift/tests/bulk.rs` |
| Know how TLC holds a chosen subset | a member of `SUBSET T` is an enumeration whatever its elements hold (read in TLC's `SubsetValue` enumerators) | `crates/gen/tests/held_forms.rs` |
| Know what SelectSeq and bit operations give | `SelectSeq` keeps its argument's elements; `Bitwise` gives integers | `crates/gen/tests/held_forms.rs` |
| Check the slots of a long value in one loop | slots of one kind are checked and written by one loop; a slot of no bits costs nothing | `crates/gen/tests/long_values.rs` |
| Compare unchanged words of a state in a loop | words no variable shares are compared whole, in a loop | `crates/gen/tests/long_values.rs` |
| Look a key up without writing an error | the analysis asks whether a key is there without formatting an error text | `crates/value/tests/canon.rs` |
| Evaluate a definition once where it holds | a definition's value is used again wherever evaluating it again would give the same value, error and effects | `crates/gen/tests/definitions_once.rs` |
| Walk a constant union whose parts are apart | one proof, `meets_once`, says that a set is met without repeats; both repeat checks use it | `crates/gen/tests/repeated_members.rs` |
| Know a key no value of a set can reach | an integer span apart from every possible member of the set is not in it, which ends `IsLexLeq` | `crates/gen/tests/recursion_ends.rs` |
| Join branches that assign the same variables | the rest of an action is compiled once after branches that assign the same variables | `crates/gen/tests/joined_branches.rs` |
| Count recursive calls over all their arguments | definitions that call each other are planned together; the depth is counted from the values of every call, not of the first | `crates/gen/tests/recursion_ends.rs`, `tests/check.rs` |
| Compile the body of a long function once | `[i \in 1..n \|-> e]` whose body computes the same way at every key is one loop over the keys in order; the first key that fails raises TLC's error | `crates/gen/tests/fixed_domains.rs`, `tests/check.rs` `a_function_of_thousands_of_keys_matches_tlc` |
| Decide an impossible key before its domain | a key no value of the function can have raises the error without building the domain | `crates/gen/tests/recursion_ends.rs` `a_key_out_of_reach_builds_no_domain` |
| Expect the SDP answers from the JIT again | test only | `tests/check.rs` `interned_corpus_models_check_without_a_rust_toolchain` |
| Assign a variable only some branches assigned | after an `IF`, `CASE` or `\/` where only some paths assign `y`, a later `y' = e` gives `y` a value on the others. Its range was left out, so forced JIT stopped with `encoding_overflow` where TLC and v0.4.0 answer. Not caused by this work; found with it | `crates/gen/tests/partly_assigned.rs` (11 specs, counts from TLC) |
| Plant the narrowed field where it is kept now | test only, see below | `crates/gen/tests/step_parity_planted_faults.rs` |
| Test a key of a long sequence by its length | `s[k]` on a sequence with room for more than 64 entries needs no set of its positions | `crates/gen/tests/fixed_domains.rs` `a_long_sequence_is_read_at_any_key` |
| Know that an empty sequence has no key | applying a sequence that is always empty is TLC's error, whatever the sort of the entries it never has | `crates/gen/tests/recursion_ends.rs` `an_empty_sequence_has_no_key` |
| Unfold a recursion less deep before giving up | a body that calls itself twice doubles at each level; a program over the limit is tried again with the depth the first call allows | `crates/gen/tests/recursion_ends.rs` `a_body_that_calls_itself_twice_is_unfolded_less_deep` |
| Loop over the keys of any range or constant set | the body loop covers any integer range, listed integers and model values. A program over the limit uses it from 9 keys on | `crates/gen/tests/fixed_domains.rs` `a_heavy_body_is_compiled_once_for_keys_of_any_kind`, `a_heavy_stored_function_keeps_its_entries` |
| Write entries out where a loop is declined | the loop keeps less of each entry than a copy per key. A program with such a loop that is declined for a reason other than its size is tried again with the entries written out, so the loop costs no answer | `crates/gen/tests/fixed_domains.rs` `a_use_the_loop_does_not_serve_has_its_entries_written_out` |
| Expect an answer for a definition read twice | test only, see below | `crates/gen/tests/pipeline_entries.rs` |
| Compare the very program a package was made of | tests only: the parity harness specialized again by itself, without the retries, and could compare another program than the package holds | every user of `crates/gen/tests/support/parity.rs` |
| Check the recursive and branching models on the JIT | test only: LeastCircularSubstring Small and BufferedRandomAccessFile | `tests/corpus_gap.rs` `recursion_and_branches_compile_within_the_limit` |

`crates/gen/tests/maps.rs`: `MapZSeq` and `MapZSeqTrace` were expected to be refused for possible repeats. They now compile and agree with the interpreter and with TLC (547 / 667 depth 5; exit 12 `Bad`, 277 / 280). The assertion got stricter, from "declines" to "compiles".

`crates/gen/tests/step_parity_planted_faults.rs`: the fault `NarrowMask` was planted in the mask an unchanged variable was copied through. That copy no longer exists. The same fault (the unchanged `y` loses its high bit) is now planted in the mask that clears `x` beside it, as `WideClear`. The comparison must name the same state, action, variable and values as before.

Two rounds of adversarial comparison with TLC, about 1,600 small specs, found no wrong answer. They found four specs the base answered and this branch's own earlier commits stopped on. The commits "Test a key of a long sequence by its length", "Know that an empty sequence has no key", "Unfold a recursion less deep before giving up" and "Write entries out where a loop is declined" repair them. Each is now a test, and each was seen failing before its fix.

`crates/gen/tests/pipeline_entries.rs` `repeated_lazy_operands_are_bounded_before_lowering` expected the limit to stop `A1 == A0 + A0` doubled 20 times. A definition read twice is now walked once, so it answers as TLC does (2 / 3), and the test expects that. The limit is checked with calls whose arguments differ, which still multiply.

# Tests of v0.4.0 without a full replacement (`corpus-budget.tsv`)

- `interned_corpus_models_check_on_cranelift`: restored in `tests/check.rs` `interned_corpus_models_check_without_a_rust_toolchain`. Forced JIT again gives SDP_Attack_Spec's violation of DataAccessSafeLaw with 11 states and SDP_Attack_New_Solution_Spec's 2,881 / 6,826 / 21 with `--int-bits 16`. Both pass `--seq-words`, which v0.4.0 did not need.

# What multiplies the work

- SDP: every one of 72 successor walks copied each unchanged variable by itself (about 130,000 of 598,000 nodes), and the slot walk is written three times. Once that was gone, Cranelift took over 90 s on sets of 64 subsets of 32 records, moved field by field.
- AnomaliesCosmosDB: the copied `IF` continuations (1,754 calls of `ApplyTraceElement`), times the constant definition `AllTraces` evaluated again at each use (10,515 times, about 700 nodes each).
- BufferedRandomAccessFile: names an `INSTANCE ... WITH` substitutes are evaluated again at each use (`LogicalFileContent` 3,391 times in the property checks).

# State of each model (forced JIT)

- SDP_Attack_New_Solution_Spec: with `--seq-words 8`, TLC's exit 0, 2,881 / 6,826. 4.0 s and 254 MB: 0.17 of v0.4.0's time, 0.20 of its memory.
- SDP_Attack_Spec: with `--seq-words 4`, TLC's exit 12, DataAccessSafeLaw, 526 / 1,103. 3.3 s and 247 MB: 0.38 of the time, 0.29 of the memory.
- Without that option both stop with `encoding_overflow`: the guessed room for a sequence is too small. The retry that widens it is "Search again with a wider layout on overflow" on `cloud/jit-representation`. Both models need the two branches together; I did not copy the retry.
- LeastCircularSubstring Small: TLC's 8,554 / 8,681. 0.17 s and 42 MB.
- BufferedRandomAccessFile: TLC's 3,316 / 128,581. 9.6 s and 261 MB. It needs 228,285 of the 250,000 units, so it has little slack.
- RecDataWalk 36 / 469, RecTreeSplit 27 / 38, RecFaultOrder exit 14 with 2 / 2: as TLC and v0.4.0.
- DeepRecursion: still stops ("operator calls nest past 256 levels"). Its calls have constant arguments of 300 and 500; the cause is the nesting limit, not a missing bound, so the rules above do not reach it. It would need a recursion compiled as a real loop. Still a loss against v0.4.0, for the owner to decide.
- AnomaliesCosmosDB: no longer stops on the budget. It now stops in 2.9 s with "a Java operand with an unresolved evaluation order" (v0.4.0 stopped too).
- MCBinarySearch: still stops, and v0.4.0 answered it (27,953 / 34,383 in 32 s). It passes the repeat check now. Two other rules stop it. With `MaxSeqLen` of 5 or more, the test of `SortedSeqs` on a known member is not decided at compile time ("a lazy set whose member test runs as it enumerates"). With 2 to 4 it gets past that and stops on `TypeOK`, a membership in a set whose lazy form the syntax does not tell. Membership is another session's, and the first alone would not make the model answer, so I left both.
- LeastCircularSubstring Medium: not run to the end; listed initial states, also the other branch.

The times in this list are of an earlier build without LTO. The table below is the final one.

# Time and memory against v0.4.0

Release builds, forced JIT, two threads, the least of three alternating runs, each with an empty cache. CPU time and peak memory of the whole check, since the two versions do not split the time alike. The machine was also running tests, so CPU time is the fair measure. The base stops on all of these but the last two rows, which I did not time there.

| Model | v0.4.0 | This branch | Time | Memory |
|---|---|---|---|---|
| LeastCircularSubstring Small | 0.52 s, 123 MB | 0.14 s, 42 MB | 0.27 | 0.34 |
| SDP_Attack_Spec (`--seq-words 4` here) | 6.35 s, 851 MB | 2.95 s, 225 MB | 0.46 | 0.26 |
| SDP_Attack_New_Solution_Spec (`--seq-words 8` here) | 19.96 s, 1,073 MB | 3.29 s, 234 MB | 0.16 | 0.22 |
| BufferedRandomAccessFile | 55.09 s, 1,576 MB | 15.58 s, 261 MB | 0.28 | 0.17 |
| RecDataWalk | 1.00 s, 148 MB | 0.23 s, 62 MB | 0.23 | 0.42 |
| RecTreeSplit | 0.18 s, 121 MB | 0.64 s, 145 MB | **3.6** | 1.20 |
| RecFaultOrder | 0.17 s, 121 MB | 0.03 s, 36 MB | 0.18 | 0.30 |
| `[i \in 1..1500 \|-> (i + c) % 7]` | 1.60 s, 183 MB | 0.24 s, 68 MB | 0.15 | 0.37 |
| `[i \in 1..4096 \|-> (i + c) % 7]` | 10.64 s, 980 MB | 0.95 s, 260 MB | 0.09 | 0.27 |

Exit codes and counts were the same in every pair of runs. AnomaliesCosmosDB stops in both: 0.10 s in v0.4.0, 2.76 s and 431 MB here, because it now gets much further before it stops.

# Trial merge with `cloud/jit-representation` (at 570ca77b, not pushed)

It answers every model of this task on forced JIT without `--seq-words`: both LeastCircularSubstring Small and BufferedRandomAccessFile, SDP_Attack_Spec (exit 12, 526 / 1,103), SDP_Attack_New_Solution_Spec (2,881 / 6,826), RecDataWalk, RecTreeSplit and RecFaultOrder. `[i \in 0..4095 |-> ...]` gives TLC's 4 / 4 in 4.9 s, also with `--compact 1024` (v0.4.0: 10.5 s), and `0..1000` in 0.8 s.

Conflicts and what I did with each:

- `crates/cranelift/src/lower.rs`: keep this branch's side; its bulk `write_into` covers the other's `init`.
- `analysis/infer.rs`: `acted` has the type `Option<Next>`; keep the other branch's `closed` field.
- `lower/state/read.rs`, `write.rs`: import both; `first_fit` takes the count and the room, with the room from `len.fits`. `lower/state.rs` needs `use warpspec_lir::build::state::{Leaf, read}`.
- `lower/walk/construct.rs`: `put_at` becomes a method that takes the kind of the keys and marks the key with `self.u().present(k).add(..)` instead of one `u64`. `put` calls it with the other branch's `at`.
- `lower/walk.rs` `entries_at`: call the new `put_at`; a function that lists its entries (`Rep::Graph`) is refused there.
- `specialize/action.rs`, `value/build.rs`, `CHANGELOG.md`: keep both sides.

# Open

- Functions with a fixed domain `1..n` give TLC's answer, also at 4,096 keys and with `--compact 1024`. Over another domain, such as `0..4095`, a function of more than 64 keys stops here with "a function over more than 64 values of one kind": storing it needs the presence words of `cloud/jit-representation`. The loop itself covers such keys; see the trial merge.
- `Append` to a stored sequence of 64 or more entries stops with `encoding_overflow` on forced JIT. TLC and v0.4.0 answer. It stopped before this work too. The room of a computed sequence belongs to `cloud/jit-representation`.
- When the retry of `cloud/jit-representation` is merged, `interned_corpus_models_check_without_a_rust_toolchain` can drop its two `--seq-words` and expect `jit` instead of `interp` for the automatic choice.
- `RecTreeSplit` compiles more slowly than in v0.4.0, see the table.

# Not mine, seen on the way

- `warpspec-cranelift`'s `compile_fail::a_probe_cannot_reach_a_verdict` fails on the untouched branch too (compiler wording of `probe_module_compiles_as_model.rs`).
- `tests/check.rs` `a_model_value_key_on_an_initial_tuple_is_tlcs_error` fails. The binary built from the base stops on `RuntimeTupleModelKey` in the same way, automatic and forced.

`results/release-inventory.json` needs nothing: it lists the `cross_product` and `soundness_audit` tests, and I added none there.

# Tests in `tests/check.rs` whose expectation changed

Each expected a stop on the JIT. None lost an assertion about an answer.

| Test | Before | Now |
|---|---|---|
| `a_function_too_wide_to_compile_is_answered_as_tlc`, now `a_wide_function_is_answered_as_tlc` | `WideTrace` (140 keys) stopped on `jit` and `rustc` | both give TLC's 7 / 8 / 4, exit 12 and trace, and 9 / 13 / 5 without the invariant. `WideMax` still has to stop |
| `a_wide_frontier_spills_within_a_byte_budget` | `WideFan` (1,024 keys) stopped | searched whole and with `--spill` on `jit`, as v0.4.0's test did, 20,001 / 20,001 / 2. `WideSpan` is still checked too |
| `generator_limits_are_flags_that_key_the_model` | 400 values passed 1 MB of code | they fit in 1 MB now and answer. The limit is checked with 600 values (TLC: 1,002 / 1,602 / 3) |
| `wide_inits_and_runtime_permutations_match_tlc` | `PermsOfRuntime` refused as `identity-sensitive` in `Init` | still refused, for what really stops it: the functions over a run-time domain in `Next`. The old reason was wrong: that `Init` repeats no member, and alone it now gives TLC's 120 / 240 |

Two tests of that file fail on the base too, with the same stop, and I left them alone: `a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `random_walks_check_several_temporal_properties`.

# Found beside the task: v0.4.0 answered, the base and this branch stop (forced JIT only)

Automatic selection answers the five of these that were tried. I repaired none of them.

- Recursion over two arguments where one is known at compile time and the other is not, such as `F(a, b) == IF a <= 0 THEN b ELSE IF b <= 0 THEN F(a - 1, 1) ELSE (1 + F(a, b \div 2)) % 5` with `F(2, n % 3)`: "recursion deeper than compiled limit". 14 of 50 random two-argument recursions stop this way.
- A sequence made longer than 64 entries by `\o` or `Append`: `encoding_overflow`.
- `Cardinality(DOMAIN Tail(s))` with more than 64 entries, and functions over more than 64 keys that do not start at 1: "a function over more than 64 values of one kind". `cloud/jit-representation` changes that storage.
- `[h EXCEPT ![n + 1] = @ + 1][n + 1]` with a `LET` function `h` of 70 keys: "unsupported construct".
- An integer wider than its register at a key TLC never evaluates.
- A definition that calls itself by 20 levels of two calls with different arguments: 250,000 nodes (v0.4.0: 9 s, 2.1 GB).
