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

# What multiplies the work

- SDP: every one of 72 successor walks copied each unchanged variable by itself (about 130,000 of 598,000 nodes), and the slot walk is written three times. Once that was gone, Cranelift took over 90 s on sets of 64 subsets of 32 records, moved field by field.
- AnomaliesCosmosDB: the copied `IF` continuations (1,754 calls of `ApplyTraceElement`), times the constant definition `AllTraces` evaluated again at each use (10,515 times, about 700 nodes each).
- BufferedRandomAccessFile: names an `INSTANCE ... WITH` substitutes are evaluated again at each use (`LogicalFileContent` 3,391 times in the property checks).

# State of each model (forced JIT)

- SDP_Attack_New_Solution_Spec: with `--seq-words 8`, TLC's exit 0, 2,881 / 6,826. 4.0 s and 254 MB: 0.17 of v0.4.0's time, 0.20 of its memory.
- SDP_Attack_Spec: with `--seq-words 4`, TLC's exit 12, DataAccessSafeLaw, 526 / 1,103. 3.3 s and 247 MB: 0.38 of the time, 0.29 of the memory.
- Without that option both stop with `encoding_overflow`: the guessed room for a sequence is too small. The retry that widens it is "Search again with a wider layout on overflow" on `cloud/jit-representation`. Both models need the two branches together; I did not copy the retry.
- AnomaliesCosmosDB: in work. Branches of conditionals in a row are joined where copying them outgrows the budget, and a definition that reads no variable is evaluated once.
- The other models: not fixed yet.

These times are of a build without LTO. The final table uses the release profile.

# Not mine, seen on the way

- `warpspec-cranelift`'s `compile_fail::a_probe_cannot_reach_a_verdict` fails on the untouched branch too (compiler wording of `probe_module_compiles_as_model.rs`).
