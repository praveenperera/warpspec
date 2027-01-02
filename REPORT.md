WORKING

# How much room a compiled value gets

## Setup
| Item | State |
| --- | --- |
| Clone | works, `cloud/jit-representation` at `7e32ce302` |
| Push | works (this file) |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, SHA-256 matches |
| Free disk | 58 GB |
| `cargo check --locked -p warpspec --tests` | 53.9 s |
| `jit-representation.tsv` | not on `cloud/data` |

## Before any change (`7e32ce302`, forced `--cpu-backend jit`)
| Model | v0.4.0 | `7e32ce302` |
| --- | --- | --- |
| `Ind`, `IndInt`, `Ninety` | 0, 61/61, 29/29, 91/91 | `encoding_overflow`, exit 1 |
| rows 1, 2 `RuntimeFcn` | expected answer | no answer within 25 s in a debug build, cause open |
| rows 3-6 | expected answer | a function over more than 64 values of one kind |
| rows 7, 8, 11, 12, 13 | expected answer | `encoding_overflow` |
| rows 9, 10 | expected answer | a state of 513 words |
| rows 14, 15 | expected answer | set size may exceed `-maxSetSize` |
| row 16 | expected answer | compiled register or storage capacity |

"Expected answer" is the exit code and counts of the brief's table. 

## Now
Pushed up to `d22ac054`. Done: the retry, rows 11 to 13, the fixed length (section 5), `-maxSetSize` (section 6), functions
over more than 64 keys, products a bound walks (row 16), a width for each slot (`Near512`), the first size of a guessed
set, and loops for values of many slots (sections 9 and 10).
**All 16 rows and `Near512` gave TLC's exit code, counts and depth in every mode asked for on `322a4bd9`.** They have to run
again on the final tree.

### Mistakes of mine that were on the pushed branch
| Commits | What was wrong | Fixed in |
| --- | --- | --- |
| `72af32b9` to `3c9fdf36`, about an hour | `SparseGuardedCup` stopped with "a state of 2201 words" | `3c9fdf36` |
| `b4b0e88f` to `d01f671a`, 11:18 to 12:08 UTC | `SparseComp`, `SparseGuardedCup`, `SparseInts`, `SparseUnion` stopped with "a state of 2182 to 2530 words": the number of members a set could be drawn from counted as a size seen. I pushed without `pipeline_parity`, which covers them | `d01f671a` |
| `97f764e7` to `c9e7e23c` | a debug line (`eprintln!("DBG ...")`) was printed | `c9e7e23c` |
| `97f764e7` to `4c3192cb` | states were reordered where that saved no word; three `warpspec-gen` tests caught it | `4c3192cb` |

`7e32ce302` is the base. An earlier timing of mine compared with a build that was not that commit. Those numbers are withdrawn
and appear nowhere below.

### Found now: sets of more than 4,096 members, a loss, open
A set known at compile time with more than 4,096 members is refused: "an interval of 10000 is too large", "a set of records of
10000 is too large". Of 23 small specs (interval and record set under `\in`, `\E`, `\A`, `CHOOSE`, `{x \in S : P}`, `\cup`, `\`, `#`,
`Cardinality`, in `Init` and in `Next`), v0.4.0's `jit` gives TLC's answer on 22 and runs out of time on one. This branch answers 7.
From the corpus: `LargeConst`, `CompactFull`, `WorkerFailures`, `ViewPressure`. The default check answers through the
interpreter. `--compact` stops. This is the next thing I work on.

### The rows on `322a4bd9`: exit code, generated/distinct/depth
TLC itself was run on all 17 models and agrees with the brief's table (`LockHS` and `MCPaxos` with the `tlapm` modules on
its library path). The states of each trace (rows 2, 4, 8, 10) are equal to
v0.4.0's and the interpreter's, value by value.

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

### State sizes against v0.4.0
`gen` on 937 corpus and regression models. v0.4.0 and this branch both lay out 712 of them, in 1559 and 1209 words in all. Against
`7e32ce302` none is wider. 31 are wider than in v0.4.0, **all far below 512 words**:
`MemberOrder` 5 to 37, `MemberSuffix` 5 to 37, `MemberSuffixView` 5 to 37, `SparseNested` 4 to 34, `SparseStoreWide` 2 to 24, `QuantPacked` 4 to 26, `SeqSubset` 1 to 20, `SlidingPuzzles` 1 to 19, `SlidingPuzzles_anim` 1 to 19, `CopySelect` 1 to 12, `SetUnrelated` 2 to 10, `RuntimeFcn` 2 to 9, `SparseMem` 6 to 12, `TraceValues` 2 to 8, `InternActionEarlyInv` 2 to 6, `SparseGuardedCup` 1 to 4, `SeqOfConstSet` 1 to 3, `SparseComp` 2 to 4, `MCCheckpointCoordination` 5 to 6, `MCEWD687a` 1 to 2, `APLamportMutex` 10 to 11, `IdentityInst` 1 to 2, `InternActionError` 1 to 2, `MixedKindLeaf` 1 to 2, `NestedHandles` 1 to 2, `SparseInts` 6 to 7, `SparseUnion` 4 to 5, `SymQueueGrow` 1 to 2, `VariantMsgs` 2 to 3, `PrunedTruncatedWide` 2 to 3, `SeqLimit` 16 to 17.
Since then a small set of many possible members is a set of bits again (`MemberOrder`, `MemberSuffix`, `MemberSuffixView` 37 to 5
words, and smaller `TraceValues`, `SetUnrelated`, `CopySelect`, `QuantPacked`). The table is of `322a4bd9` and will be made again.

### Neighbours of `Near512`
22 specs, compared with TLC on forced `jit`: slots at both ends, keys from 0, pairs as keys, counting down, every value replaced by
another slot's, `CONSTRAINT`, `SYMMETRY`, `VIEW`, a failing step, a violated invariant, a wide part beside Booleans, and the function in
a tuple, a record and another function. On `d22ac054` 20 agree, `SymKeys` and `ViewAll` among them. `Flip` (541 words) and `Sets`
(1,650 words) are refused, as in v0.4.0. 18 more specs of values with many slots agree on `jit`; `--compact` refuses the one
with a `VIEW`, as v0.4.0 does.

### Compile time
Values of many slots, debug build: the function in another function 41 s to 2.0 s, in a tuple or a record from no answer in 60 s
to about 1 s. Still slow: a `VIEW` over such a function spends 32.8 s in the LIR interpreter, which computes the initial views. **Open.**

The corpus, release build of `4d914623` against v0.4.0, while other builds ran: the 689 models both compile take 67.8 s in all
(v0.4.0: 179.1 s). Summed peak memory is 29,909 MB (v0.4.0: 27,081 MB). Slower than v0.4.0, in seconds: `PConProof` 1.11 to
4.26, `MCYoYoNoPruning` 1.48 to 3.39, `MCFlashWithMutexLive` 0.97 to 2.74, `RecTreeSplit` 0.04 to 1.03, `MCVoting` 0.45 to 1.34,
`SnapshotFold` 0.41 to 1.26, `VoteProof` 0.68 to 1.43, `MC` 1.09 to 1.75, `APFlashWithMutex` 0.30 to 0.90, `2PCwithBTM` 0.07 to
0.56. Whether any of it is this branch's needs the comparison with `7e32ce302`, which is being built.

`specs/regress/SnapshotFold.tla` stops on forced `jit` ("comparison of mixed value kinds"), as it did before these changes. v0.4.0
answers 1763/860/9. It belongs to the rule of mixed kinds.

Functions of 1,000 keys inside a tuple, a record, a set, another function, under `SYMMETRY` and `VIEW`, and with the domain
written as a product, a record set, a map, a filter, a union, a `LET` or a nested definition give TLC's counts on forced
`jit`. A set of such functions (`InSet1000`) is refused by the node budget; v0.4.0 gave no answer in 50 s either.
A literal of 1,000 rows took 24 s to compile, because the register allocator's time grows with the square of the values
live at once. Storing each part as it is evaluated brings it to 2.1 s.

**Losses against v0.4.0 that are open now**
- A function over 4,160 keys (`<<0..64, 1..64>>`): "the contexts of a bound of 4160 is too large". v0.4.0 answers 43/38.
  4,096 keys answer. The compiler lists at most `MAX_UNROLL` members.
- An intersection whose operand is a set read out of the state, such as `((1..3) \ {id}) \cap @` in an update or `x \cap S`
  for a bound `x`: "comparison of mixed value kinds depends on TLC's Java class order". TLC and v0.4.0 answer (55/27/5 and
  142/51/5 on the reduced specs). The stop is raised in `specialize/sets/members.rs` for a set whose lazy form the syntax
  does not tell (`SetVal::Opaque`, reached by `combine_sets`, `narrow_receiver`, `filter_by_set_val`), and `7e32ce302`
  stops the same way. `cloud/union-lazy-operands` is rewriting that code, so it is left to that branch.
- A state of more than 512 words on `rustc`: v0.4.0's `rustc` answered one, `7e32ce302` and this branch refuse it. The
  `Width` spec that showed this needs 33 words now and answers 3/3/3 on `jit` and `rustc`, where v0.4.0's `jit` refused it
  at `--int-bits 32`. `PastWidth` (537 words) takes its place in the tests of the limit.
- `tests/check.rs`, both already so at `7e32ce302` and not caused here: `a_model_value_key_on_an_initial_tuple_is_tlcs_error`
  (v0.4.0 exits 75, this branch stops) and `random_walks_check_several_temporal_properties` (the walks refuse it).

What TLC counts against `-maxSetSize` (TLC runs at 11 to 18, and the bytecode of the set classes): the limit in force is
`max(10, n)`. A union lists the receiver's entries, repeats included, and then each member of the other operand that is
not listed yet. A mapped set lists one entry for each binding. A difference walks only its left operand, and an intersection
one of the two, so neither adds entries. An operand that fails does so before the union lists anything.
WarpSpec gives TLC's answer or error at each limit tried, or its own typed stop where a receiver is only bounded and the
limit lies between its members and that bound. It never reported TLC's error where TLC answers.

Universes of 255, 256, 257 and 1,001 new members give TLC's counts on forced `jit`. At 3,999 the node budget refuses
the set constructor before any search. v0.4.0 gave no answer within 40 s at 1,001 or 3,999.

`RuntimeFcn` (rows 1, 2) stopped or ran out of time for three reasons: the 3,093 keys were listed again for each of
8,039 temporaries, each possible key had its own piece of unrolled code, and a record key was compared with every key in
code. A loop puts one key at a time now and a table finds the slot. A debug build takes about 15 s, nearly all of it
compiling, and v0.4.0's release build 0.2 s. The release comparison is still to be done.

Neighbours of a function over `{p, q}` with 64, 65, 129 and 1,000 possible keys (22 shapes: read, `EXCEPT`, `IF` with another
domain, `@@`, `CHOOSE`, in a tuple, record, set and function, tuple, record and set keys, mixed values, `SYMMETRY`, `VIEW`,
a failing body, a missing key, a violated invariant). Sizes 65 and 1,000 were compared with TLC on `jit`, `interp`,
`auto`, `--compact` and `--spill`. All agree except:
- `{f} \subseteq {g, <<2>>}`, a set with a function and a tuple in it: "TLC's order cannot compare every pair of its
  members" on forced `jit`, `--compact` and `--spill`. TLC and v0.4.0's `jit` answer 38/21/7. It is the same with 64 keys and at
  `1711d2a5`, so no size is involved. **A loss, open**, and it belongs to the rule of mixed kinds in a set.
- `VIEW` of such a function is refused on forced `jit`. v0.4.0 refused it too. The default check answers.

`[g EXCEPT ![1] = g[2]]` on a function of functions whose domain is read at run time stops with "unsupported construct in
compiled model", with 64 keys as with 1,000, and did so at `7e32ce302`. TLC and v0.4.0 answer 49/20/7. It is the same rule
as `FixInSet` below, not a size.

## Expectations put back
- `tests/check.rs`: `a_wide_frontier_spills_within_a_byte_budget` runs `WideFan` on `jit` again, plain and spilled, beside the
  generated spec that took its place. `WideFan` takes 256 words now (v0.4.0: 342), so the generated spec stays for the
  3 KiB state the test is about.
- The test that expected `WideTrace` and `WideMax` to stop expects TLC's answers on `jit`, `rustc`, `interp` and the default
  check, `WideMax` also runs under `--compact` and `--compact --spill`, and `Width` answers on each backend.

## Test fixtures changed
- `Wide512` and `Wide70` in `tests/check.rs` were 511 and 69 words once a length that never varies took no room. They have a few
  more entries so they still fill 512 and 70 words. The assertions are as they were.

## Decisions so far
- The retry has one owner, `src/dispatch/widen.rs`. A compiled search is denied every effect, so a discarded search
  has printed and written nothing. Startup runs once and is kept.
- The layout says which sizes it guessed (`Guesses`). A store that overflows names its variable, and only that
  variable's guesses grow. Where nothing is named (a value an invariant or an intermediate sequence computes), every
  guess grows at once, then each alone.
- The wider model is compiled before the stopped search is dropped, so a check no wider layout holds still ends in
  the same typed stop.
- `--checkpoint` and `--recover` keep the stop v0.4.0 had: saved states have the first layout.
- The default check widens on the JIT before it turns to the interpreter, as v0.4.0 did
  (`tests/tier0.rs` of v0.4.0 asserts it).
- `LockHS` (row 12): an action handed to an operator as an argument, `NoStutter(l1(self))`, lost its assignments when
  the layout was inferred, because only the argument's own text was searched for primes and not the definitions it
  calls. Ten small specs (`tests/specs/inferred/Act*`) cover calls, `LET`, `LAMBDA`, `IF`, `Init` and `SYMMETRY`. All ten
  stop on forced `jit` without the fix and give TLC's counts with it.
- A set that never has a member has no form for one, so converting a set of tuples to it declined the model
  (`tests/specs/SparseTupleTransientUnion.tla`, 2/1/1 in TLC and v0.4.0, a stop at `7e32ce302`). Only an empty set converts
  now and any other is a checked stop.
- Rows 11 and 13: see section 2 of the design. Eleven small specs (`PickSubset*`, `New*`). Ten stop without the fix;
  `PickSubsetView` was answered before too and is kept as a neighbour.

- A variable whose values all have one length has the shape of a tuple for the compiler too. Without that, an EXCEPT
  on a 1,024-entry sequence tested for a key that is always there and decoded the whole value.
- A *stored* map whose domain changes and has more than 64 possible keys stays an interned value, as it is today. That limit
  chooses between two forms that both answer on the CPU; it causes no stop.
- A function in a register is a sorted list only where that takes less room than a slot for each key, and only past 64
  keys. `RuntimeFcn` itself keeps slots: its set of messages is stored as bits and has no smaller proven size.

## Losses found that belong to another rule
- `x \cup {[s EXCEPT ![i] = v]}` for `s` taken from a set (`FixInSet`, `QOne`): v0.4.0 and TLC answer 25/20 and 13/4,
  this branch stops with "unsupported construct in compiled model" on forced `jit`. The compiler refuses because TLC
  may hold the member as a function it has not converted ("EXCEPT on a possibly unconverted lazy function" in
  `specialize/value/update.rs`). No size is involved. Differences of mapped sets that hold such a function (`DfFun`,
  `DfRep`, `DfRight`, scratch specs, 2/2 in TLC and v0.4.0) stop the same way. Left for the work on function forms.

## Checks so far
On the first commit, built alone in its own worktree unless marked:

| Check | Result |
| --- | --- |
| `cargo fmt --check`, workspace clippy with `-D warnings` | clean (clippy also covered the `LockHS` change) |
| `warpspec` unit tests | 198 passed |
| `tests/widen.rs` | 25 passed |
| `tests/schema.rs` | 26 passed |
| `tests/compiled_stop.rs` | 1 passed |
| `tests/dispatch_soundness.rs`, `tests/dfid.rs`, `tests/cold_selection.rs` | 11, 41 and 5 passed, before the last edits to other test files |
| `tests/tier0.rs` | 42 passed |
| `tests/check.rs` | every test run: 225 passed, 2 failed (both fail the same way at `7e32ce302`, see the losses). Later commits reran only the tests they touch |
| `warpspec-gen`, 21 suites, on the `-maxSetSize` commit | passed, `pipeline_parity` among them; `io_replay` and `pipeline_init` need a run outside the worktree |
| `tests/set_room.rs`, `tests/inferred_layouts.rs` on that commit | passed |
| `warpspec-cranelift` `compile_fail` | 1 failed: this machine's `rustc` words one diagnostic differently from the stored text; the changed file is not involved |

| `2b113a69` (its tree before a change of one fixture) | `schema`, `bag_bounds_parity`, `v050_boundary_parity`, `trap_reasons` passed |
| State sizes, 937 corpus and regression models, `gen` before and after functions over 64 keys | 1,649 words to 1,642 in all, none wider, two more models compile |
| A checkpoint saved by a `7e32ce302` build | refused by the new build ("of a different model"); one saved by the new build resumes |

| `d22ac054`: `tests/set_widths.rs`, `tests/slot_widths.rs`, clippy of `warpspec-gen` with `-D warnings` | 6 and 9 passed, clean |
| `4d914623`: `warpspec-cranelift`, all suites | passed except `compile_fail` as above |
| `d22ac054`: `warpspec-gen`, all suites | running, no failure so far |

## Not run
xtask clippy, `check-arch`, `check-internal-ids`, `soundness_audit` modules, the corpus comparison of compile time and
memory.
