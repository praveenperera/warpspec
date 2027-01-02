READY: b1a33c5806686b16ad587d9cc62f7431ea550aea
Mode: 1 "permissionMode":"auto"

# One rule for comparing any two values

Plain commits on `cloud/jit-comparisons`, no merges and no rewritten history. The design is in `DESIGN.md`.

## Messages from the root

- **Merging.** I merge nothing. The earlier plan, to merge `cloud/union-lazy-operands` here, is dropped.
- **L96 (`Cardinality(UNION {{<<n>>}, {[a |-> n]}, {{n}}}) = 3`, the KindMixedSet case): answered.** Exit 75, 1 generated, 1 distinct, depth 1, as TLC and v0.4.0, on `jit`, `--compact`, `--spill`, `interp` and the default. `a7e7521cc`, which you merged, already answers it on `jit`. If the merged tree stops there, the stop comes from the merge. 17 neighbours are right in the same five modes: other orders, two of the three members, `\cup` and a written set in place of `UNION`, one level deeper in a tuple, a record, a set and a function, tests by `\in`, `\E` and `#`, and an error two states later. They are `a_union_of_unlike_members_fails_where_tlc_sorts_it` in `tests/soundness_audit/unlike_values.rs`.

## Wrong answers fixed since the merge of `a7e7521cc`

| Input | TLC | v0.4.0 | Before | Now | Commit |
|---|---|---|---|---|---|
| A VIEW with `{FALSE, 1}` | 75 | 75 | 0 on `jit` | 75 | `aa21cc52` |
| `1 \in TLCEval({1, "a"})` and other constants without an order under `TLCEval` | 75 | 0 | 0 on `jit` **and the default** | 75 | `5019977c` |
| `Assert(FALSE, {x, TRUE})` | 75 | 14 | 14 on `interp` and the default | 75 | `6e0f306a` |
| `Len({x, TRUE})` in `Next` | 75 | 75 | stop of the default ("admission mismatch") | 75 | `2edcd4f4` |
| `[b : {"bad"}, a : {1}] # [b : {0}, c : {1}]` | 75 | 75 (stopped on the rerun) | 0 on `jit`, a violation in `pipeline_analysis::a_compiled_answer_is_tlcs_or_none` | 75 | `6cf2adc8` |
| `<<SUBSET {x, "a"}, 2>>[2] = 2`, `Len(<<[{1} -> {x, "a"}]>>) = 1` and 40 more: a set TLC never lists | 0 4/3 | 0 4/3 | false claim of 75 on `jit`, which also stopped the **default** on some runs ("compiled evidence differs from the started interpreter") | 0 4/3 | `e3e44f02`, `b55ab03a` |
| `LET f == [s \in (SUBSET {1}) \cap [{1} -> {}] |-> x] IN ([f EXCEPT ![{5}] = 5] = f \/ TRUE)` | 75 | stopped | 0 5/3 on `jit` | stops; 33 of 37 neighbours answer 75, 14 did before | `e3e44f02`, `b35e94a8` |
| `y' = SUBSET {0, "a"}` in a successor or an initial state that a CONSTRAINT prunes | 0 3/2 | 0 3/2 | false claim of 75 on `jit`; for an initial state it stopped the **default** | 0 3/2 | `b35e94a8` |

## What these commits close

| Commit | What it does |
|---|---|
| `aa21cc52` | **wrong answer before**: a VIEW such as `{FALSE, 1}` passed on `jit`. TLC sorts the whole successor, also what a VIEW leaves out, and then the whole VIEW. A variable left unchanged is not sorted again |
| `d6a39ecf` | TLC asks whether a product, a set of records or of functions is empty before it sorts a factor. `{} = ({FALSE, x} \X {})` and 44 neighbours stopped |
| `4ba63489` | `{[z EXCEPT !.q = 1] : z \in x}` for a set `x` in the state, a common form, stopped (`x_ExH`, `xi_*`, `xj_*`). Also a key of another kind than the function's |
| `5305ddd5` | the interpreter accepts a compiled stop at a successor TLC cannot sort. Runs ended with "admission mismatch" |
| `c5b89a34` | the interpreter finds an empty range before it sorts the domain |
| `cf6b25fc` | `SymOtherType` was expected to stop. It answers as TLC and v0.4.0 do, 13/3 depth 2 |
| `9cf90a33` | the refusal of a handle order under VIEW has its typed reason again (`SymmetryViewOmitted` failed before) |
| `a70b9d78` | clippy: wildcard arms and two more lints left by earlier commits of this branch |
| `f848f101`, `c32ec047`, `c0133463` | tests: the v0.4.0 assertions of `fingerprint.rs` are back, and the new module `unlike_values` |
| `b90cf0f5` | a set its program could not sort is restored from a snapshot as it was |
| `7ac24496` | `{s \in {{x, 1}, {"a"}} : ...}` ended with "compiler defect: InvalidSet" |
| `f14b9d1e` | `[d1 -> r] = [d2 -> r]` asks the right one of the two domains |
| `2edcd4f4` | false claims on `jit`, which stopped the **default** engine too, in three places. (1) An error that prints a set sorts the set first, so `Len({x, TRUE})` in `Next` is exit 75, not the method's 255. (2) A domain, a function's keys and a set of functions stay as written until TLC lists them: `<<DOMAIN [z \in {x, "a"} \|-> 1], 2>>[2]` is `2` (v0.4.0 wrongly 75), `Cardinality([{x, TRUE} -> {1}])` is 1. (3) `f @@ g` asks each key of `g` about those of `f` through `Compared`, so unlike keys give TLC's 75 in place of a stop |
| `8cdc1040` | 24 rows for the above in `unlike_values` |
| `22d95aba` | a value of the state that `jit` converted was no longer known to be sorted (`SymMapBag` stopped) |
| `ffbbe15f` | `TLCEval([k \in S \|-> e])` is held listed, so its keys are in TLC's order |
| `6e0f306a` | two sets of functions, records, tuples or subsets compare by the sets they are made of, as TLC's `equals` does, and by their members where TLC listed one. Where both give one answer, that is the answer: `[1..1 -> 0..1] # [1..1 -> BOOLEAN]` is TLC's 75 in place of a stop |
| `5019977c` | the constant that `TLCEval` keeps is sorted |
| `5fdbbafd` | a constant such as `{([a \|-> 1] :> 1) @@ (<<>> :> 2)}` beside a state value ended with "compiler defect: the LIR module does not build". The arena of the program now takes each constant as the compiler lists it |
| `6cf2adc8` | **wrong answer before**: two sets of records compare name by name, and the sets of the fields before the first name that differs are compared too |
| `e3e44f02` | **false claim before**: a set of functions, records, tuples or subsets over a set TLC cannot sort is an error only where TLC lists it. `\cap` and `\` ask their right operand about members and never list it |
| `b55ab03a` | such a set is a value of its own (`Node::Unlisted`). A program may keep it in a tuple, a record, a function or a set and pass it on. Listing, counting or printing it is TLC's 75. Comparing it with another set declines |
| `8e55bb71` | `lazy_fingerprint`: `NestedCap`, `NestedDiff` and `DelayedNested` were expected to stop on `jit` and now answer as TLC and v0.4.0 do |
| `694b9053` | `EXCEPT` with a number or a name as its key, on a function whose form is known only at run time: every form answers alike, so no stop (`ea_MkkA`, `ea_MkkS`, `ea_MkkT`, `eb_IwIvk1`, `eb_IwIvkA`, `eb_TeRck1`, `eb_LeRck1`). A state holding a set such as `{<<>>, [a \|-> 1]}` is decoded in the order the model listed it; `jit` ended with "compiled search lacks matching run evidence" |
| `c7d53ce3` | `Assert(FALSE, m)` with a message TLC cannot sort is TLC's 75, 76 in `Next` (`EC_asrt`). Such a set compared with a set TLC lists is TLC's error |
| `b35e94a8` | a value assigned to a variable stays as written until every constraint has let the state through. An `EXCEPT` asks the domain of a function TLC keeps as written about the key, without listing it |
| `f07d6389` | two unit tests that expected a stop where TLC's error is now given |

## Where it stands

Rows that match TLC in exit, generated, distinct, depth, trace and printed lines, of the 92 (the 91 of the brief, the configurations of `MapClash` counted apart), measured on the code of `694b9053`:

| Engine | Right |
|---|---|
| forced `jit`, alone and with `--compact` and `--spill` | 88 |
| `interp`, default, `--slots` | 92 |

| Row that stops on `jit` | TLC | v0.4.0 `jit` | Why |
|---|---|---|---|
| `inline/OutputA`, `inline/OutputB` | 75 1/1 | 0 2/1 (wrong) | compiled prints, which another branch owns |
| `inline/SubOrder` | 0 2/1 | 75 (wrong) | the order of the keys decides, see "TLC's answer changes" |
| `inline/FilterOrder` | 0 2/1 | stopped | same |

About 1,900 neighbours of my own on `jit` and the default, 700 of them on `interp`: no wrong answer but the exit codes named under "For the project owner".

## Losses still open

v0.4.0's forced `jit` gives TLC's whole answer and the branch stops. The default answers all of them. Found by comparing 1,100 specs of my own with TLC and v0.4.0. None is an expected stop I ask to keep, except the group "for the project owner".

00. Around a set TLC never lists (`SUBSET {x, "a"}` and the like, 830 rows of my own). `UNION {S}` that nothing reads (`*_unn`, TLC 0); two such sets of different kinds compared inside a tuple, `<<[{1} -> {x, "a"}]>> = <<SUBSET {1}>>` (TLC 75); `(SUBSET {x}) \cap ({x} \X {x})` assigned to a variable (`pc/?C`, `?M`, `?U`, TLC 0 when pruned, 75 when kept); `{} \X C` and `[{} -> C]` where `C` is an intersection that fails (`EmptyFactorProduct`, `EmptyDomainFuncSet`); `[{1} -> {2}] \cap [{1} -> {x + 2, "a"}]` (`D30`, "no bound proves").

000. `EXCEPT` on a function with a kept domain behind a `LET` name: `LET f == [s \in (SUBSET {1}) \cap ({1} \X {1}) |-> x] IN ([f EXCEPT ![{}] = 5] = f \/ TRUE)` (TLC and v0.4.0: 75 1/1). `jit` stops with "EXCEPT without a fresh, repeatable lazy function domain". Written in place it answers 75.

0. Keys or entries of a function that fail only if TLC builds it, inside `IF`, `EXCEPT`, a tuple or a `LET` (`FE_*`, `FG_*`, `FK_exc`).

1. A VIEW with a set of two kinds built at run time: `<<{FALSE, x}, x>>`, `{FALSE, x}`, `{{FALSE, 1}}` beside a state value, `{FALSE} \cup {x}` (`Wb0`, `Wc0`, `Wj0`).
2. `EXCEPT` with a key of another kind on a function bound from a set of one that TLC never listed, `\E z \in {[s \in SUBSET {1} |-> 0]} : y' = [z EXCEPT ![1] = x]`: `ec_Lzk1`, `ec_LzkA`, `ed2_Lzk1`, `ed2_LzkA` (TLC 75).
3. Two products of one size whose members do not compare: `<<{x,2} \X {"a","b"}>> # <<{x,2,3,4} \X {5}>>` (`c_LazyKey`, `c_LazyProdN`, `c_LazyProdS`).
4. `~IsInjective(20 :> x @@ 10 :> TRUE @@ 30 :> 1)` (`g_InjOrdD`), where the order of the keys decides.

5. A bound or `LET` value of two kinds under `TLCEval`: `1 \in TLCEval({y, "a"})` (TLC and v0.4.0: 75) and `LET k == 1 IN ... TLCEval({k, "a"})`.

### For the project owner: TLC's answer depends on how it holds the value

- **Keys that compare in one direction only.** `[a |-> 0].equals(<<0, 0>>)` is false and `<<0, 0>>.equals([a |-> 0])` is an error. `DOMAIN (([a |-> 0] :> x) @@ (<<0, 0>> :> x)) # {}` is 75 in TLC and v0.4.0. `Len(<<([a |-> 0] :> x) @@ (<<0, 0>> :> x)>>) = 1` passes in both. Which of the two it is depends on whether TLC had sorted the keys before, and so on what it evaluated earlier (`maps::insertion_order_immutability_and_runtime_class_parity` has 23 such specs, where v0.4.0 was wrong on 7). Forced `jit` stops, the default answers. Tests: `KeyRecordTuple`, `EagerRecordTuple`, `RuntimeImageOutOfOrderEq`, `BothArms`.
- **Described sets whose two comparisons differ.** `[1..2 -> {0}] = [BOOLEAN -> BOOLEAN]` is an error by parts and false by members. Forced `jit` stops where it cannot tell whether TLC listed one (`KeySetRange`, `EagerSetDomain`, `dq/G1`, `G2`, `G3`, `G12`).
- **Equal functions held in two key orders** (`eqf/Q1`, `Q3`, `Q5`).

### Needs compiled prints (another branch)

`inline/OutputA`, `inline/OutputB`, `PrunedCap`, `PrunedConst`, `PrunedGuarded`, and `Assert` with a message that is known only at run time and holds a set.

TLC's exit for an initial state that holds `SUBSET {0, "a"}` is 255, an exception nothing catches while it prints the state. `interp` and the default report 75 with the same message. This is older than the branch, and it is a Java crash, so I left it.

`interp`, and so the default, stops on `m_SrcC`, `m_SrcD`, `m_SrcK` and `m_SrcO` (a set TLC holds sorted or not by its history; v0.4.0's counts differ from TLC's there).

## Checks

Each row names the commit the check ran on. A check that has not been repeated on the `READY` commit says so.

| Check | Result | Ran on |
|---|---|---|
| The 92 rows on `jit`, `interp`, default, `--compact`, `--spill`, `--slots` | 88 right on `jit`, `--compact` and `--spill`, 92 on the other three, no wrong answer | `4b5f5fb9` |
| My 183 rows around described sets and the 32 rows of the r32 list, `jit` and default | no wrong answer, no false claim | `4b5f5fb9` |
| `cargo xtask check-arch`, `check-internal-ids` | pass | `4b5f5fb9` |
| `cargo fmt --all -- --check` | pass | `b1a33c58` |
| `soundness_audit` `lazy_fingerprint` | 18 of 18 pass | `b1a33c58` |
| `soundness_audit` `evaluation_order` 212, `lazy_union` 36, `lazy_apply::an_empty` 2 | pass | `4b5f5fb9` |
| `soundness_audit` `unlike_values` | 101 of 103. The two that failed were new tests of mine with the function behind a `LET` name. `jit` stops there and v0.4.0 answered 75, so it is a loss, listed above. The two tests now write the function in place, which passes as a run of the program; they have not run as tests since. A repeat of its 103 tests is running. | `4b5f5fb9` |
| `soundness_audit` `gen_error_class` 46, `op_error_class` 8, `value_order` 21, `temporal_shape` 22, `stored_sets` 15, `lazy_set_ops` 3, `maps` 14, `sorted_domains` 1, `membership_eval` 16 | pass | `b55ab03a` |
| `warpspec-gen` `--lib`, `pipeline_specialize` 45, `pipeline_analysis` `a_compiled…` | pass | `b35e94a8` (the last), earlier ones before it |
| `warpspec-value`, `warpspec-intern` | pass | `b55ab03a` |
| `warpspec-lir` `lazy_union`, `rust_emit` | 2 and 19 pass | `b1a33c58` |

**How the audit ran.** The `rustc` rows of these filters ran on `jit` through a wrapper, to save the time of a build per row. No real `rustc` run has been made on these commits. `bag_dispatch` is 13 of 15 this way, and the two that fail (`function_graphs_match_tlc`, `only_the_matching_count…`) ask for a `rustc` build by name.

The difference between `4b5f5fb9` and `b1a33c58` is the reason of a stop, no answer.

**Not run on this commit:** workspace clippy (clean on `f62dd17a`), clippy of `xtask` (fails at `xtask/src/sentinel.rs:518` under the compiler here, a file this branch does not touch), the rest of `pipeline_analysis`, `pipeline_e2e`, `warpspec-interp`, `warpspec-tlc-value`, `warpspec-cranelift`, `warpspec-ptx` (running: its `trace_sim` holds a constant I changed), root `check` beyond 20 tests, compile time and memory against `7e32ce302`, every real `rustc` build, every GPU run.

**Cannot run here:** nine `warpspec-lir` `diff_fuzz` tests, which need the address sanitizer library (`libclang_rt.asan`). The package cannot be installed on this machine.

**Stop reason.** `PrunedCup` in `crates/ptx/fixtures` stops as before on the compiled kernels. The reason is now "set order" and no longer "mixed kinds", the same as the audit tests give for the same set written in place. I changed the constant in `crates/lir/tests/lazy_union.rs` and `crates/ptx/src/tests/trace_sim.rs`. TLC answers this spec, v0.4.0's compiled search did not.

## Next, in order

The losses above, then root `check`, the filtered `soundness_audit` modules, compile time and memory against `7e32ce302`, and the documentation and changelog.


## Commits of the earlier session, oldest first

The branch started at `7e32ce302`.

| Commit | What it does |
|---|---|
| `996ac90bf` | `compare` in `crates/value/src/canon/order.rs`, the one owner |
| `9044b60e0` | `Held` (`crates/value/src/operation.rs`): which classes TLC may hold functions in |
| `ea9fe437c` | a set TLC cannot sort is a value, `Node::Unsorted`; the error comes only from what sorts it |
| `02600389a` | every comparing arena call takes `held: u32` |
| `19e1b5e1b` | one `injective` for `IsInjective` |
| `a7f6e4699` | functions compare in key order |
| `1b0d62376`, `cf88ca99a` | typed model values: sets TLC cannot sort, registers for values of several types |
| `735c30346` | what an Init function was built by |
| `3f7a04143` | `UNION` is listed at once only where all members are listed sets |
| `b439e2960`, `95580b0a4` | the interpreter repeats `FcnRcdValue.sort` on the keys of a function (wrong answers before) |
| `31034e81a`, `77115257d` | tests of the value, intern, tlc-value and cranelift crates; `IMPORT_HASH` is now `0x83ae_dbfe_5a1f_ee65` |
| `b6fca9a35` | a second `EXCEPT` update at a field of a record held whole; `SelectSeq`/`SubSeq` without a known bound build their result in the arena (`Room` in `specialize/value/access.rs`) |
| `bff592d49`, `a7e7521cc` | `crates/gen/tests` expect the answers that came back |

## TLC's answer changes with a meaningless edit

Each pair was run in TLC. Each stops on `jit`; `interp` and the default answer. The project owner decides; I have marked none as an expected stop for that reason.

| Spec | TLC | After the edit | TLC |
|---|---|---|---|
| `~IsInjective(20 :> x @@ 30 :> 1 @@ 10 :> TRUE)` | 0 | `20 :> x @@ 10 :> TRUE @@ 30 :> 1` | 75 (v0.4.0 answered this one) |
| `Absent(P) == [a \|-> 1] \notin P /\ Cardinality(P) = 2` with `{<<x, 2>>, <<2, 3>>}` | 0 | the two conjuncts swapped | 75 |
| `x \ {zz}` with `x = {A_1, zz, 1}` a state value | 0 | the same set written in place of `x` | 75 |
| `[k \in d \|-> 0] /= <<0>>` with `d = {m}` | 75 | `<<0>>` written `[i \in {1} \|-> 0]` | 0 |

## Decisions and reasons

- **One owner, closed type.** `Compared {Less, Equal, Greater, Fails, Unfixed}`; only `Unfixed` lets a caller refuse. Receiver and argument are separate parameters, as TLC's answer can depend on which is which.
- **Sets.** Every pair adjacent in TLC's sorted output was compared directly, so a pair of neighbours that never compares fails every sort. A pair further apart decides nothing by itself: then the order written decides and the result is `Unfixed`.
- **A set never sorted raises nothing**, hence `Node::Unsorted`; `\in` walks it from the start.
- **A sort may treat every set as listed.** `SubsetValue` compares bases, which gives the same first difference; all other lazy sets convert and list.
- **`x \ {zz}` on a sorted state set is refused on `jit`**: TLC keeps the "sorted" mark of the source, which is normalization history (AGENTS.md keeps that out of the compiler).
- **Interpreter key sort raises at once**, not when the function is next used: deferring gave the right error but one generated state too many.
- **`SelectSeq` result in the arena** rather than a raised limit: no stored form bounds it.
- **`MapTupleModelConst`, `MapSortIntervalModel`, `MapSortShapesMixed` stay stops on `jit`.** The `.tsv` says `MapTupleModelConst` must answer 75, but v0.4.0's own test expects an encoding overflow there and its binary stops. TLC's answer depends on the form of an equal function (last row of the table above).

## What the code does not show

- TLC `ValueVec.sort` is a binary insertion sort with the inserted element as receiver; `FcnRcdValue.sort` first compares key 0 with every other key, then insertion-sorts, so it can fail on a set that sorted. `{A_1, zz, 1}` sorts (`zz` is an untyped model value), `[k \in {A_1, zz, 1} |-> 0]` fails.
- `member`: sorted set, binary search, element is receiver; unsorted, linear, member is receiver.
- A `RecordValue` receiver converts its argument with `toRcd()` first; tuple and listed function receivers accept any function. A function on an interval compared with an equally large listed one fails on a key that is no integer.
- `EXCEPT` at a name on the empty function: the tuple form fails, the listed form is unchanged. So that operation traps (`MapStopExceptEmpty`, `x_ExF`).
- `--compact N` stops when N buckets are too few. That is no defect.
- Memory: heavy runs beside each other make WarpSpec stop with "the search held 0 MiB more resident memory ...". Such a stop says nothing about the code.
- In the harness, do not bind a variable named `m`: it clashes with the constant and TLC rejects the spec.

## The four v0.4.0 tests of `jit-comparisons.tsv`

| Test | What became of it |
|---|---|
| `members_are_found_among_values_that_do_not_all_compare` | back in `crates/intern/tests/semantics.rs`, with TLC's answers |
| `sets_whose_neighbours_do_not_compare_survive_a_checkpoint` | back in `crates/intern/tests/checkpoint_symmetry.rs`; its difference `{a_1,z,1} \ {z}` is refused, see decisions |
| `comparisons_whose_order_tlc_keeps_apart_stop_the_run` | now `comparisons_of_unlike_keys` in `crates/gen/tests/maps.rs`, with the missing `MapSortShapesMixed` case; `MapTypedKeysOther` and `MapTupleSourceSet` now answer |
| `constant_view_deep_normalize_and_fingerprint_match_tlc` | back in `tests/soundness_audit/fingerprint.rs`: forced `jit` and `rustc` answer every constant VIEW again, passes and exit 75 |

Other tests renamed or replaced: `a_collection_of_members_that_do_not_all_compare_is_declined` (intern) by the first test above and the new `typed_model_values_are_found_beside_an_untyped_one`; `collections_whose_members_do_not_all_compare_are_declined` is `sets_tlc_cannot_sort_are_admitted_as_written` (tlc-value); `receiver_dependent_pairs_answer_where_no_class_changes_the_answer` (tlc-value) and `a_set_of_two_values_is_sorted_exactly_when_they_compare` (value) are new names; `interval_replacements_and_typed_model_mismatches_still_decline` is `..._fail_in_init` (gen). Deleted: the `lower/rep` unit test `canonical_declines_incomparable_values_without_a_total_order`, whose refusal is gone. I have not named a test that protects it now: do so, or add one.

## Messages after the brief

Only one, an automated message asking for this handover: start nothing new; stop checks needing more than 5 minutes; commit and push work in progress; rewrite this report for a reader without this session's memory, with first line `HANDOVER: full commit SHA` if the work is not finished; push the report last and then nothing more, since another session then writes to this branch. No other task and no answer came.

## Tools

Setup used here: TLC built from source at the revision of the nightly workflow, v0.4.0's release binary, and `https://github.com/tlaplus/Examples` at `286420be1` in `corpus/examples` (ignored by git). `tools/*.jar` are ignored too.

```sh
set -x
S=/tmp/claude-0/s/119018908573/scratchpad
cd $S/tlc
REV=faafd1753ce53f89ea378419a697cfd2c905f3b7
mkdir -p src && cd src && git init -q . && git fetch --depth 1 https://github.com/tlaplus/tlaplus $REV && git checkout -q FETCH_HEAD && cd ..
curl -fsSL --retry 3 -o ant.tgz https://archive.apache.org/dist/ant/binaries/apache-ant-1.10.15-bin.tar.gz && sha512sum ant.tgz && tar xzf ant.tgz
curl -fsSL --retry 3 -o CommunityModules-deps.jar https://github.com/tlaplus/CommunityModules/releases/download/202612012002/CommunityModules-deps-202612012002.jar; sha256sum CommunityModules-deps.jar
cd $S/v040 && curl -fsSL --retry 3 -o w.tgz https://github.com/praveenperera/warpspec/releases/download/v0.4.0/warpspec-v0.4.0-x86_64-unknown-linux-gnu.tar.gz && tar xzf w.tgz && ls -R | head -30
echo FINISHED
```

`cmp.py ROWSFILE` compares TLC, v0.4.0 and the current build; it prints only rows that are not right in every mode (`ALL=1` prints all). Environment: `M` modes, `J` jobs, `V` message length, `NEW` binary. Set its `S` to your own directory, which needs `h/` and `v040/warpspec`.

```python
#!/usr/bin/env python3
"""cmp.py ROWS [--modes a,b] [--ref] : compare TLC, v0.4.0 and the current build"""
import sys,os,json,subprocess,re,shutil,tempfile,hashlib
from concurrent.futures import ThreadPoolExecutor
S="/tmp/claude-0/s/119018908573/scratchpad"; R="/home/user/warpspec"
NEW=os.environ.get("NEW",R+"/target/debug/warpspec"); OLD=S+"/v040/warpspec"
def paths(row):
    f=row.split(); n=f[0]
    if n.startswith("inline/"):
        d=f"{S}/{n}"; t=[x for x in os.listdir(d) if x.endswith(".cfg")][0][:-4]
        return f"{d}/{t}.tla",f"{d}/{t}.cfg"
    if n.startswith("case/"):
        d=f"{R}/tests/specs/tlc/cases/{n[5:]}"; return d+"/M.tla",d+"/M.cfg"
    if n.startswith("/"):
        c=f[1] if len(f)>1 else n[:-4]+".cfg"; return n,c
    d=f"{R}/specs/regress"; c=f[1] if len(f)>1 else n
    return f"{d}/{n}.tla",f"{d}/{c}.cfg"
ENV=dict(os.environ,CUDA_VISIBLE_DEVICES="",WARPSPEC_NO_GPU="1")
def ws(binary,tla,cfg,args,timeout=120):
    tmp=tempfile.mkdtemp(dir=S+"/h")
    try:
        a=[x.replace("@T",tmp) for x in args]
        p=subprocess.run([binary,"check",tla,cfg,"--cpu","--threads","1","--json","--cache-dir",tmp+"/c"]+a,capture_output=True,text=True,env=ENV,cwd=tmp,timeout=timeout)
        try: v=json.loads(p.stdout)
        except Exception: return {"exit":p.returncode,"raw":(p.stdout+p.stderr)[-400:]}
        st=v.get("stats") or v.get("stopped_bfs") or v.get("compiled_bfs") or {}; e=v.get("error") or {}
        tr=v.get("trace"); 
        return {"exit":p.returncode,"gen":st.get("states_generated",st.get("generated")),"dist":st.get("distinct_states",st.get("distinct")),"depth":st.get("depth"),"kind":e.get("kind"),"prop":v.get("property") or e.get("property") or (v.get("violation") or {}).get("name") if isinstance(v.get("violation"),dict) or v.get("violation") is None else str(v.get("violation")),
          "trace":[s.get("vars") for s in tr] if tr else None,"prints":v.get("prints"),"msg":e.get("message"),"result":v.get("result"),"stats":st,"violation":v.get("violation"),"backend":v.get("backend") or v.get("engine")}
    except subprocess.TimeoutExpired: return {"exit":"timeout"}
    finally: shutil.rmtree(tmp,ignore_errors=True)
def tlc(tla,cfg):
    key=hashlib.sha1((tla+cfg+"".join(open(os.path.join(os.path.dirname(tla),x)).read() for x in [os.path.basename(tla)])+open(cfg).read()).encode()).hexdigest()
    c=f"{S}/h/tlc-{key}.json"
    if os.path.exists(c): return json.load(open(c))
    tmp=tempfile.mkdtemp(dir=S+"/h")
    env=dict(ENV); env.pop("JAVA_TOOL_OPTIONS",None); env.pop("_JAVA_OPTIONS",None)
    p=subprocess.run(["java","-XX:+UseSerialGC","-XX:TieredStopAtLevel=1","-DTLA-Library="+os.path.dirname(tla),"-cp",f"{R}/tools/tla2tools.jar:{R}/tools/CommunityModules-deps.jar","tlc2.TLC","-workers","1","-noGenerateSpecTE","-metadir",tmp,"-config",cfg,tla],capture_output=True,text=True,env=env,cwd=tmp)
    o=p.stdout; m=re.findall(r"([\d,]+) states? generated, ([\d,]+) distinct",o); d=re.search(r"depth of the complete state graph search is (\d+)",o)
    n=lambda s:int(s.replace(",",""))
    r={"exit":p.returncode,"gen":n(m[-1][0]) if m else None,"dist":n(m[-1][1]) if m else None,"depth":int(d.group(1)) if d else None,"states":len(re.findall(r"^State \d+:",o,re.M)),"out":o[-3000:]}
    shutil.rmtree(tmp,ignore_errors=True); json.dump(r,open(c,"w")); return r
MODES={"jit":["--cpu-backend","jit"],"interp":["--cpu-backend","interp"],"auto":["--cpu-backend","auto"],
 "compact":["--compact","1024"],"spill":["--spill","@T/s"],"slots":["--slots","65536"],"ckpt":["--checkpoint","@T/k","--checkpoint-interval","0"],"jcompact":["--cpu-backend","jit","--compact","1024"],"jspill":["--cpu-backend","jit","--spill","@T/s"]}
def short(r): return f"{r.get('exit')} {r.get('gen')}/{r.get('dist')}"
def verdict(r,t,o,itp):
    if t["gen"] is None and ("Semantic errors" in t["out"] or "Parsing or semantic" in t["out"] or "Could not parse" in t["out"]): return "BADSPEC"
    if r["exit"]!=t["exit"] or r["gen"]!=t["gen"] or r["dist"]!=t["dist"]:
        return "STOP" if r.get("result")=="stopped" else "WRONG"
    bad=[]
    if t["depth"] and r["depth"]!=t["depth"]: bad.append("depth")
    if itp and itp["exit"]==r["exit"]:
        for k in("trace","prints","kind","prop","depth"):
            if itp.get(k)!=r.get(k): bad.append(k)
    n=len(r["trace"] or [])
    if t["exit"] and n!=t["states"] and not (t["states"]==0 and n<=1): bad.append(f"tracelen{n}!={t['states']}")
    return "ok" if not bad else "DIFF:"+",".join(bad)
def main():
    rows=[l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
    ms=os.environ.get("M","jit,interp,auto,compact,spill").split(",")
    def one(row):
        tla,cfg=paths(row); t=tlc(tla,cfg)
        ok=f"{S}/h/old-{hashlib.sha1((row+open(tla).read()+open(cfg).read()).encode()).hexdigest()}.json"
        if os.path.exists(ok): o=json.load(open(ok))
        else:
            o=ws(OLD,tla,cfg,MODES["jit"]); json.dump(o,open(ok,"w"))
        res={m:ws(NEW,tla,cfg,MODES[m]) for m in ms}
        return row,t,o,res
    allok=0;out=[]
    with ThreadPoolExecutor(int(os.environ.get("J","4"))) as ex:
        for row,t,o,res in ex.map(one,rows):
            itp=res.get("interp"); v={m:verdict(r,t,o,itp) for m,r in res.items()}
            good=all(x=="ok" for x in v.values()); allok+=good; out.append((row,t,o,res,v))
            if good and not os.environ.get("ALL"): continue
            print(f"{row:44} tlc {short(t):12} d{t['depth']} v040 {short(o):12} "+" ".join(f"{m}:{v[m]}"+("" if v[m]=="ok" or v[m]=="STOP" else f"({short(res[m])})") for m in res),flush=True)
            if not good and os.environ.get("V"):
                for m in res:
                    if v[m]!="ok": print("     ",m,(res[m].get("msg") or res[m].get("raw") or "")[:int(os.environ["V"])])
    print(f"{allok}/{len(rows)} rows fully ok")
main()
```

`mkn.py DIR < FILE` writes the appendix rows as specs and `DIR/rows.txt`.

```python
"""mkn.py DIR < 'Name ||| Init ||| Next ||| Inv ||| extra cfg(;;)||| defs(;;)' two variables x,y"""
import sys,os,re
d=sys.argv[1]; os.makedirs(d,exist_ok=True); rows=[]
for l in sys.stdin:
    l=l.strip()
    if not l or l[0]=='#': continue
    p=[x.strip() for x in l.split('|||')]+['']*6
    n,init,nxt,inv,cfg,defs=p[:6]
    vs = "x, y" if "y" in re.findall(r"\w+", init) else "x"
    open(f"{d}/{n}.tla","w").write(f"""---- MODULE {n} ----
EXTENDS Integers, Sequences, FiniteSets, TLC{", Functions" if "IsInjective" in l else ""}
CONSTANTS m, A_1, B_1
VARIABLES {vs}
{defs.replace(';;',chr(10))}
Init == {init}
Next == {nxt}
Inv == {inv or 'TRUE'}
====
""")
    open(f"{d}/{n}.cfg","w").write("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS m = m\n A_1 = A_1\n B_1 = B_1\nCHECK_DEADLOCK FALSE\n"+cfg.replace(';;','\n')+"\n")
    rows.append(f"{d}/{n}.tla")
open(f"{d}/rows.txt","w").write("\n".join(rows)+"\n")
```

## Specs

Rows file of the brief, in the form `cmp.py` reads (`inline/NAME` is a directory under `S`, `case/NAME` is under `tests/specs/tlc/cases`, others are `specs/regress`, module then configuration):

```
CrossTypeShortCircuit; FieldImport; FieldOrderReverse; FunKeyLater; FunctionDomainsPass; InvKindClashTyped; MapClash MapClashCmpKeys; MapClash MapClashCmpModel; MapDomainEq MapDomainEqHolds; MapNestedClash MapNestedClashHolds; MapTypedSure; ModelKeyTuple; SeqMember; SeqRecordEq; SeqRecordLeft; SetEqModels SetEqModelsHolds; SetOrderPass; SparseEmptyEq; SparseEqClass; SparseEqMay; SparseEqSize; SparseEqSizeKind; SparseJoinMiss; SparseNestedCap; SparseSubsetCap; TupleRecordEq; TupleRecordSizes; VarModelSelect; VarPackedTuple; VarPackedTupleLeftStop; VarPackedTupleRight; VarPackedTupleStop; VarRecordTuple; VarRuntimeTuple; VarRuntimeTupleEq; VarRuntimeTupleEqRight; VarRuntimeTupleRight; VarSelectProduct; VarTupleEq; VariantRecordEqStop; ChooseOrderMixed; ChooseOrderSets; FoldMixedNested; FoldMixedSet; MapClash MapClashSortValues; MapEnumStore; MapExceptAbsent MapExceptAbsentHolds; MapExceptAbsent MapExceptAbsentPresent; MapReach MapReachMixed; MapReach MapReachReached; MapSmallTypeOK; MapStop MapStopKeyOrder; MapStop MapStopUnion; MapStop MapStopUnionStop; SetInternOrder; SetInternOrderReverse; SetSortSizes; SetSortStop; SetSortSymbolic; SetSortTupleRecord; SetSymbolOrder; SetSymbolOrderStop; SparseSubsetStop; VarMapCoerce; VarNullFunEq; inline/OutputA; inline/OutputB; case/subset_lone_left_compared; case/subset_lone_left_empty; case/subseteq_sort_runtime; case/subseteq_sort_tuples; case/subseteq_sort_typed; case/typed_model_listed; case/typed_model_order; MapOrder MapOrderHolds; SparseClashMiss; SparseFnKeyClash; SparseNestedElems; SparseNestedElemsMiss; SparseNestedMiss; SparseNestedSet; SparseRecClash; SparseSetField; SparseSetFieldMiss; SparseTupClash; SparseVarClash; SparseVarMiss; inline/SubMembers; inline/SubOrder; inline/FilterOrder; case/subset_runtime_short; case/subset_runtime_short2
```

The inline rows:

```tla
\* FilterOrder/FilterOrder.cfg
INIT Init NEXT Next
\* FilterOrder/FilterOrder.tla
---- MODULE FilterOrder ----
EXTENDS TLC, Integers, FiniteSets, Functions
VARIABLES x, y
F == {g \in [{1} -> {(20 :> x @@ 30 :> 1 @@ 10 :> TRUE)}] : TRUE}
Init == x = 1 /\ y = 0
Next == /\ \E g \in F : Cardinality({g[1], (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
        /\ \E h \in F : ~IsInjective(h[1])
        /\ UNCHANGED <<x, y>>
====
\* FilterOrder/Sub.tla
---- MODULE Sub ----
EXTENDS TLC, Integers, FiniteSets, Functions
CONSTANT P
Norm == Cardinality({P, (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
Check == ~IsInjective(P)
Sort == Cardinality(P) = 2
Absent == [a |-> 1] \notin P
====
\* OutputA/Output.cfg
INIT Init NEXT Next
\* OutputA/Output.tla
---- MODULE Output ----
EXTENDS TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == PrintT({1, "a"}) /\ x' = x
====
\* OutputB/Output.cfg
INIT Init NEXT Next
\* OutputB/Output.tla
---- MODULE Output ----
EXTENDS TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == IsFiniteSet(Print(1, {1, "a"})) /\ x' = x
====
\* SubMembers/Sub.tla
---- MODULE Sub ----
EXTENDS TLC, Integers, FiniteSets, Functions
CONSTANT P
Norm == Cardinality({P, (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
Check == ~IsInjective(P)
Sort == Cardinality(P) = 2
Absent == [a |-> 1] \notin P
====
\* SubMembers/SubMembers.cfg
INIT Init NEXT Next
\* SubMembers/SubMembers.tla
---- MODULE SubMembers ----
EXTENDS TLC, Integers, FiniteSets, Functions
VARIABLE x
S == INSTANCE Sub WITH P <- {<<x, 2>>, <<2, 3>>}
Init == x = 1
Next == S!Sort /\ S!Absent /\ UNCHANGED x
====
\* SubOrder/Sub.tla
---- MODULE Sub ----
EXTENDS TLC, Integers, FiniteSets, Functions
CONSTANT P
Norm == Cardinality({P, (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
Check == ~IsInjective(P)
Sort == Cardinality(P) = 2
Absent == [a |-> 1] \notin P
====
\* SubOrder/SubOrder.cfg
INIT Init NEXT Next
\* SubOrder/SubOrder.tla
---- MODULE SubOrder ----
EXTENDS TLC, Integers, FiniteSets, Functions
VARIABLE x
S == INSTANCE Sub WITH P <- (20 :> x @@ 30 :> 1 @@ 10 :> TRUE)
Init == x = 1
Next == S!Norm /\ S!Check /\ UNCHANGED x
====
```

The small EWD998Chan model, beside the corpus modules and the `TLAPS.tla` of `crates/modules/tlapm`, which TLC needs there:

```tla
---- MODULE MC ----
EXTENDS EWD998Chan
Small == /\ \A i \in DOMAIN inbox : NumberOfMsg(inbox[i]) < 2
         /\ \A i \in DOMAIN counter : counter[i] <= 1
====
CONSTANTS N = 2
CONSTRAINTS Small
SPECIFICATION Spec
INVARIANT TypeOK
PROPERTIES EWD998Spec
CHECK_DEADLOCK FALSE
```

## Appendix: neighbours with TLC's answers

One comment line, then one row for `mkn.py`: name, Init, Next, Inv, extra configuration, definitions (`;;` is a line break). Answers are exit, generated/distinct, depth. `jit ok` also means right on `interp`, `--compact` and `--spill`. `-` means the report had no counts.

```
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_AppU ||| x = 0 ||| UNCHANGED x ||| [y \in {x, "s"} |-> 1][x] = 1
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_AppU2 ||| x = 0 ||| UNCHANGED x ||| [y \in {"s", x} |-> 1][x] = 1
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_CapOk ||| x = 0 ||| UNCHANGED x ||| ({x, "s"} \cap {0}) = {0}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_CapOk2 ||| x = 0 ||| UNCHANGED x ||| ({0} \cap {x, "s"}) = {0}
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_CardBad ||| x = 0 ||| UNCHANGED x ||| Cardinality({x, "s"}) = 2
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_CupIn ||| x = 0 ||| UNCHANGED x ||| x \in ({x} \cup {"s"})
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_CupIn2 ||| x = 0 ||| UNCHANGED x ||| x \in ({"s"} \cup {x})
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_DiffBad ||| x = 0 ||| UNCHANGED x ||| ({0} \ {"s", x}) = {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_DiffBad2 ||| x = 0 ||| UNCHANGED x ||| ({x, "s"} \ {0}) = {"s"}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_DiffOk ||| x = 0 ||| UNCHANGED x ||| ({0} \ {x, "s"}) = {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_DomU ||| x = 0 ||| UNCHANGED x ||| DOMAIN [y \in {x, "s"} |-> 1] # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_EqEmpty ||| x = 0 ||| UNCHANGED x ||| ~({x, "s"} = {})
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_Filt ||| x = 0 ||| UNCHANGED x ||| {y \in {x, "s"} : TRUE} # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_Fst ||| x = 0 ||| UNCHANGED x ||| (CHOOSE y \in {x, "s"} : TRUE) = 0
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_FunU ||| x = 0 ||| UNCHANGED x ||| [y \in {1} |-> x] \in [{1} -> {x, "s"}]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_MapS ||| x = 0 ||| UNCHANGED x ||| {<<y>> : y \in {x, "s"}} # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_NeEmpty ||| x = 0 ||| UNCHANGED x ||| {x, "s"} # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_NeEmpty2 ||| x = 0 ||| UNCHANGED x ||| {} # {x, "s"}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_NeOne ||| x = 0 ||| UNCHANGED x ||| {x, "s"} # {1}
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
a_NeStat ||| x = 0 ||| UNCHANGED x ||| {0, "s"} # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_PowEq ||| x = 0 ||| UNCHANGED x ||| SUBSET {x, "s"} # SUBSET {1}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_ProdU ||| x = 0 ||| UNCHANGED x ||| <<x, 1>> \in ({x, "s"} \X {1})
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_Quant ||| x = 0 ||| UNCHANGED x ||| \E y \in {x, "s"} : y = 0
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_Quant2 ||| x = 0 ||| UNCHANGED x ||| \E y \in {x, "s"} : TRUE
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_RecLazy ||| x = 0 ||| UNCHANGED x ||| [a |-> {x, "s"}, b |-> 1].b = 1
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_RecTup ||| x = 0 ||| UNCHANGED x ||| Cardinality({[a |-> x], <<1, 2>>}) = 2
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_RecTup1 ||| x = 0 ||| UNCHANGED x ||| Cardinality({[a |-> x], <<1>>}) = 2
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_RecTup1B ||| x = 0 ||| UNCHANGED x ||| Cardinality({<<1>>, [a |-> x]}) = 2
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_RecTupB ||| x = 0 ||| UNCHANGED x ||| Cardinality({<<1, 2>>, [a |-> x]}) = 2
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_RecU ||| x = 0 ||| UNCHANGED x ||| [a |-> x] \in [a : {x, "s"}]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_SelfEq ||| x = 0 ||| UNCHANGED x ||| LET s == {x, "s"} IN s = s
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_SelfMem ||| x = 0 ||| UNCHANGED x ||| LET s == {x, "s"} IN s \in {s}
# TLC 0 2/1 d1 | v0.4.0 1 - | jit ok
a_SeqU ||| x = 0 ||| UNCHANGED x ||| <<x>> \in Seq({x, "s"})
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_Sub2 ||| x = 0 ||| UNCHANGED x ||| {x} \subseteq {0, "s"}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_Sub3 ||| x = 0 ||| UNCHANGED x ||| {x} \subseteq {"s", 0}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_SubBad ||| x = 0 ||| UNCHANGED x ||| {x, "s"} \subseteq {0, "s"}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_SubsetU ||| x = 0 ||| UNCHANGED x ||| {} \in SUBSET {x, "s"}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_SubsetV ||| x = 0 ||| UNCHANGED x ||| {x} \in SUBSET {x, "s"}
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_ThreeA ||| x = 0 ||| UNCHANGED x ||| Cardinality({x, m, "s"}) = 3
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_ThreeB ||| x = 0 ||| UNCHANGED x ||| Cardinality({"s", m, x}) = 3
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
a_TupNe ||| x = 0 ||| UNCHANGED x ||| <<1, {x, "s"}>> # <<2, {x, "s"}>>
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_TupNe2 ||| x = 0 ||| UNCHANGED x ||| <<1, {x, "s"}>> # <<1, {1}>>
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_TypA ||| x = 0 ||| UNCHANGED x ||| Cardinality({A_1, m, B_1}) = 3
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_TypB ||| x = 0 ||| UNCHANGED x ||| Cardinality({m, A_1, B_1}) = 3
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
a_TypC ||| x = 0 ||| UNCHANGED x ||| Cardinality({A_1, B_1}) = 2
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_UnionM ||| x = 0 ||| UNCHANGED x ||| x \in UNION {{x, "s"}, {1}}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
a_UnionU ||| x = 0 ||| UNCHANGED x ||| UNION {{x, "s"}, {1}} # {}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
b_StAct ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} ||| TRUE ||| ACTION_CONSTRAINT C ||| C == x' = 0
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
b_StCon ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} ||| TRUE ||| CONSTRAINT C ||| C == x = 0
# TLC 0 1/0 d1 | v0.4.0 0 1/0 | jit ok
b_StConIn ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} ||| TRUE ||| CONSTRAINT C ||| C == x \in {0} /\ 0 \in y
# TLC 0 1/1 d1 | v0.4.0 0 1/1 | jit ok
b_StCut ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} /\ FALSE ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 1 - | jit ok
b_StEx ||| x = 0 /\ y = 0 ||| x = 0 /\ y' \in {{x, "s"}, {1}} /\ x' = 1 ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 1 - | jit stop
b_StEx2 ||| x = 0 /\ y = 0 ||| x = 0 /\ y' \in {{x, "s"}} /\ x' = 1 ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit stop
b_StFun ||| x = 0 /\ y = [i \in {3} |-> {1}] ||| x < 2 /\ x' = x + 1 /\ y' = [i \in {3} |-> {x, "s"}] ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit stop
b_StGuard ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} /\ x \in y' ||| TRUE
# TLC 255 - | v0.4.0 1 - | jit stop
b_StInit ||| x = 0 /\ y = {1, "s"} ||| UNCHANGED <<x, y>> ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit stop
b_StNest ||| x = 0 /\ y = <<{1}>> ||| x < 2 /\ x' = x + 1 /\ y' = <<{x, "s"}>> ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit stop
b_StNext ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} ||| TRUE
# TLC 0 3/2 d2 | v0.4.0 1 - | jit ok
b_StQ ||| x = 0 /\ y = 0 ||| \E z \in {{x, "s"}} : x' = 1 /\ y' = 1 /\ 1 \notin {3} ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit stop
b_StRec ||| x = 0 /\ y = [a |-> {1}] ||| x < 2 /\ x' = x + 1 /\ y' = [a |-> {x, "s"}] ||| TRUE
# TLC 0 3/3 d3 | v0.4.0 75 1/1 | jit ok
b_StSet2 ||| x = 0 /\ y = {} ||| x < 2 /\ x' = x + 1 /\ y' = {[a |-> x], <<1, 2>>} ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit stop
b_StSet2R ||| x = 0 /\ y = {} ||| x < 2 /\ x' = x + 1 /\ y' = {<<1, 2>>, [a |-> x]} ||| TRUE
# TLC 0 3/3 d3 | v0.4.0 0 3/3 | jit ok
b_StSort ||| x = 0 /\ y = {} ||| x < 2 /\ x' = x + 1 /\ y' = {<<x>>, <<1, 2>>, m} ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit stop
b_StSym ||| x = m /\ y = {} ||| x = m /\ x' = A_1 /\ y' = {A_1, m, 1} ||| TRUE
# TLC 75 2/1 d1 | v0.4.0 0 3/3 | jit stop
b_StView ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} ||| TRUE ||| VIEW V ||| V == x
# TLC 75 2/1 d1 | v0.4.0 1 - | jit stop
b_StViewY ||| x = 0 /\ y = {1} ||| x < 2 /\ x' = x + 1 /\ y' = {x, "s"} ||| TRUE ||| VIEW V ||| V == y
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyApp ||| x = 0 ||| UNCHANGED x ||| [s \in {{x,2} \X {"a","b"}} |-> 0][{x,2} \X {"a","b"}] = 0
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyCap ||| x = 0 ||| UNCHANGED x ||| ({[{x} -> {1}]} \cap {[{x,2} -> {"a","b"}]}) = {}
# TLC 12 - | v0.4.0 12 - | jit ok
c_LazyElem ||| x = 0 ||| UNCHANGED x ||| [{x,2} -> {"a","b"}] \in {[{x} -> {1,2,3,4}]}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyEnum ||| x = 0 ||| UNCHANGED x ||| Cardinality({[{x,2} -> {"a","b"}], [{x} -> {1,2,3,4}]}) = 2
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyEnumP ||| x = 0 ||| UNCHANGED x ||| Cardinality({{x,2} \X {"a","b"}, {x,2,3,4} \X {5}}) = 2
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyFun ||| x = 0 ||| UNCHANGED x ||| [{x,2} -> {"a","b"}] # [{x} -> {1,2,3,4}]
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyFunR ||| x = 0 ||| UNCHANGED x ||| [{x} -> {1,2,3,4}] # [{x,2} -> {"a","b"}]
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit stop
c_LazyKey ||| x = 0 ||| UNCHANGED x ||| [s \in {{x,2} \X {"a","b"}} |-> 0] # [s \in {{x,2,3,4} \X {5}} |-> 0]
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyProd ||| x = 0 ||| UNCHANGED x ||| ({x,2} \X {"a","b"}) # ({x,2,3,4} \X {5})
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
c_LazyProdB ||| x = 0 ||| UNCHANGED x ||| ({x} \X {"a","b"}) # ({"c"} \X {x})
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit stop
c_LazyProdN ||| x = 0 ||| UNCHANGED x ||| <<{x,2} \X {"a","b"}>> # <<{x,2,3,4} \X {5}>>
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazyProdR ||| x = 0 ||| UNCHANGED x ||| ({x,2,3,4} \X {5}) # ({x,2} \X {"a","b"})
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit stop
c_LazyProdS ||| x = 0 ||| UNCHANGED x ||| {{x,2} \X {"a","b"}} # {{x,2,3,4} \X {5}}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
c_LazyRec ||| x = 0 ||| UNCHANGED x ||| [a: {x}, b: {"a", "b"}] # [a : {"s"}, b: {1}]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
c_LazySub ||| x = 0 ||| UNCHANGED x ||| (SUBSET {x}) # (SUBSET {"a"})
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
c_LazySubB ||| x = 0 ||| UNCHANGED x ||| (SUBSET {x}) # (SUBSET {"a", "b"})
# TLC 12 - | v0.4.0 12 - | jit ok
c_LazySubEq ||| x = 0 ||| UNCHANGED x ||| {[{x} -> {1}]} \subseteq {[{x,2} -> {"a","b"}]}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
d_CombAp ||| x = [s \in {{0,1}} |-> 0] /\ y = 0 ||| x' = x /\ y' = y ||| x[{1,0}] = 0
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
d_CombBU ||| x = {{0,1}} /\ y = 0 ||| x' = {{"a"}} /\ y' = y ||| Cardinality(UNION {x, {{"a"}}}) \in {1,2}
# TLC 0 5/2 d2 | v0.4.0 1 - | jit ok
d_CombC ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| {{x, 2}, {x+1, 3}} \cap {{"a"}} = {}
# TLC 75 1/1 d1 | v0.4.0 1 - | jit ok
d_CombCf ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| {{x}, {x+1}} \cap {{"a"}} = {}
# TLC 0 5/2 d2 | v0.4.0 1 - | jit ok
d_CombD ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| Cardinality({{x, 2}, {x+1, 3}} \ {{"a"}}) = 2
# TLC 75 1/1 d1 | v0.4.0 1 - | jit ok
d_CombDf ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| Cardinality({{x}, {x+1}} \ {{"a"}}) = 2
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
d_CombDm ||| x = [s \in {{0,1}} |-> 0] /\ y = 0 ||| x' = x /\ y' = y ||| {"a"} \notin DOMAIN x
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
d_CombEx ||| x = [s \in {{0,1}} |-> 0] /\ y = 0 ||| x' = [x EXCEPT ![{"a"}] = 1] /\ y' = y ||| TRUE
# TLC 76 2/2 d2 | v0.4.0 76 2/2 | jit ok
d_CombFA ||| x = {{0,1}} /\ y = 0 ||| x' = {{"a"}} /\ y' = y ||| [s \in x |-> 0] # [s \in {{2}} |-> 0]
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
d_CombFK ||| x = {{0,1}} /\ y = 0 ||| x' = {{"a"}} /\ y' = y ||| \A s \in x : ~(s = {"b","c","d"})
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
d_CombS ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| ~({{x, 2}, {x+1, 3}} \subseteq {{"a"}})
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
d_CombSf ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| ~({{x}, {x+1}} \subseteq {{"a"}})
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
d_CombU ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| Cardinality({{x}, {x+1}} \cup {{TRUE, FALSE, "a"}}) = 3
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
d_CombUf ||| x = 0 /\ y = 0 ||| x' \in {0,1} /\ y' = y ||| Cardinality({{x}, {x+1}} \cup {{TRUE}}) = 3
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
d_CombV ||| x = {{0,1}} /\ y = 0 ||| x' = {{"a"}} /\ y' = y ||| ~(x \subseteq {{"a"}}) \/ x = {{"a"}}
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
d_CombVC ||| x = {{0,1}} /\ y = 0 ||| x' = {{"a"}} /\ y' = y ||| Cardinality(x \cap {{"a"}}) \in {0,1}
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
d_CombVD ||| x = {{0,1}} /\ y = 0 ||| x' = {{"a"}} /\ y' = y ||| Cardinality(x \ {{"a"}}) \in {0,1}
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
d_CombVU ||| x = {{0,1}} /\ y = 0 ||| x' = {{"a"}} /\ y' = y ||| Cardinality(x \cup {{"a"}}) \in {1,2}
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit ok
e_MemAfterD ||| x = 1 /\ y = 0 ||| Cardinality(D) = 2 /\ [a |-> 1] \notin D /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| D == {<<x, 2>>, <<2, 3>>}
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
e_MemConst ||| x = 1 /\ y = 0 ||| UNCHANGED <<x, y>> ||| [a |-> x] \notin D |||  ||| D == {<<1, 2>>, <<2, 3>>}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
e_MemConstP ||| x = 1 /\ y = 0 ||| UNCHANGED <<x, y>> ||| [a |-> x] \notin {<<1, 2>>, <<2, 3>>}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
e_MemEarly ||| x = 1 /\ y = 0 ||| <<1, 2>> \in D /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| D == {<<x, 2>>, "b"}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
e_MemEarlyB ||| x = 1 /\ y = 0 ||| <<1, 2>> \in D /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| D == {"b", <<x, 2>>}
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
e_MemInv ||| x = 1 /\ y = 0 ||| UNCHANGED <<x, y>> ||| [a |-> 1] \notin {<<x, 2>>, <<2, 3>>}
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit ok
e_MemInvD ||| x = 1 /\ y = 0 ||| UNCHANGED <<x, y>> ||| [a |-> 1] \notin D |||  ||| D == {<<x, 2>>, <<2, 3>>}
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit ok
e_MemLet ||| x = 1 /\ y = 0 ||| (LET P == {<<x, 2>>, <<2, 3>>} IN [a |-> 1] \notin P) /\ UNCHANGED <<x, y>> ||| TRUE
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit ok
e_MemLetAfter ||| x = 1 /\ y = 0 ||| (LET P == {<<x, 2>>, <<2, 3>>} IN (IF Cardinality(P) = 2 THEN [a |-> 1] \notin P ELSE FALSE)) /\ UNCHANGED <<x, y>> ||| TRUE
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit stop
e_MemLoop ||| x = 1 /\ y = 0 ||| Absent({<<x, 2>>, <<2, 3>>}) /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| Absent(P) == \A i \in 1..2 : [a |-> i] \notin P
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
e_MemLoopSort ||| x = 1 /\ y = 0 ||| Absent({<<x, 2>>, <<2, 3>>}) /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| Absent(P) == \A i \in 1..2 : [a |-> i] \notin P /\ Cardinality(P) = 2
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit ok
e_MemParam ||| x = 1 /\ y = 0 ||| Absent({<<x, 2>>, <<2, 3>>}) /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| Absent(P) == [a |-> 1] \notin P
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
e_MemParamAfter ||| x = 1 /\ y = 0 ||| Absent({<<x, 2>>, <<2, 3>>}) /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| Absent(P) == Cardinality(P) = 2 /\ [a |-> 1] \notin P
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit stop
e_MemParamBefore ||| x = 1 /\ y = 0 ||| Absent({<<x, 2>>, <<2, 3>>}) /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| Absent(P) == [a |-> 1] \notin P /\ Cardinality(P) = 2
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
e_MemRecTup ||| x = 1 /\ y = 0 ||| [a |-> 1] \notin {<<x, 2>>, <<2, 3>>} /\ UNCHANGED <<x, y>> ||| TRUE
# TLC 0 2/1 d1 | v0.4.0 1 1/1 | jit ok
e_MemRecTupD ||| x = 1 /\ y = 0 ||| [a |-> 1] \notin D /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| D == {<<x, 2>>, <<2, 3>>}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
e_MemTupRec ||| x = 1 /\ y = 0 ||| <<1, 2>> \notin {[a |-> x], [a |-> 2]} /\ UNCHANGED <<x, y>> ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit ok
e_MemTupRecD ||| x = 1 /\ y = 0 ||| <<1, 2>> \notin D /\ UNCHANGED <<x, y>> ||| TRUE |||  ||| D == {[a |-> x], [a |-> 2]}
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
e_MemVar ||| x = {<<1, 2>>, <<2, 3>>} /\ y = 0 ||| [a |-> 1] \notin x /\ UNCHANGED <<x, y>> ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
e_MemVarF ||| x = {<<1, 2>>, <<2, 3>>} /\ y = 0 ||| [a |-> 1] \notin x /\ y' = 1 /\ UNCHANGED x ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit not rerun
ed_EdA ||| x \in {{m}, {m, 0}} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in x |-> 0] /= <<0>>
# TLC 0 4/2 d1 | v0.4.0 1 1/1 | jit not rerun
ed_EdB ||| x \in {{m}, {m, 0}} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in x |-> 0] /= [i \in {1} |-> 0]
# TLC 0 4/2 d1 | v0.4.0 1 1/1 | jit not rerun
ed_EdC ||| x \in {{m}, {m, 0}} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [i \in {1} |-> 0] /= [k \in x |-> 0]
# TLC 75 2/1 d1 | v0.4.0 1 1/1 | jit not rerun
ed_EdD ||| x \in {{m}, {m, 0}} /\ y = 0 ||| UNCHANGED <<x, y>> ||| <<0>> /= [k \in x |-> 0]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjFun ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective([i \in {1,2} |-> IF i = x THEN 0 ELSE "s"])
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
f_InjFun3 ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective([i \in {4,5,6} |-> IF i = 4 THEN "s" ELSE 0])
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjFunI ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective([i \in 1..2 |-> IF i = x THEN 0 ELSE "s"])
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjMerge ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective((20 :> x @@ 10 :> TRUE))
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjMergeEq ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective((20 :> x @@ 30 :> 2 @@ 10 :> TRUE))
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjMergeEqF ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective((10 :> TRUE @@ 20 :> x @@ 30 :> 2))
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
f_InjModel ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<x, m>>)
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjModelT ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<x, A_1>>)
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjModelTT ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective([a |-> A_1, b |-> B_1, c |-> x])
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjRec ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective([a |-> x, b |-> TRUE])
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjRecEq ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective([a |-> x, b |-> 2, c |-> TRUE])
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjRecEqL ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective([a |-> TRUE, b |-> 2, c |-> x])
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjSet ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<{x}, {TRUE}>>)
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
f_InjSet2 ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<{x, 7}, {TRUE}, {}>>)
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjTup ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<x, 2, TRUE>>)
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
f_InjTupL ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<TRUE, 2, x>>)
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
f_InjTupOk ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<x, 3>>)
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
f_InjTupTup ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| IsInjective(<<<<x>>, <<x, TRUE>>>>)
# TLC 75 0/0 | v0.4.0 1 - | jit stop
fs_FsA ||| x = [k \in {[a |-> 0], <<1, 2>>} |-> 0] /\ y = 0 ||| UNCHANGED <<x, y>> ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 75 - | jit stop
fs_FsB ||| x = 0 /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in {[a |-> 0], <<1, 2>>} |-> 7][<<1,2>>] = 7
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
fs_FsC ||| x = {[a |-> 0]} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in x \cup {<<1, 2>>} |-> 7][<<1,2>>] = 7
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
fs_FsD ||| x = {[a |-> 0]} /\ y = 0 ||| UNCHANGED <<x, y>> ||| DOMAIN [k \in x \cup {<<1, 2>>} |-> 7] # {}
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
fs_FsE ||| x = {[a |-> 0]} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in x \cup {<<1, 2>>} |-> 7] # <<>>
# TLC 75 1/1 d1 | v0.4.0 1 1/1 | jit stop
fs_FsF ||| x = {<<1>>} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in x \cup {[a |-> 1, b |-> 2]} |-> 7] # <<>>
# TLC 75 1/1 d1 | v0.4.0 1 - | jit ok
fs_FsG ||| x = {<<1>>} /\ y = 0 ||| UNCHANGED y /\ x' = [k \in {<<1>>, [a |-> 1, b |-> 2]} |-> 7] ||| TRUE
# TLC 0 3/2 d2 | v0.4.0 1 - | jit stop
fs_FsH ||| x = {<<1>>} /\ y = 0 ||| UNCHANGED y /\ x' = [k \in {[a |-> 1, b |-> 2], <<1>>} |-> 7] ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 1 - | jit stop
fs_FsI ||| x = {zz} /\ y = 0 ||| UNCHANGED y /\ x' = [k \in {A_1, zz, 1} |-> 7] ||| TRUE ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 0 2/1 | jit ok
fs_FsJ ||| x = 0 /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in {A_1, zz, 1} |-> 7][A_1] = 7 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
fs_FsK ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [k \in x |-> 7][A_1] = 7 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 1/1 d1 | v0.4.0 1 - | jit stop
fs_FsL ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| Cardinality(DOMAIN [k \in x |-> 7]) = 3 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
fs_FsM ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| [[k \in x |-> 7] EXCEPT ![zz] = 1][A_1] = 7 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
g_InjOrdA ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([i \in {4,5,6} |-> IF i = 4 THEN "s" ELSE 0])
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
g_InjOrdB ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([i \in {5,6,4} |-> IF i = 4 THEN "s" ELSE 0])
# TLC 0 2/1 d1 | v0.4.0 75 1/1 | jit stop
g_InjOrdC ||| x = 1 /\ y = 0 ||| UNCHANGED <<x, y>> ||| ~IsInjective(20 :> x @@ 30 :> 1 @@ 10 :> TRUE)
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit stop
g_InjOrdD ||| x = 1 /\ y = 0 ||| UNCHANGED <<x, y>> ||| ~IsInjective(20 :> x @@ 10 :> TRUE @@ 30 :> 1)
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
h_InjCup ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([s \in {5,6} \cup {4} |-> IF s = 4 THEN "s" ELSE 0])
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
h_InjFilt ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([s \in {i \in {5,6,4} : TRUE} |-> IF s = 4 THEN "s" ELSE 0])
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
h_InjSub ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([s \in SUBSET {1,2} |-> IF s = {} THEN "s" ELSE 0])
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
h_InjSubZ ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([s \in SUBSET {1,2} |-> IF s = {1,2} THEN "s" ELSE 0])
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
i_ZA ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([s \in SUBSET {1,2} |-> IF s = {2} THEN "s" ELSE 0])
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
i_ZB ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([s \in {5,6} \cup {4} |-> IF s = 6 THEN "s" ELSE 0])
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
i_ZC ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective([s \in {5,6} \cup {4} |-> IF s = 6 THEN "s" ELSE x])
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit ok
i_ZD ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective((4 :> 0 @@ 5 :> 0 @@ 6 :> "s"))
# TLC 75 1/1 d1 | v0.4.0 0 5/2 | jit stop
i_ZE ||| x = 1 /\ y = 0 ||| x' \in {1,2} /\ y' = y ||| ~IsInjective((6 :> "s" @@ 4 :> 0 @@ 5 :> 0))
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModEnum ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin {1,2}
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModEnumB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin {1,2}
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModEnumS ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin {{1}}
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModEnumSB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin {{1}}
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModFcn ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin [1..2 -> Int]
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModFcnB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin [1..2 -> Int]
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModInt ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin 1..2
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModIntB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin 1..2
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModNat ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin Nat
# TLC 75 1/1 d1 | v0.4.0 255 3/3 | jit ok
j_ModNatB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin Nat
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModProd ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin Int \X Int
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModProdB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin Int \X Int
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModRec ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin [a : Int]
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModRecB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin [a : Int]
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModSeq ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin Seq(Int)
# TLC 75 1/1 d1 | v0.4.0 255 3/3 | jit ok
j_ModSeqB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin Seq(Int)
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit ok
j_ModStr ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin STRING
# TLC 75 1/1 d1 | v0.4.0 255 3/3 | jit ok
j_ModStrB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin STRING
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
j_ModSub ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin SUBSET Int
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModSubB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin SUBSET Int
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit ok
j_ModSubI ||| x = m /\ y = 0 ||| x' \in {m, A_1} /\ y' = y ||| x \notin SUBSET {1,2}
# TLC 75 1/1 d1 | v0.4.0 75 3/3 | jit ok
j_ModSubIB ||| x = m /\ y = 0 ||| x' \in {m, A_1, B_1} /\ y' = y ||| {x} \cap {m} = {m} \/ x \notin SUBSET {1,2}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
k_TyDiff ||| x = {A_1} /\ y = {B_1} ||| x' = {} /\ y' = y ||| x \ y = x
# TLC 76 2/2 d2 | v0.4.0 76 2/2 | jit not rerun
k_TyFun ||| x = [k \in {A_1} |-> 0] /\ y = 0 ||| x' \in {[k \in {B_1} |-> 0]} /\ y' = y ||| x[A_1] = 0
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
k_TyFunEq ||| x = [k \in {A_1} |-> 0] /\ y = 0 ||| x' \in {[k \in {B_1} |-> 0]} /\ y' = y ||| x /= [k \in {B_1} |-> 0]
# TLC 0 3/2 d2 | v0.4.0 1 - | jit not rerun
k_TyFunM ||| x = [k \in {A_1, m} |-> 0] /\ y = 0 ||| x' \in {[k \in {B_1, m} |-> y]} /\ y' = y ||| DOMAIN x /= {m}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
k_TyInv ||| x = {A_1} /\ y = 0 ||| x' \in {{A_1}, {B_1}, {m}} /\ y' = y ||| x /= {B_1}
# TLC 76 3/2 d2 | v0.4.0 76 3/2 | jit not rerun
k_TyMem ||| x = {A_1} /\ y = m ||| x' = x /\ y' \in {m} \cup {B_1} ||| y \notin x
# TLC 76 2/2 d2 | v0.4.0 76 2/2 | jit not rerun
k_TyRec ||| x = [a |-> {A_1}] /\ y = 0 ||| x' \in {[a |-> {B_1}]} /\ y' = y ||| x.a = {A_1}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
k_TySub ||| x = {A_1} /\ y = {B_1} ||| x' \in SUBSET x /\ y' = y ||| x \subseteq y
# TLC 150 - | v0.4.0 150 - | jit not rerun
k_TySym ||| x = {} /\ y = {} ||| \/ x' = x \cup {A_1} /\ y' = y \/ y' = y \cup {B_1} /\ x' = x ||| x = {} \/ y = {} \/ x # y
# TLC 0 3/2 d2 | v0.4.0 1 - | jit not rerun
k_TyTup ||| x = <<A_1, {A_1}>> /\ y = 0 ||| x' \in {<<B_1, {B_1}>>} /\ y' = y ||| x[1] \in x[2]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
k_TyUnion ||| x = {A_1} /\ y = B_1 ||| x' = x \cup {y} /\ y' = y ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
k_TyUnionCard ||| x = {A_1} /\ y = B_1 ||| UNCHANGED <<x,y>> ||| Cardinality(x \cup {y}) = 2
# TLC 75 5/3 d2 | v0.4.0 1 5/3 | jit not rerun
k_TyUnionM ||| x = {A_1} /\ y = m ||| x' = x \cup {y} /\ y' \in {m, B_1} ||| m \in x \/ A_1 \in x
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
k_TyUnionUse ||| x = {A_1} /\ y = B_1 ||| UNCHANGED <<x,y>> ||| (x \cup {y}) # {}
# TLC 12 - | v0.4.0 12 - | jit not rerun
l_SyA ||| x = {"a"} /\ y = m ||| x' \in {{A_1}, {"a"}} /\ y' = y ||| x /= {"a"}
# TLC 75 5/3 d2 | v0.4.0 1 5/3 | jit not rerun
l_SyB ||| x = {"a"} /\ y = m ||| x' = x \cup {y} /\ y' \in {A_1, m} ||| x /= {m}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
l_SyC ||| x = "a" /\ y = A_1 ||| x' \in {"a", m} /\ y' = y ||| x = m \/ {x} /= {y}
# TLC 75 1/1 d1 | v0.4.0 0 5/2 | jit not rerun
l_SyD ||| x = "a" /\ y = A_1 ||| x' \in {"a", m} /\ y' = y ||| Cardinality({x}) = 1 /\ (x = m \/ Cardinality({x, y}) = 2)
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
l_SyE ||| x = <<"a">> /\ y = <<A_1>> ||| x' = y /\ y' = x ||| {x, y} # {x}
# TLC 76 2/2 d2 | v0.4.0 1 - | jit not rerun
l_SyF ||| x = [k \in {"a"} |-> 0] /\ y = 0 ||| x' \in {[k \in {A_1} |-> 0]} /\ y' = y ||| DOMAIN x # {"b"}
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit not rerun
l_SyG ||| x = [k \in {"a", m} |-> 0] /\ y = 0 ||| x' \in {[k \in {A_1, m} |-> 0]} /\ y' = y ||| m \in DOMAIN x
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
l_SyH ||| x = {<<A_1>>} /\ y = {<<B_1>>} ||| x' = x \cup y /\ y' = {} ||| TRUE
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
l_SyI ||| x = {<<A_1>>} /\ y = {<<B_1>>} ||| x' = y /\ y' = x ||| x \cap y = {} \/ x # y
# TLC 0 4/3 d3 | v0.4.0 0 4/3 | jit not rerun
l_SyJ ||| x = [k \in {<<A_1>>} |-> 0] /\ y = {} ||| x' = [k \in {<<B_1>>} |-> 0] /\ y' = DOMAIN x ||| Cardinality(DOMAIN x) = 1
# TLC 0 4/3 d3 | v0.4.0 0 4/3 | jit not rerun
l_SyK ||| x = [k \in {{A_1}} |-> 0] /\ y = {} ||| x' = [k \in {{B_1}} |-> 0] /\ y' = DOMAIN x ||| Cardinality(DOMAIN x) = 1
# TLC 75 12/12 d2 | v0.4.0 1 - | jit not rerun
l_SyL ||| x = {} /\ y = {} ||| x' \in SUBSET {A_1, m} /\ y' \in SUBSET {B_1, m} ||| x \cap y \subseteq {m}
# TLC 75 4/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcA ||| x \in {<<0>>, [i \in {1} |-> 1]} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {"a"} |-> 1]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcB ||| x \in {[i \in {5} |-> 1], [i \in {6} |-> 1]} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {"a"} |-> 1]
# TLC 75 4/3 d1 | v0.4.0 75 3/3 | jit not rerun
m_SrcC ||| x \in {[i \in {5} |-> <<1>>], <<>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {5} |-> 1]
# TLC 75 4/3 d1 | v0.4.0 75 3/3 | jit not rerun
m_SrcD ||| x \in {[i \in {<<1>>} |-> 1], <<>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {2} |-> 1]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcE ||| x \in {[i \in {} |-> 1], <<>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= A_1
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcF ||| x \in {[i \in {} |-> 1], <<1>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= A_1
# TLC 75 4/3 d1 | v0.4.0 75 3/3 | jit not rerun
m_SrcG ||| x \in {<<1>>, [i \in {} |-> 1]} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= <<"a">>
# TLC 75 3/3 d1 | v0.4.0 75 3/3 | jit not rerun
m_SrcH ||| x \in {[i \in 1..1 |-> 1], <<>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= <<"a">>
# TLC 75 3/3 d1 | v0.4.0 75 3/3 | jit not rerun
m_SrcI ||| x \in {[a |-> 1], [i \in {"b"} |-> 1]} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {"b"} |-> "a"]
# TLC 75 4/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcJ ||| x \in {[a |-> 1], [i \in {"b"} |-> 1]} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [a |-> "a"]
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcK ||| x = [i \in {5} |-> <<1>>] /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {5} |-> 1]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcL ||| x = [i \in {5} |-> [j \in {6} |-> 1]] /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {5} |-> [j \in {6} |-> "a"]]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcM ||| x = [i \in {5} |-> <<1>>] /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {"a"} |-> <<1>>]
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcN ||| x = [i \in {5} |-> <<1>>] /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= A_1
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcO ||| x = [i \in {5,6} |-> <<1>>] /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {5,6} |-> <<i, 7>>] /\ x /= [i \in {5, 6} |-> i]
# TLC 75 2/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcP ||| x \in {<<>>, [i \in {} |-> 1]} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= A_1
# TLC 75 4/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcQ ||| x \in {<<1>>, <<2>>, [i \in 1..1 |-> 1]} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= A_1
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcR ||| x \in {<<2>>, [i \in 1..1 |-> 1], <<1>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= A_1
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcS ||| x \in {<<2>>, [i \in 1..1 |-> 1], <<1>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= [i \in {"a"} |-> 1]
# TLC 75 6/1 d1 | v0.4.0 75 1/1 | jit not rerun
m_SrcT ||| x \in {<<2>>, [i \in {5} |-> 1], <<1>>} /\ y \in {0, 1} ||| UNCHANGED <<x,y>> ||| x /= {1}
# TLC 75 1/1 d1 | v0.4.0 1 - | jit not rerun
n_PowInt ||| x = 1 /\ y = 0 ||| x' = 3 - x /\ y' = y ||| x \in SUBSET {1, 2}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
n_PowMix ||| x = {1} /\ y = 0 ||| x' \in {{}, {1}} /\ y' = y ||| {x, {"a"}} \notin SUBSET SUBSET Int
# TLC 76 3/3 d2 | v0.4.0 1 2/2 | jit not rerun
n_PowMix2 ||| x = {1} /\ y = 0 ||| x' \in {{}, {"a"}} /\ y' = y ||| x \in SUBSET Int
# TLC 76 3/3 d2 | v0.4.0 1 2/2 | jit not rerun
n_PowMixE ||| x = {1} /\ y = 0 ||| x' \in {{}, {"a"}} /\ y' = y ||| x \in SUBSET {1, 2}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
n_PowStr ||| x = {1} /\ y = "a" ||| x' = x /\ y' \in {"a", "b"} ||| x \in SUBSET {1, 2} /\ y \notin SUBSET Int
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
n_PowTup ||| x = <<1>> /\ y = 0 ||| x' \in {<<2>>, <<1>>} /\ y' = y ||| x \notin SUBSET {1, 2}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
n_UniA ||| x \in {0, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| UNION {{x, "s"}, {1}} # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
n_UniB ||| x \in {0, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| UNION {{1}, {x, "s"}} # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
n_UniC ||| x \in {0, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| UNION {{1}, {{x}, "s"}} # {}
# TLC 0 4/2 d1 | v0.4.0 0 4/2 | jit not rerun
n_UniD ||| x \in {0, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| UNION {{x, m}, {1}} # {}
# TLC 75 1/1 d1 | v0.4.0 75 1/1 | jit not rerun
n_UniE ||| x \in {0, 1} /\ y = 0 ||| UNCHANGED <<x, y>> ||| UNION {{x}, {"s"}} # {}
# TLC 255 - | v0.4.0 1 - | jit not rerun
s_SmA ||| x = {} /\ y = 0 ||| x' \in {{A_1}, {B_1}, {m}} /\ y' = y ||| TRUE ||| SYMMETRY Sy ||| Sy == Permutations({A_1, B_1})
# TLC 255 - | v0.4.0 1 - | jit not rerun
s_SmB ||| x = {} /\ y = 0 ||| x' \in {{A_1}, {m}} /\ y' = y ||| TRUE ||| SYMMETRY Sy ||| Sy == Permutations({A_1, B_1})
# TLC 255 - | v0.4.0 1 1/1 | jit not rerun
s_SmC ||| x = {} /\ y = 0 ||| \E a \in {A_1, A_2} : \E b \in {B_1, B_2} : x' = {a} /\ y' = {b} ||| TRUE ||| SYMMETRY Sy;;CONSTANTS A_2 = A_2;;B_2 = B_2 ||| CONSTANTS A_2, B_2;;Sy == Permutations({A_1, A_2}) \cup Permutations({B_1, B_2})
# TLC 255 - | v0.4.0 1 - | jit not rerun
s_SmD ||| x = {} /\ y = 0 ||| \E a \in {A_1, A_2} : \E b \in {B_1, B_2} : x' \in {{a}, {b}} /\ y' = {b} ||| TRUE ||| SYMMETRY Sy;;CONSTANTS A_2 = A_2;;B_2 = B_2 ||| CONSTANTS A_2, B_2;;Sy == Permutations({A_1, A_2}) \cup Permutations({B_1, B_2})
# TLC 150 - | v0.4.0 150 - | jit not rerun
s_SmE ||| x = {A_1} /\ y = {} ||| \/ y' = x \cup {A_2} /\ x' = x \/ \E b \in {B_1, B_2} : x' = {b} /\ y' = y ||| TRUE ||| SYMMETRY Sy;;CONSTANTS A_2 = A_2;;B_2 = B_2 ||| CONSTANTS A_2, B_2;;Sy == Permutations({A_1, A_2}) \cup Permutations({B_1, B_2})
# TLC 255 - | v0.4.0 1 - | jit not rerun
s_SmF ||| x = A_1 /\ y = {} ||| x' \in {A_1, B_1} /\ y' \in {{}, {x}} ||| TRUE ||| SYMMETRY Sy ||| Sy == Permutations({A_1, B_1})
# TLC 0 5/2 d2 | v0.4.0 1 - | jit not rerun
s_SmG ||| x = A_1 /\ y = {} ||| x' \in {A_1} /\ y' \in {{}, {x, m}} ||| TRUE ||| SYMMETRY Sy ||| Sy == Permutations({A_1, m})
# TLC 75 1/1 d1 | v0.4.0 1 - | jit not rerun
s_SmH ||| x = A_1 /\ y = {} ||| x' \in {A_1, m} /\ y' \in {{}, {x, B_1}} ||| TRUE ||| SYMMETRY Sy ||| Sy == Permutations({A_1, m})
# TLC 151 - | v0.4.0 1 - | jit not rerun
s_SmV ||| x = {A_1} /\ y = 0 ||| x' \in {{A_1}, {B_1}} /\ y' = 1 - y ||| TRUE ||| VIEW x
# TLC 75 1/1 d1 | v0.4.0 1 - | jit not rerun
s_SmW ||| x = {A_1} /\ y = 0 ||| x' \in {{A_1}, {B_1}} /\ y' = 1 - y ||| TRUE ||| VIEW Vw ||| Vw == x \cup {A_1}
# TLC 0 7/6 d6 | v0.4.0 0 7/6 | jit ok
sl_SlA ||| x = <<>> /\ y = 0 ||| x' = Append(x, y) /\ y' = (y + 1) % 3 ||| Len(SelectSeq(x, LAMBDA k : k = 1)) < 3 /\ SelectSeq(x, LAMBDA k : k > 5) = <<>> ||| CONSTRAINT Sm ||| Sm == Len(SelectSeq(x, LAMBDA k : k # 1)) < 4
# TLC 0 6/5 d5 | v0.4.0 0 6/5 | jit ok
sl_SlB ||| x = <<>> /\ y = 0 ||| x' = Append(x, y) /\ y' = y + 1 ||| SelectSeq(x, LAMBDA k : k = 2) \in {<<>>, <<2>>} ||| CONSTRAINT Sm ||| Sm == Len(SelectSeq(x, LAMBDA k : k # 1)) < 4
# TLC 0 6/5 d5 | v0.4.0 0 6/5 | jit ok
sl_SlC ||| x = <<>> /\ y = 0 ||| x' = Append(x, IF y = 1 THEN "a" ELSE y) /\ y' = (y + 1) % 3 ||| SubSeq(x, 1, Len(x)) = x /\ Len(SelectSeq(x, LAMBDA k : TRUE)) = Len(x) ||| CONSTRAINT Sm ||| Sm == Len(x) < 5
# TLC 76 3/3 d3 | v0.4.0 76 3/3 | jit ok
sl_SlD ||| x = <<>> /\ y = 0 ||| x' = Append(x, IF y = 1 THEN "a" ELSE y) /\ y' = (y + 1) % 3 ||| SelectSeq(x, LAMBDA k : k = 2) = <<>> ||| CONSTRAINT Sm ||| Sm == Len(x) < 5
# TLC 0 8/7 d7 | v0.4.0 0 8/7 | jit ok
sl_SlE ||| x = <<>> /\ y = 0 ||| x' = SelectSeq(Append(x, [k |-> y]), LAMBDA r : r.k # 1) /\ y' = (y + 1) % 3 ||| TRUE ||| CONSTRAINT Sm ||| Sm == Len(x) < 5
# TLC 0 3/2 d2 | v0.4.0 1 - | jit stop
t_DfA ||| x = {A_1, zz, 1} /\ y = 0 ||| x' = x \ {zz} /\ y' = y ||| TRUE ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
t_DfB ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| Cardinality(x \ {zz}) = 2 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
t_DfC ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| x \ {zz} # {A_1} ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 1/1 d1 | v0.4.0 75 - | jit stop
t_DfD ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| {A_1, zz, 1} \ {zz} # {A_1} ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 1/1 d1 | v0.4.0 1 - | jit stop
t_DfE ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| Cardinality({A_1, zz, 1} \ {zz}) = 2 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 1/1 d1 | v0.4.0 1 - | jit stop
t_DfF ||| x = {A_1, zz, 1} /\ y = 0 ||| x' = x \cap {A_1, zz} /\ y' = y ||| TRUE ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 3/2 d2 | v0.4.0 1 - | jit stop
t_DfG ||| x = {A_1, zz, 1} /\ y = 0 ||| x' = {w \in x : w # zz} /\ y' = y ||| TRUE ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
t_DfH ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| \A w \in x : w \in x ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
t_DfI ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| 1 \in x ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
t_DfJ ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| A_1 \in x ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit ok
t_DfK ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| zz \in x ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit ok
t_DfL ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| A_1 \in {A_1, zz, 1} /\ 1 \in {zz, 1, A_1} ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 1/1 d1 | v0.4.0 1 - | jit ok
t_DfM ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| {A_1, 1} \subseteq x ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 0/0 | v0.4.0 1 - | jit stop
t_DfN ||| x = [k \in {A_1, zz, 1} |-> 0] /\ y = 0 ||| UNCHANGED <<x,y>> ||| x[1] = 0 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 75 0/0 | v0.4.0 1 - | jit stop
t_DfO ||| x = [k \in {A_1, zz, 1} |-> 0] /\ y = 0 ||| UNCHANGED <<x,y>> ||| x[A_1] = 0 ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 0 2/1 d1 | v0.4.0 1 - | jit stop
t_DfP ||| x = {A_1, zz, 1, 2, 3} /\ y = 0 ||| UNCHANGED <<x,y>> ||| 1 \in x /\ 2 \in x ||| CONSTANTS zz = zz ||| CONSTANT zz
# TLC 255 - | v0.4.0 1 - | jit stop
u_MeA ||| x = {A_1, A_2, zz, 1, 2, 3} /\ y = 0 ||| UNCHANGED <<x,y>> ||| 1 \in x ||| CONSTANTS zz = zz;;A_2 = A_2 ||| CONSTANT zz, A_2
# TLC 75 1/1 d1 | v0.4.0 75 - | jit ok
u_MeB ||| x = {A_1, zz, 1} /\ y = 0 ||| UNCHANGED <<x,y>> ||| 1 \in {A_1, zz, 1} ||| CONSTANTS zz = zz;;A_2 = A_2 ||| CONSTANT zz, A_2
# TLC 0 2/1 d1 | v0.4.0 75 - | jit ok
u_MeC ||| x = 0 /\ y = 0 ||| UNCHANGED <<x,y>> ||| 1 \in S ||| CONSTANTS zz = zz;;A_2 = A_2 ||| CONSTANT zz, A_2;;S == {A_1, zz, 1}
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit ok
u_MeD ||| x = 0 /\ y = 0 ||| UNCHANGED <<x,y>> ||| Cardinality({A_1, A_2, zz, 1, 2, 3}) = 6 ||| CONSTANTS zz = zz;;A_2 = A_2 ||| CONSTANT zz, A_2
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit stop
u_MeE ||| x = 0 /\ y = 0 ||| UNCHANGED <<x,y>> ||| [k \in {A_1, zz, 1} |-> 0] # <<>> ||| CONSTANTS zz = zz;;A_2 = A_2 ||| CONSTANT zz, A_2
# TLC 75 1/1 d1 | v0.4.0 0 2/1 | jit stop
u_MeF ||| x = 0 /\ y = 0 ||| UNCHANGED <<x,y>> ||| [k \in {A_1, zz, 1} |-> 0] # [k \in {1, zz, A_1} |-> 1] ||| CONSTANTS zz = zz;;A_2 = A_2 ||| CONSTANT zz, A_2
# TLC 75 1/1 d1 | v0.4.0 75 - | jit stop
u_MeG ||| x = 0 /\ y = 0 ||| UNCHANGED <<x,y>> ||| ((A_1 :> 0) @@ (zz :> 0) @@ (1 :> 0)) # [k \in {zz, 5, A_2} |-> 1] ||| CONSTANTS zz = zz;;A_2 = A_2 ||| CONSTANT zz, A_2
# TLC 0 11/7 d3 | v0.4.0 1 - | jit ok
u2_EuA ||| x \in {f \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] : Cardinality({i \in DOMAIN f : f[i] # <<>>}) = 1} /\ y = 0 ||| \/ (x' = [x EXCEPT ![0] = Append(@, [t |-> "pl"])] /\ y' = y) \/ \E j \in 1..Len(x[1]) : x[1][j].t = "tok" /\ x' = [x EXCEPT ![0] = Append(@, [x[1][j] EXCEPT !.q = @ + 1]), ![1] = <<>>] /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in 0..1 : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 8/5 d3 | v0.4.0 1 - | jit ok
u2_EuB ||| x = <<<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>>> /\ y = 0 ||| \/ (x' = [x EXCEPT ![1] = Append(@, [t |-> "pl"])] /\ y' = y) \/ \E j \in 1..Len(x[2]) : x[2][j].t = "tok" /\ x' = [x EXCEPT ![1] = Append(@, [x[2][j] EXCEPT !.q = @ + 1]), ![2] = <<>>] /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in 1..2 : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 22/14 d3 | v0.4.0 1 - | jit ok
u2_EuC ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \/ (x' = [x EXCEPT ![0] = Append(@, [t |-> "pl"])] /\ y' = y) \/ \E j \in 1..Len(x[1]) : x[1][j].t = "tok" /\ x' = [x EXCEPT ![0] = Append(@, [x[1][j] EXCEPT !.q = @ + 1]), ![1] = <<>>] /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in DOMAIN x : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC ? | v0.4.0 ? | jit not rerun
u2_EuD ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \/ (x' = [x EXCEPT ![0] = Append(@, [t |-> "pl"])] /\ y' = y) \/ \E j \in 1..Len(x[1]) : x[1][j].t = "tok" /\ x' = [x EXCEPT ![0] = Append(@, [x[1][j] EXCEPT !.q = 1]), ![1] = <<>>] /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in DOMAIN x : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 22/14 d3 | v0.4.0 1 - | jit ok
v_EvA ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \/ (x' = [x EXCEPT ![0] = Append(@, [t |-> "pl"])] /\ y' = y) \/ \E j \in 1..Len(x[1]) : x[1][j].t = "tok" /\ x' = [x EXCEPT ![0] = Append(@, [x[1][j] EXCEPT !.q = @ + 1]), ![1] = <<>>] /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in 0..1 : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 24/13 d5 | v0.4.0 1 - | jit ok
v_EvB ||| x \in {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| \/ (x' = Append(x, [t |-> "pl"]) /\ y' = y) \/ \E j \in 1..Len(x) : x[j].t = "tok" /\ x' = <<[x[j] EXCEPT !.q = @ + 1]>> /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == Len(x) < 4 /\ \A j \in 1..Len(x) : x[j].t = "pl" \/ x[j].q < 3
# TLC 0 5/4 d3 | v0.4.0 1 - | jit ok
v_EvC ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x[1].t = "tok" /\ x' = <<[x[1] EXCEPT !.q = @ + 1]>> /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == x[1].t = "pl" \/ x[1].q < 3
# TLC 0 5/5 d4 | v0.4.0 1 - | jit ok
v_EvD ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x[1].t = "tok" /\ y < 3 /\ x' = <<[x[1] EXCEPT !.q = @ + 1]>> /\ y' = y + 1 ||| TRUE
# TLC 0 5/5 d4 | v0.4.0 1 - | jit ok
v_EvE ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x[1].t = "tok" /\ y < 3 /\ x' = <<[x[1] EXCEPT !.q = @ + 1, !.c = "w"]>> /\ y' = y + 1 ||| TRUE
# TLC 0 22/14 d3 | v0.4.0 0 22/14 | jit ok
w_EwA ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \/ (x' = [x EXCEPT ![0] = Append(@, [t |-> "pl"])] /\ y' = y) \/ \E j \in 1..Len(x[1]) : x[1][j].t = "tok" /\ x' = [x EXCEPT ![0] = Append(@, [x[1][j] EXCEPT !.q = (@ + 1) % 3, !.c = "w"]), ![1] = <<>>] /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in 0..1 : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 20/12 d3 | v0.4.0 0 20/12 | jit ok
w_EwB ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \/ (x' = [x EXCEPT ![0] = Append(@, [t |-> "pl"])] /\ y' = y) \/ \E j \in 1..Len(x[1]) : x[1][j].t = "tok" /\ x' = [x EXCEPT ![0] = Append(@, x[1][j]), ![1] = <<>>] /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in 0..1 : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 12/8 d2 | v0.4.0 0 12/8 | jit ok
w_EwC ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \/ (x' = [x EXCEPT ![0] = Append(@, [t |-> "pl"])] /\ y' = y) ||| TRUE ||| CONSTRAINT Sm ||| Sm == \A i \in 0..1 : Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
w_EwD ||| x = <<>> /\ y = 0 ||| x' = Append(x, [t |-> "pl"]) /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == Len(SelectSeq(x, LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit ok
w_EwE ||| x = <<[t |-> "tok", q |-> 0]>> /\ y = 0 ||| x' = Append(x, [t |-> "pl"]) /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == Len(SelectSeq(x, LAMBDA mm : mm.t = "pl")) < 2
# TLC 0 4/3 d3 | v0.4.0 0 4/3 | jit ok
w_EwF ||| x = <<[t |-> "tok", q |-> 0]>> /\ y = 0 ||| x' = Append(x, [t |-> "pl"]) /\ y' = y ||| TRUE ||| CONSTRAINT Sm ||| Sm == Len(x) < 4
# TLC 0 5/4 d3 | v0.4.0 0 5/4 | jit ok
x_ExA ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x[1].t = "tok" /\ x' = <<[x[1] EXCEPT !.q = IF @ < 2 THEN @ + 1 ELSE @, !.c = "w"]>> /\ y' = y ||| TRUE
# TLC 0 5/4 d3 | v0.4.0 0 5/4 | jit ok
x_ExB ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x[1].t = "tok" /\ x' = <<[x[1] EXCEPT !.c = "w", !.q = IF @ < 2 THEN @ + 1 ELSE @]>> /\ y' = y ||| TRUE
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit ok
x_ExC ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x' = <<[x[1] EXCEPT !.q = 1, !.c = "w"]>> /\ y' = y ||| TRUE
# TLC 12 - | v0.4.0 12 - | jit ok
x_ExD ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x' = <<[x[1] EXCEPT !.q = "s", !.t = 3, !.c = {}]>> /\ y' = y ||| x[1].t # "pl"
# TLC 75 0/0 | v0.4.0 1 - | jit ok
x_ExE ||| x \in {<<<<1, 2>>>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x' = <<[[x[1] EXCEPT ![1] = 1] EXCEPT !.c = "w"]>> /\ y' = y ||| TRUE
# TLC 75 2/2 d1 | v0.4.0 1 - | jit stop
x_ExF ||| x \in {<<<<>>>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x' = <<[x[1] EXCEPT !.q = 1, !.c = "w"]>> /\ y' = y ||| TRUE
# TLC 75 3/3 d2 | v0.4.0 1 - | jit ok
x_ExG ||| x \in {<<1, 2>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| y = 0 /\ y' = [x[1] EXCEPT !.q = 1, !.c = "w"] /\ x' = x ||| TRUE
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit stop
x_ExH ||| x \in {{[t |-> "pl"]}, {[t |-> "tok", q |-> 0, c |-> "b"]}} /\ y = 0 ||| x' = {[z EXCEPT !.q = 1, !.c = "w"] : z \in x} /\ y' = y ||| TRUE
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit ok
x_ExI ||| x \in {[a |-> [t |-> "pl"]], [a |-> [t |-> "tok", q |-> 0, c |-> "b"]]} /\ y = 0 ||| x' = [x EXCEPT !.a.q = 1, !.a.c = "w"] /\ y' = y ||| TRUE
# TLC 0 12/5 d3 | v0.4.0 0 12/5 | jit ok
x_ExJ ||| x \in {[i \in 1..2 |-> [t |-> "pl"]], [i \in 1..2 |-> [t |-> "tok", q |-> i, c |-> "b"]]} /\ y = 0 ||| \E i \in 1..2 : x' = [x EXCEPT ![i].q = 1, ![i].c = "w"] /\ y' = y ||| TRUE
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit stop
xi_XiA ||| x \in {{[t |-> "pl"]}, {[t |-> "tok", q |-> 0, c |-> "b"]}} /\ y = 0 ||| x' = {[z EXCEPT !.q = 1] : z \in x} /\ y' = y ||| TRUE
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit stop
xi_XiB ||| x \in {{[t |-> "pl"]}, {[t |-> "tok", q |-> 0, c |-> "b"]}} /\ y = 0 ||| x' = {[[z EXCEPT !.q = 1] EXCEPT !.c = "w"] : z \in x} /\ y' = y ||| TRUE
# TLC 0 6/4 d2 | v0.4.0 0 6/4 | jit stop
xi_XiC ||| x \in {{[t |-> "pl"]}, {[t |-> "tok", q |-> 0, c |-> "b"]}} /\ y = 0 ||| x' = {[z EXCEPT !.q = 1, !.t = "w"] : z \in x} /\ y' = y ||| TRUE
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit stop
xi_XiD ||| x \in {{[t |-> "pl"], [t |-> "tok", q |-> 0, c |-> "b"]}, {[t |-> "a"]}} /\ y = 0 ||| x' = {[z EXCEPT !.q = 1, !.c = "w"] : z \in x} /\ y' = y ||| \A z \in {[w EXCEPT !.q = 1, !.c = "w"] : w \in x} : z.t # "zz"
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit stop
xi_XiE ||| x \in {{[t |-> "pl"]}, {[t |-> "tok", q |-> 0, c |-> "b"]}} /\ y = 0 ||| x' = UNION {{[z EXCEPT !.q = 1, !.c = "w"]} : z \in x} /\ y' = y ||| TRUE
# TLC 0 6/4 d2 | v0.4.0 0 6/4 | jit stop
xj_XjA ||| x \in {{[t |-> "a", q |-> 0]}, {[t |-> "tok", q |-> 0]}} /\ y = 0 ||| x' = {[z EXCEPT !.q = 1] : z \in x} /\ y' = y ||| TRUE
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit stop
xj_XjB ||| x = {[t |-> "a", q |-> 0]} /\ y = 0 ||| x' = {[z EXCEPT !.q = 1] : z \in x} /\ y' = y ||| TRUE
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit stop
xj_XjC ||| x = {[t |-> "a", q |-> 0], [t |-> "b"]} /\ y = 0 ||| x' = {[z EXCEPT !.q = 1] : z \in x} /\ y' = y ||| TRUE
# TLC 0 5/3 d2 | v0.4.0 0 5/3 | jit stop
xj_XjD ||| x = {[t |-> "a", q |-> 0], [t |-> "b"]} /\ y = 0 ||| \E z \in x : x' = {[z EXCEPT !.q = 1]} /\ y' = y ||| TRUE
# TLC 0 5/2 d2 | v0.4.0 0 5/2 | jit stop
xj_XjE ||| x = {[t |-> "a", q |-> 0], [t |-> "b"]} /\ y = 0 ||| \E z \in x : x' = (x \ {z}) \cup {[z EXCEPT !.q = 1]} /\ y' = y ||| TRUE
# TLC 0 3/2 d2 | v0.4.0 0 3/2 | jit not rerun
xj_XjF ||| x = [t |-> "a", q |-> 0] /\ y = {[t |-> "b"]} ||| x' = [x EXCEPT !.q = 1] /\ y' = y \cup {[x EXCEPT !.q = 2]} ||| TRUE
# TLC 0 4/4 d3 | v0.4.0 1 - | jit not rerun
y_EyA ||| x \in {<<[t |-> "pl"]>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| x[1].t = "tok" /\ x' = Append(x, [x[1] EXCEPT !.q = @ + 1, !.c = "w"]) /\ Len(x) < 3 /\ y' = y ||| TRUE
# TLC 0 12/12 d4 | v0.4.0 1 - | jit not rerun
y_EyB ||| x \in {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>} /\ y = 0 ||| /\ Len(x) < 3 /\ y' = y /\ (x' = Append(x, [t |-> "pl"]) \/ \E j \in 1..Len(x) : x[j].t = "tok" /\ x' = Append(x, [x[j] EXCEPT !.q = @ + 1, !.c = "w"])) ||| TRUE
# TLC 12 25/23 d3 | v0.4.0 1 - | jit not rerun
y_EyC ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \E i \in 0..1 : /\ Len(x[i]) < 3 /\ y' = y /\ (x' = [x EXCEPT ![i] = Append(@, [t |-> "pl"])] \/ \E j \in 1..Len(x[i]) : x[i][j].t = "tok" /\ x' = [x EXCEPT ![1-i] = Append(@, [x[i][j] EXCEPT !.q = @ + 1, !.c = "w"]), ![i] = <<>>]) ||| \A i \in 0..1 : Len(x[i]) < 3
# TLC 12 25/23 d3 | v0.4.0 1 - | jit not rerun
y_EyD ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \E i \in 0..1 : /\ Len(x[i]) < 3 /\ y' = y /\ (x' = [x EXCEPT ![i] = Append(@, [t |-> "pl"])] \/ \E j \in 1..Len(x[i]) : x[i][j].t = "tok" /\ x' = [x EXCEPT ![1-i] = Append(@, [x[i][j] EXCEPT !.q = @ + 1, !.c = IF y = 0 THEN "w" ELSE x[i][j].c]), ![i] = <<>>]) ||| \A i \in 0..1 : Len(x[i]) < 3
# TLC 0 52/36 d5 | v0.4.0 0 52/36 | jit not rerun
z_EzA ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \E i \in 0..1 : /\ Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2 /\ y' = y /\ (x' = [x EXCEPT ![i] = Append(@, [t |-> "pl"])]) ||| TRUE
# TLC 0 334/180 d8 | v0.4.0 0 334/180 | jit not rerun
z_EzB ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \E i \in 0..1 : /\ Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2 /\ y' = y /\ (x' = [x EXCEPT ![i] = Append(@, [t |-> "pl"])] \/ \E j \in 1..Len(x[i]) : x[i][j].t = "tok" /\ x' = [x EXCEPT ![1-i] = Append(@, [x[i][j] EXCEPT !.q = (@ + 1) % 3, !.c = "w"]), ![i] = <<>>]) ||| \A i \in 0..1 : Len(x[i]) < 9
# TLC 0 76/36 d5 | v0.4.0 0 76/36 | jit not rerun
z_EzC ||| x \in [0..1 -> {<<>>, <<[t |-> "tok", q |-> 0, c |-> "b"]>>}] /\ y = 0 ||| \E i \in 0..1 : /\ Len(SelectSeq(x[i], LAMBDA mm : mm.t = "pl")) < 2 /\ y' = y /\ (x' = [x EXCEPT ![i] = Append(@, [t |-> "pl"])] \/ \E j \in 1..Len(x[i]) : x[i][j].t = "pl" /\ x' = [x EXCEPT ![i] = SubSeq(@, 1, j-1) \o SubSeq(@, j+1, Len(@))]) ||| \A i \in 0..1 : Len(x[i]) < 9
```
