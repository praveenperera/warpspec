DONE

Model: Grok 5

Base commit `31ca4cdec` on `cloud/compiled-red-tests`.

## Answers that differ from TLC

None of the 124 specs below gave a different exit code, generated or distinct count, depth, violated name or trace in any of the five modes, before or after the changes.

The only difference is the wording of one kind of error. It is the same in every mode that answers, including `interp`, and the same before and after. For `SymScalars` (and `YInts`, `YLate`, `YNeg`, `YOne`, `YStrs`, `YTypedOne`) TLC prints `Attempted to compare the typed model value b_1 and non-model value FALSE` and WarpSpec prints `Attempted to compare model value b_1 with boolean FALSE`. The other six differ in the same way. Exit code, counts and trace agree. I treated it as diagnostic wording (category 4 in `AGENTS.md`) and left it.

```tla
---- MODULE SymScalars ----
EXTENDS TLC
CONSTANTS b_1, u, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> b_1)
    \/ x = (p1 :> FALSE) @@ (p2 :> b_1) @@ (p3 :> u)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> FALSE)
Next == UNCHANGED x
====
\* cfg:
INIT Init
NEXT Next
CONSTANTS b_1 = b_1 u = u
CONSTANTS p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
CHECK_DEADLOCK FALSE
```

## Machine

```
Sat Jan  2 07:19:39 PM UTC 2027
rustc 1.83.0 (90b35a623 2024-11-26)
cargo 1.83.0 (5ffbef321 2024-10-29)
--: line 1: just: command not found
openjdk version "21.0.13.1" 2026-11-17
OpenJDK Runtime Environment (build 21.0.13.1+2-1-24.04.1-Ubuntu)
OpenJDK 64-Bit Server VM (build 21.0.13.1+2-1-24.04.1-Ubuntu, mixed mode, sharing)
ls: cannot access '/workspace/target': No such file or directory
ls: cannot access 'tools/tla2tools.jar': No such file or directory
4
               total        used        free      shared  buff/cache   available
Mem:              15          10           3           0           1           4
Swap:              0           0           0
```

Setup took about 35 seconds from 19:19:39 UTC. Rust 1.101.0 with rustfmt and clippy, installed through rustup, was ready after 27 s. TLC of revision `faafd1753ce53f89ea378419a697cfd2c905f3b7`, built alongside it with Ant 1.10.15 as `.github/workflows/fuzztla-nightly.yml` does, was ready after 35 s. The CommunityModules jar that workflow names was fetched about a minute later, because the `BagToSet` specs extend `SequencesExt`. Everything stayed outside the repository.

The default `c++` here is a clang that finds no C++ headers. I pointed `c++` and `CXX` at the installed `g++` and installed nothing for it. `just` was missing and was not installed.

Builds used `CARGO_PROFILE_DEV_OPT_LEVEL=1` and no debug info, with `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`.

## Summary

| Test | On the base commit | Decision |
| --- | --- | --- |
| `set_widths::a_set_that_outgrows_every_list_is_kept_whole` | red | A rule was lost. Fixed in the compiler. |
| `set_widths::a_set_that_outgrows_its_guess_gets_a_bit_for_each_integer` | red | Same cause, same fix. |
| `codegen_budget::a_fold_over_subset_generates_a_bounded_model` | red, 5,349,232 bytes | A limit was lost. Fixed in the compiler, 864,889 bytes. |
| `pipeline_parity::a_view_that_fails_stops_the_check` | green | Nothing to change. |
| `pipeline_parity::symmetry` | green | Nothing to change. |
| `pipeline_parity::symmetry_over_values_of_unlike_types` | green | Nothing to change. |
| `set_builtins::init_draws_each_member_as_often_as_tlc` | green | Nothing to change. |
| `build_api` (`m_abi_check`) | red | The C++ caller in the test was stale. Fixed there. |
| `navigation` (`src/c/head.rs`) | green | Nothing to change. |

No expectation of any test was changed.

## What was wrong and what changed

Line numbers of causes refer to the base commit, those of changes to the final tree.

### Set sizes (`tests/set_widths.rs`)

`Grows` (`tests/set_widths.rs:129`) expects one widening step that gives the set a bit for each integer. `Pairs` (`tests/set_widths.rs:190`) expects the set to end up kept whole outside the state. Both answered as TLC does, but without any widening step.

Cause: commit `f65d490ea` "Evaluate every large known set by rows" (`origin/cloud/known-sets`) added `bind_counted` in `crates/gen/src/pipeline/analysis/infer/eval.rs`. At line 468 it sizes a set map `{e : i \in S}` by `Shapes::most` (`crates/gen/src/pipeline/analysis/shape.rs:267`). Where a set has no known size, `most` falls back to the number of values its members could be drawn from. A range with run-time ends has no known size (`crates/gen/src/pipeline/analysis/shape/ops.rs:47`), so that number became the set's size.

That bypassed the rule the layout owns. `crates/gen/src/pipeline/analysis/shape/project.rs:41-43` says that how many members a set could be drawn from does not tell its size, and line 239 takes that number only up to 256. A set filter already keeps only the known size (`infer/eval.rs:627`). Once the size counted as known, `whole_sets` (`crates/gen/src/pipeline/schema.rs:269`) could no longer move the set out of the state.

For `Grows` the result was the same 16-word layout, reached directly. For `Pairs` it was a 200-word list where a 1-word state had been. With a larger guard the forced JIT lost its answer: `P1500` stopped with "layout limit: a state of 1200 words, past the 512 a search holds" and `P3000` likewise. `P600` took 480 words, against 1 word now. In the second test only `Pairs` failed. So I treated this as a lost rule.

Change (`321c7542a`): `Shapes::told` (`shape.rs:273`) gives the size only where the size of the set itself is known, sharing its body with `most`. `bind_counted` uses it (`infer/eval.rs:468`). A set map over a set of known size keeps the size `f65d490ea` gave it. A unit test in `shape.rs` covers both.

### Model size (`tests/codegen_budget.rs:135`)

`warpspec gen` wrote 5,349,232 bytes for `specs/regress/SnapshotFold.tla`. Built from `origin/jit-cpu-checks` (`448c88680`) it writes 526,284 bytes.

Cause: commit `fb63a9683` "Evaluate deep recursion in stages" (`origin/cloud/corpus-budget`) added `unfolds_open` (`crates/gen/src/pipeline/specialize/apply.rs:709`, used at line 677). The rule unfolds a chain of calls that nothing bounds up to the limit of 256 nested calls. Before, such a call was not unfolded. `snap` holds `NULL` or a record and is kept as a handle, so `DOMAIN seq` in `SumSeq` has no bound, and `f[s \in SUBSET set]` was unfolded 124 levels deep. The specializer counted only about 10,000 nodes. The lowered function weighed about 26.5 million, above the limit `LIGHT` (16,777,216) in `crates/gen/src/pipeline/lower/weight.rs:17`. `unrolled` (`crates/gen/src/pipeline/specialize/expansion.rs:54`) tried a shallower recursion only when a program was declined, so this one was kept. With no such call unfolded in a scratch build the model had about 551,000 bytes.

Change (`fc2fa5259`): when the program does not fit and unfolded such a chain, `unrolled` (`expansion.rs:64`) writes it again with at most 16 and then 4 calls (`SHORTER_CHAINS`, line 32) and keeps the lighter one. `unfolds_open` (`apply.rs:710`) applies the limit. A loop that takes over tail calls starts no later than that limit (`tail.rs:126`). A call past the limit stops the run as a call past any other unfolded depth does (`recursion deeper than compiled limit`). Programs that are light keep the full depth. `docs/architecture.md` and `CHANGELOG.md` describe it.

Decision: I chose a retry driven by weight over a fixed limit, so that cheap chains such as `RCheap2` (90 calls) keep their depth. Of the limits I tried, 16 was the largest that fit: 24 gave 1.19 MB and 32 gave 1.63 MB. The cost is that a forced-JIT run needing more than 16 calls of a costly chain now stops (`RTwenty`, `RForty`). The default mode still answers through the interpreter. In return, chains that were too heavy to compile at all now answer (`RMid`, `RMidErr`, `RMidViol`).

### C++ caller (`crates/lir/tests/build_api.rs:913`)

Functions the C emitter writes take a trailing `ws_trap` argument (`crates/lir/src/c.rs:24`, `crates/lir/src/c/expr.rs:248`). The hand-written caller passed it to `m_arith_all` and `m_control_all` but not to `m_abi_check` (line 913), `m_ref_snapshot_alias` (916) or `m_ref_select_snapshot_alias` (918). The emitter is right, so the caller in the test now passes it. No assertion changed. On the base commit the test fails with "too few arguments to function `m_abi_check`".

### Tests that were already green

The base commit holds these expectations, and they pass:

- `ViewUnlikeInOneBranch`, `crates/gen/tests/pipeline_parity.rs:216`: declined as `Interned`.
- `SymmetryViewOmitted`, line 843: declined as `Identity`.
- `SymScalars`, `SymEqualFunctions`, `SymEqualTuples`, lines 908-914: stop at a value past the stored form.
- `BagToSet`, `crates/gen/tests/set_builtins.rs:102`: compiles with TLC's counts.
- `crates/lir/README.md:47` lists `head.rs`.

The first three are the expectations `master` has. The failures in the brief match another line, `origin/ci/line-compiled`, which expects `Feature` and `OutsideUniverse` (the expectations `1ee9fdb0d` on `origin/cloud/gpu-maps` introduced), still expects `BagToSet` to be declined, and has a README without `head.rs`. `70a1248e4` on `origin/cloud/jit-set-forms` changed `BagToSet` to expect the counts. I did not look for the commit that made it compile. I still compared these specs and neighbours of each with TLC. The parity harness asserts the kind of ending and the counts; I left those tests as they are because the brief says to change only what is needed.

## Comparison with TLC

Each spec ran in TLC with `-workers 1 -noGenerateSpecTE -metadir <tmp>` and in `warpspec check --cpu --json --threads 1` with `--cpu-backend jit`, `--cpu-backend interp`, no backend flag, `--compact 16` and `--spill disk`. Compared: exit code, generated, distinct, depth, violated name, message and the states of the trace. Messages and states were compared without whitespace. A message also counted as equal when WarpSpec's was contained in TLC's, which happened only where TLC puts `Evaluating invariant Inv failed.` in front. Action labels of trace steps were not compared.

The TLC column is `exit generated/distinct/depth [violated] [tN states of trace]`. `-` means TLC printed no totals. A cell without mode names holds for all five modes. `--compact` refuses every VIEW. Stop reasons are cut short.

Groups: `M*` and `P600`, `P1500`, `P3000` around the set sizes, `R*` and `Halves` around recursion, `V*` around `ViewUnlikeInOneBranch`, `O*` around `SymmetryViewOmitted`, `Y*` around `SymScalars`, `B*` around `BagToSetCup`.

| Spec | TLC | Before | After |
| --- | --- | --- | --- |
| `BBig` | 0 768/768/1 | jit,interp,default,spill: = TLC; compact: stop: search capacity exhausted: compact_set_full | jit,interp,default,spill: = TLC; compact: stop: search capacity exhausted: compact_set_full |
| `BCap` | 0 4/4/1 | = TLC | = TLC |
| `BCopies` | 0 8/8/1 | = TLC | = TLC |
| `BEmpty` | 0 2/2/1 | = TLC | = TLC |
| `BEmptyBag` | 0 2/2/1 | = TLC | = TLC |
| `BErr` | 75 0/0/0 | = TLC | = TLC |
| `BErrIn` | 75 0/0/0 | = TLC | = TLC |
| `BInt` | 0 5/5/1 | = TLC | = TLC |
| `BInv` | 12 - Inv t1 | = TLC | = TLC |
| `BLazy` | 0 12/8/1 | = TLC | = TLC |
| `BMinus` | 0 6/6/1 | = TLC | = TLC |
| `BNeg` | 0 5/5/1 | = TLC | = TLC |
| `BNotBag` | 0 5/5/1 | = TLC | = TLC |
| `BOne` | 0 4/4/1 | = TLC | = TLC |
| `BRec` | 0 4/4/1 | = TLC | = TLC |
| `BSetToBag` | 0 8/8/1 | = TLC | = TLC |
| `BStr` | 0 4/4/1 | = TLC | = TLC |
| `BTup` | 0 4/4/1 | = TLC | = TLC |
| `BZero` | 0 5/5/1 | = TLC | = TLC |
| `BagToSetCup` | 0 8/8/1 | = TLC | = TLC |
| `BagToSetIf` | 0 8/8/1 | = TLC | = TLC |
| `BagToSetLet` | 0 8/8/1 | = TLC | = TLC |
| `Grows` | 0 4/4/4 | = TLC | = TLC |
| `Halves` | 0 500/500/500 | jit,interp,default,spill: = TLC; compact: stop: search capacity exhausted: compact_set_full | jit,interp,default,spill: = TLC; compact: stop: search capacity exhausted: compact_set_full |
| `InFunction` | 0 181/100/19 | = TLC | = TLC |
| `InRecord` | 0 10/10/10 | = TLC | = TLC |
| `InSet` | 12 14/14/14 Inv t14 | = TLC | = TLC |
| `Interval` | 0 14/14/14 | = TLC | = TLC |
| `MEmpty` | 0 4/4/4 | = TLC | = TLC |
| `MErr` | 255 4/4/4 t4 | = TLC | = TLC |
| `MErrBound` | 255 4/4/4 t4 | = TLC | = TLC |
| `MFiltered` | 12 5/5/5 Inv t5 | = TLC | = TLC |
| `MKnown` | 0 4/4/4 | = TLC | = TLC |
| `MKnownBig` | 12 3/3/3 Inv t3 | jit,compact,spill: stop: unsupported feature: a function too large to compile in the memory a c; interp,default: = TLC | jit,compact,spill: stop: unsupported feature: a function too large to compile in the memory a c; interp,default: = TLC |
| `MMulti` | 0 7/7/7 | = TLC | = TLC |
| `MNeg` | 0 5/5/5 | = TLC | = TLC |
| `MOver` | 0 4/3/3 | = TLC | = TLC |
| `MRec` | 0 6/6/6 | = TLC | = TLC |
| `MSmall` | 0 6/6/6 | = TLC | = TLC |
| `MStr` | 12 6/6/6 Inv t6 | = TLC | = TLC |
| `MSym` | 0 36/21/11 | = TLC | = TLC |
| `MTwo` | 0 8/7/6 | = TLC | = TLC |
| `OAlike` | 0 3/2/2 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `ODiv` | 255 1/1/1 t1 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `OEmpty` | 0 3/2/2 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `OGuard` | 0 3/3/3 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `OInit` | 255 - | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `OInv` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `OLate` | 75 4/3/3 t3 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `ONeg` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `ONoSym` | 75 2/1/1 t1 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `ORec` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `OSame` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `OShown` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `OStr` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `OSymVal` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: a VIEW with SYMMETRY that may tell which image TLC; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: a VIEW with SYMMETRY that may tell which image TLC; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `OTup` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `OTwo` | 75 3/2/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `P1500` | 12 9/9/9 Inv t9 | jit: stop: layout limit: a state of 1200 words, past the 512 a search holds; interp,default: = TLC; compact,spill: stop: needs a compiled search | = TLC |
| `P3000` | 12 9/9/9 Inv t9 | jit: stop: layout limit: a state of 3000 words, past the 512 a search holds; interp,default: = TLC; compact,spill: stop: needs a compiled search | = TLC |
| `P600` | 12 9/9/9 Inv t9 | = TLC | = TLC |
| `Pairs` | 12 9/9/9 Inv t9 | = TLC | = TLC |
| `RBits` | 0 16/16/16 | = TLC | = TLC |
| `RCheap` | 0 5/5/5 | jit,compact,spill: stop: a value left the JIT runner's encoding; interp,default: = TLC | jit,compact,spill: stop: a value left the JIT runner's encoding; interp,default: = TLC |
| `RCheap2` | 0 5/5/5 | = TLC | = TLC |
| `RCostly` | 0 8/8/8 | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `RCostlyDeep` | 0 26/26/26 | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `RCostlyErr` | 76 6/6/6 t6 | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `RCostlyViol` | 12 6/6/6 Inv t6 | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `REmpty` | 0 2/2/2 | = TLC | = TLC |
| `RErr` | 76 6/6/6 t6 | = TLC | = TLC |
| `RFew` | 0 5/5/5 | = TLC | = TLC |
| `RForty` | 0 42/42/42 | = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `RMid` | 0 8/8/8 | jit,compact,spill: stop: unsupported feature: a function too large to compile in the memory a c; interp,default: = TLC | = TLC |
| `RMidDeep` | 0 22/22/22 | jit,compact,spill: stop: unsupported feature: a function too large to compile in the memory a c; interp,default: = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `RMidErr` | 76 6/6/6 t6 | jit,compact,spill: stop: unsupported feature: a function too large to compile in the memory a c; interp,default: = TLC | = TLC |
| `RMidViol` | 12 9/9/9 Inv t9 | jit,compact,spill: stop: unsupported feature: a function too large to compile in the memory a c; interp,default: = TLC | = TLC |
| `RNeg` | 0 8/8/8 | = TLC | = TLC |
| `ROp` | 0 8/8/8 | = TLC | = TLC |
| `RSeq` | 0 8/8/8 | = TLC | = TLC |
| `RSet` | 0 8/8/8 | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `RTail` | 0 5/5/5 | = TLC | = TLC |
| `RTen` | 0 12/12/12 | = TLC | = TLC |
| `RTwenty` | 0 22/22/22 | = TLC | jit,compact,spill: stop: (recursion deeper than compiled limit); interp,default: = TLC |
| `RTwo` | 0 13/13/7 | = TLC | = TLC |
| `RViol` | 12 10/10/10 Inv t10 | = TLC | = TLC |
| `SnapshotFold` | 0 1763/860/9 | jit,compact,spill: stop: unsupported construct in compiled model; interp,default: = TLC | jit,compact,spill: stop: unsupported construct in compiled model; interp,default: = TLC |
| `SymEqualFunctions` | 75 1/0/1 t1 | = TLC | = TLC |
| `SymEqualTuples` | 75 2/0/1 t1 | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp |
| `SymScalars` | 75 1/0/1 t1 | = TLC, other wording | = TLC, other wording |
| `Symmetric` | 0 100/55/19 | = TLC | = TLC |
| `SymmetryViewOmitted` | 75 2/1/1 t1 | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: identity-sensitive: an ambiguous handle order under VIEW; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `VAlike` | 0 5/2/1 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `VCase` | 75 2/1/1 t1 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `VDiv` | 75 2/1/1 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `VEmpty` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `VInv` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `VKinds` | 0 5/2/1 | jit,spill: stop: unsupported feature: a conditional whose arms have values of different; interp,default: = TLC; compact: stop: no VIEW under --compact | jit,spill: stop: unsupported feature: a conditional whose arms have values of different; interp,default: = TLC; compact: stop: no VIEW under --compact |
| `VLateAlike` | 0 4/4/4 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `VLater` | 0 2/1/1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `VLaterEmpty` | 0 2/1/1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `VNever` | 0 6/4/2 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `VOther` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `VRec` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `VStr` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `VTup` | 75 2/1/1 t1 | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact | jit,interp,default,spill: = TLC; compact: stop: no VIEW under --compact |
| `VTwo` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `ViewUnlikeInOneBranch` | 75 2/1/1 t1 | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search | jit: stop: a temporary needs the CPU's interned-value arena; interp,default: = TLC; compact: stop: no VIEW under --compact; spill: stop: needs a compiled search |
| `YDiff` | 75 1/0/1 t1 | = TLC | = TLC |
| `YEmptySets` | 0 4/1/1 | = TLC | = TLC |
| `YErr` | 75 0/0/0 | = TLC | = TLC |
| `YIntBool` | 75 1/0/1 t1 | = TLC | = TLC |
| `YInts` | 75 1/0/1 t1 | = TLC, other wording | = TLC, other wording |
| `YInv` | 12 - Inv t1 | = TLC | = TLC |
| `YLate` | 75 2/1/1 t1 | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: = TLC, other wording | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: = TLC, other wording |
| `YNeg` | 75 1/0/1 t1 | = TLC, other wording | = TLC, other wording |
| `YOne` | 75 1/0/1 t1 | = TLC, other wording | = TLC, other wording |
| `YRec` | 75 3/0/1 t1 | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp |
| `YSets` | 75 3/0/1 t1 | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp |
| `YStrs` | 75 1/0/1 t1 | = TLC, other wording | = TLC, other wording |
| `YTup` | 75 3/0/1 t1 | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp | jit,compact,spill: stop: the value core declined an operation: not a canonical layout: attempte; interp,default: stop: an error checking an initial state, on a value whose source the interp |
| `YTyped` | 0 4/1/1 | = TLC | = TLC |
| `YTypedOne` | 75 1/0/1 t1 | = TLC, other wording | = TLC, other wording |
| `YUntyped` | 0 4/1/1 | = TLC | = TLC |

Separately, I ran 243 specs of `specs/` and `tests/` that have recursion or a comprehension on forced JIT with both binaries, without TLC and with a 20 s limit. I compared exit code, counts, message and model layout. The only two differences, `CommunityIO` and `ViewSnapshot`, came from files earlier runs left behind. Rerun each in an empty folder, both binaries agree.

## Tests and results

| Command | Result |
| --- | --- |
| `cargo test --locked --test set_widths` | 7 passed |
| `cargo test --locked --test codegen_budget` | 4 passed |
| `cargo test --locked -p warpspec-gen --lib --tests --no-fail-fast -- --skip _on_rustc` | 53 binaries, 579 passed, 3 failed, 4 ignored. `--lib`: 86 passed. `recursion_ends`: 20 passed |
| `cargo test --locked -p warpspec-lir --lib --tests --no-fail-fast -- --skip _on_rustc` | 16 binaries, 154 passed. `--lib`: 33 passed. `build_api`: 8 passed. `navigation`: 2 passed |
| `cargo test --locked --test soundness_audit -- --skip _on_rustc known_sets:: stored_sets:: dense_bitmap:: interval_set_rep:: runtime_class_sets:: domain_forms:: lazy_union:: composition_places:: symmetry_storage:: runtime_kinds::` | 459 passed, 21 failed |
| `cargo test --locked --test soundness_audit -- --skip _on_rustc level_bounds:: lazy_filter_errors:: emitted_stop:: gen_error_class:: evaluation_order::` | 293 passed, 12 failed |
| `cargo fmt --all -- --check` | clean |
| `cargo clippy --locked --workspace --all-targets -- -D warnings` | clean |
| `cargo xtask check-arch`, `cargo xtask check-internal-ids` | clean |

Every failing test was run again on the base commit and fails the same way. I did not touch them. For the audit tests I compared the assertion that failed; cases after that assertion in the same test were not reached.

| Test | Base commit | Final commit |
| --- | --- | --- |
| `pipeline_analysis::a_compiled_answer_is_tlcs_or_none` | `K3x14`, `K6x13`, `K6x21` stopped | same |
| `refusal_neighbors::every_decline_rule_triggers_and_has_a_passing_neighbor` | 5 of 26 triggers compile | same |
| `steps_regress::regress_small_compiling_models_match_interp_step_by_step` | 65 specs differ from the recorded skips | same |
| 15 tests of `composition_places` | need `WARPSPEC_TEST_RUSTC=1` | same |
| `evaluation_order::normalized_sets::permutations_runtime` | got Some(1), expected Some(75) (`tests/soundness_audit/evaluation_order.rs:837:9`) | same |
| `evaluation_order::printed_sets::permutations` | got Some(1), expected Some(75) (`tests/soundness_audit/evaluation_order.rs:837:9`) | same |
| `evaluation_order::union_module_errors::empty_interval` | got Some(255), expected Some(1) (`tests/soundness_audit/evaluation_order.rs:322:5`) | same |
| `evaluation_order::union_module_errors::empty_operand` | got Some(255), expected Some(1) (`tests/soundness_audit/evaluation_order.rs:322:5`) | same |
| `evaluation_order::union_module_errors::named` | got Some(75), expected Some(1) (`tests/soundness_audit/evaluation_order.rs:322:5`) | same |
| `evaluation_order::union_module_errors::repeated_operand` | got Some(75), expected Some(1) (`tests/soundness_audit/evaluation_order.rs:322:5`) | same |
| `gen_error_class::community_predicate_errors_keep_their_class` | got Some(75), expected Some(1) (`tests/soundness_audit/support.rs:857:29`) | same |
| `lazy_filter_errors::a_view_counts_the_states_a_source_it_reads_decides::enumeration` | got Some(75), expected Some(1) (`tests/soundness_audit/lazy_filter_errors.rs:1203:13`) | same |
| `lazy_filter_errors::a_walk_tests_a_lazy_filter_as_tlc_does` | got Some(0), expected Some(1) (`tests/soundness_audit/lazy_filter_errors.rs:523:17`) | same |
| `lazy_filter_errors::an_error_in_a_lazy_filter_never_answers_otherwise_than_tlc` | got Some(75), expected Some(1) (`tests/soundness_audit/lazy_filter_errors.rs:152:21`) | same |
| `lazy_filter_errors::sorting_an_outer_union_fails_where_tlc_builds_it` | got Some(75), expected Some(1) (`tests/soundness_audit/lazy_filter_errors.rs:779:21`) | same |
| `lazy_union::tlceval_converts_as_tlc_does_where_it_caches` | got Some(1), expected Some(75) (`tests/soundness_audit/evaluation_order.rs:195:13`) | same |
| `level_bounds::higher_order_let_properties_preserve_the_operators_level` | got Some(75), expected Some(1) (`tests/soundness_audit/support.rs:589:13`) | same |
| `runtime_class_sets::an_interned_union_past_max_set_size_is_never_passed` | got Some(75), expected Some(1) (`tests/soundness_audit/runtime_class_sets.rs:759:9`) | same |
| `stored_sets::a_stored_interval_on_the_right_of_a_union_is_compared` | got Some(76), expected Some(1) (`tests/soundness_audit/evaluation_order.rs:322:5`) | same |
| `stored_sets::a_write_through_a_local_operator_is_read_back` | got Some(12), expected Some(1) (`tests/soundness_audit/evaluation_order.rs:322:5`) | same |
| `stored_sets::sets_inside_stored_values_keep_their_form` | got Some(0), expected Some(1) (`tests/soundness_audit/evaluation_order.rs:322:5`) | same |
| `stored_sets::unknown_stored_set_forms_refuse_and_function_stored_intervals_keep_rep` | got String("generation"), expected "runner" (`tests/soundness_audit/evaluation_order.rs:331:5`) | same |

## Not run

- `just pre-push` as one command. Its fmt, clippy, architecture and internal-ID parts ran singly.
- clippy, fmt and tests of `xtask` and `xtask/fetch-corpus`, and the Python tests in `scripts/`.
- Anything with `WARPSPEC_TEST_RUSTC=1`, so no `rustc` backend run and no `composition_places` result.
- The other `soundness_audit` modules. Of the 25 that `cargo xtask select-audit --base 31ca4cdec` names, 8 ran.
- Root suites other than `set_widths`, `codegen_budget` and those audit modules.
- `cargo xtask verify kept-answers check`, `kept-tests check`, `cross_product`, fuzzing and benchmarks.
- Corpus models. `corpus/` is absent here, so tests that need it may have skipped silently. I did not check `LeastCircularSubstring`, `BufferedRandomAccessFile` or `SDP_Verification`, which `CHANGELOG.md` names in the same entry.
- `cargo xtask tlc probe`. I ran the same pinned TLC directly.
- Doctests and GPU backends.

## What stays open

- A forced-JIT run of a costly unbounded chain that needs more than 16 calls stops where the base commit answered (`RTwenty`, `RForty`). The default mode answers. Keeping both the depth and the size would need non-tail recursion compiled as a loop.
- The retry keys on weight. A chain whose model is large in bytes but light in weight is not shortened. `SnapshotFold` has about 18% of room under the limit.
- A program that is heavy for another reason and also has such a chain loses depth too, and is specialized and lowered up to three times.
- `SnapshotFold` still stops on forced JIT, as it did on the base commit and on `origin/jit-cpu-checks`.
- The wording difference for typed model values described at the top.
- The first commit, `c76ab23d9`, carries a `Co-authored-by` trailer that the environment added. Removing it would need a force-push. Later commits have none.
- `VLater` and `VLaterEmpty` never reach their failing branch, so they test less than their names say.

## Specs

<details><summary>Every spec of the table and its config</summary>

### BBig

```tla
---- MODULE BBig ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET (1..m + 6) |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BCap

```tla
---- MODULE BCap ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cap (SUBSET {n}))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BCopies

```tla
---- MODULE BCopies ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 3])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BEmpty

```tla
---- MODULE BEmpty ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {} |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BEmptyBag

```tla
---- MODULE BEmptyBag ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet(EmptyBag)
Init == n \in {2, 3} /\ x \in (S(n) \cup {1})
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BErr

```tla
---- MODULE BErr ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup {1 \div (n - n)})
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BErrIn

```tla
---- MODULE BErrIn ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1 \div Cardinality(s)])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BInt

```tla
---- MODULE BInt ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([i \in 1..m |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BInv

```tla
---- MODULE BInv ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == ~(Cardinality(x) = 2 /\ n = 3)
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
INVARIANT Inv
```

### BLazy

```tla
---- MODULE BLazy ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup (SUBSET {n}))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BMinus

```tla
---- MODULE BMinus ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \ {{}})
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BNeg

```tla
---- MODULE BNeg ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([i \in 1..m |-> -i])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BNotBag

```tla
---- MODULE BNotBag ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([i \in 1..m |-> TRUE])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BOne

```tla
---- MODULE BOne ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n = 2 /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BRec

```tla
---- MODULE BRec ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([a |-> 1, b |-> m])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BSetToBag

```tla
---- MODULE BSetToBag ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet(SetToBag(SUBSET {1, m}))
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BStr

```tla
---- MODULE BStr ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([i \in {"a", "b"} |-> m])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BTup

```tla
---- MODULE BTup ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([i \in {<<1, m>>, <<m, 1>>} |-> 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BZero

```tla
---- MODULE BZero ----
EXTENDS Integers, Sequences, TLC, Bags, FiniteSets
VARIABLES n, x
S(m) == BagToSet([i \in 1..m |-> i - 1])
Init == n \in {2, 3} /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x>>
Inv == TRUE
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BagToSetCup

```tla
---- MODULE BagToSetCup ----
EXTENDS Integers, Sequences, TLC, Bags, SequencesExt
VARIABLES n, x, y
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ y = 0 /\ x \in (S(n) \cup S(n))
Next == FALSE /\ UNCHANGED <<n, x, y>>
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BagToSetIf

```tla
---- MODULE BagToSetIf ----
EXTENDS Integers, Sequences, TLC, Bags, SequencesExt
VARIABLES n, x, y
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ y = 0 /\ x \in (IF n = 2 THEN S(n) \cup S(n) ELSE S(n))
Next == FALSE /\ UNCHANGED <<n, x, y>>
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### BagToSetLet

```tla
---- MODULE BagToSetLet ----
EXTENDS Integers, Sequences, TLC, Bags, SequencesExt
VARIABLES n, x, y
S(m) == BagToSet([s \in SUBSET {1, m} |-> 1])
Init == n \in {2, 3} /\ y = 0 /\ x \in (LET T == S(n) IN T \cup T)
Next == FALSE /\ UNCHANGED <<n, x, y>>
====
\* cfg:
INIT Init NEXT Next CHECK_DEADLOCK FALSE
```

### Grows

```tla
---- MODULE Grows ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == /\ k < 3
        /\ k' = k + 1
        /\ x' = x \cup {i * 37 % 1000 : i \in (k * 40)..(k * 40 + 39)}
Inv == Cardinality(x) < 130
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### Halves

```tla
---- MODULE Halves ----
EXTENDS Integers, Sequences
VARIABLES x, s
RECURSIVE Bits(_), Gcd(_, _)
Bits(n) == IF n = 0 THEN <<>> ELSE Append(Bits(n \div 2), n % 2)
Gcd(a, b) == IF b = 0 THEN a ELSE Gcd(b, a % b)
Init == x = 1 /\ s = <<<<>>, 0>>
Next == x < 500 /\ x' = x + 1 /\ s' = <<Bits(x), Gcd(x, 360)>>
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
```

### InFunction

```tla
---- MODULE InFunction ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Sym == Permutations(P)
Init == x = [p \in P |-> {}]
Next == \E p \in P : Cardinality(x[p]) < 300 /\ x' = [x EXCEPT ![p] = 1..(Cardinality(@) * 2 + 1)]
Inv == \A p \in P : Cardinality(x[p]) < 600
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### InRecord

```tla
---- MODULE InRecord ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [a |-> {}, b |-> 0]
Next == x.b < 9 /\ x' = [x EXCEPT !.a = 1..(Cardinality(@) * 2 + 1), !.b = @ + 1]
Inv == \A i \in x.a : i < 600
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### InSet

```tla
---- MODULE InSet ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {{}}
Next == \E s \in x : Cardinality(s) < 9000 /\ x' = {1..(Cardinality(s) * 2 + 1)}
Inv == \A s \in x : Cardinality(s) < 5000
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### Interval

```tla
---- MODULE Interval ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 5000 /\ x' = 1..(Cardinality(x) * 2 + 1)
Inv == x \subseteq 1..100000
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MEmpty

```tla
---- MODULE MEmpty ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {1} /\ k = 0
Next == k < 3 /\ k' = k + 1 /\ x' = {i + k : i \in 5..(k + 1)}
Inv == Cardinality(x) <= 1
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MErr

```tla
---- MODULE MErr ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 5 /\ k' = k + 1 /\ x' = {<<i, 100 \div (i - 50)>> : i \in 1..(k * 20)}
Inv == TRUE
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MErrBound

```tla
---- MODULE MErrBound ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 5 /\ k' = k + 1 /\ x' = {<<i, i>> : i \in 1..(60 \div (3 - k))}
Inv == TRUE
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MFiltered

```tla
---- MODULE MFiltered ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 5 /\ k' = k + 1 /\ x' = {<<i, k>> : i \in {j \in 1..(k * 50) : j % 2 = 0}}
Inv == Cardinality(x) < 70
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MKnown

```tla
---- MODULE MKnown ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 3 /\ k' = k + 1 /\ x' = {<<i, k>> : i \in 1..100}
Inv == Cardinality(x) <= 100
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MKnownBig

```tla
---- MODULE MKnownBig ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 2 /\ k' = k + 1 /\ x' = {<<i, k, 0>> : i \in 1..700}
Inv == <<5, 1, 0>> \notin x
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MMulti

```tla
---- MODULE MMulti ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 6 /\ k' = k + 1 /\ x' = {<<i, j>> : i \in 1..(k * 3), j \in 1..8}
Inv == Cardinality(x) <= 120
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MNeg

```tla
---- MODULE MNeg ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == ~(k >= 4) /\ k' = k + 1 /\ x' = x \cup {((i * 13) % 900) - 450 : i \in (k * 30)..(k * 30 + 29)}
Inv == ~(\E i \in x : i = 1000)
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MOver

```tla
---- MODULE MOver ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, y
Init == x = 1..80 /\ y = {}
Next == y' = {<<i, i + 1>> : i \in x} /\ x' = x \ {1}
Inv == <<2, 3>> \in y \/ y = {}
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MRec

```tla
---- MODULE MRec ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = [a |-> {}, b |-> 0] /\ k = 0
Next == k < 5 /\ k' = k + 1 /\ x' = [x EXCEPT !.a = {[v |-> i, w |-> k] : i \in 1..(k * 25)}, !.b = k]
Inv == x.b <= 5
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MSmall

```tla
---- MODULE MSmall ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 5 /\ k' = k + 1 /\ x' = {<<i, k>> : i \in 1..k}
Inv == Cardinality(x) <= 4
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MStr

```tla
---- MODULE MStr ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k = 0
Next == k < 5 /\ k' = k + 1 /\ x' = {<<i, IF i % 2 = 0 THEN "a" ELSE "b">> : i \in 1..(k * 25)}
Inv == Cardinality(x) < 90
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### MSym

```tla
---- MODULE MSym ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Sym == Permutations(P)
Init == x = [p \in P |-> {}]
Next == \E p \in P : Cardinality(x[p]) < 100 /\ x' = [x EXCEPT ![p] = {<<i, p>> : i \in 1..(Cardinality(@) * 3 + 1)}]
Inv == TRUE
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
SYMMETRY Sym
```

### MTwo

```tla
---- MODULE MTwo ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {} /\ k \in {0, 1}
Next == k < 6 /\ k' = k + 1 /\ x' = {<<i, -i>> : i \in 1..(k * 30)}
Inv == \A y \in x : y[2] > -200
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### OAlike

```tla
---- MODULE OAlike ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, 2}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### ODiv

```tla
---- MODULE ODiv ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1 \div x}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OEmpty

```tla
---- MODULE OEmpty ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OGuard

```tla
---- MODULE OGuard ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x < 2 /\ x' = x + 1 /\ s' = IF x > 5 THEN {1, TRUE} ELSE {x}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OInit

```tla
---- MODULE OInit ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {1, TRUE}
Next == UNCHANGED <<x, s>>

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OInv

```tla
---- MODULE OInv ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, TRUE}
Inv == x = 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
INVARIANT Inv
```

### OLate

```tla
---- MODULE OLate ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x < 3 /\ x' = x + 1 /\ s' = IF x = 2 THEN {1, TRUE} ELSE {}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### ONeg

```tla
---- MODULE ONeg ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == ~(x = 1) /\ x' = 1 /\ s' = {TRUE, 1}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### ONoSym

```tla
---- MODULE ONoSym ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, TRUE}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
VIEW V
```

### ORec

```tla
---- MODULE ORec ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = [a |-> {}]
Next == x' = 1 /\ s' = [a |-> {1, TRUE}]

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OSame

```tla
---- MODULE OSame ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 0 /\ s' = {1, TRUE}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OShown

```tla
---- MODULE OShown ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == s
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, TRUE}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OStr

```tla
---- MODULE OStr ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, "a"}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OSymVal

```tla
---- MODULE OSymVal ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = s1 /\ s = {}
Next == x' = s2 /\ s' = {1, TRUE}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OTup

```tla
---- MODULE OTup ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = <<>>
Next == x' = 1 /\ s' = <<{1, TRUE}>>

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### OTwo

```tla
---- MODULE OTwo ----
EXTENDS Integers, TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x \in {0, 1} /\ s = {}
Next == x' = 2 /\ s' = {1, TRUE}

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
```

### P1500

```tla
---- MODULE P1500 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == /\ Cardinality(x) < 1500
        /\ x' = {<<i, 0 - i>> : i \in 1..(Cardinality(x) * 2 + 1)}
Inv == \A y \in x : y[1] < 200
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### P3000

```tla
---- MODULE P3000 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == /\ Cardinality(x) < 3000
        /\ x' = {<<i, 0 - i>> : i \in 1..(Cardinality(x) * 2 + 1)}
Inv == \A y \in x : y[1] < 200
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### P600

```tla
---- MODULE P600 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == /\ Cardinality(x) < 600
        /\ x' = {<<i, 0 - i>> : i \in 1..(Cardinality(x) * 2 + 1)}
Inv == \A y \in x : y[1] < 200
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### Pairs

```tla
---- MODULE Pairs ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == /\ Cardinality(x) < 300
        /\ x' = {<<i, 0 - i>> : i \in 1..(Cardinality(x) * 2 + 1)}
Inv == \A y \in x : y[1] < 200
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
```

### RBits

```tla
---- MODULE RBits ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES x, s
RECURSIVE Bits(_)
Bits(n) == IF n = 0 THEN <<>> ELSE Append(Bits(n \div 2), n % 2)
Init == x = 1 /\ s = <<>>
Next == x < 100 /\ x' = x + 7 /\ s' = Bits(x)
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
```

### RCheap

```tla
---- MODULE RCheap ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES x, y
RECURSIVE Up(_, _)
Up(n, k) == IF n >= k THEN 0 ELSE 1 + Up(n + 1, k)
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = Up(0, 30 * x)
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
```

### RCheap2

```tla
---- MODULE RCheap2 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES x, y
RECURSIVE Up(_, _)
Up(n, k) == IF n >= k THEN 0 ELSE 1 + Up(n + 1, k)
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = Up(0, 30 * x) % 10
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
```

### RCostly

```tla
---- MODULE RCostly ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 6 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4) + (IF (g.got[i] + 5) % 7 = 0 THEN k ELSE Len(g.got) * 5) + (IF (g.got[i] + 6) % 8 = 0 THEN k ELSE Len(g.got) * 6) + (IF (g.got[i] + 7) % 9 = 0 THEN k ELSE Len(g.got) * 7) + (IF (g.got[i] + 8) % 10 = 0 THEN k ELSE Len(g.got) * 8) + (IF (g.got[i] + 9) % 11 = 0 THEN k ELSE Len(g.got) * 9) + (IF (g.got[i] + 10) % 12 = 0 THEN k ELSE Len(g.got) * 10) + (IF (g.got[i] + 11) % 13 = 0 THEN k ELSE Len(g.got) * 11) + (IF (g.got[i] + 12) % 14 = 0 THEN k ELSE Len(g.got) * 12) + (IF (g.got[i] + 13) % 15 = 0 THEN k ELSE Len(g.got) * 13) + (IF (g.got[i] + 14) % 16 = 0 THEN k ELSE Len(g.got) * 14) + (IF (g.got[i] + 15) % 17 = 0 THEN k ELSE Len(g.got) * 15) + (IF (g.got[i] + 16) % 18 = 0 THEN k ELSE Len(g.got) * 16) + (IF (g.got[i] + 17) % 19 = 0 THEN k ELSE Len(g.got) * 17) + (IF (g.got[i] + 18) % 20 = 0 THEN k ELSE Len(g.got) * 18) + (IF (g.got[i] + 19) % 21 = 0 THEN k ELSE Len(g.got) * 19) + (IF (g.got[i] + 20) % 22 = 0 THEN k ELSE Len(g.got) * 20) + (IF (g.got[i] + 21) % 23 = 0 THEN k ELSE Len(g.got) * 21) + (IF (g.got[i] + 22) % 24 = 0 THEN k ELSE Len(g.got) * 22) + (IF (g.got[i] + 23) % 25 = 0 THEN k ELSE Len(g.got) * 23) + (IF (g.got[i] + 24) % 26 = 0 THEN k ELSE Len(g.got) * 24)) + a, DOMAIN g.got, 0) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RCostlyDeep

```tla
---- MODULE RCostlyDeep ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 24 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4) + (IF (g.got[i] + 5) % 7 = 0 THEN k ELSE Len(g.got) * 5) + (IF (g.got[i] + 6) % 8 = 0 THEN k ELSE Len(g.got) * 6) + (IF (g.got[i] + 7) % 9 = 0 THEN k ELSE Len(g.got) * 7) + (IF (g.got[i] + 8) % 10 = 0 THEN k ELSE Len(g.got) * 8) + (IF (g.got[i] + 9) % 11 = 0 THEN k ELSE Len(g.got) * 9) + (IF (g.got[i] + 10) % 12 = 0 THEN k ELSE Len(g.got) * 10) + (IF (g.got[i] + 11) % 13 = 0 THEN k ELSE Len(g.got) * 11) + (IF (g.got[i] + 12) % 14 = 0 THEN k ELSE Len(g.got) * 12) + (IF (g.got[i] + 13) % 15 = 0 THEN k ELSE Len(g.got) * 13) + (IF (g.got[i] + 14) % 16 = 0 THEN k ELSE Len(g.got) * 14) + (IF (g.got[i] + 15) % 17 = 0 THEN k ELSE Len(g.got) * 15) + (IF (g.got[i] + 16) % 18 = 0 THEN k ELSE Len(g.got) * 16) + (IF (g.got[i] + 17) % 19 = 0 THEN k ELSE Len(g.got) * 17) + (IF (g.got[i] + 18) % 20 = 0 THEN k ELSE Len(g.got) * 18) + (IF (g.got[i] + 19) % 21 = 0 THEN k ELSE Len(g.got) * 19) + (IF (g.got[i] + 20) % 22 = 0 THEN k ELSE Len(g.got) * 20) + (IF (g.got[i] + 21) % 23 = 0 THEN k ELSE Len(g.got) * 21) + (IF (g.got[i] + 22) % 24 = 0 THEN k ELSE Len(g.got) * 22) + (IF (g.got[i] + 23) % 25 = 0 THEN k ELSE Len(g.got) * 23) + (IF (g.got[i] + 24) % 26 = 0 THEN k ELSE Len(g.got) * 24)) + a, DOMAIN g.got, 0) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RCostlyErr

```tla
---- MODULE RCostlyErr ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 6 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4) + (IF (g.got[i] + 5) % 7 = 0 THEN k ELSE Len(g.got) * 5) + (IF (g.got[i] + 6) % 8 = 0 THEN k ELSE Len(g.got) * 6) + (IF (g.got[i] + 7) % 9 = 0 THEN k ELSE Len(g.got) * 7) + (IF (g.got[i] + 8) % 10 = 0 THEN k ELSE Len(g.got) * 8) + (IF (g.got[i] + 9) % 11 = 0 THEN k ELSE Len(g.got) * 9) + (IF (g.got[i] + 10) % 12 = 0 THEN k ELSE Len(g.got) * 10) + (IF (g.got[i] + 11) % 13 = 0 THEN k ELSE Len(g.got) * 11) + (IF (g.got[i] + 12) % 14 = 0 THEN k ELSE Len(g.got) * 12) + (IF (g.got[i] + 13) % 15 = 0 THEN k ELSE Len(g.got) * 13) + (IF (g.got[i] + 14) % 16 = 0 THEN k ELSE Len(g.got) * 14) + (IF (g.got[i] + 15) % 17 = 0 THEN k ELSE Len(g.got) * 15) + (IF (g.got[i] + 16) % 18 = 0 THEN k ELSE Len(g.got) * 16) + (IF (g.got[i] + 17) % 19 = 0 THEN k ELSE Len(g.got) * 17) + (IF (g.got[i] + 18) % 20 = 0 THEN k ELSE Len(g.got) * 18) + (IF (g.got[i] + 19) % 21 = 0 THEN k ELSE Len(g.got) * 19) + (IF (g.got[i] + 20) % 22 = 0 THEN k ELSE Len(g.got) * 20) + (IF (g.got[i] + 21) % 23 = 0 THEN k ELSE Len(g.got) * 21) + (IF (g.got[i] + 22) % 24 = 0 THEN k ELSE Len(g.got) * 22) + (IF (g.got[i] + 23) % 25 = 0 THEN k ELSE Len(g.got) * 23) + (IF (g.got[i] + 24) % 26 = 0 THEN k ELSE Len(g.got) * 24)) + a + 6 \div (k - 4), DOMAIN g.got, 0) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RCostlyViol

```tla
---- MODULE RCostlyViol ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 6 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4) + (IF (g.got[i] + 5) % 7 = 0 THEN k ELSE Len(g.got) * 5) + (IF (g.got[i] + 6) % 8 = 0 THEN k ELSE Len(g.got) * 6) + (IF (g.got[i] + 7) % 9 = 0 THEN k ELSE Len(g.got) * 7) + (IF (g.got[i] + 8) % 10 = 0 THEN k ELSE Len(g.got) * 8) + (IF (g.got[i] + 9) % 11 = 0 THEN k ELSE Len(g.got) * 9) + (IF (g.got[i] + 10) % 12 = 0 THEN k ELSE Len(g.got) * 10) + (IF (g.got[i] + 11) % 13 = 0 THEN k ELSE Len(g.got) * 11) + (IF (g.got[i] + 12) % 14 = 0 THEN k ELSE Len(g.got) * 12) + (IF (g.got[i] + 13) % 15 = 0 THEN k ELSE Len(g.got) * 13) + (IF (g.got[i] + 14) % 16 = 0 THEN k ELSE Len(g.got) * 14) + (IF (g.got[i] + 15) % 17 = 0 THEN k ELSE Len(g.got) * 15) + (IF (g.got[i] + 16) % 18 = 0 THEN k ELSE Len(g.got) * 16) + (IF (g.got[i] + 17) % 19 = 0 THEN k ELSE Len(g.got) * 17) + (IF (g.got[i] + 18) % 20 = 0 THEN k ELSE Len(g.got) * 18) + (IF (g.got[i] + 19) % 21 = 0 THEN k ELSE Len(g.got) * 19) + (IF (g.got[i] + 20) % 22 = 0 THEN k ELSE Len(g.got) * 20) + (IF (g.got[i] + 21) % 23 = 0 THEN k ELSE Len(g.got) * 21) + (IF (g.got[i] + 22) % 24 = 0 THEN k ELSE Len(g.got) * 22) + (IF (g.got[i] + 23) % 25 = 0 THEN k ELSE Len(g.got) * 23) + (IF (g.got[i] + 24) % 26 = 0 THEN k ELSE Len(g.got) * 24)) + a, DOMAIN g.got, 0) < 3000
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### REmpty

```tla
---- MODULE REmpty ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 0 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ SumSeq(g.got) = 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RErr

```tla
---- MODULE RErr ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 6 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : (6 \div (g.got[i] + (IF k < 4 THEN 1 ELSE 0))) + a, DOMAIN g.got, 0) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RFew

```tla
---- MODULE RFew ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 3 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ SumSeq(g.got) <= 6
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RForty

```tla
---- MODULE RForty ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 40 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ SumSeq(g.got) < 100
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RMid

```tla
---- MODULE RMid ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 6 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4)) + a, DOMAIN g.got, 0) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RMidDeep

```tla
---- MODULE RMidDeep ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 20 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4)) + a, DOMAIN g.got, 0) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RMidErr

```tla
---- MODULE RMidErr ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 10 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4)) + a + 6 \div (k - 4), DOMAIN g.got, 0) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RMidViol

```tla
---- MODULE RMidViol ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 8 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : ((IF (g.got[i] + 1) % 3 = 0 THEN k ELSE Len(g.got) * 1) + (IF (g.got[i] + 2) % 4 = 0 THEN k ELSE Len(g.got) * 2) + (IF (g.got[i] + 3) % 5 = 0 THEN k ELSE Len(g.got) * 3) + (IF (g.got[i] + 4) % 6 = 0 THEN k ELSE Len(g.got) * 4)) + a, DOMAIN g.got, 0) < 400
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RNeg

```tla
---- MODULE RNeg ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 6 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ ~(SumSeq(g.got) > 50)
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### ROp

```tla
---- MODULE ROp ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, y
RECURSIVE Cnt(_)
Cnt(s) == IF s = {} THEN 0 ELSE LET x == CHOOSE x \in s : TRUE IN 1 + Cnt(s \ {x})
Init == g = NULL /\ y = 0
Next == \/ g = NULL /\ g' = [s |-> {}] /\ UNCHANGED y
        \/ g # NULL /\ Cardinality(g.s) < 6 /\ g' = [g EXCEPT !.s = @ \cup {Cardinality(@) * 7}] /\ y' = Cnt(g.s)
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
```

### RSeq

```tla
---- MODULE RSeq ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, y
RECURSIVE Len2(_)
Len2(s) == IF s = <<>> THEN 0 ELSE 1 + Len2(Tail(s))
Init == g = NULL /\ y = 0
Next == \/ g = NULL /\ g' = [s |-> <<>>] /\ UNCHANGED y
        \/ g # NULL /\ Len(g.s) < 6 /\ g' = [g EXCEPT !.s = Append(@, 1)] /\ y' = Len2(g.s)
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
```

### RSet

```tla
---- MODULE RSet ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 6 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ Fold(LAMBDA i, a : a \cup {g.got[i]}, DOMAIN g.got, {}) \subseteq 0..2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RTail

```tla
---- MODULE RTail ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES x, y
RECURSIVE K(_, _)
K(n, a) == IF n <= 0 THEN a ELSE K(n - 1, (a + 12 \div (n - 1000)) % 7)
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = K(100 * x, 0)
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
```

### RTen

```tla
---- MODULE RTen ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 10 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ SumSeq(g.got) < 100
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RTwenty

```tla
---- MODULE RTwenty ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 20 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ SumSeq(g.got) < 100
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RTwo

```tla
---- MODULE RTwo ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g \in {NULL, [got |-> <<1>>, w |-> {}]} /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 5 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ SumSeq(g.got) >= 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### RViol

```tla
---- MODULE RViol ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS A, B, NULL
Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)
VARIABLES g, k
Init == g = NULL /\ k = 0
Next == \/ g = NULL /\ g' = [got |-> <<>>, w |-> {A}] /\ UNCHANGED k
        \/ g # NULL /\ k < 10 /\ k' = k + 1 /\ g' = [g EXCEPT !.got = Append(@, k % 3)]

Inv == g = NULL \/ SumSeq(g.got) < 7
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS A = A B = B NULL = NULL
INVARIANT Inv
```

### SnapshotFold

```tla
---------------------------- MODULE SnapshotFold ----------------------------
(* A marker snapshot of money moving between nodes over FIFO inboxes. Each   *)
(* node's snapshot is NULL until it records one, then a record, so the       *)
(* variable holds NULL or one of many records; the invariant sums it with a  *)
(* fold that takes one CHOOSE'd member off a runtime set per call            *)
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS Nodes, Tokens, NULL

VARIABLES bal, inbox, snap, spent
vars == <<bal, inbox, snap, spent>>

Fold(op(_, _), set, base) ==
    LET f[s \in SUBSET set] ==
        IF s = {} THEN base
        ELSE LET x == CHOOSE x \in s : TRUE IN op(x, f[s \ {x}])
    IN f[set]
SumSeq(seq) == Fold(LAMBDA i, a : seq[i] + a, DOMAIN seq, 0)

Start == 4

Init ==
    /\ bal = [n \in Nodes |-> Start]
    /\ inbox = [n \in Nodes |-> <<>>]
    /\ snap = [n \in Nodes |-> NULL]
    /\ spent = {}

Markers(n, to) ==
    [m \in Nodes |-> IF m \in to
                     THEN Append(inbox[m], [kind |-> "marker", amt |-> 0, src |-> n])
                     ELSE inbox[m]]

Send(t, a, b, k) ==
    /\ t \notin spent
    /\ bal[a] >= k
    /\ bal' = [bal EXCEPT ![a] = @ - k]
    /\ inbox' = [inbox EXCEPT ![b] = Append(@, [kind |-> "money", amt |-> k, src |-> a])]
    /\ spent' = spent \cup {t}
    /\ UNCHANGED snap

Record(n) ==
    /\ snap[n] = NULL
    /\ snap' = [snap EXCEPT ![n] = [waiting |-> Nodes \ {n}, got |-> <<>>, bal |-> bal[n]]]
    /\ inbox' = Markers(n, Nodes \ {n})
    /\ UNCHANGED <<bal, spent>>

Receive(n) ==
    /\ inbox[n] /= <<>>
    /\ LET m == Head(inbox[n]) IN
       IF m.kind = "marker"
       THEN IF snap[n] = NULL
            THEN /\ snap' = [snap EXCEPT ![n] =
                       [waiting |-> Nodes \ {n, m.src}, got |-> <<>>, bal |-> bal[n]]]
                 /\ inbox' = [Markers(n, Nodes \ {n}) EXCEPT ![n] = Tail(@)]
                 /\ UNCHANGED bal
            ELSE /\ snap' = [snap EXCEPT ![n].waiting = @ \ {m.src}]
                 /\ inbox' = [inbox EXCEPT ![n] = Tail(@)]
                 /\ UNCHANGED bal
       ELSE /\ bal' = [bal EXCEPT ![n] = @ + m.amt]
            /\ inbox' = [inbox EXCEPT ![n] = Tail(@)]
            /\ snap' = IF snap[n] /= NULL /\ m.src \in snap[n].waiting
                       THEN [snap EXCEPT ![n].got = Append(@, m.amt)]
                       ELSE snap
    /\ UNCHANGED spent

Next ==
    \/ \E t \in Tokens, a, b \in Nodes, k \in 1..2 : a /= b /\ Send(t, a, b, k)
    \/ \E n \in Nodes : Record(n) \/ Receive(n)

Spec == Init /\ [][Next]_vars /\ \A n \in Nodes : WF_vars(Receive(n)) /\ WF_vars(Record(n))

\* no node need ever record, so the snapshot may never finish
SpecUnfair == Init /\ [][Next]_vars /\ \A n \in Nodes : WF_vars(Receive(n))

Finished == \A n \in Nodes : snap[n] /= NULL /\ snap[n].waiting = {}

SnapshotSum ==
    Fold(LAMBDA n, a : snap[n].bal + SumSeq(snap[n].got) + a, Nodes, 0)

Conserved == ~Finished \/ SnapshotSum = Start * Cardinality(Nodes)

Terminates == <>Finished

Symmetry == Permutations(Tokens)
=============================================================================
\* cfg:
SPECIFICATION Spec
CONSTANTS
    NULL = NULL
    Nodes = {n1, n2}
    Tokens = {t1, t2}
INVARIANT Conserved
PROPERTY Terminates
SYMMETRY Symmetry
CHECK_DEADLOCK FALSE
```

### SymEqualFunctions

```tla
---- MODULE SymEqualFunctions ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
Init ==
    \/ x = (p1 :> (FALSE :> 1)) @@ (p2 :> (0 :> 1))
    \/ x = (p1 :> (0 :> 1)) @@ (p2 :> (FALSE :> 1))
Next == UNCHANGED x
====
\* cfg:
INIT Init
NEXT Next
CONSTANTS p1 = p1 p2 = p2
SYMMETRY Sym
CHECK_DEADLOCK FALSE
```

### SymEqualTuples

```tla
---- MODULE SymEqualTuples ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
Init ==
    \/ x = (p1 :> <<FALSE>>) @@ (p2 :> <<0>>)
    \/ x = (p1 :> <<0>>) @@ (p2 :> <<FALSE>>)
Next == UNCHANGED x
====
\* cfg:
INIT Init
NEXT Next
CONSTANTS p1 = p1 p2 = p2
SYMMETRY Sym
CHECK_DEADLOCK FALSE
```

### SymScalars

```tla
---- MODULE SymScalars ----
EXTENDS TLC
CONSTANTS b_1, u, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> b_1)
    \/ x = (p1 :> FALSE) @@ (p2 :> b_1) @@ (p3 :> u)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> FALSE)
Next == UNCHANGED x
====
\* cfg:
INIT Init
NEXT Next
CONSTANTS b_1 = b_1 u = u
CONSTANTS p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
CHECK_DEADLOCK FALSE
```

### Symmetric

```tla
---- MODULE Symmetric ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Sym == Permutations(P)
Init == x = [p \in P |-> {}]
Next == \E p \in P : Cardinality(x[p]) < 300 /\ x' = [x EXCEPT ![p] = 1..(Cardinality(@) * 2 + 1)]
Inv == \A p \in P : Cardinality(x[p]) < 600
====
\* cfg:
CONSTANT P = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
SYMMETRY Sym
```

### SymmetryViewOmitted

```tla
---- MODULE SymmetryViewOmitted ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, TRUE}
====
\* cfg:
INIT Init
NEXT Next
CONSTANTS s1 = s1 s2 = s2
SYMMETRY Sym
VIEW V
CHECK_DEADLOCK FALSE
```

### VAlike

```tla
---- MODULE VAlike ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN {TRUE} ELSE {TRUE, FALSE}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VCase

```tla
---- MODULE VCase ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == CASE x = 0 -> {TRUE} [] OTHER -> {TRUE, 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VDiv

```tla
---- MODULE VDiv ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN {1} ELSE {1 \div (x - 1), 5}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VEmpty

```tla
---- MODULE VEmpty ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN {} ELSE {TRUE, 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VInv

```tla
---- MODULE VInv ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN {TRUE} ELSE {TRUE, 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
INVARIANT Inv
```

### VKinds

```tla
---- MODULE VKinds ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN {TRUE} ELSE {1, 2}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VLateAlike

```tla
---- MODULE VLateAlike ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
V == IF x < 2 THEN {x} ELSE {x, x + 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VLater

```tla
---- MODULE VLater ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
V == IF x < 3 THEN {TRUE} ELSE {TRUE, 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VLaterEmpty

```tla
---- MODULE VLaterEmpty ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
V == IF x < 3 THEN {} ELSE {1, "a"}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VNever

```tla
---- MODULE VNever ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x < 9 THEN {x} ELSE {TRUE, 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VOther

```tla
---- MODULE VOther ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x # 0 THEN {TRUE, 1} ELSE {TRUE}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VRec

```tla
---- MODULE VRec ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN [a |-> {TRUE}] ELSE [a |-> {TRUE, 1}]
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VStr

```tla
---- MODULE VStr ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN {"a"} ELSE {"a", 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VTup

```tla
---- MODULE VTup ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN <<{TRUE}>> ELSE <<{TRUE, 1}>>
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### VTwo

```tla
---- MODULE VTwo ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Init == x \in {0, 1}
Next == x < 3 /\ x' = x + 1
V == IF x = 0 THEN {TRUE} ELSE {TRUE, 1}
Inv == x # 2
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW V
```

### ViewUnlikeInOneBranch

```tla
---- MODULE ViewUnlikeInOneBranch ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..2
Next == x < 3 /\ x' = x + 1
Zero == 0
Pass == x
NatPair == <<x, Nat>>
Mixed == {TRUE, x}
Picky == Assert(x < 2, "bad view")
DivZero == 1 \div 0
Low == x < 5
None == x > 5
Sometimes == IF x = 0 THEN {TRUE} ELSE {TRUE, 1}
Shown == IF PrintT(1 \div x) THEN x ELSE 0
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
VIEW Sometimes
```

### YDiff

```tla
---- MODULE YDiff ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> (FALSE :> 1)) @@ (p2 :> (0 :> 1)) @@ (p3 :> (0 :> 2))
    \/ x = (p1 :> (0 :> 1)) @@ (p2 :> (0 :> 2)) @@ (p3 :> (FALSE :> 1))
    \/ x = (p1 :> (0 :> 2)) @@ (p2 :> (FALSE :> 1)) @@ (p3 :> (0 :> 1))
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YEmptySets

```tla
---- MODULE YEmptySets ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> {}) @@ (p2 :> {}) @@ (p3 :> {1})
    \/ x = (p1 :> {}) @@ (p2 :> {1}) @@ (p3 :> {})
    \/ x = (p1 :> {1}) @@ (p2 :> {}) @@ (p3 :> {})
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YErr

```tla
---- MODULE YErr ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> u) @@ (p2 :> 1 \div 0) @@ (p3 :> b_1)
    \/ x = (p1 :> 1 \div 0) @@ (p2 :> b_1) @@ (p3 :> u)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> 1 \div 0)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YIntBool

```tla
---- MODULE YIntBool ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> 0)
    \/ x = (p1 :> FALSE) @@ (p2 :> 0) @@ (p3 :> u)
    \/ x = (p1 :> 0) @@ (p2 :> u) @@ (p3 :> FALSE)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YInts

```tla
---- MODULE YInts ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> u) @@ (p2 :> 0) @@ (p3 :> b_1)
    \/ x = (p1 :> 0) @@ (p2 :> b_1) @@ (p3 :> u)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> 0)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YInv

```tla
---- MODULE YInv ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> w)
    \/ x = (p1 :> FALSE) @@ (p2 :> w) @@ (p3 :> u)
    \/ x = (p1 :> w) @@ (p2 :> u) @@ (p3 :> FALSE)
Next == UNCHANGED x
Inv == x[p1] # u
====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
INVARIANT Inv
```

### YLate

```tla
---- MODULE YLate ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == x = (p1 :> u) @@ (p2 :> u) @@ (p3 :> u)
Next == x' = [x EXCEPT ![p2] = FALSE, ![p3] = b_1]

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YNeg

```tla
---- MODULE YNeg ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> u) @@ (p2 :> ~FALSE) @@ (p3 :> b_1)
    \/ x = (p1 :> ~FALSE) @@ (p2 :> b_1) @@ (p3 :> u)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> ~FALSE)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YOne

```tla
---- MODULE YOne ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> b_1)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YRec

```tla
---- MODULE YRec ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> [a |-> u]) @@ (p2 :> [a |-> FALSE]) @@ (p3 :> [a |-> b_1])
    \/ x = (p1 :> [a |-> FALSE]) @@ (p2 :> [a |-> b_1]) @@ (p3 :> [a |-> u])
    \/ x = (p1 :> [a |-> b_1]) @@ (p2 :> [a |-> u]) @@ (p3 :> [a |-> FALSE])
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YSets

```tla
---- MODULE YSets ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> {}) @@ (p2 :> {1}) @@ (p3 :> {TRUE})
    \/ x = (p1 :> {1}) @@ (p2 :> {TRUE}) @@ (p3 :> {})
    \/ x = (p1 :> {TRUE}) @@ (p2 :> {}) @@ (p3 :> {1})
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YStrs

```tla
---- MODULE YStrs ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> u) @@ (p2 :> "a") @@ (p3 :> b_1)
    \/ x = (p1 :> "a") @@ (p2 :> b_1) @@ (p3 :> u)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> "a")
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YTup

```tla
---- MODULE YTup ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> <<u>>) @@ (p2 :> <<FALSE>>) @@ (p3 :> <<b_1>>)
    \/ x = (p1 :> <<FALSE>>) @@ (p2 :> <<b_1>>) @@ (p3 :> <<u>>)
    \/ x = (p1 :> <<b_1>>) @@ (p2 :> <<u>>) @@ (p3 :> <<FALSE>>)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YTyped

```tla
---- MODULE YTyped ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> b_1) @@ (p2 :> b_2) @@ (p3 :> b_1)
    \/ x = (p1 :> b_2) @@ (p2 :> b_1) @@ (p3 :> b_1)
    \/ x = (p1 :> b_1) @@ (p2 :> b_1) @@ (p3 :> b_2)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YTypedOne

```tla
---- MODULE YTypedOne ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == x = (p1 :> b_1) @@ (p2 :> FALSE) @@ (p3 :> b_1)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

### YUntyped

```tla
---- MODULE YUntyped ----
EXTENDS Integers, TLC
CONSTANTS b_1, b_2, u, w, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init == 
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> w)
    \/ x = (p1 :> FALSE) @@ (p2 :> w) @@ (p3 :> u)
    \/ x = (p1 :> w) @@ (p2 :> u) @@ (p3 :> FALSE)
Next == UNCHANGED x

====
\* cfg:
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
CONSTANTS b_1 = b_1 b_2 = b_2 u = u w = w p1 = p1 p2 = p2 p3 = p3
SYMMETRY Sym
```

</details>
