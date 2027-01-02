READY: 0fb9e91d70b99707d312a24f419939161d57a6b5
Mode:       1 "permissionMode":"auto" 

# Current state

`READY` names the tip that may be merged now. It contains `cloud/jit-comparisons` up to `a7e7521c` (merge commit `4a8edf65`) and nothing
else from other branches. Since the last READY it gained two commits that change tests only.

**Eligible was not the same as correct.** Point 11 is now done for this tip. Of the 44 newly eligible configs of the brief, 33 answer as TLC does,
**10 compile but stop without an answer**, and 1 is too large for the LIR interpreter. All 26 register configs answer. Of the interned list,
`GrowingDomains` answers and `PrunedSeqMaps` stops. No config gives a wrong answer. Until the next READY, count those 11 as open. They need values of several kinds in one register, which is the work in progress.

## What this tip closes
| Part | Result |
| --- | --- |
| Functions built a key at a time, functions of varying domain | pack in registers on the CPU and the GPU. 33 of the brief's 168 configs answer on a GPU package (0 at the base) |
| Registers after the search | the 4 configs of the brief and 22 of the new ones answer |
| A wrong comparison that came with `cloud/jit-comparisons` | two record sets with different field names answered FALSE before their shared fields were compared. Fixed in `3007fc7a`. Test `record_sets_that_share_a_field` in `crates/gen/tests/gpu_answers.rs` (`c820dbdc`): both ways round, and three neighbours that hold. TLC's answers were probed. Without the fix the test gives Pass where TLC fails |

**Registers, how it is decided.** The LIR verifier refuses a register call in any module that does not declare a runtime (`meta.runtime`),
so a GPU package without one cannot have set a register, and the finalizers read startup's. `startup_registers` in `src/dispatch.rs`
supplies them after a CPU and a GPU search.

Left to other branches, as told: `FpMode`, `ModeSim`, `JavaEffects`, `RuntimeRegisterNegative`, `CdotConstraintLevel`. Open here: `AliasCfgValued`, whose
finalizers read the seen states, which a GPU run does not return.

## Point 11: every newly eligible config
Each was compiled for the GPU, and that package searched in the LIR interpreter and in Cranelift. Both must agree state by state. The PTX and the Metal
form are written from this one LIR module, so there is one form to run. Both dialects accept every module listed as answering.
ALIAS and POSTCONDITION run on the host after the search. For those configs the search was compared here, and the finalizers' exit code on forced `jit`, which uses the same code.

| Config | LIR interpreter on the GPU package | Verdict; TLC exit; generated/distinct/depth against TLC; trace |
| --- | --- | --- |
| `specs/regress/CopyBagRoom` | answers | Pass; exit 0; 11/7/3 same |
| `specs/regress/CopySelect` | answers | Pass; exit 0; 32/24/5 same |
| `specs/regress/FunMerge` | answers | Pass; exit 0; 41/41/4 same |
| `specs/regress/FunMergeOver` | answers | Pass; exit 0; 16/10/3 same |
| `specs/regress/MapApplyErr` | answers | NextError; exit 75; 4/4/2 same; trace of 2 same |
| `specs/regress/MapApplyInv` | answers | InvariantError; exit 75; 1/1/1, one state. The reference interpreter refuses this one, so TLC alone was compared (test `functions_tlc_fails_on`) |
| `specs/regress/MapBound` | answers | Violated; exit 12; 12/9/4 same; trace of 4 same |
| `specs/regress/MapClashCmpBool` | answers | InvariantError; exit 75; 4/1/1 same; trace of 1 same |
| `specs/regress/MapClashExceptKey` | **stops** | Some(MixedKinds); TLC exit 75 3/3/1 |
| `specs/regress/MapClashInInt` | answers | InvariantError; exit 75; 4/1/1 same; trace of 1 same |
| `specs/regress/MapClashInValues` | answers | InvariantError; exit 75; 4/3/1 same; trace of 1 same |
| `specs/regress/MapCmpErrCmpInt` | answers | InvariantError; exit 75; 2/1/1 same; trace of 1 same |
| `specs/regress/MapCmpErrInNat` | answers | InvariantError; exit 75; 1/1/1 same; trace 1, TLC prints no state with this error |
| `specs/regress/MapCmpErrInRec` | answers | InvariantError; exit 75; 2/2/1 same; trace of 1 same |
| `specs/regress/MapEmptyBag` | answers | Pass; exit 0; 41/16/7 same |
| `specs/regress/MapExceptAbsentHolds` | answers | Pass; exit 0; 4/2/1 same |
| `specs/regress/MapExceptAbsentPresent` | answers | InvariantError; exit 75; 2/2/1 same; trace of 1 same |
| `specs/regress/MapExceptKeyHolds` | **stops** | Some(MixedKinds); TLC exit 0 4/2/1 |
| `specs/regress/MapExceptKeyInner` | **stops** | Some(MixedKinds); TLC exit 75 2/2/1 |
| `specs/regress/MapExceptSetKey` | answers | Pass; exit 0; 8/4/1 same |
| `specs/regress/MapLiteralFirstHolds` | answers | Pass; exit 0; 4/2/1 same |
| `specs/regress/MapLiteralFirstLate` | **stops** | Some(MixedKinds); TLC exit 75 2/2/1 |
| `specs/regress/MapLiteralNestedHolds` | answers | Pass; exit 0; 4/2/1 same |
| `specs/regress/MapLiteralNestedLate` | **stops** | Some(MixedKinds); TLC exit 75 2/1/1 |
| `specs/regress/MapSortIntervalInt` | answers | Pass; exit 0; 5/3/2 same |
| `specs/regress/MapSortShapesTuple` | answers | Pass; exit 0; 6/4/2 same |
| `specs/regress/MapStopExceptEmpty` | **stops** | Some(MixedKinds); TLC exit 75 3/1/1 |
| `specs/regress/MapStopUnion` | answers | Pass; exit 0; 6/3/1 same |
| `specs/regress/MapStopUnionStop` | answers | InvariantError; exit 75; 3/2/1 same; trace 1, TLC prints no state with this error |
| `specs/regress/MapStoreMixedHolds` | answers | Pass; exit 0; 6/4/2 same |
| `specs/regress/MapZeroBit` | answers | Pass; exit 0; 5/3/2 same |
| `specs/regress/BagRuntimeRtFun` | answers | Pass; exit 0; 4/2/1 same |
| `specs/regress/BagSparse` | answers | Pass; exit 0; 4/2/1 same |
| `specs/regress/LazyApply` | **stops** | Some(Unsupported); TLC exit 0 10/4/2 |
| `specs/regress/MapDomRange` | answers | InvariantError; exit 76; 2/2/2 same; trace of 2 same |
| `specs/regress/MapLazyHolds` | **stops** | Some(Unsupported); TLC exit 0 8/4/1 |
| `specs/regress/MapOrderHolds` | **stops** | Some(Unsupported); TLC exit 0 12/6/1 |
| `specs/regress/RecordKeyExcept` | answers | Pass; exit 0; 4/2/1 same |
| `specs/regress/RecordPackedSequenceKey` | answers | Pass; exit 0; 3/2/2 same |
| `specs/regress/RuntimeFcn` | **stops** | Some(MixedKinds); TLC exit 0 32604/5566/13 |
| `specs/regress/RuntimeFcnTrace` | answers | Violated; exit 12; 24/24/3 same; trace of 3 same |
| `GameOfLife/GameOfLife` | answers | Pass; exit 0; 131072/65536/1 same |
| `PaxosHowToWinATuringAward/MCPaxosSmall` | not run to its end | 185,369 states are past what the LIR interpreter walks here. Forced `jit`: 1,361,380/185,369, no error. TLC without the proof modules cannot parse it |
| `PaxosHowToWinATuringAward/MCPaxosTiny` | answers | Pass; 23563/3921/17, same as forced `jit` and the interpreter. TLC without the proof modules cannot parse it |
| `specs/regress/AliasLevel` | answers | Violated; exit 12; counts and states same. TLC shows the ALIAS values, which the finalizers add; forced `jit` exit same |
| `specs/regress/AliasLevelNext` | answers | Violated; exit 12; counts and states same. TLC shows the ALIAS values, which the finalizers add; forced `jit` exit same |
| `DiningPhilosophers/DiningPhilosophers_anim` | answers | Pass; exit 0; 174/58/6 same |
| `tower_of_hanoi/Hanoi_anim` | answers | Violated; exit 12. The reference interpreter refuses in the test harness, so the counts were compared on forced `jit`: 80/25, same as TLC |
| `tests/specs/AliasCfgValued` | not eligible | finalizers need the seen states; the search itself gives TLC's verdict, counts and trace |
| `tests/specs/AliasShapesLaterRefused` | answers | Violated; exit 12; counts and states same. TLC shows the ALIAS values, which the finalizers add; forced `jit` exit same |
| `tests/specs/tlc/AllPruned` | answers | Pass; exit 0; 4/0/1 same |
| `tests/specs/tlc/FingerprintShow` | answers | Pass; exit 0; 2/1/1 same |
| `specs/regress/JavaEffects` | not eligible | the program refuses it, and its package stops at `TLCSet`. Belongs to another branch |
| `tests/specs/tlc/NamedWorkerRange` | answers | Pass; exit 10; 2/1/1 same |
| `tests/specs/tlc/PossibleSeedShow` | answers | Pass; exit 0; 2/1/1 same |
| `specs/sentinel/Post` | answers | Violated; exit 12; 3/3/3 same; trace of 3 same |
| `tests/specs/tlc/Post` | answers | Pass; exit 0; 4/4/4 same |
| `tests/specs/tlc/PostConfig` | answers | Pass; exit 0; 4/4/4 same |
| `tests/specs/tlc/PostConfigFields` | answers | Pass; exit 0; 4/4/4 same |
| `tests/specs/tlc/PostContinue` | answers | Violated; exit 12; 3/3/3 same; trace of 3 same |
| `tests/specs/tlc/PostFailed` | answers | Pass; exit 10; 4/4/4 same |
| `tests/specs/tlc/PostFalse` | answers | Pass; exit 10; 4/4/4 same |
| `tests/specs/tlc/PostLiveStats` | answers | LivenessViolated; exit 13; 3/2/2 same |
| `tests/specs/tlc/PostMode` | answers | Pass; exit 0; 2/1/1 same |
| `tests/specs/tlc/PostNamed` | answers | Pass; exit 10; 2/2/2 same |
| `tests/specs/tlc/PostNamedHelper` | answers | Pass; exit 0; 3/3/3 same |
| `tests/specs/tlc/PostNamedRead` | answers | Pass; exit 0; 2/1/1 same |
| `tests/specs/tlc/PostSimFields` | answers | Pass; exit 10; 4/4/4 same |
| `specs/regress/RuntimeRegisterNegative` | not eligible | the program refuses it. Belongs to another branch |
| `tests/specs/tlc/SimWalkStats` | answers | Deadlock; exit 11; 3/3/2 same; trace of 2 same |
| `tests/specs/tlc/SimWorkerActual` | answers | Pass; exit 10; 2/1/1 same |
| `tests/specs/TraceLogMatched` | answers | Pass; exit 0; 6/5/5 same |
| `tests/specs/TraceLogUnmatched` | answers | Pass; exit 10; 4/3/3 same |
| `tests/specs/tier0/GrowingDomains` | answers | Pass; exit 0; 58/28/4 same |
| `tests/specs/PrunedSeqMaps` | **stops** | trap "a sequence of values of varying shape" at the first `Append`; TLC exit 12 3/2/2. The CPU `jit` answers as TLC does |

**Why the 11 stop.** `MixedKinds` and `Unsupported` are arms the compiler could not give a register form on a GPU, so it put a trap there. The run reaches
that arm, so these are not the other thread's cause (a trap of an arm that is not taken). `gpu-report` still says yes for them, because it only asks whether the package compiles.

## The 13 points of the review
| Point | State |
| --- | --- |
| 1. One owner for what a pair of kinds gives | partly. `compare` in `order.rs` is the only rule the compiled code asks (`4a8edf65`, `3007fc7a`). The pairs of a split are in work |
| 2. Typed model values | open. They have a sort of their own in the work in progress. Tests not written |
| 3. No value in two sorts | open. Written for the sorts, tests not run |
| 4. `Sort::Symbol` and its GPU test | open. The GPU test is gone in the work in progress |
| 5. The split is the only way to a payload; a dead side never counts | open. In work, fixture not written |
| 6. No config of the brief among accepted stops | open. 168 minus the 33 above |
| 7. VIEW of a function of varying domain; the hash has the kind | open. v0.4.0's answer not checked yet |
| 8. SYMMETRY | open. Maps stay whole under SYMMETRY |
| 9. Limit on register width | open. A limit exists in the work in progress. Not measured |
| 10. Registers decided from the package | done, `c2078581` |
| 11. Every eligible config run against TLC | done for this tip, above. Repeated for each later part |
| 12. Who owns what | followed. The rows left for other branches are named once the split is in |
| 13. Fuzz templates and `soundness_audit` | open |

## Interned list
Read from `origin/simplify/local-reasoning` with `git show`: `CcBad`, `CcOk`, `F17`, `F18`, `X17nosub`, `X18eq`, `X18nosub`, `X18small`, `ReadReg`. They are in the next sweep.

## Checks on this tip
| Check | Result |
| --- | --- |
| `warpspec-gen`, all 43 test binaries (run on `c2078581`) | pass, except `pipeline_init::bitmask_filter_and_subset_folding_preserve_semantics_and_faults`, which fails at the base commit too. `perf_builtins` ran past 550 s and has no result |
| `warpspec-value`, `-interp`, `-intern`, `-lir`, 54 binaries (run on `c2078581`) | pass, except `lazy_union` (fails at the base commit too) and `rust_emit::emitted_rust_host_arena_visitor_and_features`. That one broke with the `jit-comparisons` merge, whose `eq` takes one more operand. The test is brought up to date in `0fb9e91d`. `cuda_host` and `diff_fuzz` passed 500 s beside other jobs and then passed alone |
| `warpspec-ptx` | its one large binary passed 500 s and runs again alone. No result yet |
| Clippy, workspace, all targets, Rust 1.101 | no finding in code of this branch. **14 findings in code from `cloud/jit-comparisons`** stop it under `-D warnings` (`operation.rs`, `ops.rs`, `entries.rs`, `sets.rs`, `members.rs`, `injective.rs`, `access.rs`, `action.rs`). The two in `warpspec-value` are fixed on that branch's tip. I did not check the others there, and did not touch them |
| Root tests `gpu_report`, `pruned_init`, `alias`, and those of `check` about registers, GPU, interned values, POSTCONDITION and finalizers | pass |
| `cargo fmt --check`, `check-arch`, `check-internal-ids` (on `c2078581`) | pass |
| Not run | clippy for `xtask`, the other root suites, `soundness_audit`, CPU timing |

Three test expectations changed with the merge, because TLC's answer is now given or the reason for a stop changed: `SymOtherType`
(TLC's 3/13/2, was declined), `InternActionBadDom` (TLC's exit 75, was a stop), `ProductSymmetry` (answered on the GPU, was declined).
`ViewUnlikeInOneBranch`, `SymmetryViewOmitted`, `SymScalars`, `SymEqualFunctions` and `SymEqualTuples` still stop and expect the new reason.
`GpuReportBlocked.tla` had a value that now packs, so it uses one that does not.

## Failing at the base commit already
`crates/ptx` `trace_sim::fixture_boundary_mask_high_bits`; `crates/gen` `pipeline_init::bitmask_filter_and_subset_folding_preserve_semantics_and_faults`;
`crates/lir/tests/lazy_union.rs` `lir_interpreter_and_gpu_dialects_preserve_lazy_union_repeats_and_witness`.

## Other notes
- No GPU is in this machine. Nothing here ran on one.
- `/arms.py` in this container is a stray file of mine. Removing it was refused, so it stays.


# Earlier notes

A second session continues from here. Its setup: clone, fetch and push work, Rust 1.100.1, TLC built from tlaplus `faafd1753` (Ant 1.10.15,
Java 21), CommunityModules checksum matches, WarpSpec v0.4.0 runs, `tlaplus/Examples` at `286420be1`, 60 GB free. The design is in `DESIGN.md` beside this file. The work goes on with it, since nobody is there to review it.

# GPU backends check every model v0.4.0 could check on a GPU

Written for a reader with no memory of the first session. That session read code, took baselines and ran one experiment.
**No product code is written or committed.** `cloud/gpu-maps` is still at its starting commit `d22ac054`, and `DESIGN.md` is
not written yet. A draft of its content is below.

## State
| Item | State |
| --- | --- |
| Commits on `cloud/gpu-maps` | none |
| In progress | the design. One throwaway experiment, as a patch below. Not committed: the brief wants the design pushed before product code |
| Running jobs | none |
| Base | `d22ac054`. `cloud/jit-representation` had nothing newer when last fetched. Fetch again before finishing the design, as the brief asks |

## Setup that worked
- Clone, push, Rust 1.100.1. Set the author to `Praveen Perera <praveen@avencera.com>`, the container's default is another.
- TLC built from tlaplus `faafd1753` (Ant 1.10.15, Java 21, about 1 minute). CommunityModules checksum matches the workflow.
- WarpSpec v0.4.0 runs, SHA-256 matches. `gh release download` fails here (GraphQL is refused). Use
  `gh api -H 'Accept: application/octet-stream' repos/praveenperera/warpspec/releases/assets/ID`.
- `tlaplus/Examples` at `286420be1`: a shallow fetch by short SHA fails. Fetch `master` with `--filter=blob:none`, then check it out.
- `cargo check --locked -p warpspec --tests`: 58.9 s. Free disk 59 GB.
- Release build of the binary: 3m23s the first time, 2m12s after an edit in `warpspec-gen`, with `CARGO_PROFILE_RELEASE_LTO=off
  CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. There is no `/usr/bin/time`.
- `tools/`, `corpus/examples` and all scratch files were in the old container and have to be made again.

## Measured
**Eligibility** (`check --gpu-report`, default CUDA compiler, direct PTX):

| Binary | Eligible of the brief's 168 configs |
| --- | --- |
| v0.4.0 | 168 (`MultiPaxos_MC_small` passed a 40 s limit beside a build and answers yes when run alone) |
| `d22ac054` | 0 |
| `d22ac054` with the experiment | 39 |

NVRTC (`WARPSPEC_CUDA_BACKEND=nvrtc`) and Metal were **not** swept with any binary.

**`MultiCarElevator/ElevatorSafetyMedium`**, forced `jit`, 2 threads, one run each, one after the other, idle machine:

| Version | Time | Peak memory | Generated / distinct |
| --- | --- | --- | --- |
| v0.4.0 | 18.7 s (search 17.2 s) | 916 MB | 120,792,180 / 17,997,111, depth 54 |
| `d22ac054` | 41.0 s | 507 MB | 120,792,180 / 17,997,111 |

This machine is slower than the brief's (8.5 s and 27.0 s), so compare only times taken on one machine. Generated Rust for this
model calls the interned store mostly for `mem` (150), `eq` (141) and `apply` (48).

**State width** (`gen`, 168 configs): 141 laid out by both, 263 words in v0.4.0 and 200 here. 102 of the 142 models this commit lays out
use the interned store. Wider than v0.4.0: `CopySelect`, `MapSearchHolds`, `MapSearchLiteralLate`, `MixedKindLeaf`, `NestedHandles`,
`ElevatorSafetyMedium` and the `LSpec-model` of `DijkstraMutex` 1 to 2, `VariantMsgs` and `VariantMsgsTrace` 2 to 3,
`MCCheckpointCoordination` 5 to 6, `Safety-4-processors` of `DijkstraMutex` 1 to 3, `RuntimeFcn` and `RuntimeFcnTrace` 2 to 9.

## The experiment
It removes three GPU gates and nothing else. It builds, with a dead-code warning for `CompoundKeys::Refused`. Only eligibility was
checked with it: no answers, no kernels, no tests.

```diff
diff --git a/crates/gen/src/pipeline/lower.rs b/crates/gen/src/pipeline/lower.rs
index f5fb52de..8794e26f 100644
--- a/crates/gen/src/pipeline/lower.rs
+++ b/crates/gen/src/pipeline/lower.rs
@@ -238,7 +238,7 @@ fn prepare_layout(
         &input.startup.tree,
         input.names,
         match input.request.target().is_gpu() {
-            true => CompoundKeys::Refused,
+            true => CompoundKeys::Indexed,
             false => CompoundKeys::Indexed,
         },
         symmetry,
diff --git a/crates/gen/src/pipeline/schema.rs b/crates/gen/src/pipeline/schema.rs
index 171bcd16..41e4910b 100644
--- a/crates/gen/src/pipeline/schema.rs
+++ b/crates/gen/src/pipeline/schema.rs
@@ -210,7 +210,7 @@ fn symbols(input: &CompilerInput<'_>) -> bool {
 
 /// How the states of `input` hold functions on several domains
 fn maps(input: &CompilerInput<'_>) -> Maps {
-    match input.plan.symmetry.is_some() || input.request.target().is_gpu() {
+    match input.plan.symmetry.is_some() {
         true => Maps::Interned,
         false => Maps::Stored,
     }
diff --git a/crates/gen/src/pipeline/specialize/value/build.rs b/crates/gen/src/pipeline/specialize/value/build.rs
index 4aaea6ea..880eadb8 100644
--- a/crates/gen/src/pipeline/specialize/value/build.rs
+++ b/crates/gen/src/pipeline/specialize/value/build.rs
@@ -360,9 +360,6 @@ impl<'a> Spec<'a> {
         st: &St,
         (width, at): (TupleWidth, ExprId),
     ) -> R<CoreVal> {
-        if self.input.request.target().is_gpu() {
-            return unsupported("a GPU target: a function built a key at a time");
-        }
         let id = Some(at);
         let shape = self.shape(&domain);
         let elem = self.shapes.elem(shape);
@@ -510,9 +507,6 @@ impl<'a> Spec<'a> {
         v: CoreVal,
         dom: &Sort,
     ) -> R<CoreVal> {
-        if self.input.request.target().is_gpu() {
-            return unsupported("a GPU target: a function built a key at a time");
-        }
         let (f, v, sort) = self.entry_sorts(f, v, dom)?;
         if sort == Sort::Dynamic {
             return self.merged(f, CoreVal::Static(key), v, None);
```

What each config says with it (names without a path are in `specs/regress`):

| Configs | Result | Names |
| --- | --- | --- |
| 39 | eligible | `BagRuntimeRtFun` `BagSparse` `CopyBagRoom` `CopySelect` `FunMerge` `FunMergeOver` `GameOfLife` `LazyApply` `MapApplyErr` `MapApplyInv` `MapBound` `MapClashCmpBool` `MapClashExceptKey` `MapClashInInt` `MapClashInValues` `MapCmpErrCmpInt` `MapCmpErrInNat` `MapCmpErrInRec` `MapDomRange` `MapEmptyBag` `MapExceptKeyHolds` `MapExceptKeyInner` `MapExceptSetKey` `MapLazyHolds` `MapLiteralFirstHolds` `MapLiteralFirstLate` `MapLiteralNestedHolds` `MapLiteralNestedLate` `MapOrderHolds` `MapSortIntervalInt` `MapSortShapesTuple` `MapStoreMixedHolds` `MapZeroBit` `MCPaxosSmall` `MCPaxosTiny` `RecordKeyExcept` `RecordPackedSequenceKey` `RuntimeFcn` `RuntimeFcnTrace` |
| 94 | a variable is a handle | every config of the brief's lists that no other row names |
| 10 | comparison of two known kinds, "by receiver" | `MapClashCmpKeys` `MapClashCmpModel` `MapClashCmpValues` `MapClashInKeys` `MapClashSortValues` `MapClashTupleKeys` `MapDomainEqClash` `MapDomainEqHolds` `MapNestedClashClash` `MapNestedClashHolds` |
| 8 | a set TLC's order cannot compare | `MapExceptAbsentHolds` `MapExceptAbsentPresent` `MapSmallTypeOK` `MapStopExceptEmpty` `MapStopFieldOrder` `MapStopKeyOrder` `MapStopUnion` `MapStopUnionStop` |
| 4 | "finalizers need registers" | `AliasLevel` `AliasLevelNext` `DiningPhilosophers_anim` `Hanoi_anim` |
| 2 | `Seq` membership of a value without a sequence sort | `MapCmpErrInSeq` `MapToSeq` |
| 2 | membership in a Cartesian product | `MapProductKeyInt` `MapProductKeyStr` |
| 2 | a function over a set no stored form lists | `MapTypedKeysOther` `MapTypedKeysSame` |
| 2 | walking a constant set that may repeat members | `MapZSeq` `MapZSeqTrace` |
| 1 each | `Len` of a value whose sort is no sequence; a comparison with a set compared by parts; a lazily kept set with repeats; 9,841 members too large; 250,001 nodes past the budget | `MapSeqConstraint`; `MapEnumStore`; `PermsOfRuntime`; `MCLeastCircularSubstringMedium`; `MCLeastCircularSubstringSmall` |

## What the code does not show at a glance
- **The packed form of a function with a varying domain exists and is complete in the state**: `VarRepr::Map` is a presence mask, then one
  value slot per key (`schema/repr.rs`, `placement.rs`, `lower/state/plan.rs`). Lowering reads and writes it without the arena. The GPU was
  only gated out of it, and out of compound keys (`CompoundKeys::Refused` in `lower.rs`).
- **The mixed values are the real work.** `Sort::Dynamic` means "held as an arena handle". `sorts::joined` gives it to any two
  different kinds (`WhyInterned::Kinds`). Even where the state stores a small enumeration index (`VarRepr::Enum` of a finite domain), the
  register form is `Rep::Handle`, so reading the field goes through the arena. That is the cost in the elevator model:
  `PersonState[p].location` is `Floor \cup Elevator`, an integer or a model value.
- v0.4.0 typed those leaves as an enumeration of the values (`Ty::Enum`), a record of several forms or a null value
  (`Ty::Var`), or a map (`Ty::Map`), and staged an operation once per listed value.
- `Sort::Symbol` (a string or an untyped model value) is such a union without an arena already. `symbols()` in `schema.rs` turns it
  off for a GPU, a `VIEW` and typed model values. Whether the GPU exclusion has a reason was not checked.
- `maps()` in `schema.rs` also picks handles under `SYMMETRY`, on every target. `Shapes::closed` already closes the keys of a map under the
  group, and `lower/symmetry.rs` already checks a map's layout for closure. Whether `canon` permutes one correctly was not checked.
- `project.rs` takes a map only with at most `MAX_MAP_KEYS` = 64 keys and values of one leaf (`one_leaf`). A map inside a set or a map
  is held as a handle.
- The register stop is in `src/dispatch/gpu_report.rs` and in `claim` of `src/device/eligibility.rs`: both ask
  `prove_unused::<Registers>()`. The CPU path passes `CompiledRegisters::Supplied` in `src/dispatch/attempt.rs`.
  A GPU kernel writes no register, so passing the unchanged startup registers looks right. Not tried.
- Tests that expect the old refusal: `crates/ptx/src/tests.rs` (near lines 1043, 2121, 2155) and `crates/ptx/src/tests/trace_sim.rs`
  (near 771), both for `InternedHandle`. `docs/architecture.md:595` and `:606` say that such a function is a handle under `SYMMETRY` and
  refused on a GPU.

## Other branches, as read
- `cloud/jit-comparisons` owns comparing two known kinds: `compare` in `crates/value/src/canon/order.rs`, with `Fails` and `Unfixed`. The
  rows "by receiver" and "a set TLC's order cannot compare" look like its rule. Not tested against it.
- `cloud/jit-runtime-kinds` covers operators on values whose kind is known only at run time, which touches the same specializer code as
  a union sort. Its branch had only a setup report.
- `cloud/jit-representation` owns `lower/mask.rs`, `lower/rep.rs` and the list form of functions over many keys (`Rep::Graph`).
- `cloud/corpus-budget` owns the node budget and loops over many members, where both `LeastCircularSubstring` rows now stop.

## Draft of the design
1. **Functions with a varying domain:** one layout on every target, `VarRepr::Map`. Delete the target test in `maps()`, both in
   `specialize/value/build.rs`, and `CompoundKeys`. Then see whether `SYMMETRY` can use it too, which would leave `Maps::Interned` only for
   members of sets and maps.
2. **Values of several kinds:** a new sort, a union of alternatives no value of which can be equal to one of another: Boolean, integer,
   string, model value, set, record forms, and tuples or functions whose domains cannot agree. The register form is a tag and one payload for each
   alternative, zero where inactive, like `Rep::Variants`. The state keeps `VarRepr::Enum` where the values are listed (so the width stays
   v0.4.0's) and a tag with payloads where they are not.
   - An operation on a union branches on the tag and runs the ordinary operation on each alternative. TLC's error for a wrong kind is
     then the one that operation already raises. One combinator in `specialize/varying.rs` would own the split.
   - Two alternatives that may hold an equal value, such as a sequence and a function on integers (both may be empty), stay
     `Sort::Dynamic`, which then means only "needs the CPU's store".
   - It uses nothing a GPU lacks, so PTX, NVRTC, Metal and the LIR interpreter should need no new operation. To be confirmed.
   - Chosen over staging per listed value as v0.4.0 did, because it also covers open domains and does not grow with the number of values.
3. **Registers:** hand the finalizer the startup registers when the package performs no register effect.
4. **Still to work out:** order across kinds for sets and `CHOOSE`, typed model values, `SYMMETRY`, `VIEW`, fingerprints, trace decoding,
   liveness, and the reason a model that truly needs the store stops with.

## Decisions
| Decision | Reason |
| --- | --- |
| Experiment kept out of the branch | the design comes before product code, and it has had no test but eligibility |
| Union sort instead of more cases for a GPU | the brief asks that the target not choose the meaning of a value, and the CPU pays the same cost |
| Use `ElevatorSafetySmall` while developing, `Medium` only before and after | a `Medium` pair takes a minute and needs an idle machine |
| Treat "design ready" as a checkpoint | `cloud/jit-representation-report` shows `BLOCKED: design ready` at 07:01 UTC and "Go on after the design review" at 07:05 |

## Checks
| Check | Result |
| --- | --- |
| `cargo check --locked -p warpspec --tests` at `d22ac054` | passes |
| Eligibility sweeps, elevator timing, widths | above |
| `fmt`, clippy, `--lib` and integration tests, root suites, `soundness_audit` modules, `check-arch`, `check-internal-ids` | **not run** |
| CPU answers against TLC and v0.4.0 | **not run**, except the two elevator runs above |
| Anything on CUDA or Metal hardware | not possible here |

## Remaining steps, in order
1. Set up again (binaries, TLC, examples), fetch every `cloud/` branch, and read what `jit-comparisons`, `jit-runtime-kinds` and `jit-representation`
   have by then.
2. Write `DESIGN.md` beside this file and push it with the first line `BLOCKED: design ready`.
3. Remove the gates of the experiment properly, with tests and fixtures in `crates/ptx/fixtures/`, and change the tests that expect the refusal.
4. Build the union sort: sorts and join, registers, state, comparison, decoding, then the split in the specializer.
5. The register rows.
6. Functions with a varying domain under `SYMMETRY`, and in a `VIEW` if v0.4.0 did it.
7. The remaining rows that are not another branch's, each named as done or left to its branch.
8. The two tests of `cloud/data:gpu-maps.tsv`, both from v0.4.0's `crates/gen/tests/maps.rs`: `counterexample_fixture_builds` (compiled `jit` must
   answer `MapZSeqTrace`) and `zero_based_sequences_and_init_domains_pack_as_maps` (compiled `jit` must answer `MapZSeq`, 547/667/5). Neither
   is looked at yet.
9. Sweep direct PTX, NVRTC and Metal. Compare CPU answers with TLC and v0.4.0. Measure the elevator model and the state widths again.
10. Update `docs/architecture.md` and the changelog, run the closing checks of the brief, and list here the specs to run on real hardware.

## Messages after the brief
1. An instruction on running commands, given several times: make slow commands finish sooner while still running every test and check
   as often as before; split slow suites into independent parts that run at the same time in one tool call; write scripts that check
   or measure to finish in about a minute unless a reliable answer needs longer; do not overload the computer, damage the project or make results less
   reliable; before deleting something you did not create, look at what it holds and ask first if it holds anything the user did not
   mention; still ask for authorization where you normally would. (With the brief's rule of one cargo command at a time per checkout: build once, then run
   the built test binaries side by side.)
2. This handover, in full: "This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do
   only this now: 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise
   stop it. 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
   3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in
   progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and
   which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after
   the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full
   commit SHA of your cloud/ branch. 4. Push the report last. After that push nothing more and do nothing more, whatever message
   arrives: another session then writes to this branch."

No answer to a question and no review of a design was received.

## Scripts to make the sweep again
`groups.json` maps a group name to the brief's config names. `configs.py` pairs each with its module (the longest prefix of the name with a `.tla` in
`specs/regress`, the manifests in `corpus/examples`). `sweep.sh BIN OUT CONFIGS` prints the verdicts. Paths are the old container's.

```python
import re,os,json,sys,glob
S='/tmp/claude-0/s/955730590760/scratchpad'; R='/home/user/warpspec'
groups=json.load(open(S+'/groups.json'))
man={}
for p in glob.glob(R+'/corpus/examples/specifications/*/manifest.json'):
    for m in json.load(open(p))['modules']:
        for c in m.get('models',[]): man[c['path']]=m['path']
out=[]
for g,names in groups.items():
    for n in names:
        if n.startswith('specs/regress/'):
            cfg=f'{R}/{n}.cfg'; stem=n.split('/')[-1]; d=f'{R}/specs/regress'
            t=next((stem[:i] for i in range(len(stem),0,-1) if os.path.exists(f'{d}/{stem[:i]}.tla')),None)
            tla=f'{d}/{t}.tla' if t else None
        else:
            cfg=f'{R}/corpus/examples/specifications/{n}.cfg'
            k=f'specifications/{n}.cfg'; tla=f'{R}/corpus/examples/{man[k]}' if k in man else None
        out.append((g,n,tla or 'NONE',cfg,os.path.exists(cfg)))
for o in out:
    if o[2]=='NONE' or not o[4]: print('BAD',o,file=sys.stderr)
    print('\t'.join(map(str,o[:4])))
```

```bash
#!/bin/bash
# sweep.sh BIN OUT [CONFIGS] [extra env assignments]: --gpu-report verdict per config, 4 at a time
. /tmp/claude-0/s/955730590760/scratchpad/env.sh
BIN=$1; OUT=$2; C=${3:-$S/configs.tsv}; export BIN S
one(){ IFS=$'\t' read -r g n t c <<<"$1"; d=$(mktemp -d $S/cw.XXXX); L2=""; [[ $n == *PConProof* || $n == *toolbox* ]] && L2="--lib $(dirname $t)/.."
r=$(cd $(dirname $t) && timeout ${TMO:-60} $BIN check $t $c --gpu-report $L2 --cache-dir $d 2>&1 </dev/null); e=$?
rm -rf $d; l=$(grep -m1 -i "GPU eligible" <<<"$r" | head -c 60); w=$(grep -A1 -i "GPU eligible" <<<"$r" | sed -n 2p; grep -m2 -iE "error|refus|cannot|unsupported" <<<"$r" | tr '\n' '|')
printf '%s\t%s\t%s\t%s\t%s\n' "$g" "$n" "$e" "$l" "$(tr '\n\t' '  ' <<<"$w" | cut -c1-400)"; }
export -f one
tr '\n' '\0' < $C | xargs -0 -P ${P:-4} -I{} bash -c 'one "$1"' _ {} > $OUT
cut -f1,4 $OUT | sort | uniq -c
```

## Review: accepted, with these points
The text below is the review as received. The points are part of the design, and where they differ from a section above, they win.

1. The pairs in section 2 "Comparison" are wrong as written. "Any other pair is TLC's error" does not hold: tuples of different lengths and records with different fields are FALSE, and some pairs depend on which side is the receiver (`[a |-> x] = <<1, k>>` fails, `<<1, k>> = [a |-> x]` is FALSE). Do not write a second rule. `compare` in `crates/value/src/canon/order.rs` on `cloud/jit-comparisons` owns it. Before step 2, merge that branch into yours once, and take what a pair of alternatives gives from a function beside `compare`. `Unfixed` is the only answer that lets you refuse.
2. Typed model values (a name such as `a_1`) are not in your list. `ModelValue.equals` and `compareTo`: a typed one fails against any value that is no model value and against one of another type, and compares with an untyped one. So they are not "a model value that differs from everything". State whether they are an alternative of their own or stay whole, and test both.
3. Before you put two sorts side by side, prove that no value belongs to both. TLC calls these equal: a record and a function on strings with the same fields, a tuple and a function on 1..n, and every empty function, record, tuple and sequence. One test for each, on the packed words as well as on the verdict, since two encodings of one value are two states.
4. `Sort::Symbol` is already a union of a string and a model value, and `symbols()` switches it off for a GPU. Do not leave two owners: either it becomes a case of the new sort, or say why it stays and remove the GPU test if it has no reason.
5. `As(v, i)` may only be written inside the branch where `Is(v, i)` holds. Make the split the only way to get one, so wrong use cannot be written. A GPU may run both sides of a split: an error raised on the dead side must not count. Fixture for it.
6. Section 6 is not a list of accepted stops. No config of your brief may be in it, and no other config v0.4.0 accepted. If one is, name it with TLC's and v0.4.0's answer, and solve it or report it as a loss.
7. VIEW. "Stays refused, as now" needs the same check: if v0.4.0 answered a VIEW that is a function with a varying domain as TLC does, it is a loss to restore, not a state to keep. The hash of a union must include the kind, so that 1, "1" and a model value never give one view.
8. SYMMETRY. "If they hold" is not an end: if `canon` does not permute such a map correctly, repair it. A listed domain must be closed under the group, and a set of union members is sorted again after the permutation. Test each against TLC's counts.
9. Width of the register. A tag with one payload for EACH alternative grows with their sum. Set a typed limit where the CPU goes on holding the value whole, so that no CPU model that compiles today stops, slows down or needs more memory, and measure a model with two large alternatives. On a GPU past the limit: a stop that names the limit.
10. Registers after the search. Decide from a typed fact of the package that it performs no register effect, never from the target. Another branch is about to compile register writes into kernels for the CPU; such a package must not pass here by accident.
11. Eligible is not correct. Run every config that becomes eligible in the LIR interpreter and compare exit, counts and trace with TLC, for both PTX and Metal forms of the program where they differ. Do this for the 39 of step 1 already, and push step 1 on its own before you start step 2. v0.4.0's GPU answers are not proven correct either, so TLC decides.
12. Who owns what. You own the new sort and its one split. `cloud/jit-runtime-kinds` owns operations on a value that is held whole (`Dynamic`): after your split, leave those to it, and do not add another way to read an operand. The 18 rows that depend on comparison or TLC's order belong to `cloud/jit-comparisons`; `Seq`, `Len` and product membership of a whole value to `cloud/jit-runtime-kinds`; the two LeastCircularSubstring rows to `cloud/corpus-budget`. Rerun them after the merge in point 1 and name what is left.
13. Add mixed-kind values to the fuzz templates (`xtask/src/fuzz/templates.rs`) and to `soundness_audit`, on every CPU storage mode and the LIR interpreter.
