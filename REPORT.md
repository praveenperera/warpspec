READY: d83ed1eb235a17032b7e2678dea6a34fbf1d04dd
Mode: 1 auto

# When it matters whether TLC has built a value yet

Second session. TLC is the pinned jar. "Same" means that exit code, generated, distinct, depth, trace and printed lines equal TLC's.

## Ready to merge

**What the tip closes.** Forced `jit` gives TLC's answer on 12 of the 33 rows; it stopped on all 33 at the base. No wrong answer is known that this branch adds.

| Commit | Rule |
| --- | --- |
| `aa5013dee` Follow a variable through operator parameters | A variable passed to an operator (`Ord(s)`) no longer counts as assigned any value. The operator's assignments to that parameter are followed through every caller. The alias walker in `crates/sema/src/alias.rs` now names a plain operator parameter as it names a primed one |
| `53765f773` Test a stored filter by the members TLC listed | TLC lists a filter when it fingerprints the state that holds it. `SetForm::Converted` says so. Not under SYMMETRY or VIEW, and not for a value read from the successor |
| `219868a12` Compile tests both forms of a set answer alike | `SetVal::Opaque`, which always stopped, is gone. `SetVal::Either` compiles a membership test when no part of the member is of another kind than the members', and `Spec::either_form` is the one owner of that question |
| `7beb4e3af` Expect the later stop of four set tests | Two audit tests. The stops remain, the reasons changed, the answers did not |
| `d83ed1eb2` Look an EXCEPT key up as every form does | A key of another kind fails in every form of a function that has a key, and one of its own kind is searched alike. Only the empty function can differ |

**Which rows.** GuardedCase, InternSym (both configurations), MemFilter, RecAccumLoop, ListedSeqOps, ListedSubSeqAlwaysError, ListedSubSeqEdgeCases, ListedSubSeqError, LazyTupCupFiltMem, MapExceptKeyHolds, EmptyExcept.

**Rows another pushed branch answers on `jit`**, measured by building each tip. I leave them alone:

| Row | Branch |
| --- | --- |
| EnumExceptKinds, VariantMsgs, VariantMsgsTrace (EmptyExcept too) | `cloud/jit-comparisons` |
| MapExceptKeyInner, IntervalClash | `cloud/union-lazy-operands` |
| InternFunDomain, InternLazyDomain | `cloud/jit-runtime-kinds` |
| UnionGuardedBesideBitset | `cloud/jit-representation` |
| MapClashExceptKey | `cloud/init-error-totals`, by its report; I have not built it |

**Rows that should answer only once two branches are together.** I have not tested the combination:
- LazyStoredFilt and ExceptNullableNestedKey: the form is right here, and the remaining stop is the comparison of two tuples whose parts differ in kind, which `cloud/jit-comparisons` owns.

**Still stopping, mine:** RuntimeTupleModelKey, SnapshotFold (both), LazyApply, LazyAlias, MapLazyHolds, SubstScope, StandardReplace, SubsetFilterForms, member_java_set_nested.

## For whoever merges

- `specialize/value/update.rs` and `value/access.rs`: I copied `never_a_key` and its use word for word from `cloud/jit-comparisons`. Where the two differ (the guard of the `Sort::Dynamic` arm in `has_key`, and the `Sort::Dynamic` line of `compatible` in `except_at`), take this branch's: it accepts every key kind but model values, where the other accepts names only.
- `forms/variables.rs`: `indirect` is replaced by `unfollowed`. `cloud/union-lazy-operands` and `cloud/jit-comparisons` both edit that file.

## Checks

| Check | Commit | Result |
| --- | --- | --- |
| `--lib` of `warpspec-gen`, `warpspec-sema`, `warpspec-value` | the tree of `219868a12` | pass (85, 77, 33) |
| New `tests/value_forms.rs`: 10 rows, 34 neighbours, on `jit`, `jit --compact`, `jit --spill`, `interp` and the cold default | `219868a12` | pass. The 2 rows and 16 `EXCEPT` neighbours added in `d83ed1eb2` pass too |
| 150 further neighbours on `jit` and `interp` against TLC | the tree of `219868a12` | no wrong answer; `jit` answers 95, the rest stop |
| Seven named `soundness_audit` tests | `219868a12`, two of them again at `7beb4e3af` | pass |

**Not run yet:** clippy, `check-arch`, `check-internal-ids`, the `warpspec-gen` integration tests (two are running), the root suites, the other audit modules, compile time and memory on the corpus. The full rows on `--compact` and `--spill` are only those in `value_forms.rs`.

## Found beside the task

- `Via(s', 1..n)`, where `Via(v, w) == Set(v, w)` and `Set(v, w) == v = w`, stops on forced `jit` with "a value left the JIT runner's encoding". The base stops too and v0.4.0 answers. `cloud/jit-runtime-kinds` says that `664bc0304` fixes an assignment passed on by name; I have not tried this model there.
- `SnapshotFoldUnfair` on `interp` and the default gives another trace than TLC, with TLC's exit and counts.
