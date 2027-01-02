READY: 9ccf309ad0e8ca308fd5d3fdbdbad9c35319062b
Mode: 1 auto

# When it matters whether TLC has built a value yet

Second session. TLC is the pinned jar. "Same" means that exit code, generated, distinct, depth, trace and printed lines equal TLC's.

## Ready to merge

**What the tip closes.** On forced `jit`, `--compact`, `--spill`, `interp` and the default, 23 of the 33 rows are the same as TLC. A 24th, SnapshotFoldUnfair, has TLC's exit and counts and another valid counterexample; `interp` and v0.4.0 differ from TLC's trace there too. All 33 stopped on forced `jit` at the base. I know of no wrong answer this branch adds.

| Commit | Rule |
| --- | --- |
| `aa5013dee` | A variable passed to an operator no longer counts as assigned any value. The operator's assignments to that parameter are followed through every caller |
| `53765f773` | TLC lists a filter when it fingerprints the state that holds it. Not under SYMMETRY or VIEW, and not for a value read from the successor |
| `219868a12` | `SetVal::Opaque`, which always stopped, is gone. `Spec::either_form` is the one owner of whether both forms of a set answer a test alike |
| `d83ed1eb2` | An EXCEPT key of another kind fails in every form of a function that has a key, and one of its own kind is searched alike |
| `f2ff33a4e`, `480bdf838` | A function TLC has not built is applied at the one key, also through operators, LET, IF and CASE |
| `0c7d222ee` | Startup may keep an empty function over an interval. The compiler takes it as either form |
| `21bf88ce9` | A filter over a union of lazy sets is tested by its parts |
| `5adb382cd` | Startup may keep a filter. Every use shares it, so it counts as listed or not, whichever an earlier use left |
| `a5a8073d5` | `{q \in SUBSET S : \A e \in q : P(e)}` with `SUBSET S` too large to list is the subsets of the members that satisfy P. Only where those fit `-maxSetSize` |
| `02e6e04e7` | A recursion that takes one member off per call unfolds 16 levels where nothing bounds the argument, and traps past them. It trapped at the first call before. A program too large with 16 is tried with 2 and then none |
| `7beb4e3af`, `ef13695eb`, `76c1ee171`, and `Expect the answers of applied functions` | Test expectations. Every change is from a stop to TLC's answer, except five empty-set cases that still stop with another reason, as v0.4.0 stopped |

**Rows left**

| Row | Why, and who |
| --- | --- |
| LazyStoredFilt, ExceptNullableNestedKey | The form is right here. What is left is comparing tuples whose parts differ in kind: `cloud/jit-comparisons`. Not tried together |
| InternFunDomain, InternLazyDomain | `cloud/jit-runtime-kinds` answers them |
| UnionGuardedBesideBitset | `cloud/jit-representation` answers it |
| IntervalClash | `cloud/union-lazy-operands` answers it |
| MapClashExceptKey | `cloud/init-error-totals`, by its report. `interp` stops too |
| RuntimeTupleModelKey | Two parts. The compiler has to know that `s` is always a tuple, which `cloud/jit-comparisons` tracks (`HeldClass`), so I did not add a second notion. The count 2/1 needs `cloud/init-error-totals`; `interp` stops too. v0.4.0 gave 1/1, which is not TLC's |
| member_java_set_nested | `Nat` inside a tuple or on the left of `=` has no compiled value. That is `compare.rs`, which `cloud/jit-comparisons` is editing. To do after it is merged |

None of these is a case for an accepted stop.

## For whoever merges

- `specialize/value/update.rs` and `value/access.rs`: `never_a_key` is copied word for word from `cloud/jit-comparisons`. Where the two differ (the guard of the `Sort::Dynamic` arm in `has_key`, and the `Sort::Dynamic` line of `compatible` in `except_at`), take this branch's: it accepts every key kind but model values, where the other accepts names only.
- `forms/variables.rs`: `indirect` is replaced by `unfollowed`. `cloud/union-lazy-operands` and `cloud/jit-comparisons` both edit that file.
- `SetVal::Either` holds `empties_alike` (was `empties_convert`). `function_entry` and `applied` take `(f, at)` and `(args, env)`. `case` in `value/branch.rs` takes the function to run on an arm.

## Checks

| Check | Commit | Result |
| --- | --- | --- |
| The 33 rows on five modes against TLC | `02e6e04e7` | 23 same, 1 another valid trace, 9 stop |
| `tests/value_forms.rs`: rows and neighbours, each on five modes | `9ccf309ad` for the rows, earlier commits for the rest | pass. The neighbours of `5adb382cd`, `a5a8073d5` and `02e6e04e7` stop at the base, so those tests fail without the change |
| Neighbours that stop are left out of the tests | | no wrong answer among them |
| `soundness_audit`, by name: the 12 tests whose expectation changed | `a5a8073d5` and before | 11 pass, 1 still running |
| `soundness_audit` modules stored_sets, membership, lazy_apply, lazy_union, lazy_sets, union_staging, function_sets, startup, membership_eval, value_order, maps, symmetry_sets with `jit` in place of `rustc`, which takes minutes rather than hours | `a5a8073d5` | every difference found is fixed above. This is a screen and not the real suite |
| `--lib` of `warpspec-gen` and `warpspec-tlc-value` | `21bf88ce9` | pass (85, 82) |
| `--lib` of `warpspec-sema` and `warpspec-value` | `219868a12` | pass (77, 33) |
| `warpspec-gen` integration tests | `5adb382cd` | 23 suites pass so far, the rest are running. `corpus_coverage` failed on one stop that is now TLC's answer, fixed in `76c1ee171`. `finite_domains` failed once because I was editing the source it compiles; to be run again |
| clippy for `warpspec-gen`, `cargo fmt --check`, `check-arch`, `check-internal-ids` | `480bdf838` for clippy, `9ccf309ad` for the rest | pass |

**Not run yet:** clippy for the workspace and `xtask`, the root suites, the other audit modules with `rustc`, compile time and memory on the corpus.

## Found beside the task

- `Via(s', 1..n)`, where `Via(v, w) == Set(v, w)` and `Set(v, w) == v = w`, stops on forced `jit` with "a value left the JIT runner's encoding". The base stops too and v0.4.0 answers. `cloud/jit-runtime-kinds` says that `664bc0304` fixes an assignment passed on by name; I have not tried this model there.
- `[F(d) EXCEPT ![k] = v][k]`, where another entry of `F(d)` fails, stops and v0.4.0 answered. Six audit cases in `lazy_apply` expect that stop. I am working on it now.
