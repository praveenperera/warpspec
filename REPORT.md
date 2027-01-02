WORKING: a new session took over at 7e32ce302792ae7a87953215552dada455f66dd8
Mode: 1 "permissionMode":"auto"

Setup of the new session: clone and push work, Rust 1.100.1, v0.4.0 binary installed, TLC builds from the pinned commit, free disk 60 GB. No rule is implemented yet. R09 comes first. Everything below is the survey of the earlier session.

# Library operators, startup and action shapes

Written for a session that knows nothing of this one. `cloud/jit-library` is still at its base commit. **No rule is implemented and no source file was changed.** What exists is a working setup, a full baseline against TLC and v0.4.0, a survey of every Java operator, and a design for the first rule that is not yet code.

## 1. State

| Item | State |
| --- | --- |
| Commits on `cloud/jit-library` by this session | none. The branch head is the base, `7e32ce302` |
| Work in progress | none in the tree, no stash. Only reading and the design in section 5 |
| R09 (Java operators) | surveyed and designed, no code |
| R10, R22, R20, R38, R67, 32-bit `IsFiniteSet` | the place that stops was found for each (section 6), no code |
| `DESIGN.md` | not written. Section 5 is its content so far |
| Tests and documentation | none changed |

When the handover was asked for, nothing was running and nothing was uncommitted.

## 2. Messages received after the brief

Only one, a scheduled message. Its full text:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

The brief itself came as the first message and is not repeated here. The new session needs it: it holds the rules, the 26 rows and the list of parallel branches.

## 3. Setup, and how to get it again

The container is not kept, so everything outside the repository has to be rebuilt.

- Rust 1.100.1 stable. Before building: `export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=3 CUDA_VISIBLE_DEVICES= WARPSPEC_NO_GPU=1`, and unset `JAVA_TOOL_OPTIONS`.
- `tools/tla2tools.jar` was built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21 by the script in appendix C. `tools/CommunityModules-deps.jar` matches the checksum in the workflow. `tools/v040/warpspec` is the v0.4.0 release binary and prints `warpspec 0.4.0`.
- Times on this machine: `cargo check --locked -p warpspec --tests` took 69.6 s from an empty target directory. The debug build of `warpspec` also passed.
- Set the author before committing: `git config user.name` and `user.email` must match `git log -1 --format='%an <%ae>'`. The container starts with another name. The checkout also starts on another branch, so switch to `cloud/jit-library`.
- Fetch the other branches with `git fetch origin 'refs/heads/cloud/*:refs/remotes/origin/cloud/*'`. Without this refspec `git show origin/cloud/...` fails.
- `git show origin/cloud/data:jit-library.tsv` does not exist, so there are no extra v0.4.0 tests for this task.
- Appendix A holds the comparison script. It runs all 26 rows on four engines in about 6 s.

## 4. Baseline

### The 26 rows

- TLC gives exactly the exit codes and counts in the brief.
- v0.4.0 forced `jit` agrees on all rows but `inline/Effects`, where it gives 76 and TLC gives 0. TLC is right, as the brief says.
- Today forced `jit` and `--compact` stop with exit 1 on all 26.
- Today `interp` and the default check give TLC's exit code on all 26, TLC's counts on every row that passes, and traces of TLC's length where there is one. For rows that end in an error the saved output has no counts, because the script did not read `stopped_bfs` yet, and trace contents were not compared with TLC on these two engines. Run them again with TLC as the first mode.
- `--spill` was not run.

### One probe per Java operator

All probes share the frame in appendix B. Cells show exit code and generated/distinct/depth. `stop` is exit 1 without an answer. v0.4.0 prints no depth or counts in some error rows.

| Probe | Extra modules | Invariant | TLC | v0.4.0 jit | jit now | interp now |
| --- | --- | --- | --- | --- | --- | --- |
| AllSubSeqs | SequencesExt | `<<>> \in AllSubSeqs(s) /\ s \in AllSubSeqs(s) /\ Cardinality(AllSubSeqs(s)) <= 8` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| AntiFunction | Functions | `DOMAIN AntiFunction(s) = {s[i] : i \in DOMAIN s}` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| AntiFunctionBad | Functions | `x < 2 \/ AntiFunction(x) = <<>>` | 255 4/5/3 | stop | stop | 255 4/5/3 |
| AnyEq | TLC | `x < 2 \/ x \notin {Any}` | 75 4/5/3 | 255 | stop | 75 4/5/3 |
| AnyIn | TLC | `x \in Any /\ s \in Any` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| AnyInSet | TLC | `{x} \in SUBSET Any` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| AreConn | Graphs | `AreConnectedIn(0, x, [node \|-> 0..2, edge \|-> {<<0, 1>>}]) = (x < 2)` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| AssertError | TLCExt | `AssertError("foo", x = x)` | 12 | stop | stop | 12 |
| Atoi | IOUtils | `atoi("12") = 12` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| AtoiX | TLC, IOUtils | `atoi(ToString(x)) = x` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| BagDiff | Bags | `(SetToBag(S) (-) SetToBag({1})) = SetToBag(S \ {1})` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| BagOfAll | Bags | `LET Sq(e) == e * e IN BagOfAll(Sq, SetToBag(S)) \in {BagOfAll(Sq, SetToBag(S))}` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| BagUnion | Bags | `BagUnion({SetToBag(S)}) = SetToBag(S)` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| CausalOrder | VectorClocks | `CausalOrder(<<[h \|-> "a", c \|-> [a \|-> 1]]>>, LAMBDA l : l.c, LAMBDA l : l.h, LAMBDA c : DOMAIN c) = <<[h \|-> "a", c \|-> [a \|-> 1]]>>` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| ChiSquare | Statistics | `ChiSquare([a \|-> 10], [a \|-> 10], "0.05")` | 75 1/1/1 | 75 | stop | 75 1/1/1 |
| Components | UndirectedGraphs | `Cardinality(ConnectedComponents([node \|-> 0..3, edge \|-> {{0, x}}])) \in 3..4` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| Contains | SequencesExt | `Contains(s, 1) = (1 \in {s[i] : i \in DOMAIN s})` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| ContainsBad | SequencesExt | `x < 2 \/ Contains(x, 1)` | 255 4/5/3 | stop | stop | 255 4/5/3 |
| ContainsKind | SequencesExt | `x < 2 \/ ~Contains(s, "a")` | 75 4/5/3 | 75 | stop | 75 4/5/3 |
| Dot | GraphViz | `DotDiGraph([node \|-> {0, x}, edge \|-> {<<0, x>>}], LAMBDA n : "n", LAMBDA e : "e") # ""` | 75 1/1/1 | stop | stop | 75 1/1/1 |
| DyadicReduce | DyadicRationals | `Half([num \|-> x, den \|-> 2]).den \in {1, 2, 4}` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| GetOrDefault | TLCExt | `TLCGetOrDefault(5, x) = x` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| IoEnv | IOUtils | `"PATH" \in DOMAIN IOEnv` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| JavaTime | TLC | `JavaTime > 0` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| JsonRead | Json | `ndJsonDeserialize("no.json") = <<>> \/ TRUE` | 75 1/1/1 | 75 | stop | 75 1/1/1 |
| KSubset | FiniteSetsExt | `Cardinality(kSubset(1, S)) = Cardinality(S)` | 0 15/7/3 | stop | stop | stop |
| LCP | SequencesExt | `LongestCommonPrefix({s, s \o <<7>>}) = s` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| LCPEmpty | SequencesExt | `x < 2 \/ LongestCommonPrefix({}) = <<>>` | 255 4/5/3 | stop | stop | 255 4/5/3 |
| LCPStr | SequencesExt | `LongestCommonPrefix({"abc", IF x = 1 THEN "abd" ELSE "abcd"}) \in {"ab", "abc"}` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| Line | SVG | `PointOnLine([x \|-> 0, y \|-> 0], [x \|-> 10, y \|-> 10], 2) # <<>>` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| ModelValue | TLCExt | `TLCModelValue("m") # TLCModelValue("n")` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| Permutations | TLC | `Cardinality(Permutations(S)) \in {1, 2, 6}` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| Quantify | FiniteSetsExt | `Quantify(S, LAMBDA e : e > 1) <= Cardinality(S)` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| RemoveFirst | SequencesExt | `Len(RemoveFirst(s, 1)) \in {Len(s), Len(s) - 1}` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| RemoveFirstMatch | SequencesExt | `Len(RemoveFirstMatch(s, LAMBDA e : e = 1)) \in {Len(s), Len(s) - 1}` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| ReplaceAll | SequencesExt | `Len(ReplaceAllSubSeqs(<<9>>, <<1>>, s)) = Len(s)` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| ReplaceFirst | SequencesExt | `Len(ReplaceFirstSubSeq(<<9>>, <<1>>, s)) = Len(s)` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| ReplaceStr | SequencesExt | `ReplaceAllSubSeqs("b", "a", IF x = 1 THEN "aa" ELSE "ba") = "bb"` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| Ring | SVG | `NodeOfRingNetwork(0, 0, 10, x, 3) # <<>>` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| SelectInSeq | SequencesExt | `SelectInSeq(s, LAMBDA e : e = 1) \in 0..3` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| SelectInSubSeq | SequencesExt | `s = <<>> \/ SelectInSubSeq(s, 1, Len(s), LAMBDA e : e = 1) \in 0..3` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| SelectLastInSeq | SequencesExt | `SelectLastInSeq(s, LAMBDA e : e = 1) \in 0..3` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| SelectLastInSubSeq | SequencesExt | `s = <<>> \/ SelectLastInSubSeq(s, 1, Len(s), LAMBDA e : e = 1) \in 0..3` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| SetToSeq | SequencesExt | `Len(SetToSeq(S)) = Cardinality(S) /\ (S # {} => SetToSeq(S)[1] = x0(S))` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| SetToSeqBad | SequencesExt | `x < 2 \/ SetToSeq(x) = <<>>` | 255 4/5/3 | 255 | stop | 255 4/5/3 |
| SetToSeqs | SequencesExt | `Cardinality(SetToSeqs(S)) >= 1 /\ \A q \in SetToSeqs(S) : Len(q) = Cardinality(S)` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| SimplePath | Graphs | `<<0>> \in SimplePath([node \|-> {0, 1}, edge \|-> {<<0, 1>>}])` | 0 15/7/3 | stop | stop | stop |
| SortSeq | TLC | `SortSeq(s, <) = SortSeq(s, LAMBDA a, b : a < b)` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| SortSeqBad | TLC | `x < 2 \/ SortSeq(x, <) = <<>>` | 255 4/5/3 | stop | stop | 255 4/5/3 |
| Strongly | Graphs | `IsStronglyConnected([node \|-> {0}, edge \|-> {<<0, 0>>}])` | 0 15/7/3 | 0 15/7/3 | stop | stop |
| SubBag | Bags | `SetToBag(S) \in SubBag(SetToBag(S))` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| SubBagEq | Bags | `SetToBag(S) \sqsubseteq SetToBag(S \cup {1})` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| Suffixes | SequencesExt | `Cardinality(Suffixes(s)) = Len(s) + 1` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| SvgText | TLC, SVG | `SVGElemToString(Text(0, 0, "a", <<>>)) # ""` | 0 15/7/3 | 0 15/7/3 | stop | 0 15/7/3 |
| TLCCache | TLCExt | `TLCCache(x, <<x>>) = x` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| TLCFP | TLCExt | `TLCFP(x) = TLCFP(x)` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| TlcEval | TLC | `TLCEval(x + 1) > x` | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 | 0 15/7/3 |
| ToCbor | CBOR | `Len(ToCBOR(x)) = 1` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| ToJson | Json | `ToJson(x) \in {"0", "1", "2"}` | 12 8/7/3 | stop | stop | 12 8/7/3 |
| ToJsonArray | Json | `ToJsonArray(s) # "q"` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| ToJsonObject | Json | `ToJsonObject([a \|-> x]) # "q"` | 0 15/7/3 | stop | stop | 0 15/7/3 |
| ToString | TLC | `ToString(x) \in {"0", "1", "2"} /\ ToString(s) # ToString(x)` | 12 8/7/3 | stop | stop | 12 8/7/3 |
| Warshall | TransitiveClosure | `TransitiveClosure({<<0, 1>>}) = {<<0, 1>>}` | 150 | 150 | 150 | 150 |

One more probe, `Kept`: with `SetToSeq({1,2}) = <<1,2>> /\ x <= 2` as the invariant and `x` counting to 2, v0.4.0 answers and forced `jit` stops today.

**Losses beyond the 26 rows.** v0.4.0 forced `jit` answered these and today's stops: AnyIn, AnyInSet, BagOfAll, ChiSquare (an error at startup), Contains, ContainsKind, DyadicReduce, JsonRead (an error at startup), Kept, LCP, Quantify, RemoveFirst, RemoveFirstMatch, SelectInSeq, SelectLastInSeq, SelectInSubSeq, SelectLastInSubSeq, SetToSeq, SetToSeqBad, SetToSeqs, SortSeq, Strongly, SubBagEq, SvgText. By the brief each has to answer again.

**Strongly needs a separate look.** `Graphs!IsStronglyConnected` was answered by v0.4.0 forced `jit`, and today even `interp` refuses it, in `crates/sema/src/resolve/java.rs` around line 120. If v0.4.0's default check answered it too, default users lost it. That was not checked.

**Not losses.** v0.4.0 forced `jit` also stopped on AllSubSeqs, AntiFunction, AntiFunctionBad, AssertError, AtoiX, BagUnion, Components (the probe, not the row), ContainsBad, Dot, GetOrDefault, KSubset, LCPEmpty, LCPStr, Permutations, the Replace probes, Ring, SimplePath, SortSeqBad, SubBag, Suffixes, TLCCache, TLCFP, and the ToCbor, ToJson and ToString probes. On AnyEq v0.4.0 gave 255 where TLC and `interp` give 75.

## 5. R09: design so far

Nothing here is code yet.

**The problem.** What a Java method takes, checks and raises is written in three places today:
- `java_method()` strings in `crates/sema/src/overrides.rs`
- `JavaSignature` in `crates/interp/src/builtins/operators.rs`, with class, method, operator name and parameters
- `Method::signature` in `crates/tlc-value/src/diagnostic.rs`, with the checks themselves inside each function of `crates/tlc-value/src/stdlib.rs`, `bags.rs` and `java_run` in `crates/interp/src/builtins/higher_order.rs`

The compiler reads none of them. `unplanned_builtin` in `crates/gen/src/pipeline/analysis.rs` refuses by name.

**The owner.** One table in `crates/sema/src/overrides`, one row per Java method:
- class, method, TLA+ operator name, result type, and whether the method declares `throws`. Only `dotDiGraph` was marked as doing so in `JavaSignature`; `pointOnLine` has it too in `Method::signature`.
- parameters left to right, each a value or an operator. An operator parameter says when a literal passed for it fails: at the cast before the method (`Cast`), or inside it for Bags, for sequences, or for non-empty sequences only.
- ordered checks: operand index, wanted kind (sequence, set, enumerable, function, integer, record, non-empty set), and how it fails: an argument error, a null dereference, or a class cast. The kind of failure gives the fault cause. Argument and null failures are `ModuleError` and casts are `EvalError`. A comparison that fails inside the method is a core `EvalError`.
- what the method does next, as a closed enum with no wildcard match.

**What gets deleted.** `JavaSignature` and `Method::signature`, the per-method checks in `java_run` and `stdlib.rs`, and the R09 arms of `unplanned_builtin`. In `tlc-value` one function would turn the operands into checked, typed operands from the table, so that a sequence or a graph is converted only once: converting again costs time and normalizes the Java value again.

**The compiler.** One evaluator for all rows, not one function per operator:
1. Evaluate the operands left to right with `ordered_operand`, as `combine_bags` and `bag_query` do.
2. Reject a literal passed for an operator, with `callable` and `method_operand`.
3. Make the checks in table order: from the sort where it is known, and by an arena operation for a `Dynamic` value, as `fold` does.
4. Run the method:

| Method body | Operators | How |
| --- | --- | --- |
| find the first or last | SelectInSeq, SelectLastInSeq, SelectInSubSeq, SelectLastInSubSeq, Contains | a `fold_loop` over positions, testing only while nothing was found |
| drop the first | RemoveFirst, RemoveFirstMatch | find, then `sequence_walk` without that position |
| count | Quantify | a fold over the members in TLC's order |
| list | SetToSeq | a fold that appends, so results stay in registers |
| insertion sort | SortSeq | an outer fold over positions and an inner fold for the place, then `sequence_walk` |
| image of a bag | BagOfAll | a fold that merges counts, like `combine_bags` |
| compare counts | SubBagEq | a loop over the left keys |
| computed whole | SetToSeqs, LongestCommonPrefix, DyadicReduce, ConnectedComponents, and if wanted Suffixes, AllSubSeqs, AntiFunction, Permutations | one new arena operation that takes the method, written once in `warpspec_value::canon::ops` over `Build`, which also folds static operands |

All methods in the last row take one argument, which keeps that arena operation simple.

**Every place a new arena operation touches.** `ArenaOp` in `core_ir/term.rs` (`sorts`, `fault_cause`), `arena_shape` in `specialize/stored.rs`, `lower/walk/varying.rs`, `ArenaFn` in `crates/lir/src/ir.rs`, `lower/arena.rs`, `crates/intern/src/gm.rs` and `compiled.rs`, `crates/cranelift/src/intern.rs`, the numbered list in `crates/cranelift/src/image.rs`, and `crates/lir/src/rust_emit/runner.rs`. `IsABag` is the best example to follow.

**Analyses that must learn the same operators.**
- `crates/gen/src/pipeline/analysis/shape/ops.rs`: an unknown built-in has shape `DYNAMIC`, so a variable holding its result is held whole. That is sound but slow. A narrower shape must be proven, and that file has tests that check shapes against results.
- `crates/gen/src/pipeline/analysis/infer/eval.rs`: callbacks need an arm like `SelectSeq` or `fold`.
- `forms/kinds.rs`, `forms/class.rs` and `forms/settle.rs`: they say how TLC holds the result.
- `application()` in `analysis.rs` passes a Java wrapper's arguments through only for the operators it lists. The table should decide this.
- `arity()` in `specialize/builtin.rs` returns none for the operators it does not plan.

## 6. Where the other rules stop today

- **R10 and R22.** `unplanned_builtin` and the last arms of `builtin_of` refuse `Nat`, `Int`, `Real`, `STRING`, `Seq` and `Any`. `LazySet` in `crates/lir/src/ir.rs` and `gm::Lazy` in `crates/intern/src/gm.rs` already describe `Nat`, `Int`, `Str`, `Any`, `Subset`, `Seq`, `FuncSet`, `RecSet`, `Product` and `Cup`, and are the natural start for the symbolic value. `IsFiniteSet` in `builtin_of` takes only listed sets, which is where the 32-bit cases stop.
- **R20.** `PreparedPlan::prepare` in `crates/gen/src/pipeline/analysis/search.rs` declines when the plan has no Next, and `crates/interp/src/snapshot.rs` around lines 90 to 150 gives `CompileDecline::ActionSplit`, "startup could not split Next into its actions".
- **R38.** `resolve_deferred` in `analysis/search.rs` around line 234 declines a captured `CapturedBinding::Deferred(DeferredBinding::Definition(..))`. Read `cloud/enabled-in-instances` first: its commits "Compile captured operator arguments" and "Require the compiled answer for an unread argument" are close to this rule. Whether they already answer the two rows was not checked.
- **R67.** `Cont::Passed` in `crates/gen/src/pipeline/specialize/action.rs` around lines 330 to 345 gives "a new assignment inside a universal action loop".

## 7. Decisions

| Decision | Reason |
| --- | --- |
| The table lives in `warpspec-sema` | the interpreter, `tlc-value` and the compiler already depend on it, and it holds the catalog of Java methods |
| Callbacks become loops in Core IR | the operator argument is compiled code, which an arena operation cannot call |
| Methods without a callback become one arena operation that takes the method | the brief forbids copying the operators one by one, and the same generic code can fold static operands |
| Every v0.4.0 answer in the probe table counts as a loss, not only the 26 rows | the brief's rule: forced `jit` must answer wherever v0.4.0's did |
| No refusal is proposed as acceptable | none was shown with TLC runs, and only the project owner may approve one |

## 8. Learned, and not plain from the code

- `SortSeq` in `TLC.java` is an insertion sort. For each element `x` from the second on it calls `cmp(x, y)` against the sorted part from its end and stops at the first false. The compiled loop has to make the same calls in the same order, since a call can fail. It tests that the first argument is a sequence before it tests the operator, and for an empty sequence it returns after both tests. Its message for a non-sequence says "natural number".
- `Bags!SqSubseteq` converts both operands before it checks either, then walks the left keys and casts each count as it reads it. A key missing on the right only leaves the count as it is, so a count of 0 or less passes. `BagOfAll` checks its operator before its bag.
- A fault of the canonical core carries its class (`OpErrorClass`), but an arena operation returns only whether it worked, with one fault cause per operation. A method that can fail in two ways needs its argument checks made before the arena call.
- `fold` tests a `Dynamic` sequence with `ArenaOp::Len`. TLC's `Len` accepts a string and `toTuple` does not, so this may accept a string that `FoldLeft` refuses. This is only a suspicion from reading. Test it before reusing that check for sequences.
- A string made at run time has no rank, and `ranked_name` stops on it. `LongestCommonPrefix` of strings and `SVGElemToString` can therefore be folded only where startup interned the result. `SvgText` is a loss, so its result has to get a rank.
- There is no arena on a GPU target or in a VIEW (`has_arena`). `ViewSnapshot` reads a file through `JsonDeserialize` in a VIEW, after an `ASSUME` wrote it, so it needs a static value there.
- `inline/Effects` writes a file from an invariant. That may belong to the branch for compiled prints and registers. Decide it after R09, and say so in the report if it is left.
- Some static Java calls already answer on forced `jit` (Atoi, CausalOrder, JavaTime, Line, ModelValue) and others do not (SetToSeq, SvgText, ChiSquare). Why was not found. Find it first, because one rule for static operands may restore several probes at once.
- `cloud/jit-representation` reports that static sets of more than 4,096 members are refused. `cloud/jit-comparisons` owns comparisons of two kinds. No branch was found that answers one of the 26 rows, but not every branch was read.

## 9. Checks

| Check | Result |
| --- | --- |
| `cargo check --locked -p warpspec --tests` on the base | pass |
| `cargo build --locked -p warpspec` on the base | pass |
| 26 rows on TLC and v0.4.0 | run, section 4 |
| 26 rows on `jit`, `interp`, `auto`, `--compact` | run, section 4 |
| operator probes on TLC, v0.4.0, `jit`, `interp` | run, section 4 |
| 26 rows on `--spill` | not run |
| neighbours of the rows, `SYMMETRY` and `VIEW` variants | not run |
| compile time and peak memory on corpus models | not run, no baseline taken |
| format, clippy, `--lib` suites, integration tests, `soundness_audit` modules, `check-arch`, `check-internal-ids` | not run, as nothing changed |

## 10. Remaining steps, in order

1. Set up as in section 3 and repeat the 26 rows with `tlc,jit,interp,auto,compact,spill`.
2. Find why some static Java calls already compile (section 8).
3. R09. Push the design as `DESIGN.md`, then the table with the interpreter reading it, then the compiler. Restore the expectations in `tests/check.rs` near lines 11436, 16436 and 16467, and remove `Decline::JavaMethod` expectations that replaced a v0.4.0 answer. Check `crates/gen/tests` for the same.
4. R10 with the 32-bit `IsFiniteSet` cases, then remove the accepted stops from `isfiniteset_enforces_32bit_size_and_empty_product_semantics` in `tests/soundness_audit/isfiniteset_order.rs`.
5. R22 through the same symbolic value.
6. R20 on every engine, and with `--simulate`.
7. R38, after reading `cloud/enabled-in-instances`.
8. R67: TLC carries the assignment from one member to the next in reverse order.
9. For each rule: one commit, a test shown failing without the fix, the neighbours from the brief, documentation and changelog lines, and a template in `xtask/src/fuzz/templates.rs` if the class has none. Push after each rule.
10. Measure compile time and peak memory against the base.
11. Run the final checks the brief lists, and write down which were not run.

## 11. For the project owner

- `results/release-inventory.json` was not edited. It needs nothing yet, as no answer changed. When a rule lands, its rows change from a stop to an answer.
- No difference from TLC or v0.4.0 needs approval yet.

## Appendix A: comparison script

Paths are those of the old container. Set `ROOT`, `XDG_CACHE_HOME` and the `dir` of `mkdtemp`. Usage: `cmp.py MODES ROW...`, where a row is `spec.tla[:cfg][:flags]` and the modes are `tlc`, `v4`, `jit`, `interp`, `auto`, `compact`, `spill`, `v4auto`, `v4compact`. The first mode is the reference. Exit code, counts and depth are always compared. Traces are compared only when `tlc` is first. Printed lines are not compared: `V=1` shows them. v0.4.0 rows without a depth are marked `BAD` although they agree.

```python
#!/usr/bin/env python3
"""cmp.py MODES ROWS...   ROW = spec.tla[:cfg][:flag flag]; MODES comma list of tlc,v4,jit,interp,auto,compact,spill
runs each in a private copy of the spec's directory, in parallel"""
import sys,subprocess,json,os,re,shutil,tempfile,concurrent.futures as F
ROOT='/home/user/warpspec'
NEW=os.environ.get('WS',ROOT+'/target/debug/warpspec'); V4=ROOT+'/tools/v040/warpspec'
CP=ROOT+'/tools/tla2tools.jar:'+ROOT+'/tools/CommunityModules-deps.jar'
T=int(os.environ.get('T','120'))
F_={'v4':['--cpu-backend','jit'],'jit':['--cpu-backend','jit'],'interp':['--cpu-backend','interp'],'auto':[],'compact':['--compact'],'spill':['--spill','SPILL'],'v4auto':[],'v4compact':['--compact']}
env=dict(os.environ,WARPSPEC_NO_GPU='1',CUDA_VISIBLE_DEVICES='',XDG_CACHE_HOME='/tmp/claude-0/s/942026004165/scratchpad/cache',LC_ALL='C.UTF-8')
env.pop('JAVA_TOOL_OPTIONS',None)
def run(mode,spec,cfg,flags):
    d=tempfile.mkdtemp(dir='/tmp/claude-0/s/942026004165/scratchpad')
    try:
        src=os.path.dirname(os.path.abspath(spec)); 
        need=closure(src,os.path.basename(spec),cfg)
        for f in need: os.symlink(os.path.join(src,f),os.path.join(d,f))
        s=os.path.basename(spec); c=cfg or s[:-4]+'.cfg'
        if mode=='tlc':
            cmd=['java','-XX:+UseParallelGC','-Xmx1g','-cp',CP,'tlc2.TLC','-workers','1','-noGenerateSpecTE','-config',c,*[f for f in flags if not f.startswith('--tlc-ints')],s]
        else:
            b=V4 if mode.startswith('v4') else NEW
            fl=[os.path.join(d,'sp') if f=='SPILL' else f for f in F_[mode]]
            if 'SPILL' in F_[mode]: fl=['--spill']
            cmd=[b,'check',s,c,'--json','--threads','1',*fl,*flags]
            if mode in('v4','v4compact','v4auto'): cmd=[x for x in cmd]
        try: r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True,timeout=T)
        except subprocess.TimeoutExpired: return dict(exit='timeout')
        o=r.stdout
        if os.environ.get('RAW'): print(mode,o,r.stderr)
        if mode=='tlc':
            m=re.findall(r'(\d+) states generated.*?(\d+) distinct states found',o); dp=re.findall(r'depth of the complete state graph search is (\d+)',o)
            er=re.findall(r'^Error: (.*)$',o,re.M)
            tr=re.findall(r'^State (\d+):.*\n((?:.+\n)*)',o,re.M)
            tr=[norm(x[1]) for x in tr]
            g=m[-1] if m else ('-','-')
            return dict(exit=r.returncode,gen=g[0],dis=g[1],depth=dp[-1] if dp else '-',what=(er[0][:110] if er else ''),trace=tr)
        try: v=json.loads(o)
        except Exception: return dict(exit=r.returncode,what=(o+r.stderr)[-300:].replace('\n',' '))
        st=v.get('stats') or v.get('stopped_bfs') or {}
        g=lambda k: st.get(k,'-')
        e=v.get('error') or {}
        w=(v.get('violation') or {}).get('property') or (e.get('message') or e.get('detail') or e.get('reason') or '') if isinstance(e,dict) else str(e)
        tr=[norm('\n'.join(f'/\\ {k} = {x}' for k,x in s_['tla'].items()) if isinstance(s_.get('tla'),dict) else '') for s_ in (v.get('trace') or [])]
        return dict(exit=r.returncode,gen=str(g('generated')),dis=str(g('distinct')),depth=str(g('depth')),what=str(w)[:170].replace('\n',' '),trace=tr,prints=v.get('prints'),backend=v.get('engine') or v.get('backend'),keys=list(v))
    finally: shutil.rmtree(d,ignore_errors=True)
def closure(src,spec,cfg):
    have=set(os.listdir(src)); out={spec}; todo=[spec]
    c=cfg or spec[:-4]+'.cfg'
    if c in have: out.add(c)
    while todo:
        w=set(re.findall(r'\w+',open(os.path.join(src,todo.pop()),errors='replace').read()))
        for x in w:
            if x+'.tla' in have and x+'.tla' not in out: out.add(x+'.tla'); todo.append(x+'.tla')
    return out
def norm(t):
    t=re.sub(r'\s+',' ',t).strip()
    if not t.startswith('/\\'): t='/\\ '+t
    return ' '.join(sorted(x.strip() for x in t.split('/\\ ') if x.strip()))
if __name__=='__main__':
    modes=sys.argv[1].split(','); rows=[]
    for a in sys.argv[2:]:
        p=a.split(':'); rows.append((p[0],p[1] if len(p)>1 and p[1] else None,p[2].split() if len(p)>2 else []))
    with F.ThreadPoolExecutor(4) as ex:
        fs={(i,m):ex.submit(run,m,*r) for i,r in enumerate(rows) for m in modes}
        bad=0
        for i,r in enumerate(rows):
            res={m:fs[i,m].result() for m in modes}; ref=res[modes[0]]
            print('##',r[0].replace(ROOT+'/',''),r[1] or '',*r[2])
            for m in modes:
                x=res[m]; k=lambda y:(y.get('exit'),y.get('gen'),y.get('dis'))
                ok=x.get('exit')==ref.get('exit') and all(ref.get(q) in('-',x.get(q)) or x.get(q)==ref.get(q) or (q=='depth' and ref.get(q)=='-') for q in('gen','dis','depth')) and (not ref.get('trace') or x.get('trace')==ref.get('trace') or modes[0]!='tlc')
                bad+=not ok
                print('  ',f"{m:8}",'ok ' if ok else 'BAD',x.get('exit'),f"{x.get('gen')}/{x.get('dis')}/{x.get('depth')}",f"tr{len(x.get('trace') or [])}",'' if ok and not os.environ.get('V') else x.get('what',''),x.get('prints') if os.environ.get('V') else '')
        print('bad',bad)
```

## Appendix B: probe and inline specs

Every probe has this frame, with the modules and the invariant from the table. `SetToSeq` also defines `x0(T) == CHOOSE e \in T : TRUE`.

```tla
EXTENDS Integers, Sequences, FiniteSets
VARIABLES x, s, S
Init == x = 0 /\ s = <<>> /\ S = {}
Next == x < 3 /\ x' = x + 1 /\ \E k \in 1..2 : s' = Append(s, k) /\ S' = S \cup {k + x}
Con == x <= 2
```

Its configuration is `INIT Init`, `NEXT Next`, `CONSTRAINT Con`, `INVARIANT Inv`, `CHECK_DEADLOCK FALSE`.

The inline rows were copied out of `tests/check.rs`. `Effects` has `INIT Init`, `NEXT Next`, `INVARIANT Inv`:

```tla
---- MODULE Effects ----
EXTENDS Naturals, TLC, Json
VARIABLE x
ASSUME PrintT(<<"mode", TLCGet("config").mode>>)
ASSUME JsonSerialize("out.json", <<1, 2>>)
ASSUME JsonDeserialize("out.json") = <<1, 2>>
Init == x = 0
Next == x' = (x + 1) % 4
Inv == x < 3 \/ JsonSerialize("late.json", <<x>>)
====
```

`CcOk` has `INVARIANT Split Const` and `CHECK_DEADLOCK FALSE`, and `CcBad` has `INVARIANT Apart`:

```tla
---- MODULE Cc ----
EXTENDS Naturals, FiniteSets, UndirectedGraphs
Nodes == 1..4
Edges == {{a, b} : a \in Nodes, b \in Nodes} \ {{n} : n \in Nodes}
Fixed == [node |-> Nodes, edge |-> {{1, 2}, {3}}]
VARIABLES es, cc
Init == es = {} /\ cc = ConnectedComponents([node |-> Nodes, edge |-> {}])
Next == \E e \in Edges \ es :
          /\ es' = es \cup {e}
          /\ cc' = ConnectedComponents([node |-> Nodes, edge |-> es'])
Split == Cardinality(cc) >= 2 \/ Cardinality(es) >= 3
Apart == ~IsStronglyConnected([node |-> Nodes, edge |-> es])
Const == ConnectedComponents(Fixed) = {{1, 2}, {3}, {4}}
====
```

## Appendix C: TLC build

`S` is a scratch directory with a `dl` folder.

```sh
set -e
cd $S/dl
curl -fsSL --retry 3 -o ant.tar.gz https://archive.apache.org/dist/ant/binaries/apache-ant-1.10.15-bin.tar.gz
echo "d78427aff207592c024ff1552dc04f7b57065a195c42d398fcffe7a0145e8d00cd46786f5aa52e77ab0fdf81334f065eb8011eecd2b48f7228e97ff4cb20d16c  ant.tar.gz" | sha512sum -c -
tar xzf ant.tar.gz
git init -q tlaplus; git -C tlaplus fetch -q --depth 1 https://github.com/tlaplus/tlaplus.git faafd1753ce53f89ea378419a697cfd2c905f3b7
git -C tlaplus checkout -q FETCH_HEAD
t=$PWD/tlaplus/tlatools/org.lamport.tlatools
R=faafd1753ce53f89ea378419a697cfd2c905f3b7
./apache-ant-1.10.15/bin/ant -q -f $t/customBuild.xml -Dgit.revision=$R -Dgit.shortRevision=${R:0:7} compile compile-test dist
cp $t/dist/tla2tools.jar /home/user/warpspec/tools/
```
