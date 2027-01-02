READY: 9eae50d92cfc941678295feb78b106666dedbcc4
Mode:       1 "permissionMode":"auto"

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`), third session

## Ready to merge

`cloud/graph-recording-c` at the commit above. It starts at `a9efd688a`, the tip of
`cloud/graph-recording-b`, which has nothing newer.

The session stopped here on the coordinator's request, with parts of the brief open: see "Left open".

**New since `f160029`** (one commit, `9eae50d`): after an evaluation error TLC takes every step of the
failing state again. It writes those steps, and any state only that replay reaches, to its dump.

- `--dump-states` left those states out while the totals counted them (`ExceptMixedKey` listed 3 of 4 distinct
  states), and `--dump-dot` left out the repeated edges. Both now equal TLC's. v0.4.0 and the base had the same gap.
- Where TLC's liveness step raises (`InternEnabledUnassignedPlain`, `LiveBoxOrderConst`, `LiveFairWalk` and others), the coverage
  was short by one more generation of that state's successors. It now equals TLC's.

An independent review found three defects in an earlier commit (`0d85df0`), all with `--coverage`.
`f160029` fixed them. **Do not merge a commit before it.** The review did not cover `9eae50d`.

- A failing check whose Init, Next or VIEW reads a register (`TLCGet(1)`), or whose Next prints while the
  VIEW raises, stopped without an answer.
- A failing check whose successor has no fingerprint (`x' = {1, "a"}`) stopped without an answer instead of exiting 75.
- Counting was quadratic in the interpreter under SYMMETRY with a liveness property: 40,000 states took 43 s,
  now 5.9 s, against 5.7 s without `--coverage`.

Fixing them closed one more difference, also without `--coverage`: where a VIEW raises on a successor, TLC builds
that successor once more, so its action's `PrintT` prints again. WarpSpec now prints it too.

**What it closes**

- `--coverage` and `--dump-states` were wrong under temporal properties, after any failure and, in the Init row,
  without liveness too. They now give TLC's rows and TLC's list in the interpreter, the JIT
  and `auto`. The rustc runner reads the same log and gave TLC's rows on the one spec tried.
- The three differences of form are stated in `docs/tlc-compatibility.md`, "State dumps and
  coverage", with the remaining differences in coverage.
- Two tests of the earlier sessions were wrong and now say what TLC does: a small `SUBSET {x}` is
  listed by its members, and `--dump-dot` under an ALIAS is answered.

**Where a merge can conflict**

- `src/dispatch/attempt.rs`: four lines that raise `storage.graph` to `GraphDetail::Edges` where a run
  has both `--coverage` and a temporal property with a tableau. The graph storage branch should
  keep this rule: `ReadyRun::counts_revisits()` decides it.
- `crates/interp/src/check/{recovery,witness}`, `diag.rs`: the counting itself.
- `CHANGELOG.md`, `docs/{cli,architecture,tlc-compatibility}.md`.

**Checks on the final commit `9eae50d`**

| check | result |
| --- | --- |
| `cargo fmt --all -- --check` | passes |
| `cargo clippy --workspace --all-targets -- -D warnings` | passes |
| `cargo xtask check-arch`, `check-internal-ids` | pass |
| `warpspec-interp --lib` | 147 passed |
| `coverage` | 8 passed: 119 TLC answers on three engine choices, 17 of them with TLC's graph edges |
| `claim_decode_and_view_replay` | 17 passed, the comparisons with a live TLC included |
| `dot_alias` | 5 passed |
| `check`, filter `dump coverage graph` | 10 passed; `dump_dot_and_coverage_match_tlc` failed on an old edge count, corrected to TLC's 2 and passing on its own. The rustc runner is included |
| 199 regression configurations that end in an error, with `--dump-dot` on `--cpu`, forced `jit` and the interpreter | the exit code is the same as at `f160029` in each |

Three tests used to remove the repeated steps from TLC's file before comparing. They now compare the whole file.

**Checks on earlier commits only**

| check | result |
| --- | --- |
| `finalize_fixtures` 8, `gpu_report` 14, `parity_modes_and_determinism` 8, `everystate_cli_parity` 9, `schema` 26 | passed before `f160029` |
| `cli_surface` | 43 passed; 3 failed on old expectations, corrected and passing alone |
| `tier0` | 40 passed; 1 depends on the size of an unoptimized binary: failed on my optimized build, passes on the normal one |
| `tool_frames` | 71 passed; 1 expected a refusal that is now an answer; it uses one still refused and passes alone |
| `tlc` | 125 passed; 1 failed on an old count, corrected to TLC's `5:16` and passing alone |
| clippy for `xtask` (not changed since) | passes |

## Left open

**Checks that did not run**

- The rest of `tests/check.rs`, `cross_product`, and every root suite not named above.
- The integration tests of `interp`, and the `--lib` and integration tests of `abi`, `host`, `tlc-value`, `trace`, `value` and `gen`.
- All filtered `soundness_audit` modules. My changes reach `action_split`, `after_run`, `first_stop`,
  `generator_record`, `hostile_text`, `interacting_failures`, `liveness_after_stop`, `multiplicity`, `overrides`,
  `possible_dump`, `replay_raise`, `startup_effects`, `stop_totals`, `successor_order`, `symmetry_liveness`,
  `trace_rebuild` and `view_liveness`.
- The sweep below ran on `34cd8f6`, before `f160029` and `9eae50d`, and was not repeated.
- Speed and peak memory of the final code against v0.4.0 (goal: within 1.5 times on forced `jit`, no slower on
  `auto`). Not measured either: the extra walk of a filtered Init and the fuller log under `--coverage`.

**Rows that still differ from TLC**

Exit code and `distinct:generated`, with `--cpu --coverage` and TLC's `-fp 0`. TLC's own row for a
constraint (`Constr`, `ActConstr`) is a documented difference.

| configuration | TLC | v0.4.0 | WarpSpec now |
| --- | --- | --- | --- |
| `SymLiveLive` | exit 0; Init 2:2, Go 5:10, Done 2:6, Pass 1:7 | exit 0; Init 1:2, Go 5:6, Done 2:3, Pass 1:6 | exit 0; Init 2:2, Go 5:9, Done 2:5, Pass 1:7 |
| `SymEdges` | exit 0; Init 2:2, Up 1:1, Down 0:2 | exit 13; Init 1:2, Up 1:1, Down 0:2 | exit 13; Init 4:4, Up 1:4, Down 0:6 |
| `SymFairExit` | exit 13; Init 4:4, EnterL 1:2, EnterR 1:2, Toggle 0:4, Exit 1:2 | exit 0; Init 1:2, EnterL 1:1, EnterR 1:1, Toggle 0:2, Exit 1:2 | exit 0; Init 2:2, EnterL 1:1, EnterR 1:1, Toggle 0:2, Exit 1:2 |
| `SymLiveFail` | exit 13; Init 4:4, Go 5:8, Done 2:5, Pass 1:7 | exit 13; Init 1:2, Go 5:6, Done 2:3, Pass 1:6 | exit 13; Init 4:4, Go 5:8, Done 2:5, Pass 1:9 |
| `SymMutexSFServed` | exit 13; Init 2:2, Want 15:28, Take 3:19, Leave 2:10 | exit 13; Init 1:1, Want 15:27, Take 3:18, Leave 2:9 | exit 13; Init 2:2, Want 15:29, Take 3:20, Leave 2:11 |
| `SymMutexSFStarve` | exit 13; Init 2:2, Want 15:40, Take 3:22, Leave 2:10 | exit 0; Init 1:1, Want 15:27, Take 3:18, Leave 2:9 | exit 0; Init 1:1, Want 15:63, Take 3:31, Leave 2:13 |
| `SymMutexWFStarve` | exit 13; Init 2:2, Want 15:45, Take 3:27, Leave 2:12 | exit 13; Init 1:1, Want 15:27, Take 3:18, Leave 2:9 | exit 13; Init 2:2, Want 15:67, Take 3:40, Leave 2:16 |
| `SymReplay` | exit 13; Init 4:4, Enter 1:2, Hold 1:4, Change 0:2 | exit 13; Init 1:2, Enter 1:1, Hold 1:2, Change 0:2 | exit 13; Init 4:4, Enter 1:2, Hold 1:4, Change 0:4 |
| `SymTableau` | exit 13; Init 4:4, Enter 1:4, Flip 0:2 | exit 13; Init 1:2, Enter 1:2, Flip 0:1 | exit 13; Init 4:4, Enter 1:4, Flip 0:1 |
| `SymTwist` | exit 13; Init 4:4, Enter 1:2, Cross 1:2, Flip 0:2 | exit 13; Init 1:2, Enter 1:1, Cross 1:1, Flip 0:1 | exit 13; Init 4:4, Enter 1:2, Cross 1:3, Flip 0:3 |
| `ViewLiveFail` | exit 13; Init 2:2, Next 1:4 | exit 13; Init 1:1, Next 1:2 | exit 13; Init 2:2, Next 1:6 |
| `ViewPrunedInit` | exit 13; Init 4:4, A 1:2, C 0:2, Constr 3:4 | exit 1; Init 1:2, A 1:1, C 0:1 | exit 13; Init 4:4, A 1:3, C 0:3 |
| `ViewPrunedInitAct` | exit 13; Init 4:4, A 1:2, C 0:2, ActConstr 2:2 | exit 13; Init 1:2, A 1:1, C 0:1 | exit 13; Init 4:4, A 1:3, C 0:3 |
| `ViewSiblingReplay8` | exit 1;  | exit 1; Init 1:1, Good 1:1, A 1:1, B 1:1, C 1:1, AtoAltB 0:1, BtoAltC 0:1, CtoAltA 0:1, Hold 0:1 | exit 13; Init 2:2, Good 1:2, A 1:1, B 1:1, C 1:1, AtoAltB 0:1, BtoAltC 0:1, CtoAltA 0:1, Hold 0:1 |
| `LiveIdle` | exit 13; Init 2:2, Up 1:2, Down 0:2 | exit 13; Init 1:1, Up 1:1, Down 0:1 | exit 13; Init 2:2, Up 1:1, Down 0:1 |
| `LoopMembersUnfair` | exit 13; Init 2:2, Send 2100:2400, Recv 6:2100 | exit 13; Init 1:1, Send 2100:2100, Recv 6:2100 | exit 13; Init 2:2, Send 2100:2400, Recv 6:2100 |
| `SnapshotFoldUnfair` | exit 13; Init 2:2, Record 170:282, Receive 555:1044, Next 134:446 | exit 13; Init 1:1, Record 170:280, Receive 555:1042, Next 134:440 | exit 13; Init 2:2, Record 170:282, Receive 555:1044, Next 134:442 |
| `MapClashTupleKeys` | exit 75; Init 6:6, Next 0:0 | exit 75; Init 4:4, Next 0:0 | exit 75; Init 4:4, Next 0:0 |
| `MapNestedClashClash` | exit 75; Init 5:5, Next 0:0 | exit 75; Init 4:4, Next 0:0 | exit 75; Init 2:2, Next 0:0 |

- `SymLiveLive`: a check that passes, so no counterexample explains it. TLC gives the same rows under eight `-fp` values. I did not find the cause.
- `MapClashTupleKeys`, `MapNestedClashClash`: an error in Init. TLC also reports 4 generated states in both; WarpSpec reports 2 and 1,
  in a plain check too, and so did the base. TLC's second pass over Init goes past the error there. `docs/tlc-compatibility.md` says
  WarpSpec refuses where it cannot tell, but it answers here.
- `SymEdges`, `SymFairExit`, `SymMutexSFStarve`: another verdict than TLC, the same as v0.4.0's. WarpSpec takes it from the full
  graph, as `AGENTS.md` asks. `SymMutexSFStarve` passes with far higher counts than TLC's; I did not check whether they are right.
- The other `Sym` and `View` rows with exit 13 on both sides show another trace than TLC. I did not check by
  hand that the trace explains every count. v0.4.0 refused `ViewPrunedInit`.
- `ViewSiblingReplay8`: TLC crashes recovering the trace (exit 1, no coverage).
- `LiveIdle`, `LoopMembersUnfair`, `SnapshotFoldUnfair`: another counterexample than TLC.
- Violations in Init (`LiveInitOrderPruned`, `LivePrunedOrder`, `PrunedStartInv`, `PrunedStartProp`): TLC prints no coverage. WarpSpec prints the
  row of Init, as v0.4.0 does. `SpillAllPruned` has no TLC rows either.

These are what is left of the 405 configurations whose coverage or list changed against the base. 350 equaled TLC on `f160029`.
`9eae50d` fixes 25 more where the liveness step raises and the short lists (`ExceptMixedKey`, `SeqElemKindError`,
`ExceptOnlyBadReplacement`, `WideEnum`, `VarPackedTupleStop`, `VarRuntimeTupleRight`; I did not run
`VarPackedTupleLeftStop` and `VarRuntimeTupleEqRight` again). A few more differ only in form, such as a set a forced
`jit` lists by member or the order of printed lines. I did not run the full list again on `9eae50d`.

**Sweep against `7e32ce302`**: all 909 regression configurations, plain, with `--coverage --dump-states` and
with `--dump-dot`, on `auto` and forced `jit`, with commit `34cd8f6`.

- No answer became a stop. Without graph options nothing differs but one message, which now has TLC's
  wording. (`tier0`'s outcome also varies between two runs of one binary, as it races with the compiler.)
- 36 runs with graph options that the base stopped are now answered, 16 of them with `--coverage`: `SYMMETRY`
  with liveness on forced `jit`, and `--dump-dot` under an ALIAS.
- The DOT files of `LcpSeq`, `SelArm`, `InternLiveConstraint`, `LevelLive`, `SparseConstraint`, `StageMemo`,
  `RuntimeLevel` and `RuntimeLevelBoundCon` lose one `rank` line. They now have as many as TLC's; the base
  and v0.4.0 had one too many.

**`results/release-inventory.json`** needs its `audits` refreshed on macOS and Linux
(`cargo xtask release-evidence . --inventory`): an earlier commit of this work renamed the audit test
`listed_history_flags_refuse_compiled_symmetry_liveness_cleanly` to
`graph_options_keep_the_answer_of_symmetry_liveness`. No test was added to or removed from the audit
or `cross_product`. I did not edit the file.

## Compared with TLC (exit, totals, every row, state list)

| probe set | cases | equal to TLC | the rest |
| --- | --- | --- | --- |
| Revisits, errors, traces (`CoverAgain`) | 20 | 19 | `cycle`: another lasso |
| Passing tableau checks, half with SYMMETRY or VIEW, half with a CONSTRAINT | 24 | 24 | |
| Init forms, SYMMETRY, VIEW, CONSTRAINT | 22 | 22 | |
| A check that raises on a successor (`CoverRaise`) | 21 | 21 | forced `jit` refuses 2, as the base |
| Violations under SYMMETRY and VIEW | 10 | 2 | 5 other lassos, 3 refusals the base has too |
| 400 random specs, interpreter | 400 | 379 | 11 violations in Init, 5 other lassos, 5 refusals the base has too |
| the same, forced `jit` | 400 | 367 | 14 with an Init violation or another lasso, 19 refusals |
| the same, `auto` | 400 | 380 | 16 as in the interpreter, 4 refusals |

Two seeds, half of the specs with SYMMETRY, VIEW, CONSTRAINT or a temporal property. They ran before
the fix for raising checks, which changes only the rows after an evaluation error. The random specs also match in their traces, and
on the second seed in depth for the interpreter.

TLC prints no coverage when an initial state violates an invariant; WarpSpec prints an Init row, as v0.4.0
did. A lasso's count follows the printed lasso, and TLC's own choice changes between runs: one
configuration gave `Add` 21:44 and then 21:42 with the same `-fp 0`. So a temporal counterexample
has no single right number. WarpSpec counts for the lasso it prints.

The earlier report called the coverage of the violation spec `Jugs` the same as TLC's. It was not: v0.4.0 and the
earlier head gave `FillSmall` 2:12 where TLC gives 2:24. It is now 2:24.

## Decisions

- Init's JSON fields keep their names and hold TLC's numbers, as `docs/cli.md` explains.
- A raised or missing VIEW match while only counting goes on from the state TLC would take. It does not stop a
  check that has an answer.
- Under SYMMETRY the counts come from the reduced graph, as in TLC, and the lasso from the full one.
- TLC's constraint rows and its rows per unnamed disjunct stay unprinted, as in v0.4.0.

## TLC's coverage rule (one worker)

It is a fixed rule, not timing: `-fp 0` and `-fp 7` give the same numbers on six LiveCounter
configurations. The numbers are read from TLC's source and confirmed by runs. Every call of
`Tool.getNextStates(action, state)` adds that action's successors to its generated count, and
TLC calls it outside the search too:

- **Liveness graph.** A new pair of an expanded state and a tableau node runs Next on that state
  again (`LiveCheck.TableauLiveChecker.addNextState`). Successors a constraint prunes count too.
- **Counterexamples.** A safety failure is rebuilt twice (the printed trace, then
  `Worker.doPostCondition`), a lasso once with its closing step. Each rebuild runs Init again and,
  for each step, every action up to the matching one.
- **Errors.** An evaluation error is replayed with the call-stack tool, which also counts the
  states it finds as distinct.

With temporal properties, `-dump` also writes each expanded state again after its successors.

`distinct:generated`, and the `x` values in the `-dump` list. WarpSpec before this change gives
the same wrong numbers in the interpreter, the JIT and `auto`, and so does v0.4.0:

| configuration | TLC Init, Inc, Reset | WarpSpec and v0.4.0 | TLC's list |
| --- | --- | --- | --- |
| LiveCounter | 1:1, 3:4, 0:1 | 1:1, 3:3, 0:1 | 0 1 0 2 1 3 2 3 |
| LiveCounterUnfair | 2:2, 3:5, 0:1 | 1:1, 3:3, 0:1 | same |
| LiveCounterUnfairInf | 2:2, 3:6, 0:1 | 1:1, 3:3, 0:1 | same |
| LiveCounterUnfairLeads | 2:2, 3:6, 0:1 | 1:1, 3:3, 0:1 | same |
| LiveCounterStaysLow | 2:2, 3:6, 0:2 | 1:1, 3:3, 0:1 | same |
| LiveCounterAction | 3:3, 3:9, 0:3 | 1:1, 3:3, 0:1 | 0 1 2 3 |

WarpSpec's list is `0 1 2 3` on all of them.

## Found on the way

**Losses against v0.4.0 that the base `7e32ce302` already has**, without any graph option. I have
not changed them; the project owner decides:

- An invariant violation with a liveness PROPERTY under SYMMETRY stops with "the liveness step
  after a stop under SYMMETRY needs the reduced graph". v0.4.0 reports the violation.
- The same under a VIEW stops with "an earlier successor that fingerprints alike".
- A temporal violation under a VIEW stops on a forced `jit`. The interpreter answers.

- A set variable that only ever holds `{}`, used as `\E p \in P : p \in s /\ s' = s \ {p}`, stops on a
  forced `jit` with "a value held as Atom(Model) used as Bool". v0.4.0's `jit` and today's `auto`
  answer it. It is the most common refusal in the random specs (15 of 400).
- A liveness PROPERTY under a VIEW (random spec R1x77) stops with "merged states could not be shown to
  agree on temporal predicates". v0.4.0 passed it, as TLC does.
- A successor that leaves a variable unassigned stops a forced `jit` ("missing unassigned successor
  evidence"). `auto` answers.
- A forced `jit` also stops where Init, Next or the VIEW reads a register. v0.4.0's `jit` answered with exit 12 or 13, as TLC. `auto` answers.
- A forced `jit` also stops on a successor with no fingerprint (`x' = Nat`, `x' = {1, "a"}`). v0.4.0's `jit`
  answered with exit 75, as TLC. `auto` answers.
