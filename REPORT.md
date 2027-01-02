READY: f1600293b5e3ced0324d710c674132f11a7b9945
Mode:       1 "permissionMode":"auto"

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`), third session

## Ready to merge

`cloud/graph-recording-c` at the commit above. It starts at `a9efd688a`, the tip of
`cloud/graph-recording-b`, which has nothing newer.

An independent review found three defects in the commit published here before (`0d85df0`), all with
`--coverage`, and this one fixes them. **Do not merge an earlier commit.**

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

**Checks that ran**

| check | result |
| --- | --- |
| `cargo fmt --all -- --check` | passes |
| `cargo clippy --workspace --all-targets -- -D warnings`, and for `xtask` | pass |
| `cargo xtask check-arch`, `check-internal-ids` | pass |
| `warpspec-interp --lib` | 147 passed |
| `tests/coverage.rs` (new) | 7 pass: 100 TLC answers on three engine choices, and the repeated print |
| `dot_alias` 5, `finalize_fixtures` 8, `gpu_report` 14, `parity_modes_and_determinism` 8, `everystate_cli_parity` 9, `schema` 26 | pass (run one commit before the last interpreter change) |
| `cli_surface` | 43 passed; 3 failed on old expectations, corrected and passing alone |
| `claim_decode_and_view_replay` | 16 passed; 1 failed, showed a real gap, fixed and passing alone |
| `tier0` | 40 passed; 1 depends on the size of an unoptimized binary, failed on my optimized build and passes on the normal one |
| `check`, the graph and coverage tests | 9 pass, the rustc runner included |
| `tool_frames` | 71 passed; 1 failed because the check it expected to be refused is now answered; it now uses one that is still refused, and passes alone |
| `tlc` | 125 passed; 1 failed on the old count of a parameterized action; corrected to TLC's `5:16`, now compared in full with TLC, and passes alone |

**Still missing**

- These suites ran before the fixes above, except `coverage.rs`. They, clippy and `check-arch` run again next.
- The rest of `tests/check.rs`.
- The integration tests of `abi`, `host`, `interp`, `tlc-value`, `trace`, `value` and `gen`, and the
  filtered `soundness_audit` modules.
- TLC's answer for the 405 configurations whose coverage or list changed in the sweep.
- Speed and memory of the final code. Not measured: what the extra walk of a filtered Init
  and the fuller log cost under `--coverage`.

**Sweep against `7e32ce302`**: all 909 regression configurations, plain, with `--coverage --dump-states` and
with `--dump-dot`, on `auto` and forced `jit` (before the fixes above).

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
