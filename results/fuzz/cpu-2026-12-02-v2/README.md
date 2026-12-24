# FuzzTLA campaign cpu-2026-12-02-v2

This campaign reruns the first differential campaign (cpu-2026-12-02, whose archive has been removed) with the current adapter and report. It uses the same seed and size on the CPU. The changes:

- Encoding stops never count as agreement.
- An initial value outside the encoding is an encoding stop, not a refusal.
- Agreement records what it rests on.
- No FALSE invariant TLC rejects is settled without a TLC verdict.

See [docs/fuzzing.md](../../../docs/fuzzing.md) for how the campaign runs and how entries are classified.

## Setup

- **FuzzTLA:** `5d81e3edd4fe0085f2c4db34809f1b73ae91d77c`, `--how=pbt`.
- **TLC:** the tla2tools snapshot FuzzTLA copied into the corpus, `2026.12.01.201816 (rev: faafd17)`. The rechecks ran the same jar.
- **Run:** seed 20261202, 4,000 entries, generation size 500. Labels are excluded from generation (F2).
- **Checkers:** TLC, Apalache and warpspec (the generic checker). warpspec ran through `cargo xtask fuzz adapter`: `warpspec check --cpu --threads 1`, a 240 s limit and 3 workers.
- **warpspec build:** a release build of commit `2d08452`, which is master `8d28b08` plus `xtask/` and docs only. `fuzz init` pinned the build in `cpu-2026-12-02-v2-bin/`, and the rechecks used the same binary.
- **Duration:** 2 h 13 min wall-clock in two runs:
  - 3:20 to 3:51 PM CT with `--max-cpus 10`;
  - 3:59 to 5:40 PM CT with `--max-cpus 6 --continue`.

  The first run stopped after about 750 checked entries. Other jobs had the machine's load average above 120, and a TLC worker JVM missed FuzzTLA's 30 s startup deadline, which aborts the whole workflow. The second run raised the parser, TLC and Apalache stage limits from 30 s to 120 s, since a stage's `timeout_sec` is also its worker's startup deadline. Because the corpus was continued, FuzzTLA marks it not reproducible.

### Report and recheck

The campaign's adapter (`2d08452`) wrote the archive. `fuzz report` and `fuzz recheck` were rerun with this branch's head. The rerun did the following:

- It read the adapter's older `refused unsupported: initial value … does not fit …` tags as encoding stops.
- It used the archive layout keyed by module and cfg.

The campaign's archive kept one cfg per module text, so a later check of the same module under another cfg could have replaced an earlier one. Before the report, it was moved to the new layout, one cfg per module with no recorded verdict. The module and cfg keys were later changed to digest the text exactly as checked, the module's `EXTENDS` line aside, and every archived check was moved to its new keys.

To confirm the extracted cfgs, every one of the 326 candidates was rerun through the adapter with the pinned build. Each reproduced the verdict the campaign recorded for it.

## Results

| | Entries |
|---|---:|
| Entries in the corpus (generated plus FuzzTLA's known-defect copies) | 4,477 |
| Checked by warpspec | 4,000 |
| `agree` | 1,777 |
| `refused/unsupported` | 1,849 |
| `encoding_unconfirmed` (TLC fails, and warpspec stops on its encoding before confirming it) | 37 |
| `disagree`, all candidates | 326 |
| `timeout` (240 s) | 0 |
| `tlc_inconclusive` (TLC crashed) | 11 |
| `fault` | 0 |
| `unchecked` (rejected by FuzzTLA's parser or matched a known-defect signature) | 477 |

**Candidates.** Of the 326, 97 are disagreements against a TLC verdict:

- 86 encoding stops (`encoding_stop`);
- 11 verdict mismatches (`verdict`).

The other 229 have no TLC verdict:

- 186 FALSE invariants and 40 FALSE properties that TLC rejects. `fuzz recheck` reruns these without the rejected lines.
- 3 TLC integer overflows.

The candidates resolve as follows:

| Outcome | Entries |
|---|---:|
| confirmed warpspec bugs (families below) | 113 |
| evaluation order (F4, both answers real) | 2 |
| agree once TLC's rejected FALSE invariant or property is removed | 197 |
| no answer on recheck: TLC errors and warpspec stops on its encoding (10), TLC crashed (1) | 11 |
| unverified (TLC's integers overflow, so there is no oracle) | 3 |

**What `agree` rests on.** The 1,777 agreements have three bases, as `agree_by_basis` in `summary.json` records:

| Basis | Entries | Meaning |
|---|---:|---|
| `states` | 606 | Both passed with the same number of distinct states |
| `failure_class` | 132 | Both failed in the same class, evaluation error or rejected spec, judged by their exit codes. The codes within a class may differ, such as TLC's 75 and warpspec's 76 |
| `category` | 1,039 | Both found a counterexample |

FuzzTLA keeps no exit code for a counterexample. So the 1,039 `category` agreements match the verdict, not the kind of violation: a safety violation (12) and a liveness violation (13) are not told apart there. The rechecks run TLC's command line and do compare codes, which is how F9 surfaced.

Refusals never count as agreement. TLC's verdicts on the 1,849 refusals:

| TLC verdict | Refusals |
|---|---:|
| failed (FuzzTLA's generator often produces modules that error) | 1,599 |
| passed | 88 |
| found a counterexample | 112 |
| crashed | 50 |

**Agreement rate.** These shares cover only the campaign's own comparisons, not the rechecks.

On the 1,788 entries where TLC and warpspec each gave a verdict, the agreements plus the 11 verdict mismatches:

- 1,777 agree (99.4%);
- 9 are confirmed bugs (F5, F7, F8; 0.5%);
- 2 are F4.

That base leaves out the 123 entries where TLC gave a verdict and warpspec stopped on its encoding instead of giving one: 86 encoding-stop bugs and 37 `encoding_unconfirmed`. Counting those as answers too gives 1,911 entries:

- 1,777 agree (93.0%);
- 95 are confirmed bugs (5.0%);
- 37 are `encoding_unconfirmed` (1.9%);
- 2 are F4.

The other 18 confirmed bugs surfaced only in the rechecks.

The output files:

- `summary.json`: the counts, the agreement bases, the verdict pairs and the commonest refusal messages.
- `entries.tsv`: one row per entry; for an agreement, the detail column names its basis.
- `bugs/<hash12>/`: each candidate's extracted module and cfg.
- `families.tsv`: maps each candidate to its family below or to its recheck outcome.
- `recheck.tsv`: the TLC and adapter results of the 226 rechecks, with the lines removed and TLC's version.

## Findings

All 113 confirmed bugs fall into the families below.

| Family | Entries | Severity | What happens | Regress candidate | TLC | warpspec |
|---|---:|---|---|---|---|---|
| F5: CHOOSE with no witness | 7 | Soundness: a missed error | `CHOOSE x \in S : P` where no element satisfies `P` evaluates to some value instead of failing. In an invariant this gives a pass. In an `\E` domain the action fires. In other entries the invented value produces a spurious violation | `FuzzChooseNone`, `FuzzChooseNoneNext` | 76, 75 | pass |
| F7: error in an empty `\E` domain | 2 | Soundness: a missed error | An evaluation error while computing an action's `\E` domain is lost when the domain comes out empty. Examples are `{e} \ {e}`, `{q \in S : FALSE}`, and a `CASE` with no true arm giving a set. A non-empty domain, or the same expression in an invariant, errors correctly | `FuzzEmptyDomainError` | 75 | pass |
| F8: error inside `ENABLED` | 1 | Soundness: a wrong verdict | An evaluation error inside `ENABLED e` in an invariant becomes a violation, and `~ENABLED e` also gives a violation. The same expression without `ENABLED` gives 76 | `FuzzEnabledError` | 75 | violation (12) |
| F1: invariant-tightened range | 71 | Wrong verdict, fail-closed | Integer ranges are tightened from invariant bounds (docs/architecture.md). A state that violates `Inv == x < 2` then falls outside the encoding. In 18 entries the violating state is a successor, and the check stops with `encoding_overflow`. In 53 entries (`F1-init`) it is an initial state, and generation stops with `initial value N does not fit Int { … }`. The first campaign filed those 53 as refusals | `FuzzInvRange`, `FuzzInvRangeInit` | 12 | error 75, stopped 1 |
| F3: value shape grows or shrinks after Init | 24 | Spurious stop, fail-closed | With no TypeOK, a variable's tuple length or function domain comes from Init alone. A tuple of another length, or a function with another domain, built by Next is then an `encoding_overflow`. Sixteen entries are tuples (`F3`), and eight are functions or records holding them (`F3-function`) | `FuzzTupleGrow`, `FuzzFnDomainGrow` | pass | error 75 |
| F9: property violation exit code | 8 | Low: the right violation, the wrong code | warpspec and TLC both report `Prop` violated, but with different exit codes. For a state-predicate property false in an initial state, TLC exits 13 ("Property Prop is violated by the initial state") and warpspec 12 (7 entries). For `[][]P`, TLC exits 12 and warpspec 13 (1 entry) | `FuzzPropInitExit`, `FuzzPropBoxBoxExit` | 13, 12 | 12, 13 |
| F4: evaluation order | 2 | Low: both answers are real | One reachable state errors, and another violates `Inv`. TLC reports the error it reaches first, and warpspec reports the violation | `FuzzEvalOrder` | 75 | violation (12) |
| F2: parameterized labels | (excluded) | Refusal | `lbl(q) :: e` fails to parse (``expected `)` ``). The campaign sets the generator to ignore labels | `FuzzParamLabel` | pass | stopped, generation |

F1, F3 and F9 never turn a violation or an error into a pass: warpspec still exits non-zero, and for F9 it names the same violated property. F5, F7 and F8 are the families that can report a pass or a violation that TLC does not.

**How the bugs were reproduced:**

- **F1-at-Init:** for the 53 entries, TLC's verdict is FuzzTLA's record, a counterexample found in the initial-state phase in every one. The cause was checked outside FuzzTLA with the pinned build: with the `INVARIANT` line removed, none of the 53 stops on an initial value.
- **Entries found in the rechecks:** 18 confirmed bugs (one F1, eight F3, one F5, eight F9) came from rechecks against the campaign's TLC.
- **Entries the first campaign also found:** these are the same modules it reproduced against TLC 2026.11.28 (rev 40a7882, `tools/tla2tools.jar -deadlock`).

**Regress candidates.** Each family has a minimal module and cfg in `regress-candidates/` whose TLC result is the expected one, 12 modules in all. All were run against TLC and the pinned warpspec build, and warpspec disagrees on every one. They are regress candidates, expected to fail until `gen/` is fixed, and are not in `specs/regress/`.

## Status on master `f0aa021`

These results are for the campaign build (master `8d28b08`). Master's #15 ("Report invariant bound violations, not overflow") has since widened invariant-tightened ranges, both past how far successors reach and to Init's values. Every regress candidate and every F1 entry was rerun against a release build of this branch rebased on master `f0aa021`:

- **F1 is fixed.** `FuzzInvRange` and `FuzzInvRangeInit` now report `Inv` violated (exit 12), as TLC does. So do all 18 F1 entries and 46 of the 53 F1-init entries.
- **7 F1-init entries are now refusals.** Generation now goes past the initial value and then stops on something unsupported:
  - five evaluation errors or `CHOOSE` with no witness;
  - one strong-fairness form;
  - one `[A]_v` property.

  The adapter would file these as refusals, never as agreement.
- **The other families are unchanged at `f0aa021`.** F3, F4, F5, F7, F8, F9 and F2 still disagree with TLC on their regress candidates.

## Status on master `4d44ffc`

Master's #19 ("Raise TLC's evaluation errors in TLC's order") has since addressed F5, F7 and F8. The regress candidates were rerun against a release build of this branch rebased on master `4d44ffc`. Only the regress candidates were rerun, not the campaign's entries, so this is unconfirmed for the rest of each family.

- **F5 and F7 now give TLC's code.** `FuzzChooseNone` exits 76, and `FuzzChooseNoneNext` and `FuzzEmptyDomainError` exit 75, as TLC does.
- **F8 now fails in the same class.** On `FuzzEnabledError`, warpspec exits 76 where TLC exits 75. Both are evaluation errors, so the report would count this as agreement on failure class.
- **F1 still matches TLC.**
- **F3, F4, F9 and F2 still disagree with TLC.** This covers `FuzzTupleGrow`, `FuzzFnDomainGrow`, `FuzzEvalOrder`, `FuzzPropInitExit`, `FuzzPropBoxBoxExit` and `FuzzParamLabel`.

## F9 since

warpspec now exits 13 for a PROPERTY that fails in an initial state or on a step, and checks `[][]P` as `[]P` with exit 12. So `FuzzPropInitExit` exits 13 and `FuzzPropBoxBoxExit` exits 12, as TLC does. Only the two regress candidates were rerun, with a debug build on the CPU, not the family's eight entries.

## Disagreements TLC gives no verdict on

A recheck counts as agreement on the same basis as the report: for two failures, the same failure class, not the same code. For example, 29152982931d agrees with TLC exiting 75 and warpspec 76.

- **`tlc_rejects_false_invariant`, 186 entries, rechecked:**
  - TLC exits 150 on an invariant that is constantly FALSE, and warpspec reports a counterexample.
  - Apalache's counterexample does not settle these. Each was rechecked with the `INVARIANT` line removed, and in 7 also the `PROPERTY` line TLC then rejected as FALSE.
  - 160 agree.
  - 15 are confirmed bugs:
    - eight F9;
    - six F3;
    - one F5, 863bb4535ff3, where TLC fails a `CHOOSE` with no witness in the initial state and warpspec passes.
  - 11 have no answer:
    - 10 where TLC's evaluation fails and warpspec stops on its encoding; one of them, a92a92e65908, timed out at 240 s in an earlier recheck run;
    - 1 where TLC crashed, its command line exiting 255.
- **`tlc_rejects_false_property`, 40 entries, rechecked:**
  - TLC rejects a property that is constantly FALSE, so it gives no verdict on `Inv`. Each was rechecked with the `PROPERTY` line removed.
  - 37 agree.
  - The other 3 are confirmed bugs: 02ff8c16bad9 (F1), and 407cfdc28f0a and d03ce7926add (F3).
- **`tlc_integer_limit`, 3 entries, unverified:**
  - TLC's 32-bit integers overflow (its command line exits 255), and warpspec's wider integers carry on.
  - warpspec reports `Inv` violated on a3ec2580e885 and bb47cccfcd4a, and a pass on abccd8a1a953.
  - These are large generated modules with no oracle, and they were not checked by hand.

## Changes from the first campaign

The two corpora share 4,473 of their 4,477 entry hashes.

- **53 refusals became F1-init bugs:**
  - The first campaign filed `initial value N does not fit …` as an unsupported refusal, so these entries never reached the candidates.
  - TLC finds a counterexample in the initial state of every one.
  - This accounts for the drop in refusals from 1,903 to 1,849 and in refusals with a TLC counterexample from 166 to 112.
- **36 entries moved from `agree` to `encoding_unconfirmed`:**
  - TLC reports an evaluation error, and warpspec stops on its encoding first.
  - Both exit non-zero, but warpspec has not shown the same failure, so the entry is no longer agreement. This accounts for most of the drop in `agree` from 1,811 to 1,777.
  - In 26 of the 37 unconfirmed entries, Apalache passes.
- **FALSE invariants are rechecked, not settled:**
  - The first campaign set aside 186 entries where TLC rejected a FALSE invariant and warpspec reported a counterexample.
  - Rechecking them found 15 bugs, including the F9 exit-code family and one more F5 soundness entry.
- **No timeouts:** the first campaign's three 240 s timeouts finished this time. Two agree, and one is `encoding_unconfirmed`. Why they finished is not confirmed: the warpspec build and the machine load both differ.
- **4 entries differ:**
  - Four hashes in each corpus are missing from the other, even though the seed is the same. The cause is not investigated.
  - One of the first campaign's four was an F3 candidate (9aa8c1e25a16). The four that are new in this campaign all agree.

## Other observations

- **Refusals:** compile-time evaluation errors become refusals rather than verdicts. The commonest refusal messages are untyped variables whose Init fails to enumerate (358 `CHOOSE` with no witness and 348 evaluation errors). Next come 207 variables with no type source, 153 `CHOOSE` with no witness, and 130 `Init raises a check that may fail`. TLC reports most of these as errors (exit 75 to 77), so warpspec could give them a verdict instead of refusing.
- **Error-path exit codes:** TLC's command line exits 255 on a division by zero, while FuzzTLA records TLC's in-process code 75 (the adapter follows FuzzTLA). An invariant that errors in an initial state gives TLC 75 but warpspec 76. Both are the same failure class, so these agree on class, not code.
