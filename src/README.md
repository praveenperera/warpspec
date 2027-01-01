# The `warpspec` check

This is the command line: it reads a request, picks the engines that may answer it,
and publishes one report. The interpreter, the compiler and the runners live in
`crates/`. Here, `src/dispatch.rs` decides who answers, `src/report.rs` decides what
is published, and `src/cache.rs` holds compiled code between checks.

## Entry points

| Need | Where |
| --- | --- |
| A check from its request to its exit code | `check_with_output` in `src/dispatch.rs` |
| What the options allow, before anything runs | `preflight` in `src/dispatch/plan.rs` |
| One compiled attempt: cache, compile, run, bind | `execute` in `src/dispatch/attempt.rs` |
| `--simulate` and `--generate` | `check` in `src/dispatch/simulate.rs` |
| `--build-only` | `run` in `src/dispatch/build.rs` |
| A warm run that skips startup | `try_run` in `src/dispatch/warm.rs` |
| The interpreter's effect-free probe | `Race` in `src/tier0.rs` |
| Whether a GPU may answer | `src/device/eligibility.rs` |
| What a GPU run proved | `settle` in `src/device/result.rs` |
| The report, in text, JSON or TLC's stream | `Output::show` in `src/report.rs` |

## Who owns each rule

| Rule | Owner |
| --- | --- |
| Whether another engine may answer | `Policy` in `src/dispatch/policy.rs` |
| Why a runner's stop ends or hands over the check | `claim_decline` in `src/dispatch/policy.rs` |
| Who holds the check's one effect gate | `CheckEffects` in `src/dispatch/effects.rs` |
| Whether the probe's answer stands | `Race::settle` in `src/tier0.rs` |
| How a claim left the encoding, and its path | `src/dispatch/overflow.rs` |
| Which cold pass a later check may replay | `Candidate` in `src/dispatch/warm/keep.rs` |
| Where the trace walks of a run come from | `TraceWalks` in `src/dispatch.rs` |
| Which entry may be seen, published or removed | `src/cache/lease.rs` |
| What a stopped report may carry | `StopExtras` in `src/report/stop.rs` |
| Which fields a report has | `Kind` in `src/report/draft.rs` |
| Which counterexample a verdict has | `Counterexample` in `src/report/answer.rs` |

## One engine answers

`Policy::of` turns `--cpu-backend` into one of three cases, and nothing else reads
the option to choose an engine.

| Option | Policy | When the compiled attempt gives no answer |
| --- | --- | --- |
| `auto` | `PreferJit` | The probe answers if it proved complete, else the interpreter runs |
| `jit`, `rustc` | `Require` | `Fallback::into_forced` stops the check |
| `interp` | none | No compiled attempt is made |

`--gpu` and `--build-only` never reach the interpreter either. Each hand-over holds a
`FallbackKind`, so the trap and its stage reach the report without reading a message.
A full table, a damaged runner and a compiler defect stop the check under every
policy, since the interpreter would hide them.

## The probe and the check

The probe runs the interpreter beside compilation with no effects. What it would print
or write is refused, and costs it its answer. `Race::settle` is the only way out of a
running probe:

| End | What follows |
| --- | --- |
| `Ended::Answered` | The check publishes the probe's answer |
| `Ended::Disputed` | The check stops: TLC may raise an error the compiled model cannot show |
| `Left::GivenUp` | The check answers on its own |
| `Left::HadEffects` | The check answers on its own, and makes the effects itself |
| `Left::SourcesChanged` | The probe read other files, so the check answers on its own |
| `Left::OutOfReach` | The probe fell short, so the compiled model answers |

`Left::after_deadline` says who answers when compilation also ran out of time.

An answer is adopted through `CheckEffects::adopt`, which refuses it once the check's
own machine has made an effect. A probe that was cancelled has no answer to adopt.

## Cached code

Cold and warm runs share `Source` in `src/dispatch.rs`, so both take the same path
through `prepare` and `run`. The cache gives each step a type that the next one needs:

1. `SharedLayout` keeps every entry in place while it is looked at.
2. `PublishPermit` is consumed by publishing one staged entry. An entry is staged
   under a private name and renamed, so no reader sees part of one. A failed compile
   drops the permit and publishes nothing.
3. `ArtifactLease` keeps a `rustc` runner in place while its process runs. Only
   `HeldRunner` in `src/cache/runner.rs` holds one, beside the runner it protects.

A JIT image is read whole into memory, so it needs no lease. A damaged image, or one
of another build, counts as a miss.

`Candidate::of` reads the run before its claim is spent, and `Candidate::keep` reads
the finished report. `plain_pass` names every field of that report, so a new one does
not compile until someone says whether a warm run could repeat it.

## What a stop may say

A stopped report has no part of an answer. `close_stop` in `src/report/draft.rs` is
the only way to make one. It takes a `StopTranscript`, which holds startup's prints
and one `StopExtras`:

| `StopExtras` | What it adds |
| --- | --- |
| `None` | Nothing |
| `FullTable` | The prints the search made before its table filled |
| `Checks` | The `postcondition` that stopped the check |
| `Overflow` | The path, the prints and the invariant's `compiled_bfs` |

`docs/schema/check-v1.json` states the same rule as `stopped_report`, so a report that
breaks it fails validation. Held writes commit after the finalizers and the trace are
ready, and before the first line of the answer. A failed write is a stop.

## Siblings to check with a change

| Change | Also check |
| --- | --- |
| A fallback reason or trap | `into_forced` and `claim_decline`, `FallbackKind` in `src/report/fallback.rs`, the enums in `docs/schema/check-v1.json` |
| A field of a report | `envelope` in `src/report/draft.rs`, `stopped_report` in the schema, the text and TLC renderers in `src/report/render.rs` |
| A `Verdict` or `ContinueFailure` variant | `src/report/answer.rs`, `src/report/continued.rs`, `src/report/transcript.rs`, all three renderers |
| What makes a run pure | `Candidate::of`, `plain_pass`, and the probe's refusals in `src/tier0.rs` |
| A runner's stop on the CPU | `src/device/result.rs` and `src/device/sim.rs` for the GPU |
| An exhaustive search | `src/dispatch/simulate.rs`, which makes the same choices for walks |

## Tests

| Behavior | Test |
| --- | --- |
| A required engine never falls back | `tests/forced_backends.rs`, `src/dispatch/tests.rs` |
| Each side of the race wins | `tests/cold_selection.rs`, the tests in `src/tier0.rs` |
| One owner of effects | `tests/effect_grants.rs`, `tests/tier0_io.rs`, `tests/print_order.rs` |
| Which pass is replayed | `only_a_pass_without_effects_leaves_a_warm_startup_entry` in `tests/check.rs`, `tests/warm_traced_cache.rs` |
| Publication, leases and eviction | `src/cache/lease.rs`, `src/cache/runner.rs`, `tests/cache_eviction.rs` |
| Stopped reports | `tests/schema.rs` |
| Traps and their stages | `tests/trap_reasons.rs`, `tests/device_result.rs` |
| The claim between a runner and the check | `tests/runner_wire.rs` |
