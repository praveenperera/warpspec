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
| What they allow for the spec that loaded | `Plan::load` in `src/dispatch/plan.rs` |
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
| Whether the options leave the interpreter able to search | `MayInterpret` in `src/dispatch/plan.rs` |
| Whether the options admit a probe | `Plan::probes` in `src/dispatch/plan.rs` |
| Who answers after a compiled attempt | `Policy::decide` in `src/dispatch/policy.rs` |
| What a check does once the compiler declines | `Policy::after_decline` in `src/dispatch/policy.rs` |
| What compiled code may do to the world | `COMPILED_EFFECTS` in `src/dispatch.rs` |
| Whether the CPU takes over from the GPU | `Refusal::settle` in `src/device/eligibility.rs` |
| When compilation stops for the probe | `Contender` in `src/tier0.rs` |
| Why a runner's stop ends or hands over the check | `claim_decline` in `src/dispatch/policy.rs` |
| Who holds the check's one effect gate | `CheckEffects` in `src/dispatch/effects.rs` |
| Whether the probe's answer stands | `Race::settle` in `src/tier0.rs` |
| How a claim left the encoding, and its path | `src/dispatch/overflow.rs` |
| Which cold pass a later check may replay | `Candidate` in `src/dispatch/warm/keep.rs` |
| Where the trace walks of a run come from | `TraceWalks` in `src/dispatch.rs` |
| Which entry may be seen, published or removed | `src/cache/lease.rs` |
| What a stopped report may carry | `StopCause` in `src/report/stop.rs` |
| What a compiled search used | `SearchEvidence` in `src/report.rs`, held by its answer |
| Which fields a report has | `Kind` in `src/report/draft.rs` |
| Which counterexample a verdict has | `Counterexample` in `src/report/answer.rs` |

## One engine answers

`Plan::load` gives `MayInterpret`, or the `NeedsCompiled` option that bars the
interpreter. Only `plan.rs` can make a `MayInterpret`, and `interpret` takes one, so no
caller can start the interpreter on options it does not support. `Policy::of` joins that
with the CPU engine asked for, and `Policy::decide` says who answers next.

| Engine | Interpreter | Policy | When the compiled attempt gives no answer |
| --- | --- | --- | --- |
| `auto` | allowed | `PreferJit` | The probe answers if it proved complete, else the interpreter runs |
| `auto` | barred | `CompiledOnly` | The check stops. A decline also names the option that bars the interpreter |
| `jit`, `rustc` | either | `Require` | `Fallback::into_forced` stops the check |
| `interp` | either | none | No compiled attempt is made, and a barred interpreter stops the check |

A compiler that declines the spec leaves one more choice, `AfterDecline`. `FallBack`
gives the interpreter the search. `Stop` ends the check. `CheckInitialOnly` is for
checks that may not use the interpreter to search: it still checks the initial states
where the decline leaves their verdict open, such as an invariant that builds a set
past `--max-set-size`. A failure there is the answer. The report leaves `cpu_backend`
null, since no search ran, and a note says the interpreter checked the initial states.

`--gpu` and `--build-only` never reach the interpreter either. Each hand-over holds a
`FallbackKind`, so the trap and its stage reach the report without reading a message.
A full table, a damaged runner and a compiler defect stop the check under every
policy, since the interpreter would hide them.

## A compiled search proposes its effects

A compiled search never prints a line or sets a register of the check. `crates/host/src/rt.rs`
holds its lines and registers in the runner, and the runner's exit carries them sealed in
`ProposedEffects`. The check's own machine makes them once, through the one gate in
`src/dispatch/effects.rs`, when it accepts the exit. What happens to them depends only on how
the search ended:

| How the search ends | Its lines and registers |
| --- | --- |
| The machine accepts its claim | Made once, before any the finalizers make |
| It traps, or its claim is refused, and the interpreter takes over | Dropped. The interpreter makes its own |
| It starts again with a wider encoding | Dropped. The new search proposes its own |
| Tier 0 answers first | Dropped with the compiled search |
| It pauses at a checkpoint | Saved with the states, not shown. The run that recovers it proposes them |
| It is stopped or killed | Dropped |

A failure's path is explored again to name its states. That runs as a rehearsal, whose lines go
nowhere, and the interpreter then prints what TLC prints while it rebuilds a trace.

The workers of a search read the registers but cannot write one or print. A row that needs to
is walked again, alone and in TLC's order, by the thread that owns them (`search/ordered.rs`).
`search/pace.rs` decides how many rows to hand the workers next, so a spec that prints on
every row does not pay for both walks. The answer does not depend on it.

GPU models are compiled with `EffectGrant::Denied` and decline a spec that prints or uses a
register. So does a CPU model for an effect in the `VIEW`, an `ENABLED`, a temporal check or a
`PROPERTY` of the initial states. Under `auto` the interpreter answers those. Under `jit`,
`rustc` and `--gpu` the check stops.

## The probe and the check

The probe runs the interpreter beside compilation with no effects. What it would print
or write is refused, and costs it its answer. `Race::settle` is the only way out of a
running probe:

| How it ends | What follows |
| --- | --- |
| `Ok(Ok(_))` | The check publishes the probe's answer |
| `Ok(Err(_))` | The check stops: TLC may raise an error the compiled model cannot show |
| `Left::GivenUp` | The check answers on its own |
| `Left::HadEffects` | The check answers on its own, and makes the effects itself |
| `Left::SourcesChanged` | The probe read other files, so the check answers on its own |
| `Left::OutOfReach` | The probe fell short, so the compiled model answers |

The compile deadline lives beside the running probe and ends with it. `Left::after_deadline`
says who answers when compilation ran out of time.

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
and why the check stopped. Three `StopCause`s bring evidence of their own, and the rest
only explain the error:

| `StopCause` | What it adds |
| --- | --- |
| `FullTable` | The prints the search made before its table filled |
| `Checks` | The `postcondition` that stopped the check |
| `Overflow` | The path and the invariant's `compiled_bfs` |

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
