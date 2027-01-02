# Continuous CPU monitoring

Run from a WarpSpec checkout on Linux with the Examples revision in
`results/examples-revision.txt`. Use `cargo fetch-corpus` to populate a fresh checkout
or point `--examples-dir` at an existing Examples checkout.

```sh
cargo xtask continuous-check --bin target/release/warpspec \
  --baseline-bin /path/to/previous/warpspec --rotation-seed 42 \
  --slice-size 24 --budget-secs 1200 --timeout-secs 20 \
  --report continuous.json --summary continuous.md --cache-dir /tmp/continuous-cache
```

The workflow compares each commit to its first parent and uses the workflow run number
as the rotation index. Consecutive indices advance by one window in a fixed SHA-256
ordering, wrapping at the end. With the default size, eight runs cover the 187 rotating
Examples rows. A date or commit string selects a reproducible starting window by hash.
Independent hashed seeds can overlap. A slice size of zero runs only the fixed panel.
All four anchors and the scaling cases are selected every time.

The anchors exercise multiple invariants, liveness, symmetry and a safety violation.
The scaling cases vary the invariant count on an 8,192-state cycle, the length of a
one-state-wide BFS, total integer packing width, Boolean function domain size and
the arity of a tuple key in a function application. A cycle of length N has N distinct
states, N + 1 generated states and depth N, including the initial state.

## Local holdouts

Pass `--holdouts-dir /path/to/models` to include a local `manifest.toml`. Keep each
module and its dependencies together. Paths are relative to the holdout directory.

```toml
[[cases]]
spec = "queue/Queue.tla"
cfg = "queue/Small.cfg"
oracle.success = { generated = 3, distinct = 2, depth = 2 }
```

Use `oracle = "safety"` or `oracle = "liveness"` for expected violations. The external
pool receives a quarter of the rotating slots rounded up, with unused slots assigned
to the other pool. The monitor never downloads holdouts.

## Evidence and alerts

Each row runs a forced JIT `--build-only`, a forced JIT search and a cold automatic search
with the tier 0 race on, as users get it. The anchors and the scaling cases also run the
forced interpreter. Every process gets one CPU worker, an empty directory and no cached
build. Use native executables to keep launcher overhead out of the measurements.

`xtask/src/completion.rs` decodes and grades these processes, as it does for
`bench jit-coverage --completion-diff` and `sentinel`. Each row records the grade in
`completion`, and each failed grade raises an alert:

| Metric | Meaning |
|---|---|
| `admission` | the JIT no longer completes a model it completed before |
| `state_words` | the packed state is wider |
| `answer` | the two binaries disagree, or the answer contradicts the oracle |
| `evidence` | a process timed out, crashed or gave a contradictory report |
| `gap` | a process listed without evidence has some now, so its entry must go |
| `engine` | automatic selection left the JIT, or a forced interpreter did not interpret |
| `wall_ms`, `peak_kib` | one process costs far more than before |
| `wall_exponent`, `rss_growth` | a scaling curve bends |

An interpreter that wins the tier 0 race raises no `engine` alert, since the forced search
decides admission. A model whose forced JIT stops with a typed reason in both binaries, or
that both refuse to check at all, grades as the same.

Evidence missing from the new binary always raises an alert, unless the model is listed
below. Where only the previous binary's is missing, the row passes if the Examples oracle
fixes the answer and the new binary gives it, and no process does worse than the same process
did before. Such a row gets a note, which the report, the summary and the workflow run show.
A baseline file with no sample of the same inputs is no such case and fails.

The cold automatic search of a model that only the new binary compiles may also hold what its
forced build held, since it compiles beside the interpreter whichever answers first.
Two searches of a model that draws random values compare in time and memory only when they
visited as many states.

Use `--baseline continuous.json` to reuse a previous report's candidate processes instead
of running a second binary. The report keeps each process's output, so saved evidence is
decoded and graded like a fresh run. The required fields are in `baseline.schema.json`.
Match the selection and input hashes. With neither baseline option, only answer, evidence,
interpreter engine and scaling checks apply. The Examples oracle marks variable successes for
verdict-only comparison. A TLC timeout supplies no expected result. Compare those
rows to a completed baseline before drawing conclusions about correctness.

A wall-time alert requires both a doubling and 50 ms extra. Peak RSS must increase
by at least 50% and 8 MiB. Adjacent forced interpreter points report the logarithmic
wall-time exponent and RSS ratio. Invariant and depth curves flag exponents above
1.5 with at least 50 ms extra, or growth of at least 8 MiB with at least 256 bytes
per additional state on the depth curve. These are screening thresholds. Repeat
uncached to confirm timing or retention on an idle machine.

The monitor prints failures as they occur. Add `--github-annotations` for inline
workflow errors. Each alert names the subsystem to investigate and a reproduction
command. Independent checks continue. A timeout, fault, mismatch or incomplete
budget returns a failing status after writing both reports. A note does not.

Planned rows exclude the named out-of-slice rows in `skipped`. A partly run row can
be both attempted and budget-deferred. Completed rows can contain mismatches.
Executed and reused count mode comparisons. A cache hit rechecks recorded samples
against the current rules. The key includes both binary digests (or the baseline
file digest), mode and a conservative closure digest over the case ID, oracle, config
and all sibling TLA+ modules. Use a separate cache per measurement host.

## Models that need longer or give no evidence

`manifest.toml` names every rotating model that the defaults do not fit:

- `limits` gives a model that finishes its own limit in seconds, at least twice the time it
  takes on a hosted runner.
- `gaps` names the processes, `build`, `jit` or `auto`, that end in a `timeout` or a
  `refusal`, and why. The timeout is the default limit, whatever `limits` says for the
  others. Exactly these processes must end so. The row fails when one of them leaves
  evidence, when another one does not, and when one crashes. The rest are graded as in any
  other row, and the listed gaps show as a note. A change that makes a listed process leave
  evidence therefore fails its row on purpose, and removes the entry in the same commit, or
  that process from it where others still leave none. The reason says so when the previous
  release answered the model. Such an entry is a regression to fix, not an accepted gap.
- `reads_examples` names the models that read files by a path from the Examples folder.
