# PR sentinels

Run from the checkout root on Linux.

```sh
cargo xtask sentinel --all --warpspec target/release/warpspec
cargo xtask sentinel --base origin/master --with-fuzz --fuzz-budget-secs 45
cargo xtask sentinel --changed-files crates/gen/src/pipeline/specialize/value.rs --cache-dir _scratch/sentinel-cache
```

The default binary is the release build. Without a diff the command runs every model.
A base selects committed changes since the merge base. Explicit paths also work for
uncommitted changes. Unknown code paths select the whole inventory. Documentation-only
changes outside the engine select no probes.

Each model in `manifest.json` gets three checks. Each process has a five-second limit.

| Check | Processes | Requires |
|---|---|---|
| Completion | forced JIT `--build-only`, forced JIT search, cold automatic search | the JIT completes the model within `max_state_words`, both searches give the reviewed answer and automatic selection does not fall back |
| Diagnostic | automatic search with the tier 0 race off | the same answer on the JIT |
| Interp | forced interpreter search | the same answer on the interpreter |

The cold automatic search is what users get, so a fast interpreter may win its race and
hide which engine the pipeline picked. The diagnostic search turns the race off to show it.
It is not admission evidence.

`xtask/src/completion.rs` decodes and grades every process, as it does for
`bench jit-coverage --completion-diff` and `continuous-check`. Only the continued violations
and the postcondition are checked here, in `xtask/src/sentinel/probe.rs`.

The two invariant violations use `--continue` to preserve complete counts. TLC reports the
violation and exits zero in that mode. WarpSpec reports the same violation with exit 12.

| Model | Observable behavior |
|---|---|
| Triple | Temporal reads of a function with a single triple binder |
| Status | Rebuild a product-key function and reach a nested tuple update |
| Eager | Fit nested block sets, status, records and unchanged maps in one word |
| Empty | Test an empty function against a record set under VIEW |
| ViewAction | Merge projected states after filtering actions |
| ViewAlias | Preserve all three aliased states in the violation trace |
| Orbit | Retain the initial representative under an asymmetric invariant |
| Live | Check a recurrent property after pruning states by CONSTRAINT |
| Post | Override a constant and check the distinct count after a fixed trace |

Closures runs only in the interpreter. Eight invariants allocate lazy functions while Next
adds to the search history. For 251 and 2,001 states, compare median search seconds and
maximum peak RSS over three runs per size. Doubling the linear time ratio gives a 16×
limit. Allow 24 MiB of additional peak RSS across the pair. These are regression limits,
not estimates of individual closure sizes.

`--cache-dir` records only successful checks. Each model runs in isolation with its module
and configuration files. Their contents, the executable bytes, the check and the
manifest expectations determine reuse. Use a native executable when a launcher can
change its target independently. Omit the cache to remeasure scaling.

`--with-fuzz` runs deterministic samples of the affected adversarial families against
the pinned TLC jar in `tools/` or `TLA2TOOLS_JAR`. The existing differential harness
resolves the pinned CommunityModules dependency. A missing TLC jar skips this optional
step locally. The workflow uses `--with-fuzz --fuzz-only` and requires the oracle.
Fuzz checks always run fresh and require actual JIT execution. Replay a reported
sample with `--sample lazy-function --index 0`. The campaign seed is 42.
The two indices per family are fixed to exercise JIT on both releases. Lazy-function,
symmetry and module-overrides use 0 and 1, pruned-action uses 1 and 2, and temporal
and stored-function use 0 and 2. A refusal or a missing comparison fails the sample.

Failures print immediately. `--github-annotations` also emits workflow errors. The final
summary counts passed, reused and failed checks and lists each failure's owner.
