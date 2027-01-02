# Command line

`warpspec --help` lists the commands. Use `warpspec <command> --help` for option names and this page for supported combinations.

- [`warpspec check`](#warpspec-check)
- [`warpspec gen`](#warpspec-gen)
- [`warpspec tlc`](#warpspec-tlc)
- [`warpspec sany`](#warpspec-sany)
- [`warpspec java`](#warpspec-java)
- [`warpspec pcal` and `warpspec conform`](#warpspec-pcal-and-warpspec-conform)
- [`warpspec doctor`](#warpspec-doctor)
- [`warpspec cache`](#warpspec-cache)
- [`warpspec upgrade`](#warpspec-upgrade)
- [Exit codes](#exit-codes)

## `warpspec check`

```bash
warpspec check Spec.tla [Spec.cfg]
```

The cfg defaults to the `.cfg` beside the spec. `CommunityModules`, `TLCExt` and `Randomization` are built in, and `--lib DIR` adds a directory of extra modules. For `check` and `gen`, each `--lib` path must be an existing directory. The front end is a pure-Rust port of SANY ([syntax.md](syntax.md)), so a spec SANY rejects is reported with SANY's message and location, and no Java is needed.

A module used in a local `LET` instance can call its own earlier imports. For example, `LET IO == INSTANCE IOUtils IN IO!zeroPadN(3, 3)` returns `"003"`. This is how `SVGSerialize` builds the file name `frame003.svg` for frame 3. A startup definition can write this file before the first `ASSUME` even when the spec never reads the definition. When a trace uses `SVGSerialize` in an `ALIAS`, warpspec writes the frames after the search. The interpreter writes them in both of TLC's passes over the counterexample, as TLC does, so an alias that appends to a file appends twice for each state. It holds those writes, and a `POSTCONDITION`'s, until the check has TLC's answer, so a check that stops writes none of them. A compiled check can replace a file, but cannot append to it during trace replay.

This also applies to qualified calls such as `C!CSVWrite`. A speculative check leaves the files untouched. If the generator cannot determine the writes of a startup definition, it stops before the search. Earlier writes can already be on disk.

The interpreter keeps ordered search writes in memory. Later file reads see the pending bytes, including CSV rows appended to an existing file. Trace evaluation and postconditions see the same changes, including new parent directories. A replacement preserves the read permissions of an existing file. Hard links and symbolic links share the same pending bytes, even when a pending write creates the target. On macOS and Windows, new names follow the case rules of the parent directory. If the check cannot resolve an alias, it stops without a verdict. The check verifies all write permits, destination permissions, and file and directory conflicts across the search, trace, and postconditions before it creates directories or writes files. A postcondition can run a process when no writes or state dumps are pending. Otherwise, the check stops before it starts the process.

A generator retry reuses any writes already made before a process started. A compiled search stops without a verdict if it reaches an unsupported file write or `TLCSet("exit", TRUE)`. An `ASSUME` that requests this stop also prevents the search. Other values such as `FALSE`, `1` and `"TRUE"` do not request a stop.

Use `warpspec check --continue` to find more than one invariant violation in a CPU search. The search checks all invariants on an initial state until one raises an error. On a successor, it stops checking invariants at the first false one. The search still expands a kept state that failed. It counts every generated copy of a pruned successor.

`check --continue` reports the count and a shortest trace for each violated invariant. It exits 12 if only invariants failed. `warpspec tlc -continue` prints each occurrence and exits 0 in that case. Both commands stop at the first fatal error or deadlock. A deadlock sets exit 11, including when Next raised an error before it generated any successor. An initial invariant evaluation error sets exit 75.

With an `ALIAS`, every trace shows its rows, as in TLC. A violation the search goes on from runs no `POSTCONDITION`. A deadlock or error that stops the search runs them as it does without `--continue`. A search that finds every state runs them once at the end, with an empty `CounterExample`. `check --continue` reports a false one and keeps the exit code of the failures. `warpspec tlc -continue` prints it after the violations and exits 10. After a deadlock it keeps exit 11. It exits 255 for a `POSTCONDITION` that is undefined or constant.

TLC shows a violation again when an invariant raises an error and its second pass over `Init` or the step meets the same state. `warpspec tlc -continue` shows it again too. If the `ALIAS` reads or changes a counter or register there, the check stops with exit 1 and no answer.

Under `--continue`, `--cpu-backend jit` runs `Print`, `PrintT` and `TLCSet` with each line where TLC prints it, between the traces. It stops with exit 1 where the spec has properties, reads the host, draws random values or has an `ALIAS` that sets a register. `--cpu-backend auto` then uses the interpreter. Initial and action property checks, temporal liveness and `_POSSIBLE` are not supported in this mode. Do not combine it with a GPU search, depth-first search, simulation, generation or checkpoints. A check that cannot verify recovery exits 1 without an answer, even with `--no-trace` or `--trace-limit`.

TLC rebuilds a trace one action at a time. It generates the whole action that produced the last step, even the successors after the one that failed. An error there or a breach of `-maxSetSize` can end the trace early. Compiled models distinguish TLC actions even if they have the same name. With an older model that supplies only names, warpspec stops without a verdict if it cannot verify the action boundary. If trace printing fails after an invariant error, TLC still checks the step again, and that second check gives the exit code and counts. For an invariant evaluation error, an effect-free interpreter check can confirm the trace, counts and exit code. This check can run even with an explicit compiled backend or `WARPSPEC_TIER0=off`. It checks at most 50,000 distinct states and respects a lower `--trace-limit`.

TLC prints a line as its search reaches it. `warpspec` holds the lines of a search and prints them in the same order before the result, so a search that stops without an answer shows none.

TLC can run `Init` and `Next` again to recover a trace and to build the counterexample for postconditions. The prints and register writes from these walks count even with `--no-trace` or a short `--trace-limit`. For example, a print in `Next` can appear once during the search and twice more for a false invariant. With `-continue`, a false invariant causes one recovery while the search is in progress. A deadlock can cause another recovery and a separate walk to build the counterexample. Recovery does not run invariants or constraints again. For a runtime loop, the compiled engines can repeat its effects when the action boundary includes all numbered effects, or skip them when it includes none. They stop if they cannot place an iteration relative to that boundary. Under `VIEW` or `SYMMETRY`, a pruned state can have the same fingerprint as a state on the path. If two actions produce the same state, recovery can use the earlier action unless ALIAS or a counterexample needs the original action. If warpspec cannot verify which state TLC recovers, it stops without a verdict. If only the display of a pruned value fails, warpspec keeps the verdict and counts without a trace.

With `-continue`, TLC recovers each trace when it finds the failure. A recovery error can stop the search. Only search failures up to that stop affect the result. A diagnostic replay can print a violation after the error. It does not add to the violation count or the list of earlier failures. Model output stays in order with the violation messages and trace rows. The interpreter keeps register writes from recovery as the search continues. Compiled checks stop without a verdict if they cannot reproduce the effects in that order or cannot verify every required trace.

After an evaluation error, TLC can expand the parent again to report the call stack. The prints from this expansion follow the trace. Trace recovery can print between states. It builds each action in full before it checks its successors. It checks constraints again, skips invariants only on kept states it has already seen, and checks action properties even on those states. An incomplete successor does not trigger this pass, but TLC can still repeat prints when it rebuilds that successor. The compiled engines stop if they cannot reproduce those prints or verify the order of checks within an action. If another successor could change the counts or print output and warpspec cannot verify that replay, the check stops without a verdict.

A stopped check reports `runner: null`. An encoding limit can keep the path and prints up to the limit. A full table can keep the prints that came before it.

`error.kind` says what stopped the check. `generation` means the spec was refused before any search ran: startup could not evaluate it, or the compiler declined it and nothing else could answer. `runner` means the engine that ran the search stopped it, such as `--cpu-backend interp` on an operator the interpreter does not evaluate. Both have `error.reason: "unsupported"`.

`stats` holds the totals of a finished search. When a failure stops the search, `stats` is null and `stopped_bfs` holds the counts at the failure, or `compiled_bfs` for a compiled search. A temporal violation found after the whole graph was searched keeps `stats`. `tier0` tells what the interpreter did and why, and gives `fallback_kind` when it [took over from the compiled pipeline](#the-interpreter-and-the-cpu-backends).

<<<<<<< HEAD
On all CPU backends, `check --json` reports a failure to rebuild the last step in the top-level `trace_rebuild` field. If TLC encounters an error during that rebuild, the JSON trace ends at the last state TLC prints before the error, except when `trace_rebuild` is `null_successor` or `recovered_null`, where the trace also keeps the failing state. TLC writes each state's text and fingerprints the state before it prints the row. A successor a constraint pruned, or an `ALIAS`'s record, can hold a set TLC cannot list or sort, such as `SUBSET (1..32)` or `{1, TRUE}`. The trace then ends at the state before it, possibly with no state at all, and `trace_unshown` gives the class of TLC's error. The verdict, the exit code and the counts stay. The check stops without a verdict where TLC goes on from such a trace under `--continue`, and for an `ALIAS` whose value TLC cannot write in an initial state's failure or a liveness trace. When the state whose expansion failed also completes a finite violation of a temporal PROPERTY, TLC reports that second and keeps the first failure's exit. The check then names the property in the top-level `also_violated` field, without its trace. On an answered check, `runner` can report `index` and `extra.liveness`. When a compiled breadth-first search ends early with an answer, `runner.stopped_bfs` mirrors the top-level `compiled_bfs` counts.
||||||| 3e86a7b80
On all CPU backends, `check --json` reports a failure to rebuild the last step in the top-level `trace_rebuild` field. If TLC encounters an error during that rebuild, the JSON trace ends at the last state TLC prints before the error, except when `trace_rebuild` is `null_successor` or `recovered_null`, where the trace also keeps the failing state. If a pruned value cannot be displayed while rendering a trace, the check stops without a verdict. On an answered check, `runner` can report `index` and `extra.liveness`. When a compiled breadth-first search ends early with an answer, `runner.stopped_bfs` mirrors the top-level `compiled_bfs` counts.
=======
On all CPU backends, `check --json` reports a failure to recover the initial state or rebuild the last step in the top-level `trace_rebuild` field. If TLC encounters an error during that rebuild, the JSON trace ends at the last state TLC prints before the error, except when `trace_rebuild` is `null_successor` or `recovered_null`, where the trace also keeps the failing state. Where Init does not give the trace's first state again, as when it holds a register Init itself writes, TLC stops before it prints any state: `trace_rebuild` is `no_initial_state` and the trace is the one the search found, which the text output prints too. If a pruned value cannot be displayed while rendering a trace, the check stops without a verdict. On an answered check, `runner` can report `index` and `extra.liveness`. When a compiled breadth-first search ends early with an answer, `runner.stopped_bfs` mirrors the top-level `compiled_bfs` counts.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

With `check --continue --json`, `violations` lists the failures, or is empty on success. When a deadlock or Next error ends the search, `failures_before_stop` lists the failures through that stop. The top-level trace shows the terminal failure. `invariants_before_stop` lists earlier invariant names. When the search ends early, `stats` is null and the report puts the closing counts in `compiled_bfs` (compiled search) or `stopped_bfs` (interpreter or tier 0).

The time of the call matters. A direct `ASSUME TLCSet("exit", TRUE)` asks TLC to stop its checker. With `Stop == TLCSet("exit", TRUE)` and `ASSUME Stop`, TLC can use a value it computed before the checker existed. In that case the search continues. If warpspec cannot tell when TLC evaluated the definition, it stops with exit 1 and gives no verdict.

<<<<<<< HEAD
`--cpu-backend jit` and `--cpu-backend rustc` run a model that stores bags when it builds them with `EmptyBag`, `SetToBag`, `EXCEPT` and function constructors, and reads them with `DOMAIN`, `BagToSet` and `B[x]`. `BagAdd`, `BagRemove` and `BagRemoveAll` compile through their definitions. `IsABag`, `BagIn`, `CopiesIn`, `BagCardinality`, `(+)`, `(-)` and `\sqsubseteq` compile on CPU. Automatic selection falls back to the interpreter when the compiler cannot establish the key order or domain. `BagUnion`, `BagOfAll` and `SubBag` require the interpreter.
||||||| 3e86a7b80
`--cpu-backend jit` and `--cpu-backend rustc` run a model that stores bags when it builds them with `EmptyBag`, `SetToBag`, `EXCEPT` and function constructors, and reads them with `DOMAIN`, `BagToSet` and `B[x]`. `BagAdd`, `BagRemove` and `BagRemoveAll` compile through their definitions. `IsABag`, `BagIn`, `CopiesIn`, `BagCardinality`, `(+)` and `(-)` compile on CPU. Automatic selection falls back to the interpreter when the compiler cannot establish the key order or domain. `BagUnion`, `BagOfAll`, `\sqsubseteq` and `SubBag` require the interpreter.
=======
`--cpu-backend jit` runs a model that stores bags when it builds them with `EmptyBag`, `SetToBag`, `EXCEPT` and function constructors, and reads them with `DOMAIN`, `BagToSet` and `B[x]`. `BagAdd`, `BagRemove` and `BagRemoveAll` compile through their definitions. `IsABag`, `BagIn`, `CopiesIn`, `BagCardinality`, `(+)` and `(-)` compile on CPU. Automatic selection falls back to the interpreter when the compiler cannot establish the key order or domain. `BagUnion`, `BagOfAll`, `\sqsubseteq` and `SubBag` require the interpreter.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

A bare `INSTANCE` keeps the Java overrides of the top-level module that defines each operator. A nested module with the same name uses its own definitions. In `Bags`, `BagIn` and `CopiesIn` check only the selected count. It must be an integer. `BagIn` is true only for a positive count. `BagCardinality` and `(+)` require all counts to be positive integers.

The sequence and function operators in `SequencesExt` and `Functions` use TLC’s Java argument rules. For example, `AllSubSeqs([a |-> 1])` fails with exit code 75 in an initial invariant.

`BagUnion` and `BagOfAll` copy the first count for each output key. When a key occurs again, both counts must be integers. A failed conversion exits 75 during successor evaluation. With TLC integers, a sum outside the signed 32-bit range exits 255. The default check uses checked signed 64-bit sums. TLC calls the mapping operator in the order the bag stores its keys. If warpspec cannot recover that order for a bag with multiple keys, it stops with exit 1 before calling the operator.

`BagCardinality` checks each count before adding it. For example, `BagCardinality(<<2147483647, 1, UNION {Nat}>>)` overflows before it checks the third count. If the order is unknown and can change which error occurs first, warpspec stops with exit 1. It also stops if copying a count would force an infinite union before TLC counts the successor.

When TLC reports a bad count, it prints the whole bag. If it must enumerate an infinite union or sort incomparable members such as `{1, TRUE}`, successor evaluation exits 75. A failed conversion to a function in `BagIn`, `CopiesIn` or `(+)` exits 255 before TLC prints the bag.

TLC can copy a count in `BagOfAll` and discover the error only after it counts the successor. If warpspec cannot delay that error, it stops with exit 1 and omits the state counts.

For membership in a set of sets, TLC can find a match before it compares an invalid member. If the compiled search cannot establish the comparison order, it stops with exit 1 and gives no verdict.

With TLC integers, the bag operators `\sqsubseteq` and `\ominus` subtract counts as signed 32-bit integers with wraparound. A missing key on the right contributes zero. The subset test is true if no difference is positive.

`Cardinality` and `SetToBag` exit 75 if TLC cannot compare two members of the selected set, including members of nested sets. An error that displays an invalid argument can also exit 75 if TLC must enumerate an infinite union to display it.

Without `--cpu` or `--gpu`, a check runs on the GPU when there is one and the model can run there, and on the CPU's Cranelift JIT otherwise, with a note listing what kept it off the GPU. A cold check on the CPU also starts the built-in interpreter ([below](#the-interpreter-and-the-cpu-backends)), which can answer a small model before the compiled one is ready. `--gpu` starts no interpreter probe.

If a `CONSTRAINT` removes an initial state, the GPU can lack the state values needed to check the initial states in order. The CPU then settles the check ([below](#when-the-cpu-settles-a-gpu-check)). Contradictory device counts or corrupt trace records stop the check with reason `fault` and no answer. Metal accepts positive threadgroup sizes (default 256) and positive frontier capacities. It reserves depth 4,294,967,295 for a capacity stop.

### What a check needs

| Check | Needs |
|---|---|
| CPU (default when no GPU can run the model) | No extra software. The interpreter and Cranelift JIT are built in. Both can check temporal properties. |
| Apple silicon GPU | macOS 15 or later. The model is lowered to Metal and compiled in-process, with no Rust toolchain or Xcode |
<<<<<<< HEAD
| NVIDIA GPU | Only the NVIDIA driver. warpspec writes the kernels as PTX itself for `sm_70` and newer. An older GPU, or a model the PTX emitter refuses, needs [NVRTC](#nvrtc), which warpspec finds on the machine or downloads with your consent. Without it the check runs on the CPU |
| `--cpu-backend rustc` | Stable Rust with Cargo from [rustup.rs](https://rustup.rs); on Windows also the Visual Studio C++ build tools. Automatic selection never invokes rustc. |
||||||| 3e86a7b80
| NVIDIA GPU | Only the NVIDIA driver. warpspec writes the kernels as PTX itself for `sm_70` and newer. A check on an older GPU, or of a model the PTX emitter refuses, runs on the CPU. `WARPSPEC_CUDA_BACKEND=nvrtc` compiles with an installed NVRTC instead |
| `--cpu-backend rustc` | Stable Rust with Cargo from [rustup.rs](https://rustup.rs); on Windows also the Visual Studio C++ build tools. Automatic selection never invokes rustc. |
=======
| NVIDIA GPU | Only the NVIDIA driver. warpspec writes the kernels as PTX itself for `sm_70` and newer. A check on an older GPU, or of a model the PTX emitter refuses, runs on the CPU. `WARPSPEC_CUDA_BACKEND=nvrtc` compiles with an installed NVRTC instead |
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

<a id="tier-0-and-the-cpu-backends"></a>

### The interpreter and the CPU backends

Automatic selection can use a GPU for simulation or generation. On the CPU it tries the JIT for supported safety checks and uses the interpreter when the model needs it. A forced compiler stops with exit 1 if it cannot perform a required check.

On Linux, the generator checks the process address-space limit before it expands a set into action branches. If there is not enough space, it stops generation rather than return a partial set of successors.

<<<<<<< HEAD
The automatic CPU backend tries the JIT and can use the interpreter when the model cannot be compiled. `--cpu-backend jit` and `--cpu-backend rustc` require the selected compiler. The interpreter compares whole states. It accepts `--slots`, `--fp128` and `--no-dense-bitmap`. A compact index or a spill budget needs a compiled CPU search. If a register read prevents compilation, the interpreter can still report an initial invariant failure before any successor search. Otherwise, if no compatible engine can run, the check stops without an answer.
||||||| 3e86a7b80
The automatic CPU backend tries the JIT and can use the interpreter when the model cannot be compiled. `--cpu-backend jit` and `--cpu-backend rustc` require the selected compiler. The interpreter compares whole states. It accepts `--slots`, `--fp128` and `--no-dense-bitmap`. A compact index, a fixed frontier or a spill budget needs a compiled CPU search. If a register read prevents compilation, the interpreter can still report an initial invariant failure before any successor search. Otherwise, if no compatible engine can run, the check stops without an answer.
=======
The automatic CPU backend tries the JIT and can use the interpreter when the model cannot be compiled. `--cpu-backend jit` requires the JIT. The interpreter compares whole states. It accepts `--slots`, `--fp128` and `--no-dense-bitmap`. A compact index, a fixed frontier or a spill budget needs a compiled CPU search. If a register read prevents compilation, the interpreter can still report an initial invariant failure before any successor search. Otherwise, if no compatible engine can run, the check stops without an answer.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

When the initial check finds an error or violation before a search backend runs, the JSON report leaves `cpu_backend` null. If the interpreter made that check because the compiler refused the spec, `notes` says `The interpreter checked the initial states alone` and gives the compiler's reason.

When a compiled search stops on a value or construct it cannot handle, the message names the check in the compiled model that stopped it, such as `a sequence longer than its register`. If the model has several that stop the same way, the message lists them as possible causes. For a value too large for the state encoding, `error.cause` gives the variable, or the operator that made the value, and the limit, and is null where the model cannot tell which value it was.

TLC orders strings by first use. A compiled search can compare a new string with a string known at startup. If it needs the order of two different strings created after startup, automatic selection uses the interpreter. A forced compiler stops without an answer. This rule also applies to record field names, traces and final checks.

The JIT counts each initial state that `Init` generates, even when a constraint excludes it. It checks invariants and initial properties on excluded states but does not add them to the search. If `Init` generates nothing, the depth is zero. If it generates states but all are excluded, the depth is one. In breadth-first search, an earlier violation takes precedence over a later error in `Init`.

If `Init` or its constraints read a TLC register, a compiled search can still pass. To verify a failure, automatic selection repeats the search on the interpreter. A forced compiler stops without an answer if verification needs that read. Like TLC, WarpSpec reports errors inside `TLCEval` as evaluator errors. If a conditional error inside `TLCEval` cannot be classified during compilation, use automatic selection.

Use automatic selection if `Init` leaves a variable unassigned, the initial states have no known storage layout, an initial constraint raises an error, or you need `--continue` with an empty `Init`. Compiled depth-first search needs a complete initial batch. If a constraint excludes every state and all initial checks pass, use automatic selection for depth-first search.

A check with `--cpu-backend auto` (the default) also starts the interpreter as a probe in `warpspec`'s own process, beside the compiled pipeline. The interpreter checks in TLC's search order. The probe has no effects: a print, a register write (`TLCSet`), a read of the host, a random draw, a file write or a process gives up its answer, and the check then answers on its own, so each line prints once.

- A cold check (no valid native model in the cache, or `--no-cache`) polls the probe during compilation and adopts its answer as soon as it finishes, or within `WARPSPEC_TIER0_MAX_MS` milliseconds (default 25) after compilation, or before GPU kernel build/launch or compiled CPU search starts. Otherwise the compiled model checks the spec.
- A warm check whose code cache already holds a validated native `.wscode` JIT image (and, whenever `--max-temps` is active, paired validated `.wsmeta` proving the image fits the budget, with no `--max-code-mb` ceiling) gives the probe up before lowering starts so it never races tier 0 or hits `WARPSPEC_COMPILE_MAX_MS` to degrade to the interpreter (running on the GPU when usable and eligible, or on the cached CPU JIT image otherwise). When paired validated `.wsmeta` metadata is also present, a warm CPU JIT check skips lowering and compilation completely (compiling the verified module lazily only when a trace, overflow diagnostic, or pruned decoder is needed). When a check lazily compiles trace walks (such as row 0 of an interned-value arena breadth-first search) and the upgraded `.wscode` and `.wsmeta` pair fits the cache limits, `warpspec` saves those trace walks into `.wscode` so subsequent warm checks reuse them without recompiling; passing interned-value breadth-first checks with saved trace walks also write a `.wswarm` pre-startup manifest to skip startup on warm hits, while an image without saved trace walks falls through cleanly to full startup. A `.wscode`-only hit (or corrupt/missing `.wsmeta`) lowers once to verify the module's digest and writes `.wsmeta`. A corrupt, truncated, or other-target `.wscode` file is treated as a cold check.
- If the compiled pipeline declines the spec, such as for a variable over `Nat` or `Seq(S)`, the check waits for the probe. If the probe gave no answer, the check runs the interpreter itself.

<<<<<<< HEAD
Only a plain breadth-first check starts a probe. `--continue`, `--dfid`, `--simulate`, `--generate`, checkpoints, `--coverage`, `--dump-dot`, `--dump-states`, trace dumps, `--compact`, `--spill`, user-requested compile limits (`--max-temps N`, `--max-code-mb N`), `--cpu-backend jit` or `rustc`, and `--gpu` do not. `WARPSPEC_TIER0=off` turns the probe off.
||||||| 3e86a7b80
Only a plain breadth-first check starts a probe. `--continue`, `--dfid`, `--simulate`, `--generate`, checkpoints, `--coverage`, `--dump-dot`, `--dump-states`, trace dumps, `--compact`, `--spill`, `--frontier`, user-requested compile limits (`--max-temps N`, `--max-code-mb N`), `--cpu-backend jit` or `rustc`, and `--gpu` do not. `WARPSPEC_TIER0=off` turns the probe off.
=======
Only a plain breadth-first check starts a probe. `--continue`, `--dfid`, `--simulate`, `--generate`, checkpoints, `--coverage`, `--dump-dot`, `--dump-states`, trace dumps, `--compact`, `--spill`, `--frontier`, user-requested compile limits (`--max-temps N`, `--max-code-mb N`), `--cpu-backend jit`, and `--gpu` do not. `WARPSPEC_TIER0=off` turns the probe off.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

`WARPSPEC_TIER0_POLICY` selects the tier-0 coordination policy explicitly (`first-wins`, `tier0-only`, `compiled-only`, or `compare-both`) and rejects invalid values as usage errors. `first-wins` is the default race. `tier0-only` runs the interpreter directly without compiling, in every search mode, and stops where an option such as `--checkpoint` or `--spill` needs a compiled search. `compiled-only` runs the compiled pipeline without starting a probe. `compare-both` runs both the effect-free tier-0 probe and the compiled engine to completion without cancelling either early, records both outcomes in `tier0.compare`, and stops the check with a mismatch fault if they disagree on verdict, full-space counts, postconditions, or whether one engine answered while the other did not.

`compare-both` compares two answers or stops. The options above that start no probe are usage errors under it, apart from `--cpu-backend jit` or `rustc` and `--gpu`, whose engine it compares with the interpreter. So are `--build-only` and `--gpu-report`. A check that only one engine can answer stops as unsupported: one that startup settles, one with no state variables, one whose TLC messages need the interpreter, and a temporal check under `WARPSPEC_LIVE_SPILL_RAM`. Where the compiler leaves the initial states to the interpreter, the comparison fails with `compiled_unanswered`. `tier0-only` also rejects `--gpu-report`.

Both `--cpu` and default automatic mode race the probe beside model compilation on cold runs with no state or time limit, and the check gives the probe up as soon as GPU kernel build and launch or a compiled CPU search starts (or before GPU or CPU lowering when a validated `.wscode` JIT image is already present). Setting `WARPSPEC_TIER0_MAX_STATES` (default 25,000 when bounded), `WARPSPEC_TIER0_MAX_MS`, or `WARPSPEC_TIER0_RACE=off` bounds the probe to those limits instead. `WARPSPEC_TIER0_RACE=on` keeps it unbounded with a limit set.

In default automatic mode, `warpspec` checks cheap CPU-only/finalizer blockers first, gives up the tier-0 probe if a validated warm `.wscode` JIT image is already cached, checks any already-finished tier-0 probe on cold runs before probing for a usable GPU, and probes GPU hardware before compiling for the GPU, so machines without a GPU (or with `WARPSPEC_NO_GPU=1`) skip GPU compilation. Forced `--gpu` compiles before probing hardware so spec-level refusal reasons stay informative.

`WARPSPEC_COMPILE_MAX_MS` is an optional opt-in time ceiling in milliseconds across GPU and CPU model compilation (analysis, specialization, and lowering — not Cranelift native codegen or GPU kernel build) for one check. It is unset (unbounded) by default, so model compilation races the tier-0 probe until whichever finishes first. When set to a positive integer, it applies only when the backend is automatic (`--cpu-backend auto`, with or without `--cpu`), the interpreter supports the request, and the tier-0 probe is still running; forced `--cpu-backend jit`, `--build-only`, `--compact`, `--spill`, `--frontier`, `--continue`, `--dfid`, `--checkpoint`, `--max-temps`, `--max-code-mb`, warm cached JIT checks, and checks whose probe already ended (for example with effects or changed sources) have no ceiling. When an explicit ceiling expires while the probe is running, model compilation stops and the check waits for the already-running probe to finish (without cancelling it at the first progress report) without caching a decline or reporting `"unsupported"`: if the probe answers or disputes, that settles the check; if the probe ended because of effects or changed sources, the check falls back to the interpreter; if the probe stopped out of reach (such as a state, time, or memory limit, an unsupported construct, or a fault), the check retries CPU compilation with no deadline and no probe so a solvable compiled check still completes compiled. Setting `WARPSPEC_COMPILE_MAX_MS` to `0`, `off`, `none`, `false`, `no`, or `unlimited` disables the ceiling.

The check takes the probe's answer only if the spec, the cfg and every module they reach still hold what they held as the check began. If the probe meets an evaluation error that TLC may raise later or not at all, the check stops (kind `runner`, reason `unsettled`, exit 1) rather than accept a compiled pass. The probe stops short of half the memory available as it starts, and the check's own interpreter short of three quarters of it, both under the process's address-space limit (`ulimit -v`). `--cpu-backend interp` then stops with what it held (kind `capacity`, exit 1).

When the interpreter answers in place of the compiled pipeline, `--json` sets `tier0.outcome` to `fallback` and `tier0.fallback_kind` to one of these. `tier0.reason` says the same in words that can change, so scripts should read `fallback_kind`.

| `fallback_kind` | Why the interpreter took over |
| --- | --- |
| `declined` | The compiled pipeline refused the check before any of the model's code ran: a construct it does not compile, a set or value it cannot bound at compile time, or a result only the interpreter shows as TLC does, such as an interval in a state dump |
| `unsupported` | The compiled search refused an operation once its code ran |
| `unsettled` | The compiled search could not prove TLC's verdict |
| `encoding` | A value left the compiled encoding during the search. `tier0.fallback_trap` gives the trap when the search recorded one, with the codes of `error.cause.at` |
| `limit` | Compilation passed an automatic size limit or the `WARPSPEC_COMPILE_MAX_MS` ceiling |

Other checks have no `fallback_kind`: a compiled answer, `--cpu-backend interp`, a probe that answered first, or a check that stopped. Reports from before the field have only the outcome and the reason. A check that moves from the GPU to the CPU gives its reason in `gpu_ineligible`.

`--json` names the engine in `cpu_backend`, and sets `speculative` to `tier0` when the check took the probe's answer. See [the interpreter's design](architecture.md#tier-0-the-interpreter).

`--coverage`, `--dump-dot`, `--dump-states`, `--dfid`, `--continue`, `--fp128`, `--auto-ram` and `--spill` without `--compact` exclude GPU execution before the device probe. Automatic selection runs them on the CPU. With `--gpu` the report gives the reason for refusal in `gpu_ineligible`. A full table or frontier stops a CPU search with a capacity error. A spill file error is a runner fault. Neither error starts a new search with default settings.

<<<<<<< HEAD
<a id="sizing-a-gpu-search"></a>

`--slots`, `--compact`, `--compact` with `--spill`, and `--no-dense-bitmap` also size a GPU search, on Metal and on both CUDA compilers. `--frontier` sizes only a GPU search: a CPU search ignores it and says so in `notes`, and it cannot be given with `--cpu`.

- Without them, the table and the frontiers grow as the search needs. `--slots N` and `--frontier N` fix them. Metal rounds the slots up to a power of two, at least 2^18.
- `--compact BUCKETS` keeps the visited set in GPU memory at about 6 bytes a state. `--slots` then sizes the table of one level, and `--frontier` the buffer of new states. `--spill DIR` moves what the set cannot hold into host memory, up to `--spill-ram` bytes, and then into files.
- `--compact` does not check temporal properties on a GPU. Use `--skip-liveness`, or leave `--compact` out.
- `--threads N` sets the host threads a CUDA search uses with `--spill`. It changes nothing else on a GPU.

If one of these buffers fills, `--gpu` stops with a capacity blocker that names the option to raise. Automatic selection runs the check again on the CPU under the same options. If a check also failed in the level that filled the buffer, the violation is reported instead. With `--json`, `runner.extra` gives the buffer sizes, the compact set and the spill files of a GPU search.

<a id="when-the-cpu-settles-a-gpu-check"></a>

A GPU search can find a failure without being able to tell which failure TLC reports first. This happens when the search for the counterexample needs more than 2^26 states (or a higher `--trace-limit`), when a model with temporal properties also fails another check, and when TLC's report needs details that the GPU does not record. The CPU then settles the check, with `--gpu` too. In `--json`, `backend` is `cpu`, `gpu_ineligible.outcome` is `cpu_settled` and `gpu_ineligible.backend` names the GPU that searched. Without `--json` a note on stderr says so.

The spill budget covers the visited index, the frontier and lineage log the search keeps, and a temporal check's graph, which move to files under the `--spill` directory. A breadth-first search drops expanded levels once finished and records compact parent-delta lineage entries, replaying only the states a counterexample needs at a failure; checkpoints save the visited keys (or compact buckets), lineage log, and current frontier at level boundaries under parallel BFS. It keeps every step in memory for `--continue`, `--dfid`, `--coverage` and state dumps, and where one worker sets registers or prints. The JSON field `runner.index` identifies the index the compiled search used at the end. A spill index reports the number of flushes and file runs. Temporal `PROPERTIES` build a state graph, which a compiled search moves to files under the `--spill` directory past `--spill-ram`. Without `--spill`, `WARPSPEC_LIVE_SPILL_RAM` sets that budget. It has no effect on safety checks. Automatic liveness spill ignores `--cache-dir`. It uses the `spill/` subdirectory of the first available location: `WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec`, `$HOME/.cache/warpspec` (`%LOCALAPPDATA%\warpspec` on Windows), or the system temporary directory. Use `--spill DIR` or set `WARPSPEC_CACHE_DIR` to redirect these files. Neither a GPU's graph nor the interpreter's can spill. Under either budget automatic selection compiles a temporal check for the CPU, and where only the interpreter can run it, the interpreter answers and a note says that the budget had no effect. So does every temporal check under `warpspec tlc`, and `--cpu-backend interp` with the variable. `--cpu-backend interp` refuses `--spill` itself. A temporal check stops with exit 1 if the variable holds no byte count.
||||||| 3e86a7b80
The spill budget covers the visited index, the frontier and lineage log the search keeps, and a temporal check's graph, which move to files under the `--spill` directory. A breadth-first search drops expanded levels once finished and records compact parent-delta lineage entries, replaying only the states a counterexample needs at a failure; checkpoints save the visited keys (or compact buckets), lineage log, and current frontier at level boundaries under parallel BFS. It keeps every step in memory for `--continue`, `--dfid`, `--coverage` and state dumps, and where one worker sets registers or prints. The JSON field `runner.index` identifies the index the compiled search used at the end. A spill index reports the number of flushes and file runs. Temporal `PROPERTIES` build a state graph, which a compiled search moves to files under the `--spill` directory past `--spill-ram`. Without `--spill`, `WARPSPEC_LIVE_SPILL_RAM` sets that budget. It has no effect on safety checks. Automatic liveness spill ignores `--cache-dir`. It uses the `spill/` subdirectory of the first available location: `WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec`, `$HOME/.cache/warpspec` (`%LOCALAPPDATA%\warpspec` on Windows), or the system temporary directory. Use `--spill DIR` or set `WARPSPEC_CACHE_DIR` to redirect these files. Neither a GPU's graph nor the interpreter's can spill, so with the variable set a temporal check runs on a compiled CPU search or stops with exit 1, as every temporal check under `warpspec tlc` does.
=======
The spill budget covers the visited index, the frontier and lineage log the search keeps and, without `--compact`, a temporal check's graph. They move to files under the `--spill` directory, or without one under the [cache directory](#spill-files). A breadth-first search drops expanded levels once finished and records compact parent-delta lineage entries, replaying only the states a counterexample needs at a failure; checkpoints save the visited keys (or compact buckets), lineage log, and current frontier at level boundaries under parallel BFS. It keeps every step in memory for `--continue`, `--dfid`, `--coverage` and state dumps, and where one worker sets registers or prints. The JSON field `runner.index` identifies the index the compiled search used at the end. A spill index reports the number of flushes and file runs. Temporal `PROPERTIES` build a state graph, which a compiled search moves to files past its memory budget, in the same place. Without `--compact`, the budget is a quarter of `--spill-ram` with `--spill DIR` and a quarter of `N` with `--auto-ram N`. In every other run `WARPSPEC_LIVE_SPILL_RAM` sets it, by default 3/4 of the available memory with `--slots` or `--compact` and 3/16 without. `--compact N --spill DIR` keeps that budget on top of `--spill-ram`. The variable has no effect on safety checks. Neither a GPU's graph nor the interpreter's can spill, so with the variable set a temporal check runs on a compiled CPU search or stops with exit 1, as every temporal check under `warpspec tlc` does.

#### Spill files

One run keeps all its spill files in one place: the visited index, the frontier, the lineage log and a temporal check's graph.

1. `--spill DIR` names the directory. A directory that cannot be made stops the run at the start.
2. Without `--spill`, including under `--auto-ram`, the files go to `v1/spill` in the [cache directory](#warpspec-cache): `--cache-dir`, `WARPSPEC_CACHE_DIR`, `$XDG_CACHE_HOME/warpspec` or `~/.cache/warpspec`.
3. `--no-cache` and a cache limit of 0 change nothing here. The run reads and keeps no cache entry, but its spill files still go to the cache directory, because the system's temporary directory may be in memory.
4. The system's temporary directory takes the files only if there is no cache directory, or if a link or a file stands at `v1` or `v1/spill`.

A search that fits in its budget makes no spill files or directories of its own. A spill directory that cannot be made stops the search with exit 1 and no answer. The files go when the run ends, whether it passes, finds a violation, stops or gets a signal it can handle.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

`--dfid N` and `warpspec tlc -dfid N` check safety on one CPU worker, including the initial state in the bound. N must be at least 2: `check --dfid 1` is a usage error, and `warpspec tlc -dfid 1` stops without an answer (both exit 1). A deadlock is visible only when the search expands the state. `stats.dfid.complete` is true after a passing iteration with no new states. Use `--skip-liveness` to request safety alone. DFID refuses a non-identity `VIEW` because TLC randomizes which state represents a merged view class; identity views are supported. It does not accept fixed slots, a fixed frontier, compact storage, a spill budget, or checkpoints.

Each DFID iteration starts with fresh worker registers. TLC creates them only after it has checked the initial states, so a check whose `Init`, or whose `CONSTRAINT` or invariant on an initial state, calls `TLCGet(i)` or `TLCSet(i, v)` stops with exit 1. TLC ends such a run with a `NullPointerException`. With DFID, `TLCGet("distinct")`, `TLCGet("generated")`, `TLCGet("queue")` and `TLCGet("diameter")` return `-1` from the first assumption through the search. The report gives the actual counts. TLC and WarpSpec skip postconditions during DFID. If an invariant raises an error and another iteration remains, TLC replays the parent. The first failed check in that replay sets the exit code. The trace still ends at the original error.

### Simulation and replay

```sh
warpspec check tests/specs/Jugs.tla --simulate --seed 7 --depth 30 --num-traces 2000
warpspec check tests/specs/Jugs.tla --simulate --seed 7 --depth 30 --num-traces 2000 --replay 141
warpspec tlc -generate num=2,file=walk,stats=off -depth 30 tests/specs/Jugs
```

`--simulate` checks each successor of the chosen action in order before it picks one to follow. `--generate` checks a drawn candidate and retries if a constraint removes it. A compiled walk stops as unsupported, and automatic selection uses the interpreter, when a successor does not fit the encoding. Where an error leaves it unknown what else could be drawn, or a property fails, the compiled walk leaves that behavior to the interpreter, which repeats none of the passing ones. Both check invariants and properties before state and action constraints. If no successor remains, a deadlock ends the run with exit 11 unless deadlock checking is off. A completed sample says nothing about behaviors that were not checked.

If a successor's invariant raises an evaluation error during a compiled CPU walk, WarpSpec repeats the seeded search on the original model to recover the error and trace. The invariant, failing behavior and generated count must agree. The error exits 76 even when a constraint would remove that successor.

Behavior numbers start at zero. Keep the mode, seed, depth, trace count and optional `--aril` unchanged for replay. Use the same WarpSpec version, since another version can draw other behaviors from a seed. Each behavior has its own SplitMix64 stream. A positive aril changes this stream, not the seed for startup. The first failure in behavior order wins, even with several workers. JSON reports the number in `simulation.failing_trace`. Replay cannot reproduce model draws or register writes shared between behaviors. Generation stops if candidate effects cannot be isolated.

Walks use a GPU when one is available and give the same behaviors, counts and counterexample there as on the CPU. `--gpu` requires the GPU: if it cannot walk the model, the command stops with exit 1 and gives the reason in `gpu_ineligible`. Without `--gpu` the walks start again on the CPU. A failure that the GPU meets but cannot settle goes to the CPU in both cases. Use `--cpu` to skip the GPU. Properties, `VIEW`, prints, behavior files, and initial states that a constraint excludes need the CPU. So can a model where evaluating one of several choices raises an error. See [simulating on the GPU](architecture.md#simulating-on-the-gpu).

Use automatic selection or `--cpu-backend interp` for walks that need runtime operations or a `VIEW`. Compiled walks check `PROPERTIES` and take TLC's `-seed`. The interpreter then walks only a behavior that fails one.

Compiled safety checks do not repeat successful behaviors in the interpreter. If a behavior fails, only that behavior is replayed to check the trace. The maximum and mean depths count steps after the initial state in completed behaviors only. Both are zero if no behavior completed.

For `warpspec tlc`, `num` is per worker. A nonpositive count still runs one behavior per worker. With a finite `num`, `file=PREFIX` writes each completed behavior to `PREFIX_worker_id`, with both numbers starting at zero. Use `stats=off` or omit it. Action-flow statistics (`basic` and `full`) are not available. A postcondition can read `TLCGet("stats").traces` after success. Statistics that depend on TLC's own random choices or the scheduling of a failure are not available.

### What runs where

- Compiled checks need a finite layout for each variable. The compiler uses bounds from `Init`, `Next` and invariants such as `x \in S`. It selects the layout before the search. If a value does not fit, automatic selection can retry on the interpreter. A forced CPU compiler stops with an encoding overflow.
- A function that starts as a tuple can lose a key and keep later keys. For example, removing key 1 from `<<7, 8>>` leaves `(2 :> 8)`. A function can gain and lose keys as a bag does, and hold up to 64 different keys over the whole search.
- Metal and NVIDIA GPUs can check liveness if the graph fits in device memory. Liveness needs the CPU with `VIEW` or `SYMMETRY`, or when the model must check states excluded by `CONSTRAINT` or `ACTION_CONSTRAINT`. The CPU also handles temporal properties that require the search to stop at the first finite violation. Automatic selection can fall back to the CPU. `--gpu` stops with exit 1 instead, unless the GPU search already [met a failure](#when-the-cpu-settles-a-gpu-check). Direct PTX kernels check liveness on an NVIDIA GPU, also with `WARPSPEC_CUDA_BACKEND=nvrtc`, where NVRTC compiles the search. NVRTC does not take over a model with temporal properties that direct PTX refuses.
- A plain breadth-first safety check can use the GPU with `VIEW` or `SYMMETRY`. With `VIEW`, use the CPU interpreter for safety simulation and a compiled CPU backend for `--spill`. `--compact` does not support `VIEW` on any backend.
- `--continue`, `--dfid`, checkpoints, coverage, state dumps and runtime operations such as `TLCGet`, `TLCSet` and `Print` need the CPU.
- For a function on a lazy set such as `SUBSET S` or `[S -> T]`, the interpreter tests a lookup key against the original domain and uses that key in the body. After a comparison converts the function to a graph, later lookups see the stored keys and values. A domain saved before conversion does not change. Printing a tuple or record copies its functions; printing a set can convert shared members. If listing can repeat or reorder keys and the graph does not establish the lookup result, the check stops without an answer.
- A tuple on the left of a comparison and membership in a Cartesian product try tuple conversion first. If that fails, they request the function graph. Sequence operators and membership in `Seq(S)` do not use this fallback. A lazy function with multiple arguments is not a sequence, even if its graph is empty.
- The interpreter distinguishes a tuple from a function on `1..n` when binding `<<a,b>>`. Quantifiers and set maps require a two-element tuple. Filtering a listed set or building a function graph requires a tuple but uses just its first two elements. A lazy filter, `CHOOSE` and direct function application can also bind a function on `1..2` by converting it to a tuple.
- A lookup in a function decoded by `FromCBOR` searches the normalized keys in order up to 31 keys, then uses binary search from 32 keys onward. If a comparison fails, the interpreter reports the error at that lookup. For example, a record compared with a tuple can fail before the search reaches a matching tuple.
- A constant function used only for direct lookups can run on multiple workers and compiled backends. If startup keeps a shared lazy function, the interpreter uses one worker, and a compiled backend compiles its definition again. The compiler stops without an answer at a lookup with a longer key, or at an `EXCEPT` or a test of `DOMAIN F` at a key that cannot be compared with the bounds, if only the order of evaluation tells whether an earlier use converted the function. It answers if no expression of the check can convert the function, or if one always does first, as in `F = F /\ [F EXCEPT ![m] = 1][{}] = 0`.
- A function of several arguments takes the first parts of a longer key until something converts it to a graph. With `F == [i \in SUBSET {1}, j \in {1} |-> 0]`, `F[<<{}, 1, 2>>]` is `0`, but after `F = F` it is an error. The interpreter follows these conversions in the order of TLC with one worker. It stops without an answer for a recursive function that startup keeps, and for a function it had to build before TLC would. A compiled backend also answers where the function is constructed in the application itself.
- When searching for initial states or successors, each use of an action `LET` creates a fresh function. A `LET` in a value expression or an `ENABLED` witness shares the function, as does an operator argument. A comparison can change which domain a later lookup sees in these shared bindings.
- An `EXCEPT` checks the key even on an empty lazy domain. The compiler declines an update if it cannot recover the original bounds. If it cannot tell whether the function was converted, it stops only at a key that one form rejects and the other ignores. It also declines a possibly empty multi-argument lazy function if the graph would lose its arity.
- The check stops without an answer if formatting an invalid `EXCEPT` key would convert a shared function and change the result on replay. It also stops if a tuple belongs to the domain but has the wrong number of parts for a single tuple parameter. TLC can return Java null in this case. A tuple outside the domain still gives a domain error.
- TLC's state counters while states are explored, such as `TLCGet("distinct")`, are refused. A `POSTCONDITION` reads the finished run's counters.
- A constant definition that reads `TLCGetOrDefault` before the checker starts keeps the default value. A direct call in an `ASSUME` sees earlier register writes. A `POSTCONDITION` reads its own writes before the final search values. If a required final register is unavailable, the check stops without a verdict.
- A startup definition such as `Dropped == TLCSet("s:k", 3)` can return `TRUE` before a checker exists. It leaves the named register unset. A direct `ASSUME TLCSet("s:k", 3)` writes the register. A numbered register write that cannot run at startup runs when the definition is used. With `CONSTANT C <- Dropped`, each use of `C` runs the write again. It does not read the saved value of `Dropped`. The same rule applies to register reads: a substituted `TLCGetOrDefault` reads the current value at each use. When a configuration entry selects a definition, it evaluates the written body. For example, after `C <- D`, `INVARIANT D` checks the body of `D` on each state. An invariant that refers to `D` inside its body still reads the saved value.
- Startup checks invariants, behavior and properties before constraints. A `CONSTRAINT` or `ACTION_CONSTRAINT` that startup computes as `TRUE` is dropped. The search never evaluates it again, so what it prints appears once. Only active checks require behavior. A model with no variables and only constant checks that evaluate to TRUE can run its assumptions and finish with zero states. `--simulate` and `--generate` stop on such a model with exit 1 and no verdict, after its startup output, since it has no behavior to walk (TLC exits 255). If Init produces a state but no next action is available, evaluation stops with exit 75 unless an active check already required a next predicate.
- Startup evaluates `SYMMETRY` before assumptions. It must be a listed set, such as `Permutations(S)`, and each member an explicit function. Function sets such as `[S -> S]`, and members that are records or tuples such as `[a |-> 1]`, are refused. TLC compares the set's size with the operands its definition is written with ([VIEW and SYMMETRY](#counterexamples-view-and-symmetry)). Where there are none to compare, as in `{}` or a name alone such as `Sym == P`, a set of fewer than two functions is refused, since TLC crashes on it. So is a definition that is no operator application, such as `LET z == 1 IN Permutations(S)`. Larger sets require permutations of model values. Output from completed startup operations appears once, even when a later configuration error stops the check.
- `_POSSIBLE` needs an exported predicate. A private name can be an invariant but cannot be imported by the generated tracking module (exit 150). If loading that module would undo a scoped replacement of a Java method, the check stops with exit 1 and no verdict.
- `_POSSIBLE` is counted only by the CPU's breadth-first search, in memory or with `--compact` and `--spill`. `--gpu`, `--simulate`, `--generate`, `--continue` and `--dfid` are refused with it. So is `--recover`, as a checkpoint does not hold the counts. What depends on TLC's exploration order, worker timing or prints as it explores is refused rather than guessed (see [architecture.md](architecture.md#_possible)).
- Without `-fp` and `-seed`, TLC picks its fingerprint polynomial and a search's seed at random, so a spec that reads `TLCGet("config").fingerprint` or `.seed` is refused until `-fp N` (0 to 130) or `-seed N` gives it; the other fields, such as `.mode` and `.worker`, still read. A simulation's seed is always known: the one given, or the one warpspec picks and prints. `.install`, where TLC is installed, is always refused, and so is the whole `TLCGet("config")` record.
- At startup, `RandomElement` on integer intervals and normalized sets containing only integers or only booleans uses TLC's Java random sequence under `-seed N`. The simulation aril does not advance this sequence. Every CPU and GPU backend checks the values startup drew, and `ALIAS`, `-view` and `POSTCONDITION` reuse them. Replay stops if the operation, evaluated arguments, or number of draws differs from startup. A seeded draw that cannot preserve TLC's order stops the check.
- Simulation checks temporal properties on each completed behavior, including stuttering at every state. It reports the first failing cycle that TLC finishes checking, not the shortest prefix, and names every property that cycle violates. An error evaluating a temporal property shows the whole behavior and exits 255, unless an earlier part of the properties is already violated. Under `SYMMETRY` a cycle returns to the same state, not only to a state of the same symmetry class. Temporal simulation with `VIEW` stops with exit 1. A `SPECIFICATION` with no next-state action gives a walk no step: it deadlocks on its first state (exit 11), or passes with deadlock checking off.
- In a `SPECIFICATION`, a named non-boolean constant is a configuration error (151). A numeric expression that TLC reaches as an initial predicate is an evaluation error (75). If an initial Cartesian product exceeds `-maxSetSize` when TLC fingerprints it, the generated count includes that state but the distinct count does not.
- Under `-simulate -seed N` or `-generate -seed N`, TLC's simulator draws an action and then one of its successors from its Java random sequence for `N`, which warpspec's walks do not reproduce, so a seeded walk that reaches a draw is refused with exit 1 on every backend. Under `-simulate` that is more than one initial state, more than one kept successor of a lone action, or a step where several actions of Next give more than one successor or error in all. Under `-generate` any step with more than one successor or error is a draw. A walk that meets none has TLC's answer for every seed; without `-seed` the walk is warpspec's own, one TLC could make. A negative seed prints as TLC prints it.
- `-maxSetSize N` bounds how many successors one action may generate as TLC recovers a counterexample, including the last step (1,000,000 by default); past it the trace stops with TLC's `Too many possible next states` error, as TLC's does. A false invariant on the first copy of a wide fork still gives exit 12 and the counts at that copy. A counterexample whose earlier state TLC would recover by fingerprinting an initial state or a successor the CONSTRAINT pruned, under a VIEW or SYMMETRY, is refused (exit 1).
- A `_POSSIBLE` predicate TLC may have failed on before the violation or error the search found, where warpspec cannot tell, stops the check (exit 1) rather than reporting what TLC may not.
- With `_POSSIBLE`, the verdict, its trace and the totals are those of the failure one-worker TLC meets first, a deadlock or an invariant later in the cfg included, as the witnesses are.
- warpspec checks a spec as TLC does when run with `-Dtlc2.tool.impl.Tool.cdot=true`, which TLC needs to evaluate action composition (`\cdot`). So `TLCGet("-Dtlc2.tool.impl.Tool.cdot")` reads `"true"`, and `TLCGet("-D<name>")` of any other user property reads the key itself, as TLC does when the property is not set. A JVM-owned system property such as `java.version`, `os.name` or `user.dir` (any name under `java.`, `javax.`, `jdk.`, `sun.`, `com.sun.`, `os.`, `user.`, `file.`, `path.`, `line.`, `native.`, `stdin.`, `stdout.`, `stderr.`, `jvmci.` or `awt.`) has an effective value determined by the JVM regardless of `-D`, so reading it always exits 1 with an error. A TLC-owned property (`tlc2.`, `tla2sany.` or `util.` other than `tlc2.tool.impl.Tool.cdot`) also exits 1 unless `-D` sets it. `TLCGet("-D")`, with an empty name, is TLC's evaluation error, as Java's `System.getProperty` raises one. Under [`warpspec java`](#warpspec-java), the `-D` options of the command line and of the JVM's environment variables set user and TLC properties.
- `x' \in S` (and `x \in S` in `Init`) yields each member as TLC's enumeration of `S` does. A union TLC leaves unbuilt, such as `{<<1,0>>} \cup ({1} \X {0})`, yields a member once for each operand that holds it, and each repeat counts as one more generated state, in `Init` too. For example, `UNION {{0,1},{1,2}}` yields `1` once, but `UNION {{0,1},1..2}` yields it twice because the second set is an interval. Generation stops as unsupported (exit 1) when that count depends on something only TLC's run decides. That includes a union shared through an argument or `LET`, or through a constant definition whose set may repeat members (TLC computes it once, and any use that builds it in place, such as a count, a comparison or `TLCEval`, changes what later walks meet), and a variable's unbuilt union enumerated after another use of it (an alias such as `a' = s'`, a count or comparison, or an earlier disjunct whose successors TLC fingerprints). It also includes a set form the generator cannot classify, such as a recursive operator whose arguments change form as it recurses.

### Output

`--json` prints one object on stdout. It carries a `schema_version`, and [schema/check-v1.json](schema/check-v1.json) is its JSON Schema: every field, its type and when it is null.

`backend` and `cpu_backend` identify the search that ran. Both are null if the check ended before search. `notes` records the requested backend and any fallback reason. A stopped check keeps startup prints exactly once, even on a runner fault, but no final totals or verdict. An encoding overflow can include the path and partial counts in `compiled_bfs`. A full table keeps prints up to the stop. If a postcondition caused the stop, `postcondition` describes that check. A false postcondition after an invariant violation does not replace the invariant or its trace.

The times are in seconds, and each part has one field:

| Field | What it measures |
| --- | --- |
| `stats.seconds` | The search alone, from its first initial state to its answer, with its check of the temporal properties. `distinct_per_s` and `generated_per_s` divide by it, as `simulation.states_per_s` divides by `simulation.seconds`. It is the same on a cold and a warm cache |
| `timings.search_s` | The same number, or 0 when the check stopped without an answer |
| `timings.generate_s` | Compiling the spec to a model, 0 when the cache had the model or the interpreter answered |
| `timings.build_s` | Compiling the model to machine code or GPU kernels, with any code the search called for only once it ran. 0 when the cache had all of it or the interpreter answered |
| `timings.run_s` | The engine that answered, from its start to the report: the search, the trace and the checks after it |
| `timings.total_s` | The whole check |

After `--recover`, `checkpoint.seconds_total` adds the time the search took before the checkpoint to `stats.seconds`. `TLCGet("duration")` counts whole seconds from the start of the run, so it includes `ASSUME`s and compilation.

When `cache` is present and not null, `cache.hit` tells you whether the check reused compiled code. `cache.inputs_hit` is always false, even when the check skipped startup.

<<<<<<< HEAD
The text report's first line names the spec, the cfg and where the check ran, such as `warpspec 0.5.0: checking Spec.tla with Spec.cfg on the CPU (8 threads) with the Cranelift JIT`. A check that stops without an answer has no such line.

A search that runs longer than 2 seconds shows its progress on stderr. Each report gives the depth, generated and distinct states, states on the queue, the rate and the engine that searches: `[interpreter]`, `[Cranelift JIT]` or `[rustc runner]`. The clock starts at the search's first count, so it leaves out compiling the model. The display updates each second on a terminal. Redirected output gets a line every 10 seconds. Set `WARPSPEC_PROGRESS_INTERVAL=SECS` to change both the first delay and the interval. `--json` and `--quiet` suppress live reports. A GPU search reports its counts only when it ends.
||||||| 3e86a7b80
A search that runs longer than 2 seconds shows its progress on stderr. Each report gives the depth, generated and distinct states, states on the queue, the rate and the engine that searches: `[interpreter]`, `[Cranelift JIT]` or `[rustc runner]`. The clock starts at the search's first count, so it leaves out compiling the model. The display updates each second on a terminal. Redirected output gets a line every 10 seconds. Set `WARPSPEC_PROGRESS_INTERVAL=SECS` to change both the first delay and the interval. `--json` and `--quiet` suppress live reports. A GPU search reports its counts only when it ends.
=======
A search that runs longer than 2 seconds shows its progress on stderr. Each report gives the depth, generated and distinct states, states on the queue, the rate and the engine that searches: `[interpreter]` or `[Cranelift JIT]`. The clock starts at the search's first count, so it leaves out compiling the model. The display updates each second on a terminal. Redirected output gets a line every 10 seconds. Set `WARPSPEC_PROGRESS_INTERVAL=SECS` to change both the first delay and the interval. `--json` and `--quiet` suppress live reports. A GPU search reports its counts only when it ends.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

With `--simulate` or `--generate`, a compiled CPU run reports the behaviors walked and states generated instead. GPU and interpreter walks report counts only when they end.

The interpreter reports counts during serial and parallel breadth-first searches. Counts include only work the search has accepted. They can stay the same while workers process a batch. If automatic selection leaves a model to the interpreter, the first report gives the reason. If a search restarts after progress appears, the CLI names the new engine and explains the count reset before the next progress report or the final totals. Reports end before the answer starts, and a check that stops without an answer has no totals even if it showed counts.

If a caller reads stdout before stderr, a full stderr pipe can cause `check` to omit progress lines and notes. The verdict and totals still go to stdout.

For example, [SymView](../tests/specs/tier0/SymView.tla) uses a `VIEW` that includes a variable changed by `SYMMETRY`. TLC applies the view to the least state in each symmetry class, and so does WarpSpec on every backend.

When symmetry moves several variables, WarpSpec can check a view that keeps all of them unchanged in tuples or records. For example, if only `x` and `y` move, `<<x, y>>` can omit a counter and `[a |-> x, b |-> <<y, c + 1>>]` can use a fixed variable `c`. A view can also ignore all moving variables. The check stops if the view keeps only some of them, uses one in a calculation or test, or reads checker context or causes effects. With a lazy filter beside another variable that moves, the interpreter stops, and a compiled check answers only if nothing it evaluates can tell whether TLC has listed the filter.

TLC applies a `SYMMETRY` only if its set has more members than the outermost operator of its definition is written with arguments, and otherwise warns that the set "contains less than two elements". WarpSpec follows this rule: `{f, g}` reduces nothing, while `Permutations(S)` does. A cfg value for `P` does not change the arguments that `Sym == P(1)` is written with. The set must still list functions. WarpSpec stops without an answer on a set such as `{1, 2}`, `{<<a>>}` or `[S -> S]`, where TLC exits 255.

The number of permutations a `SYMMETRY` generates is not limited by itself. Model values that permutations move together, such as the members of `A` in `Permutations(A) \cup Permutations(B)`, form one independent set, and each independent set can have up to 40,320 permutations (8 model values permuted in every way). Sets that overlap, or that one permutation moves at once, count as one. If a value of the state relates model values of two independent sets, such as a set of pairs in `A \X B` or a function in `[A -> B]`, the limit of 40,320 holds for the whole group. A set, sequence or function over `A \cup B` relates none, and neither does a pair of one `A` and one `B` stored as a variable of its own. Past a limit the check stops with exit 1 and gives the number of permutations.

`SYMMETRY` assumes that every invariant gives the same result on all states of a symmetry class. WarpSpec does not check this. Like TLC, it evaluates each invariant on the first state it meets in a class, so an invariant that names one of the permuted values, such as `x # a`, can pass although another state of the class violates it. Check such an invariant without `SYMMETRY`.

On Unix, SIGTERM during an interpreter search prints the last complete set of partial counts to the progress stream if it is writable. If a pipe is full, the process skips the line and exits without waiting for a reader. The shell reports status 143. There is no verdict or checkpoint. `--quiet` and `--json` suppress these counts too.

### Dumps and coverage

A check writes these files only once it has an answer. A check that stops, whether refused, over a limit or on a fault, leaves the destination as it was and adds nothing to the report. A file it cannot write stops the check as a runner fault (exit 1, `error.reason` `fault`) with no answer.

WarpSpec clears a `-userFile` before the model first writes to it at startup. Before a startup process such as `IOExec` runs, WarpSpec clears all user logs it has not already cleared, even if the check later stops. A refusal before any startup write, print or process leaves the logs untouched. Later prints start at byte zero and leave any remaining bytes intact.

An `ASSUME` can run a process at startup. If a constant substitution such as `C <- Prep` reaches a process call, WarpSpec stops before launching it. TLC can launch the process both during substitution and at each use of `C`. WarpSpec also refuses process calls in `Init`. An unused definition or a branch that never runs starts no process.

If a user log or a pending file write fails, the check restores the previous state dump. A `-userFile` that is a regular file then holds only the startup prints. A pipe or a device takes the search's prints after the other files are written, so if it fails, those files stay. A failed state dump prevents pending file writes. A read-only counterexample file gives a fault in `check`. In `tlc`, the trace postcondition fails and the violation and state counts remain in the report.

If a specification calls `JsonSerialize` in a postcondition, denied access fails that postcondition. Earlier writes still take effect when the check returns a verdict.

<<<<<<< HEAD
`--dump-dot`, `--dump-states` and `--coverage` run on the CPU and follow the search order of one TLC worker. Automatic selection uses the JIT as for a plain check. The JIT and the rustc runner log the steps of the search in memory and write the files after it. The interpreter writes a dump as it searches. TLC writes some sets by their definition, such as `1..3`, and a compiled search keeps only their members. Where a dumped state has a set that TLC may write so, automatic selection runs the check on the interpreter, which keeps the notation. A forced `jit` or `rustc` lists the members (`{1, 2, 3}`).
||||||| 3e86a7b80
`--dump-dot`, `--dump-states` and `--coverage` run on the CPU and follow the search order of one TLC worker. Automatic selection normally uses the interpreter, which writes the dump as it searches. With a spill budget or a fixed frontier it uses the JIT. The JIT and rustc runner retain the graph in memory and write it after the search. A compiled dump can show an interval such as `1..3` as the equal set `{1, 2, 3}`. Use `--cpu-backend interp` to preserve interval notation.
=======
`--dump-dot`, `--dump-states` and `--coverage` run on the CPU and follow the search order of one TLC worker. Automatic selection normally uses the interpreter, which writes the dump as it searches. With a spill budget or a fixed frontier it uses the JIT. The JIT retains the graph in memory and writes it after the search. A compiled dump can show an interval such as `1..3` as the equal set `{1, 2, 3}`. Use `--cpu-backend interp` to preserve interval notation.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

None of the three takes `--compact`, `--slots`, `--continue`, `--dfid`, `--simulate`, `--generate`, `--checkpoint` or `--recover`. A check writes one of the two dumps, and `--coverage` runs beside either.

When an evaluation error stops `Init`, the state or DOT dump includes the initial states already kept. If an invariant or property raises the error, the dump includes the state being checked. An initial state that violates a check, is incomplete or cannot be printed leaves the dump empty. These rules also apply to `warpspec tlc -dump`.

`--coverage` prints two numbers for each row, `distinct:generated`, and `--json` gives them in the fields of those names. They are TLC's numbers:

- For an action, `distinct` counts the distinct states it found. `generated` counts every state it gave, including a successor a constraint prunes (`coverage_constraint_pruned` is their number for the run).
- For `Init`, `distinct` counts every state `Init` gave, including repeats and the ones a `CONSTRAINT`, a `VIEW` or a `SYMMETRY` drops. `generated` adds the candidates it rejected: every variable had a value, and a later conjunct was false. With `Init == x \in {a, b}` under `SYMMETRY Permutations({a, b})`, the row reads `2:2` although the check keeps one state.

Both count the states TLC generates again when it checks temporal properties, rebuilds a counterexample or replays an error, so a row can exceed the check's totals. After a temporal violation the counts belong to the counterexample shown. An action whose disjuncts TLC lists apart gets one row.

When a check finds a failure, the dump and the totals stop at the same step. With a temporal property that is more than a state invariant or an action property, `--dump-states` writes each expanded state again after its successors, as TLC's `-dump` does. The report's `dump_states.states` counts every state written, so it includes them.

Under an `ALIAS`, `--dump-dot` and `warpspec tlc -dump dot` label each state with the value of the `ALIAS`, as TLC does. The tooltip keeps the variables. TLC evaluates the `ALIAS` once for each distinct state, before it checks the state's invariants, and its prints and register writes count. Where the `ALIAS` fails on a state, the label is the state's variables with the error as `_ALIASEvalError`. Where it gives no record, the label is the variables. Automatic selection runs the check on the interpreter. A forced `jit` or `rustc`, and `--spill`, label the graph too if the `ALIAS` reads only the state and `TLCGet("level")`, and stop with exit 1 otherwise. An `ALIAS` that reads `Trace`, or whose `_format` TLC cannot apply, stops the check. `--dump-states` writes the variables, as TLC does.

`--dump-trace-json` and `--dump-trace-tla` write a file for a violation or a deadlock, through the cfg's `ALIAS`. They write none when the check passes or when the spec fails to evaluate. The TLA+ module takes the file's name, so name the file with letters, digits and underscores. Under `--json`, `trace_dumps` lists the files written. A file appears whole or not at all: if the check stops because a write fails, the paths keep what they held before. A trace through an action called with an operator, or a temporal property's finite violation under an `ALIAS`, stops the check instead of writing a file TLC would write otherwise. Neither option, nor `--diff-trace`, works with `--simulate` or `--generate`, on the CPU or a GPU.

### Output paths

`check`, `gen` and `warpspec tlc` stop with exit 1, before they write anything, when a file they would write

- is the spec, the cfg or a module the spec names, including one it names after a missing module,
- is where the spec looks for a module or a Java class it finds elsewhere, such as a new `Naturals.tla` beside the spec, which the next run would load instead,
- or is another file the same command writes.

The error names the option and the file. Files are compared, not their spelling, so a relative path, a symbolic link, a hard link or other letter case on a file system that ignores it makes no difference. The rule covers `--dump-dot`, `--dump-states`, `--dump-trace-json`, `--dump-trace-tla`, TLC's `-dump`, `-dumpTrace`, `-userFile` and `-simulate file=`, and every file `gen` writes, such as its manifest beside `OUT`. It does not cover files the spec itself reads or writes through `IOUtils`. An output of an earlier run is replaced.

### Can it run on the GPU?

`warpspec check Spec.tla --gpu-report` says whether the GPU compiler accepts the spec, without checking it:

```text
$ warpspec check tests/specs/GpuReportBlocked.tla --gpu-report
GPU eligible: no (CUDA): 2 blockers
  - variable `q` holds handles into the interned-value arena (GpuReportBlocked.tla:7:10)
    to run on the GPU: bound `q`'s shape: give it values of one kind in every state, with the same fields in each record and the same domain in each function, so it packs into the state
  - `PrintT` is a CPU-only runtime builtin: it prints as states are explored, which the CUDA kernels do not (GpuReportBlocked.tla:11:12)
    to run on the GPU: remove the PrintT calls
device: none usable: no NVIDIA GPU found (the CUDA driver sees none)
  to use a GPU here: check that CUDA_VISIBLE_DEVICES leaves a GPU visible and `nvidia-smi` lists it
```

The report is for the GPU that a check on this system uses: Metal on macOS, CUDA elsewhere. `--gpu-report=cuda` and `--gpu-report=metal` ask for one of them on any system, and need the `=`. The first line names the GPU the report is for, as does `backend` under `--json`. A Linux machine therefore gives the answer a Mac would.

`GPU eligible` says what the compiler accepts, not that a GPU is present or that a check on it gives an answer. The `device` line says whether this machine has such a GPU. A CI runner without a GPU can therefore still check that a model is eligible. The report lists known blockers from settings, the configuration and the spec, with source locations and suggested changes where available.

The flags that shape a check count too. Each flag that keeps the search on the CPU, such as `--continue`, `--fp128`, `--auto-ram` or `--spill` without `--compact`, is a blocker of its own. So is `--compact` for a spec with a `VIEW` or with temporal properties. The flags that [size a GPU search](#sizing-a-gpu-search) are not. With `--simulate` the report is about random walks, and `--skip-liveness` leaves out the temporal properties. A flag combination that a check refuses stops the report with the same message. On NVIDIA the report is for the kernels a check would use, which are the direct PTX ones unless `WARPSPEC_CUDA_BACKEND` says otherwise. `--gpu-report=metal` ignores that variable.

A spec with no behavior, such as one of `ASSUME`s alone, has nothing to search, so only the flags can block it. A check of it ends at startup and uses neither a GPU nor a CPU search.

Some blockers appear only after others are fixed, because the model cannot be prepared for the GPU until then. The report stops where a check would start compiling kernels. A model that the GPU compiler refuses, or a search that outgrows the GPU's memory, is therefore reported as eligible, and a check of it goes to the CPU with that reason.

If a model is over a size limit you can raise, the hint gives the value that admits it, such as `raise --max-code-mb to 20`. Other GPU blockers can still apply. A variable whose values have no fixed layout gets a hint about its bounds.

The report never prints what the spec's `Print` calls print, writes its files or starts its processes. It skips a CSV, JSON or CBOR write in an `ASSUME` or a constant, but still tries whether the file can be opened. If startup needs a process, another kind of write, or a later read or directory that could depend on a skipped write, the report stops with a usage error (exit 1). A spec or cfg that stops a check, such as a parse error or a false `ASSUME`, stops the report with the same message and exit code, but without anything the spec printed (with `--json`, `prints` is empty); otherwise the report exits 0, whatever it finds. `--json` prints it as one object ([schema](schema/gpu-report-v1.json)): `eligible`, the `blockers` in the same form as a check's `gpu_ineligible`, and `device` with `usable`, `name` and, when none is usable, its `blocker`.

`--gpu-report` cannot be combined with the flags that choose how a check runs or what it writes: `--cpu`, `--gpu`, `--cpu-backend`, `--install-nvrtc`, `--auto-ram`, `--build-only`, `--dfid`, `--generate`, `--replay`, `--checkpoint`, `--recover`, `--coverage`, `--dump-dot`, `--dump-states`, `--dump-trace-json`, `--dump-trace-tla`, `--diff-trace`, `--no-trace` and `--trace-limit`.

### Counterexamples, VIEW and SYMMETRY

Membership in a powerset TLC keeps lazily can raise an error even when membership in a list of the same subsets returns false. `m \in SUBSET {1}` fails for a value that is not a set, and `{"a", 2} \in SUBSET {1}` fails because `"a"` cannot be compared with `1`. The same rule applies to a stored `SUBSET S` and to any lazy set that tests through one, such as `A \X SUBSET S`, `[A -> SUBSET S]`, `Seq(SUBSET S)`, a union with a powerset or a filter over one. Including the set in a `VIEW` does not change the rule.

Any other set TLC keeps lazily is tested through the sets it was built from too, and comparing the value with a member the result does not list can raise the same error. For `y = {p \in {1} \X {1} : p[1] = 2}`, which lists nothing, `<<"a", 1>> \in y` can fail because TLC compares `"a"` with `1`. This holds for a filter, `\cap`, `\`, a product, a record set, a function set and a union over one, and for `\in`, `\notin`, `\subseteq`, `\cap`, `\` and an application of a function on the set.

Compiled checks keep these tests when the tested value is proven comparable with every member TLC may compare it with, listed or not. Type checks such as `p \in Node \X SUBSET Node` and `s \in Quorum` can therefore compile when the values are subsets of the right kind, and `<<1, 2>> \notin edges` compiles for `edges = {e \in {1, 2} \X {1, 2} : FALSE}`. Otherwise, automatic selection uses the interpreter when the storage mode permits it, and an explicit compiled backend stops without a verdict. Without a `VIEW`, this can also happen when a variable is assigned sets that hide members of kinds TLC cannot compare, such as a filter that keeps nothing over `{1} \X {1}` in one step and over `{"a"} \X {1}` in another. With or without one, it happens when a model value is tested in an empty product with a powerset factor. An explicit set such as `{{}, {1}}` uses ordinary membership. For a stored filter such as `{i \in SUBSET {1} : TRUE}`, compiled checks accept `{1} \in y` and decline `m \notin y` for a model value `m`, whether or not the view includes `y`.

Invariant, deadlock and `[][A]_v` violations print a shortest counterexample, and liveness violations print the lasso's stem and cycle. Each state prints through the cfg's `ALIAS` when it names one, as TLC prints it.

An ALIAS record replaces the displayed variables for that state. A non-record leaves the variables visible. A caught evaluation error also adds `_ALIASEvalError`. Later states still use the ALIAS. A string field named `_format` controls how the other fields print. A format Java rejects does not change the verdict or the exit code. `warpspec check` shows such a state by its variables and gives the reason before the trace, or in `alias.error` with `--json`. `warpspec tlc` prints the states before it and then TLC's exception, as TLC does. TLC itself exits with the code of that exception on an initial state (75), on a lasso (1), in a simulation (255) and with `-continue`, where `warpspec tlc` keeps the code of the violation it found.

An ALIAS that recurses without end overflows Java's stack in TLC. WarpSpec reports it the same way: the verdict and its exit code stand, `alias.error` names the operator, `warpspec tlc` ends the trace with the `StackOverflowError`, and no `POSTCONDITION` runs. If the recursion prints or writes as it goes, Java's stack decides how often, so the check stops without an answer.

With `--json`, the displayed fields appear in `vars` and `tla`. The original variables stay in `unaliased.vars` and `unaliased.tla`. Read `tla` to distinguish equal sets such as `1..2` and `{1, 2}`. Both have the JSON value `[1, 2]`. The report lists ALIAS warnings with the affected state numbers.

The cfg's `POSTCONDITION`s are checked once the search is done. A search that stops on an error also checks them when TLC does: with deadlock checking on, the error came from evaluating `Next` on a state with no successors yet, and TLC goes on to check that state for a deadlock. They read the totals at the error and a `CounterExample` with `console |-> FALSE`. Its `_POSSIBLE` predicates, state predicates and actions the search must witness at least once, are counted as TLC counts them, with TLC's error and exit code 10 for one never witnessed.

Under `SYMMETRY`, the checker uses one state per symmetry class for safety and counts. It checks temporal properties on the full graph. This can require more memory, but a cycle of classes need not describe a real behavior. Like safety checks, liveness checks under `VIEW` explore one representative per view, so a view that merges states with different successors can hide invariant or temporal violations. A pass requires agreement on temporal predicates for observed aliases that remain in any check; every reported violation must replay against the unreduced specification with matching state, action and fairness predicates. It follows up to 64 trips around the view cycle to find a repeated concrete entry. Earlier trips become part of the stem. The closing step must return to the exact state that starts the cycle, even with `--no-trace`. One case needs no repeated state: a trip that only puts the same entries behind a prefix that all the logs it changes share and moves integers, each by an amount of its own, held by a variable or at one key of a function, in a model without constraints, where neither `Next` nor a temporal predicate can tell how long that prefix is or how far the integers have moved. `Len(a) < Len(b)`, the entry `a[Len(b) + 1]` past the prefix, the last entry `a[Len(a)]`, `n = m` for two counters that move alike, `c[p] = d[p]` for two functions of them, and `2 * n = m` where `m` moves twice as fast cannot. `Len(a) < 300`, `n < 300`, `n % 2`, and `n < m` or `c[1] < c[2]` for counters that move by different amounts can. Every later trip then goes the same way, so the check reports the cycle after one trip, as TLC does, or after two where the first starts from empty logs and something reads their last entry. “Back to state” then names a state with the same view, whose logs are shorter or whose counters differ. A step hidden by the view cannot count as a fair action when the trace stutters. If replay fails, the check stops without an answer. An empty symmetry group such as `Permutations({})` does not change this rule. With both `VIEW` and active `SYMMETRY`, temporal properties stop the check without an answer (exit 1, `unsupported`). Use `--skip-liveness` for safety only.

An internal failure stops the check with exit 1. In JSON, `error.kind` is `runner` and `error.reason` is `fault`. Automatic selection does not retry a failed search or discard damaged evidence.
On the CPU, `SYMMETRY` compares the contents of interned sequences, sets, records and functions, not their storage numbers. Only values that reach fingerprinting need comparable images. An empty queue can pass even if a possible entry would cause a comparison error. Safety simulation walks concrete states. Simulation checks temporal properties on those states too, so symmetry refuses none of them. If the result depends on which comparison TLC makes first, the compiled check can stop without a verdict.

### Options

| Flag | |
|---|---|
<<<<<<< HEAD
| `--cpu`, `--gpu` | Pick the CPU, or the GPU (Metal on macOS, otherwise an NVIDIA GPU); `--gpu` stops with the reasons when the model cannot run there |
| `--gpu-device N` | The NVIDIA GPU to check on, numbered as CUDA numbers them after `CUDA_VISIBLE_DEVICES` (default 0). Metal takes only 0 |
| `--install-nvrtc` | Download [NVRTC](#nvrtc) without asking if an NVIDIA check needs it and the machine has none |
| `--cpu-backend auto\|jit\|interp\|rustc` | Select a backend (default `WARPSPEC_CPU_BACKEND` or `auto`). `auto` can use the interpreter, GPU or Cranelift JIT. Add `--cpu` to exclude the GPU. Each other choice selects that CPU engine directly. `cranelift` is an alias for `jit`. `WARPSPEC_CPU_BACKEND` also accepts `interpreter` and `tier0` for `interp`, and `rust` for `rustc`. |
| `--threads N\|auto` | CPU threads (default `auto`, one per core). Giving more than one also sets the number of TLC workers the spec sees. By default the spec sees one worker on any machine. On a GPU only a CUDA search with `--spill` uses these threads |
||||||| 3e86a7b80
| `--cpu`, `--gpu` | Pick the CPU, or the GPU (Metal on macOS, otherwise NVIDIA GPU 0); `--gpu` stops with the reasons when the model cannot run there |
| `--cpu-backend auto\|jit\|interp\|rustc` | Select a backend (default `WARPSPEC_CPU_BACKEND` or `auto`). `auto` can use the interpreter, GPU or Cranelift JIT. Add `--cpu` to exclude the GPU. Each other choice selects that CPU engine directly. `cranelift` is an alias for `jit`. `WARPSPEC_CPU_BACKEND` also accepts `interpreter` and `tier0` for `interp`, and `rust` for `rustc`. |
| `--threads N\|auto` | CPU threads (default `auto`, one per core). Giving more than one also sets the number of TLC workers the spec sees and keeps the search on the CPU. The default leaves the GPU available, and the spec sees one worker on any machine |
=======
| `--cpu`, `--gpu` | Pick the CPU, or the GPU (Metal on macOS, otherwise NVIDIA GPU 0); `--gpu` stops with the reasons when the model cannot run there |
| `--cpu-backend auto\|jit\|interp` | Select a backend (default `WARPSPEC_CPU_BACKEND` or `auto`). `auto` can use the interpreter, GPU or Cranelift JIT. Add `--cpu` to exclude the GPU. Each other choice selects that CPU engine directly. `cranelift` is an alias for `jit`. `WARPSPEC_CPU_BACKEND` also accepts `interpreter` and `tier0` for `interp`. `rustc` was removed in 0.5.0 and exits 1 from the flag or the variable. |
| `--threads N\|auto` | CPU threads (default `auto`, one per core). Giving more than one also sets the number of TLC workers the spec sees and keeps the search on the CPU. The default leaves the GPU available, and the spec sees one worker on any machine |
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
| `--simulate`, `--generate` | Sample behaviors instead of exploring all states. Use `--num-traces N` (alias `--traces`, default 10000), `--depth N` (default 100, `-1` for no bound), `--seed N` and `--aril N` (default 0). With a seed, `--replay N` selects one behavior by its zero-based number. See [simulation and replay](#simulation-and-replay). |
| `--dfid MAX_DEPTH` | Depth-first iterative deepening over behaviors of at most `MAX_DEPTH` states (at least 2), as TLC's `-dfid` does (CPU) |
| `--continue` | Keep searching past violations, then report each failure with a shortest trace, as TLC's `-continue` does (CPU) |
<<<<<<< HEAD
| `--checkpoint DIR`, `--recover DIR` | Save a compiled CPU safety search without runtime effects on a timer and on Ctrl-C or SIGTERM (exit 3). Use `--checkpoint-interval N` for a minimum of N seconds between saves (default 300, zero saves every level). Resume with either CPU compiler. Keep the complete directory, including `arena.bin` when present. |
| `--slots N`, `--compact BUCKETS` | Limit the visited table to N discoveries, or use a compact set of 64-byte buckets. With both options, N limits discoveries per level, or per expanded state when `--spill` is given too. A search finishes the level in which it passes N, so it reports TLC's failure from that level, and stops with `table full` and no answer where the level has none. That level can take the table past N. Without `--compact`, a CPU check of an initial-state or `[][A]_v` property ignores `--slots`. Both also [size a GPU search](#sizing-a-gpu-search) |
||||||| 3e86a7b80
| `--checkpoint DIR`, `--recover DIR` | Save a compiled CPU safety search without runtime effects on a timer and on Ctrl-C or SIGTERM (exit 3). Use `--checkpoint-interval N` for a minimum of N seconds between saves (default 300, zero saves every level). Resume with either CPU compiler. Keep the complete directory, including `arena.bin` when present. |
| `--slots N`, `--compact BUCKETS` | Limit the visited table to N discoveries, or use a compact set of 64-byte buckets. With both options, N limits discoveries per level, or per expanded state when `--spill` is given too. Without `--compact`, a check of an initial-state or `[][A]_v` property ignores `--slots` |
=======
| `--checkpoint DIR`, `--recover DIR` | Save a compiled CPU safety search on a timer and on Ctrl-C or SIGTERM (exit 3). Use `--checkpoint-interval N` for a minimum of N seconds between saves (default 300, zero saves every level). Resume with `auto` or `--cpu-backend jit`. Keep the complete directory, including `arena.bin` when present. A paused check prints the lines its search made so far, and the check that resumes it prints the rest. After a check that was killed, the resumed check prints all of them. If the check is killed after it printed its lines but before the checkpoint recorded that, the resumed check prints them again. No line is lost. A model whose `Init` or search calls `TLCSet` cannot resume, because a checkpoint does not hold TLC's registers. The check that saves it says so in a note. A checkpoint saved by 0.4.0 or earlier is refused: finish that run with the release that saved it, or start the check again. |
| `--slots N`, `--compact BUCKETS` | Limit the visited table to N discoveries, or use a compact set of 64-byte buckets. With both options, N limits discoveries per level, or per expanded state when `--spill` is given too. Without `--compact`, a check of an initial-state or `[][A]_v` property ignores `--slots` |
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
| `--fp128` | Keep both fingerprint words, including when the index spills. Incompatible with `--compact`, `--no-dense-bitmap`, `--simulate` and `--generate` |
| `--no-dense-bitmap` | Use a narrow fingerprint table even when a bitmap can represent every packed state. Incompatible with `--compact` |
| `--spill DIR` | Move the visited index into sorted runs under DIR once the resident index reaches its share of the budget or a compact set fills, and the oldest states the search keeps into files there. `--spill-ram BYTES` sets the budget, which defaults to half the available memory |
<<<<<<< HEAD
| `--auto-ram BYTES` | Set the same budget on a growing table and use the system temporary directory. Incompatible with `--slots`, `--compact` and `--spill` |
| `--frontier N` | Fix the frontier buffers of a GPU search at N states ([sizing a GPU search](#sizing-a-gpu-search)). A CPU search ignores it. Incompatible with `--cpu` |
| `--coverage`, `--dump-dot PATH`, `--dump-states PATH` | Per-action new and generated state counts, as TLC's `-coverage` reports them, the state graph as Graphviz DOT, or every state as TLC's `-dump` writes them ([below](#dumps-and-coverage)) |
||||||| 3e86a7b80
| `--auto-ram BYTES` | Set the same budget on a growing table and use the system temporary directory. Incompatible with `--slots`, `--compact` and `--spill` |
| `--frontier N` | Limit discoveries on one CPU breadth-first level to N, including the initial level |
| `--coverage`, `--dump-dot PATH`, `--dump-states PATH` | Per-action generated and new state counts, as TLC's `-coverage` reports them, the state graph as Graphviz DOT, or every state as TLC's `-dump` writes them ([below](#dumps-and-coverage)) |
=======
| `--auto-ram BYTES` | Set the same budget on a growing table, with the files in the [cache directory](#spill-files). Incompatible with `--slots`, `--compact` and `--spill` |
| `--frontier N` | Limit discoveries on one CPU breadth-first level to N, including the initial level |
| `--coverage`, `--dump-dot PATH`, `--dump-states PATH` | Per-action generated and new state counts, as TLC's `-coverage` reports them, the state graph as Graphviz DOT, or every state as TLC's `-dump` writes them ([below](#dumps-and-coverage)) |
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
| `--dump-trace-json PATH`, `--dump-trace-tla PATH` | Write the counterexample as TLC's `-dumpTrace json` or `-dumpTrace tla` does ([below](#dumps-and-coverage)) |
| `--diff-trace` | Print each trace state after the first with only the variables that changed, as TLC's `-difftrace` does |
| `--max-set-size N` | TLC's `-maxSetSize`: how many entries a set may hold as TLC builds it before its `Attempted to construct a set with too many elements` error (default 1,000,000; a vector TLC grows starts with room for 10, so the limit is never below 10). A cfg set is held to the same limit at startup, where every written entry counts and a longer one exits 255 ([details](tlc-compatibility.md#set-values-in-the-cfg)). Set literals are preallocated. When TLC builds an eager union, it copies the left set's raw entries, including duplicates, then adds only missing members of the right set. An empty receiver returns the right operand. Intersection and difference count only surviving entries, including repeats. A compiled backend checks the limit at runtime or declines if it cannot establish the count; the default backend can fall back to the interpreter |
| `--skip-liveness`, `--no-deadlock` | Skip liveness, initial-state and `[][A]_v` `PROPERTY` checks, or turn off deadlock checking |
| `--no-trace`, `--trace-limit N` | Hide traces and suppress counterexample files, or omit each trace longer than N states from the report and say so in `notes`. Neither option skips recovery. On a GPU, an N above 2^26 also raises the number of states that the search for a counterexample can keep. Past it the CPU [settles the check](#when-the-cpu-settles-a-gpu-check). |
| `--lib DIR`, `--int-bits N` | Extra module directory (repeatable), or the bits for an integer no bound covers (1 to 32) |
| `--seq-words N`, `--seq-cap-room` | Reserve N 64-bit words for an unbounded sequence (1 to 16). For a fixed-domain function whose values are open sequences of handles, the CPU stores one interned handle per sequence by default, with no fixed element cap. Either `--seq-words` or `--no-auto-widen` selects fixed slots. Exceeding those slots stops the compiled run with `encoding_overflow`. For a sequence with a known bound whose length a `CONSTRAINT` reads, `--seq-cap-room` reserves one extra element before search. |
| `--set-cap N` | Reserve room for 1 to 64 members of a sparse set with no proven bound (default 16). |
| `--no-auto-widen` | Give an open sequence of handles fixed slots (see `--seq-words`) instead of one handle of any length. A proven bound keeps its own room whatever capacity you select, so this flag never refuses one. `--int-bits`, `--seq-words` and `--set-cap` limit open bounds only. If a value exceeds that room during the search, automatic selection uses the interpreter. A forced compiled run or a run that needs compiled storage such as `--compact` or `--spill` stops with `encoding_overflow`. No search restarts with a wider layout, with or without this flag. |
| `--max-code-mb MB`, `--max-temps N` | Stop before search if the generated Rust exceeds MB MiB or the compiler needs more than N temporaries. By default there is no code size limit. Above 4,000,000 temporaries, automatic selection uses the interpreter instead. An explicit limit of 0 removes that limit. The separate compiler expansion limit of 250,000 units always applies. If it is exceeded, automatic selection uses the interpreter. A forced compiled backend stops with exit 1 and no answer. |
| `--tlc-ints` | Use TLC’s signed 32-bit range for literals, arithmetic and open integer bounds. Cannot be combined with `--int-bits`. `warpspec tlc` always uses this mode. |
| `--gpu-report[=cuda\|metal]` | Report [GPU eligibility and device availability](#can-it-run-on-the-gpu) without searching. A completed report exits 0 even if the model is ineligible. |
| `--json` | Print one JSON object on stdout ([schema](schema/check-v1.json)) |
| `--quiet`, `-q` | Print no notes and no live progress on stderr |
<<<<<<< HEAD
| `--build-only` | Compile the kernels or the CPU code the check would run, without searching. See [building without a search](#building-without-a-search). |
| `--cache-dir DIR`, `--cache-max BYTES\|unlimited`, `--no-cache` | Select the [cache](#warpspec-cache), set its size limit, or bypass it. With `--no-cache` or a limit of 0, the rustc runner builds in a temporary directory and nothing is kept. |
||||||| 3e86a7b80
| `--build-only` | Compile for the CPU without searching. See [building without a search](#building-without-a-search). |
| `--cache-dir DIR`, `--cache-max BYTES\|unlimited`, `--no-cache` | Select the [cache](#warpspec-cache), set its size limit, or bypass it. With `--no-cache` or a limit of 0, the rustc runner builds in a temporary directory and nothing is kept. |
=======
| `--build-only` | Compile for the CPU without searching. See [building without a search](#building-without-a-search). |
| `--cache-dir DIR`, `--cache-max BYTES\|unlimited`, `--no-cache` | Select the [cache](#warpspec-cache), set its size limit, or bypass it. With `--no-cache` or a limit of 0, nothing is kept. [Spill files](#spill-files) still go to the cache directory while the search runs. |
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

### NVRTC

NVRTC is NVIDIA's runtime compiler for CUDA. A check on an NVIDIA GPU needs it only if warpspec's own PTX does not do: on a GPU older than `sm_70`, for a model the PTX emitter refuses, or for PTX the driver cannot load. `WARPSPEC_CUDA_BACKEND=nvrtc` compiles every model with it, and `WARPSPEC_CUDA_BACKEND=ptx` never uses it.

warpspec uses the first NVRTC it finds that compiles for the GPU: the library `WARPSPEC_NVRTC` names, a CUDA toolkit, a copy it downloaded before or NVIDIA's Python packages. If there is none, it can download NVIDIA's redistributable NVRTC (51 to 330 MB) into its cache. It never does so without your consent, which is one of:

- `--install-nvrtc`
- `WARPSPEC_INSTALL_NVRTC` set to `on`, `1`, `true` or `yes`
- a yes at the prompt, which appears only if stdin, stdout and stderr are a terminal. It names the URL, the size, the SHA-256 the download must match, the directory and NVIDIA's license. `--json`, `--quiet` and CI never prompt

The download must match a SHA-256 built into warpspec before anything unpacks it. One that does not is deleted, and nothing is installed. The copy goes into the [cache](#warpspec-cache) directory, which `--cache-dir` selects, also under `--no-cache`. Without consent an automatic check runs on the CPU and `--gpu` stops with exit 1, with a hint that says how to get NVRTC. A `WARPSPEC_NVRTC` that does not load stops `--gpu` too, and no download replaces it. `warpspec cache clean --nvrtc` removes the downloaded copies.

### Settings from the environment

`check`, `tlc` and `conform` read these variables. An empty value or one of spaces alone is unset. If a value cannot be read, the check runs with the default and a note gives the variable and its value.

| Variable | Value | Sets |
| --- | --- | --- |
| `WARPSPEC_TIER0` | `on` or `off` | [the interpreter's probe](#the-interpreter-and-the-cpu-backends) beside compilation |
| `WARPSPEC_TIER0_RACE` | `on` or `off` | whether the probe searches without a limit |
| `WARPSPEC_TIER0_MAX_STATES`, `WARPSPEC_TIER0_MAX_MS` | a whole number | the limits of a bounded probe |
| `WARPSPEC_COMPILE_MAX_MS` | milliseconds, or `off` | the ceiling on automatic compilation |
| `WARPSPEC_PROGRESS_INTERVAL` | seconds above 0 | how often progress is shown |
| `WARPSPEC_CACHE_MAX`, `WARPSPEC_CODE_CACHE_MAX` | bytes such as `128M`, or `unlimited` | the caps on [the cache](#warpspec-cache) |
| `WARPSPEC_LIVE_SPILL_RAM` | bytes such as `512M` | the memory a temporal check's compiled state graph may hold |
| `WARPSPEC_CUDA_BACKEND` | `ptx` or `nvrtc` | what compiles CUDA kernels |
| `WARPSPEC_INSTALL_NVRTC` | `on` or `off` | whether a check may download [NVRTC](#nvrtc) without asking |

Three invalid values still stop a command, because the default would not be what was asked for: `WARPSPEC_LIVE_SPILL_RAM` in a check of temporal properties, `WARPSPEC_CUDA_BACKEND` with `--gpu`, and a cache cap in `warpspec doctor` or `warpspec cache prune`. `WARPSPEC_CPU_BACKEND` names an engine, so an unknown one is a usage error in every command.

Notes go to stderr, and into `notes` with `--json`. `--quiet` leaves them out.

### Building without a search

<<<<<<< HEAD
`warpspec check Spec.tla --build-only` compiles what the check would run, which the other options decide as they do for a check. A later check can reuse cached code for the same model and settings. A successful build is not a verdict.
||||||| 3e86a7b80
`warpspec check Spec.tla --build-only` uses the JIT by default. Use `--cpu-backend rustc` to build a standalone runner instead. A later check can reuse cached code for the same model and settings. A successful build is not a verdict.
=======
`warpspec check Spec.tla --build-only` compiles the model with the JIT. A later check can reuse cached code for the same model and settings. A successful build is not a verdict.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

<<<<<<< HEAD
- On an NVIDIA GPU it compiles the kernels of the search, or of the walks with `--simulate` or `--generate`, and keeps them in the cache. Set `WARPSPEC_ARCH` to a compute capability such as `sm_120` to build for another GPU, or on a machine without one. A check itself ignores `WARPSPEC_ARCH`.
- With Metal it confirms that the kernels compile. Metal compiles them again in each check, so only the pipelines of `--simulate` and `--generate` are kept.
- If no GPU can run the model, or with `--cpu`, it builds for the CPU: the JIT's code, or a standalone runner with `--cpu-backend rustc`. `--gpu` stops with exit 1 instead. Walks on the CPU have nothing to build.

Startup runs as it does in a check, but the build writes no file and starts no process. It skips a plain CSV, JSON or CBOR write, since the check that follows makes it, but still tries whether the file can be opened. A check that startup settles ends with the same exit code and message as `warpspec check`, without its prints: a false `ASSUME` exits 10, as does a write whose directory is missing. The build exits 1 if startup needs a process, another kind of write, or a later read or directory that could depend on a skipped write. It also exits 1 if the model cannot compile. Do not combine `--build-only` with `--no-cache`, `--gpu-report`, `--cpu-backend interp`, or `--cpu` and `--simulate` or `--generate`. With a cache limit of zero the JIT and the GPU compilers can compile but cannot keep their code. The rustc runner needs a cache and stops with exit 1.
||||||| 3e86a7b80
Startup runs as it does in a check, but the build writes no file and starts no process. It skips a plain CSV, JSON or CBOR write and treats it as done, since the check that follows makes it. It exits 1 if startup needs a process, another kind of write, a later read that could depend on a skipped write, or finishes with a verdict or error after skipping a write (since the skipped write would have run in a real check). It also exits 1 if the model cannot compile. Do not combine `--build-only` with `--no-cache`, `--gpu`, `--gpu-report`, `--simulate`, `--generate` or `--cpu-backend interp`. With a cache limit of zero the JIT can compile but cannot keep its code. The rustc runner needs a cache and stops with exit 1.
=======
Startup runs as it does in a check, but the build writes no file and starts no process. It skips a plain CSV, JSON or CBOR write and treats it as done, since the check that follows makes it. It exits 1 if startup needs a process, another kind of write, a later read that could depend on a skipped write, or finishes with a verdict or error after skipping a write (since the skipped write would have run in a real check). It also exits 1 if the model cannot compile. Do not combine `--build-only` with `--no-cache`, `--gpu`, `--gpu-report`, `--simulate`, `--generate` or `--cpu-backend interp`. With a cache limit of zero the JIT can compile but cannot keep its code.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

## `warpspec gen`

`warpspec gen Spec.tla Spec.cfg Out.rs` writes a verified Rust model and `Out.manifest.json`. `OUT` is a Rust file when it ends in `.rs` or is already a file, which is replaced, and otherwise a directory where the module's name gives the file's. An output never replaces the spec, the cfg or a module ([output paths](#output-paths)). Repeat `--target` (alias `--emit`) or separate its values with commas.

| Target | Output |
| --- | --- |
| `rust` (default, alias `rs`) | Rust source (`.rs`) |
| `lir` | CPU intermediate code (`.gpu.lir`) and the matching Rust file |
| `gpu-lir` | GPU intermediate code (`.gpu.lir`) and the matching GPU-target Rust file. Use this instead of `lir` with `cuda` for PTX generation. |
| `msl` (alias `metal`), `cuda` | Metal (`.metal`) or CUDA (`.cu`) source |
| `wscode` (alias `jit`) | Native CPU image (`.wscode`). The code cache uses the same limits as `check`. |

`--emit-lir FILE`, `--emit-msl FILE`, `--emit-cuda FILE` and `--emit-wscode FILE` add outputs at explicit paths. The `--emit-lir` file must end in `.lir`. `--manifest FILE` sets the manifest path. With `/dev/null` as the primary output, only explicit files are written. An explicit LIR file still gets its Rust companion beside it.

| Flag | Meaning |
| --- | --- |
| `--int-bits N` | Set the width of integers with an open bound (1 to 32 bits). Conflicts with `--tlc-ints` |
| `--tlc-ints` | Use TLC's signed 32-bit literals, arithmetic and open bounds |
| `--seq-words N` | Reserve 64-bit words per unbounded sequence (1 to 16) |
| `--set-cap N` | Set member capacity for unbounded sparse sets (1 to 64) |
| `--seq-cap-room` | Reserve one extra element in sequences capped by a constraint |
| `--skip-liveness` | Skip liveness, initial-state and `[][A]_v` `PROPERTY` checks (retaining only `[]P` invariants) |
| `--lib DIR` | Add a module search directory. Repeat for more directories |
| `--cache-dir DIR` | Select the cache directory for compiled code |
| `--no-auto-widen` | Stop if the proven layout needs more integer, sequence or sparse-set room |
| `--max-code-mb MB`, `--max-temps N` | The limits of [`check`](#warpspec-check), with the same defaults: no limit on the code and 4,000,000 temporaries. A stop names the limit that admits the model. Zero removes the limit |

The manifest gives the intermediate code format, `skip_liveness`, and each file's target, path, SHA-256 and key. Relative paths start at the manifest directory. Keep the Rust file with its intermediate code. The reader checks the Rust file's digest. Generation stages all files first, then replaces each file atomically, with the manifest last.

## `warpspec tlc`

Use TLC's command line, signed 32-bit arithmetic and exit codes. It defaults to breadth-first search. As in `check`, a GPU runs the search or `-simulate` if it can, unless you name an engine with `--cpu-backend`. `-dfid`, `-continue`, `-generate`, `-dump`, `-coverage` and `-simulate` with `file=PREFIX` run on the CPU. So do all checks with `WARPSPEC_NO_GPU=1`. Give the module name with or without `.tla`. The default configuration is the adjacent `.cfg` file. For a relative `-config` name, warpspec looks in the working directory first and then beside the spec.

```bash
warpspec tlc -workers auto -config MC.cfg MySpec.tla
warpspec tlc -tool -userFile prints.txt MySpec
warpspec tlc -help
```

Set `WARPSPEC_TLC_STOP_TAG=1` to also write the stop reason or kind and message to standard error when a check stops with exit 1. This leaves the TLC transcript unchanged. The prefix is the JSON error reason when present, otherwise the error kind. An internal failure prints `fault:` (JSON kind `runner`, reason `fault`). A value outside the compiled encoding prints `encoding_overflow:` (JSON kind `encoding_overflow`).

Use `--cpu-backend auto|interp|jit` to select the CPU backend. The flag overrides `WARPSPEC_CPU_BACKEND`. An explicit `--cpu-backend jit` requires the JIT. The check stops with exit 1 if only the interpreter can produce TLC's output, for example when it checks a temporal property, reads the host or draws random values.

For a plain breadth-first `warpspec tlc` search, setting `WARPSPEC_CPU_BACKEND=jit` without the flag lets the interpreter handle those cases. With `-dfid`, `-simulate`, `-generate` or `-continue`, and in `warpspec check`, the variable works like the flag.

`--max-code-mb N` and `--max-temps N` set the same compiler limits as `check`. Zero removes the corresponding limit. In plain text and `-tool` output, the interpreter counts the new states found from each expanded state. The outdegree summary (2268) includes zero counts and groups counts of 31 or more at 31. Compiled searches omit this summary.

The state-level warning (2255) names each configured property once. A temporal property can include a state predicate without this warning. A stuttering counterexample can carry a warning (2257) after its last state. Use `-nowarning` to suppress both warnings.

`-tool` frames messages with TLC's message codes. Both formats show progress while a long search runs, first after 3 seconds and then each minute, or as `WARPSPEC_PROGRESS_INTERVAL` says, and before temporal checking. Only `-tool` adds a closing progress message before the totals. For breadth-first search, it includes generated and distinct states per minute. `-dfid` progress and the message before temporal checking omit both rates.

For compiled CPU walks with `-simulate` or `-generate`, `Progress(n)` reports the number of completed behaviors and the generated state count (message 2209). The distinct and queue counts are both `-1`. Interpreter walks report totals only at the end.

`Print` and `PrintT` write outside the frames unless you give `-userFile FILE`. Only the last file receives the prints. See [startup writes](#dumps-and-coverage). The checker flushes it before it reports the verdict.

At startup, prints from constant definitions come first, then configuration warnings (2149, 2255, 2212), then prints from each `ASSUME`. A configuration error stops after the warnings found before it. TLC repeats the prints of the `Init` or `Next` it runs again only to place an error. `warpspec tlc` publishes each print once, on standard output and in `-userFile`. An error the checker replays to place shows the stack TLC prints. A failure on a tuple or record the replayed Init or step built names where it was built (2147). A failure on a constant or on a value of the state a step leaves shows the nested expressions (2103). A failure while fingerprinting an initial state for a `VIEW` names only where the value was built, since TLC evaluates the `VIEW` outside its call stack. Where the interpreter cannot tell where a value came from, such as a member of a set, it may print the nested expressions where TLC names the source, with the same exit and counts. On an initial state with more initial states after it, those counts depend on where TLC built the value, so the check stops with exit 1 instead.

Trace recovery and `ALIAS` can print values between states. A failed postcondition follows its own prints and the trace. It changes a passing exit to 10. An earlier violation keeps its exit code.

The default is one worker. Use `-deadlock` to turn off deadlock checks, `-fp` and `-seed` to select the fingerprint and seed, and `-maxSetSize` to limit enumerated sets. `-maxSetSize N` accepts integers from 1 through 2147483647. Other values exit with code 1 and TLC’s error message. `-nowarning` suppresses warnings and keeps enumerating alternatives after the last variable is assigned. `-noGenerateSpecTE` and `-noGenerateSpecTEBin` also accept `-noTE` and `-noTEBin`. Under `SYMMETRY`, `warpspec tlc` checks temporal properties over every state, as `warpspec check` does, not over symmetry orbits. It reports liveness violations that TLC's orbit check can miss, and prints no symmetry warning (2279). `--sound-symmetry-liveness`, which once asked for this, is accepted and changes nothing.

`-coverage MIN`, `-dump FILE`, `-dump dot[,actionlabels][,colorize] FILE`, `-dumpTrace json|tla FILE` and `-difftrace` work as [`check`'s options](#dumps-and-coverage) do, with TLC's file extensions and messages. The coverage statistics (2201) come once, when the check ends. `-dumpTrace` writes each file as TLC's `_JsonTrace` or `_TLAPlusCounterExample` postcondition, among the command line's `-postCondition`s and before the cfg's own, so a file it cannot write is a failed postcondition here rather than a fault. TLC writes no trace file under `-dfid`, so the option is ignored there with a warning. Under `-continue`, it writes the files when a deadlock ends the search and none when the search finishes, as TLC does. Under `-simulate` and `-generate`, `-dumpTrace` writes the failing behavior and `-difftrace` prints only the changed variables of its last state too. A behavior that ends in a lasso keeps its `ALIAS` rows in the files. TLC does the same, but fails with a Java exception where the `ALIAS` reads the next state or its record leaves out a variable. `-dump dot` refuses `constrained`, `snapshot`, `stuttering` and `strict`. Under `-difftrace`, WarpSpec keeps the full state, or the full value of the `ALIAS`, in each DOT node's label, where TLC labels a node after the initial states with only what changed.

`-postCondition MOD!OP` evaluates operator `OP` of module `MOD` once the check ends, before the cfg's `_POSSIBLE` predicates and `POSTCONDITION`s. Repeat it for more. WarpSpec looks for `MOD` where it looks for the spec's other modules. Neither sees the other's names, and a cfg value or replacement does not reach a constant or definition only `MOD` has. Such a constant is undefined, as in TLC, even when a standard operator has its name: evaluating it fails the postcondition. An operator constant can be passed as an argument and fails only where it is applied. If it is passed to an operator TLC computes in Java, such as `SelectSeq`, where TLC fails with a Java cast error, WarpSpec stops with exit 1 and gives no answer. `OP` can be `LOCAL` or come from a module `MOD` extends. A false result changes a passing exit to 10. TLC checks no postcondition under `-dfid`, so there the option only loads the module, with a warning. WarpSpec stops with exit 1 before the search when `MOD` does not define `OP`, `MOD` declares a variable or a constant the spec also names, or `OP` takes an operator as a parameter.

`-view` prints each state of a counterexample as the cfg's `VIEW` of it, as TLC does. A tuple with as many values as the `VIEW` names variables and constants prints one line for each name, such as `/\ x = 1`. Any other value prints on its own. `-difftrace` prints the changed variables of the states between the first and the last. An `ALIAS` prints the states instead, except one on which it gives no record. The action's place in the spec is missing, since the interpreter prints these states. WarpSpec stops with exit 1 when:

- the tuple names two or more constants, since TLC keeps the one that comes first in a Java hash set
- the `VIEW` prints, writes, reads the clock, a file or the search's state, or draws a random value after startup
- the `VIEW` fails on a violating initial state. On a later state the trace ends there with the error, as in TLC, and the exit code stays the violation's
- TLC would print an initial state that failed to evaluate
- it is combined with `-continue`, `-dfid`, `-simulate`, `-generate` or `-dump`, or with both `-difftrace` and an `ALIAS`

For a compiled breadth-first safety search, `-checkpoint N` saves a WarpSpec checkpoint at intervals of N minutes. Use `-metadir DIR` to change the directory from `states`. Without a positive interval nothing is saved, and `-metadir` changes nothing. Use `-recover DIR` to resume a WarpSpec checkpoint. `-checkpoint 0` disables the timer. The interval for `warpspec check --checkpoint-interval` is in seconds, not minutes.

`-depth N` and `-aril N` apply only to `-simulate` and `-generate`. Both `-lncheck final` and `-lncheck seqfinal` check liveness at the end. `-lncheck off` skips the search of the finished state graph for cycles, as in TLC. Invariants, initial and action properties, and the predicates of temporal properties on each state and step are still checked, so an error in one still stops the check. With no cycle to search for, a temporal property may be used with `SYMMETRY` and `VIEW` together, unless the states they merge disagree on a predicate of its safety part, such as `~<>P`. `-simulate` and `-generate` check temporal properties on each behavior under every strategy.

## `warpspec sany`

```bash
warpspec sany --lib modules/ MySpec.tla
```

`warpspec sany` parses and checks specs as SANY does, in-process with no Java: syntax, module resolution, names, arities and levels. Modules resolve as they do for `warpspec check`: from the spec's directory, then `--lib DIR` directories, then the directories in `TLA_PATH`. Only `warpspec sany` reads `TLA_PATH`; `warpspec check` and `warpspec java` do not.

Specs are checked in order, stopping at the first one rejected. Errors and warnings go to stderr as `FILE:LINE:COL`, so an accepted spec prints nothing unless it has warnings; `--json` prints one object on stdout instead. The exit codes are SANY's `-error-codes` codes: 0 when every spec is accepted, 4 for a semantic or level error, and 255 for a missing spec or a parse error.

## `warpspec java`

`warpspec java` stands in for `java` when a script or editor runs the TLA+ tools:

```bash
warpspec java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -config MC.cfg MySpec.tla
warpspec java -cp tla2tools.jar tla2sany.SANY MySpec.tla
warpspec java -cp tla2tools.jar pcal.trans -wf MySpec.tla
```

It skips JVM options such as `-XX:+UseParallelGC`, and looks up specs and modules as the Java tools do: in the working directory, then (TLC only) the spec's directory, then the last `-DTLA-Library=DIRS`, then `tla2sany/StandardModules` under each `-cp` directory. It runs `tlc2.TLC` as `warpspec tlc`, `tla2sany.SANY` as `warpspec sany` (which also prints SANY's banner and progress lines there), and `pcal.trans` as `warpspec pcal`. An unknown JVM option, or any other main class, exits 1 with an error.

System properties (`-Dname=value`, the last value of a name winning) reach `TLCGet("-Dname")` as they reach TLC. Under `warpspec java`, only the `-D` properties the JVM is given are set, matching plain `java`. Like the JVM, it reads them from `JAVA_TOOL_OPTIONS`, then `JDK_JAVA_OPTIONS`, then the command line, then `_JAVA_OPTIONS`, a later value of a name replacing an earlier one, and a `-DTLA-Library` there is the module search path too. An argument file (`@FILE`), options file (`-XX:VMOptionsFile=`, `-XX:Flags=` or OpenJ9's `-Xoptionsfile=`), or JVM startup agent (`-javaagent:`, `-agentlib:`, `-agentpath:`, `-Xrun`), on the command line or in those variables, exits 1 with an error, as do quotes in those variables and a value of theirs that is not UTF-8, since warpspec cannot know what properties they set or mutate. Without `-Dtlc2.tool.impl.Tool.cdot=true`, `TLCGet("-Dtlc2.tool.impl.Tool.cdot")` reads `"-Dtlc2.tool.impl.Tool.cdot"`, and a spec whose Init or Next reaches a `\cdot` exits 1 with an error once its ASSUMEs hold, since TLC does not evaluate action composition without it; a `\cdot` the model never reaches is not an error. JVM-owned properties (such as `java.version`) always exit 1 when read through `TLCGet` even if passed with `-D`, because the JVM sets or overrides their effective values itself; other TLC-owned properties exit 1 unless `-D` sets them. Under `warpspec check`, `warpspec tlc`, `warpspec gen` and `warpspec conform`, `tlc2.tool.impl.Tool.cdot` defaults to `"true"`.

## `warpspec pcal` and `warpspec conform`

`warpspec pcal` translates PlusCal as pcal.trans does, with no Java; see [pcal.md](pcal.md). `warpspec conform Spec.tla Spec.cfg log.jsonl` checks that a log of a real system's execution is a behavior of the spec; see [conform.md](conform.md).

## `warpspec doctor`

`warpspec doctor [--json] [--cache-dir DIR]` reports what this machine has: warpspec's version and path, the CPU cores and whether Cranelift compiles for them, the GPU (Metal on macOS, the NVIDIA driver and NVRTC elsewhere) or why there is none, `cargo` and `rustc` if installed, and the cache with its size. It prints a hint for each problem it finds and ends with a line that says whether the machine is ready.

<<<<<<< HEAD
It exits 0 when CPU checks can run and keep what they compile, and 1 when they cannot:

- The cache directory, its `v1/` layout, or an area or lock in it is not the kind of file a check uses there, is a symlink, or cannot be written. Checks still answer, without the cache.
- `WARPSPEC_CACHE_MAX` or `WARPSPEC_CODE_CACHE_MAX` is invalid, which stops checks.
- `cache.corrupt` lists a damaged code image WarpSpec wrote. A check replaces it when it needs it.

A missing GPU, a missing Rust toolchain or a CPU the JIT does not support never fails it, and a cache that does not exist yet is normal. Images built for another CPU appear in `cache.other_target`. The command does not create a cache. To test that an existing directory can be written, it makes and removes one file there.

[`doctor-v1.json`](schema/doctor-v1.json) is the schema of the JSON report.
||||||| 3e86a7b80
The command exits 0 when the JIT is available and the checks pass. No GPU or Rust installation is necessary. The report lists the embedded runtime, Cargo and rustc for the optional `--cpu-backend rustc` runner. Images for a different CPU or target appear in `cache.other_target` and do not fail the check. Damaged images appear in `cache.corrupt` and cause exit 1. Invalid settings and errors reading the cache also cause exit 1.
=======
The command exits 0 when the JIT is available and the checks pass. No GPU or Rust installation is necessary. Images for a different CPU or target appear in `cache.other_target` and do not fail the check. Damaged images appear in `cache.corrupt` and cause exit 1. Invalid settings and errors reading the cache also cause exit 1.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

## `warpspec cache`

`check`, `gen`, `doctor` and `cache` use `--cache-dir DIR` first, then `WARPSPEC_CACHE_DIR`. An empty environment variable is unset. A path made only of spaces is an error. The default is `$XDG_CACHE_HOME/warpspec`, else `~/.cache/warpspec`, or `%LOCALAPPDATA%\warpspec` on Windows.

<<<<<<< HEAD
A check whose cache cannot be used, such as a directory it cannot write in, gives the same answer without it. `check` and `tlc` then print one `warning:` line with the reason on stderr. `--json`, `--quiet` and `--no-cache` print none, and neither does a check whose compiled model came from the cache. `warpspec doctor` fails for the same reasons and says how to fix them. A forced `--cpu-backend rustc` needs a cache it can write in or `--no-cache`.

`cache status` prints the total size, the managed size against its limit, the size outside the limit, each area with its size and entries, and the oldest and newest entry. With `--json` it adds `entry_list`, which names every entry. The areas are:

| Area | Holds | Counts toward the default limit |
|---|---|---|
| `models` | Runners `--cpu-backend rustc` compiled | yes |
| `code` | Native code images, with their metadata and warm startups | yes |
| `kernels` | CUDA kernels in `ptx/` and `cuda/`, and Metal archives in `metal/` | yes |
| `build` | Cargo build directories in `targets/` | no, only toward a limit you set |
| `runtime`, `digests` | What release 0.4 kept in `v1/` and this one does not read | yes |
| `nvrtc` | the [NVRTC](#nvrtc) libraries warpspec downloaded | never |
| `locks`, `other` | Lock files, and files WarpSpec did not write or cannot tell it did | never |

`legacy_bytes`, `legacy_areas` and the other `legacy` fields describe what releases before the `v1/` layout wrote directly in the cache directory. A check that writes to the cache removes such an entry once nothing in it has changed for 7 days and no older warpspec holds a lock.

- `cache clean` removes current and old entries except NVRTC. Select areas with `--models`, `--code`, `--target` and `--nvrtc`. `--code` selects CPU code and GPU kernels.
- `cache prune [--max-age DAYS | --max-bytes BYTES]` removes entries older than the age limit. Under a size limit it removes what no check reads, then entries that exceed the limit alone, then the least recently used until the rest fits. Optional `.wswarm` and `.wsmeta` files go before the `.wscode` image they belong to. The default scope excludes old entries and NVRTC. With neither limit, prune uses `WARPSPEC_CACHE_MAX` or 128 MiB.
||||||| 3e86a7b80
- `cache status --json` reports `cache_dir`, `exists`, `total_bytes` and managed `entries`. Each entry has an `area`, `path`, `bytes` and `old`. Old entries are outside `v1/`. Status includes the size of the old `runner/` build directory as an old target. It has no ownership stamp, so clean and prune leave it in place.
- `cache clean` removes current and old entries except NVRTC. Select areas with `--models`, `--code`, `--target` and `--nvrtc`. The rustc build and its runtime are one target entry. Only a completed rustc build creates a model entry, so a failed build leaves none.
- `cache prune [--max-age DAYS | --max-bytes BYTES]` removes entries older than the age limit, or removes orphaned `.wswarm` and `.wsmeta` files first and then the least recently used entries (preferring optional `.wswarm` then `.wsmeta` before `.wscode`) until the selected total fits. The default scope excludes old entries and NVRTC. With neither limit, prune uses `WARPSPEC_CACHE_MAX` or 128 MiB.
=======
- `cache status --json` reports `cache_dir`, `exists`, `total_bytes` and managed `entries`. Each entry has an `area`, `path`, `bytes` and `old`. Old entries are outside `v1/`. Status includes the size of the old `runner/` build directory as an old target. It has no ownership stamp, so clean and prune leave it in place.
- `cache clean` removes current and old entries except NVRTC. Select areas with `--models`, `--code`, `--target` and `--nvrtc`. `--models` and `--target` select the rustc runners and builds that releases before 0.5.0 left. Nothing uses them any more.
- `cache prune [--max-age DAYS | --max-bytes BYTES]` removes entries older than the age limit, or removes orphaned `.wswarm` and `.wsmeta` files first and then the least recently used entries (preferring optional `.wswarm` then `.wsmeta` before `.wscode`) until the selected total fits. The default scope excludes old entries and NVRTC. With neither limit, prune uses `WARPSPEC_CACHE_MAX` or 128 MiB.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
- Both commands accept `--old` (alias `--legacy`) for old entries only. **`--all` includes both old entries and NVRTC**, even for prune. Use `--dry-run --json` to see the entry and byte counts without deleting anything.

The schemas are [`cache-status-v1.json`](schema/cache-status-v1.json) and [`cache-cleanup-v1.json`](schema/cache-cleanup-v1.json). A command that fails prints `{"error": "..."}` under `--json` and exits 1.

**The cache never deletes or replaces a file WarpSpec did not write.** A name is not enough: a file must carry the header WarpSpec writes, and a directory its marker and only files WarpSpec puts there. Everything else is reported as `other` and kept, with the whole directory it is in. A check whose cache entry has a foreign file in its place runs without that entry. A damaged file that does carry the header is replaced. Symbolic links are never followed. The `runner/` directory of old releases has no marker, so it is kept too; delete it by hand.

The JIT cache key includes the model, options including `--no-deadlock` (sharing across `--threads` when startup does not observe the worker count), compiler sources, runtime, file format and CPU target. Pure passing CPU JIT BFS and simulation checks with zero startup side effects and no `TLCGet("config")` run-parameter reads also write a `v1/warm/<source_key>.wswarm` manifest recording the loader's exact on-disk module hashes and absent-shadow paths (higher-priority `.tla` search slots, implicit `_TLCTrace` dependencies, and local Java `.class` override paths) so unchanged warm checks skip parser and interpreter startup; any file edit, added shadowing module or `.class` override, violation, or error falls through cleanly to full startup. `WARPSPEC_CODE_CACHE_MAX` limits native `.wscode` images and their paired `.wsmeta` and `.wswarm` files separately, removing orphaned `.wswarm` and `.wsmeta` entries first and preferring optional `.wswarm` then `.wsmeta` before `.wscode` in least-recently-used order (evicting paired `.wsmeta` and `.wswarm` files whenever a `.wscode` image is evicted). Set it to `0` to bypass this cache. A total limit of `0` bypasses native image reads and writes even if the code limit is higher. Automatic cleanup applies the native image limit first. The total limit is 128 MiB by default. It counts the rustc runners and builds that releases before 0.5.0 left under `v1/` and removes them first. It excludes entries outside `v1/` and NVRTC. `--cache-max` overrides `WARPSPEC_CACHE_MAX` for a check. Limits accept byte counts, size suffixes such as `128M` and `2G`, or `unlimited`.

### Locking

<<<<<<< HEAD
Checks take a shared lock on `v1/cache.lock` while they read or publish cached code. Cleanup and pruning require an exclusive lock. If the cache is busy, they exit 1 without deleting anything. A check that runs a cached rustc runner holds a lease on that entry instead. Cleanup and pruning skip leased entries and report their number as `leased_count` in the JSON output. Automatic trimming skips a busy cache. `v1/publish.lock` serializes JIT image publication, paired metadata updates and traced-image upgrades. A full warm hit with valid `.wscode` and `.wsmeta` (or `.wswarm`) does not trigger a trim; a `.wscode`-only hit that backfills `.wsmeta` does.
||||||| 3e86a7b80
Checks take a shared lock on `v1/cache.lock` while they read or publish cached code. Cleanup and pruning require an exclusive lock. If the cache is busy, they exit 1 without deleting anything. A check that runs a cached rustc runner holds a lease on that entry instead. Cleanup and pruning skip leased entries and report their number as `leased_entries` in the JSON output. Automatic trimming skips a busy cache. `v1/publish.lock` serializes JIT image publication, paired metadata updates and traced-image upgrades. A full warm hit with valid `.wscode` and `.wsmeta` (or `.wswarm`) does not trigger a trim; a `.wscode`-only hit that backfills `.wsmeta` does.
=======
Checks take a shared lock on `v1/cache.lock` while they read or publish cached code. Cleanup and pruning require an exclusive lock. If the cache is busy, they exit 1 without deleting anything. An older `warpspec` holds a lease on a cached rustc runner while it runs. Cleanup and pruning skip leased entries and report their number as `leased_entries` in the JSON output. Automatic trimming skips a busy cache. `v1/publish.lock` serializes JIT image publication, paired metadata updates and traced-image upgrades. A full warm hit with valid `.wscode` and `.wsmeta` (or `.wswarm`) does not trigger a trim; a `.wscode`-only hit that backfills `.wsmeta` does.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

## `warpspec upgrade`

```bash
warpspec upgrade            # install the latest release over this one
warpspec upgrade --check    # only report whether a newer release exists
warpspec upgrade --version v0.5.0
```

`warpspec upgrade` downloads this platform's archive from the GitHub release and checks its SHA-256 against the release's `SHA256SUMS.txt`. It then runs the new `warpspec --version` and only replaces the installed binary if the version matches. A checksum mismatch, an archive the checksums do not list, or a binary that fails to run or is not a regular file stops the upgrade before anything is replaced. A tag must be `vMAJOR.MINOR.PATCH` with an optional `-PRERELEASE`, and `--check --version TAG` fails unless that release is published. A tag before v0.3.0 is refused, as it is by the install scripts and the GitHub Action. When a newer release is available, `--check` prints the command that installs it, with `--version TAG` when the check named one.

Upgrades of one install directory take turns through a lock file there, `.warpspec-upgrade.lock`. A running `warpspec check` or `warpspec gen` holds the same lock shared from when it starts until it ends, so an upgrade prints that it is waiting and replaces files only once those checks finish. A check that started from a binary an upgrade has since replaced stops (exit 1, `error.kind` `usage`) before it reads or writes the cache, and asks to be run again with the installed warpspec; it checks this with the running executable's file identity on Linux, macOS and Windows, and stops every check on other platforms, where it cannot. After an interrupted `warpspec upgrade --version TAG`, repeat it with the same `--version TAG`: a bare `warpspec upgrade` does nothing when the installed `warpspec` is already at or past the latest release.

Each upgrade stages its files in a directory of its own in the install directory, `.warpspec-staging-PID-TIME-N`, which it creates exclusively, only the user can enter, and marks with a `warpspec-staging` file. The new binary is written there as `warpspec.new` and renamed over the old one. An upgrade removes only `warpspec.new` and `warpspec.previous` inside marked staging directories, and a directory only once nothing else is left in it, so files of the user's own, such as `warpspec.old` or anything else beside the binary, are never touched. What an interrupted upgrade left in its staging directory stays until a later upgrade completes. On Windows, because a running executable cannot be renamed over in place, `warpspec.exe` is moved to `warpspec.exe.previous` in the staging directory before the staged binary is renamed into place, and stays there while it runs. If an upgrade is killed between those two renames and leaves `warpspec.exe` absent, restore the backup in the install directory (for example `Move-Item -Force .warpspec-staging-*\warpspec.exe.previous warpspec.exe` in PowerShell) and repeat the upgrade command, or reinstall with `install.ps1`. If replacing `warpspec.exe` fails and restoring the backup also fails, the error reports both failures and the exact backup path.

It asks before replacing anything when run at a terminal; `--yes` (`-y`) skips the question. Without `--version` it does nothing when the installed version is already the latest release, and it checks again once it holds the install's lock, so a newer release another upgrade installed meanwhile stays. `--version TAG` installs that release even if it is older. The release files are downloaded and unpacked in a new directory only the user can enter, and the new binary is written in the upgrade's own staging directory beside the old one, never through a file or link already there.

An install a package manager owns is left to it, and `upgrade` prints the command that upgrades that install where it is: `brew upgrade warpspec` for Homebrew; `npm install -g --prefix PREFIX warpspec@latest` for a global npm install (`PREFIX/bin/warpspec` links into the package under `PREFIX/lib/node_modules`; a project in a directory named `lib` is a project), `npm --prefix PROJECT install warpspec@latest` for a project's own (with `--no-save --package-lock=false` when the project has no `package.json`, or `--workspace=MEMBER` when hoisted under an npm workspace root, with brace patterns such as `packages/{a,b}` expanded and `*`, `?`, `**` and bracket classes such as `packages/[ab]` matched as npm matches them; when the root and members, or several members, declare `warpspec`, it names them all, and a workspace pattern it cannot read, such as an extglob, makes it say it cannot tell which members declare it instead of naming one), and `npx warpspec@latest` for npx's cache; and `cargo install --locked --force --root ROOT ...` for cargo. With `--version TAG` the command names that release (`warpspec@VERSION` for npm, `--version VERSION` for cargo, which installs from crates.io, or `--git ... --tag TAG` for a release before v0.3.1, which crates.io never had). A binary in the Nix store (`/nix/store`, or `$NIX_STORE_DIR`) is upgraded through the Nix profile or configuration that installed it. Cargo installs are found in `~/.cargo/bin` (or `$CARGO_HOME/bin`), `$CARGO_INSTALL_ROOT/bin`, the `install.root` in cargo's `config.toml`, and any `bin` directory whose parent's install records (`.crates.toml` or `.crates2.json`) list a `warpspec` binary, as `cargo install --root` writes them. The printed root is the one cargo was given, even when its `bin` is a link. When two roots link `bin` to one directory, the root whose records list the install it was started through wins over a configured one. `--force` replaces a cargo install anyway; Homebrew, Nix and npm installs are never replaced.

`WARPSPEC_UPGRADE_API` and `WARPSPEC_UPGRADE_DOWNLOAD` point the release lookup (`{api}/releases/latest` and `{api}/releases/tags/{tag}`) and the downloads (`{download}/{tag}/{asset}`) at a mirror.

### Homebrew

`packaging/homebrew/warpspec.rb.in` is the formula template for the `praveenperera/tap` tap, and `cargo xtask homebrew vX.Y.Z SHA256SUMS.txt` fills in a release's version and checksums. The tap is not published yet; it will be published with a release. A Homebrew install is upgraded with `brew upgrade warpspec`, never by `warpspec upgrade`.

## Exit codes

`warpspec check` and `warpspec tlc` exit with TLC's codes:

| Exit | Outcome |
|---:|---|
| 0 | No error |
| 3 | A `--checkpoint` run paused by Ctrl-C or SIGTERM, reported with its counts so far; resume it with `--recover` |
| 10 | An `ASSUME` that is false, not a Boolean, or raises an error; once the search ends, a `POSTCONDITION` that is false or fails to evaluate, other than one TLC rejects at startup as a constant value (exit 255), or a `_POSSIBLE` predicate the search never witnessed |
| 11 | Deadlock |
| 12 | An invariant, or a `[]P` `PROPERTY`, violated |
| 13 | A temporal `PROPERTY` violated, or a `PROPERTY` that fails in an initial state or on a step (`[][A]_v`, printed with a counterexample trace unless the failing step leads into a state a `CONSTRAINT` prunes); under `--simulate` or `--dfid`, also any error evaluating a `[][A]_v` property |
| 14 | An `Assert` whose first argument is FALSE in a breadth-first search, evaluating an action, a `CONSTRAINT` or `ACTION_CONSTRAINT` on a successor, a `[][A]_v` property, or an invariant on a successor a `CONSTRAINT` or `ACTION_CONSTRAINT` prunes; a false `Assert` in a temporal property's atom as the search expands a state |
| 75 | An error of TLC's core evaluator, such as a function applied outside its domain, an unset register read, or an error evaluating the argument of `TLCGet`, in a breadth-first search, evaluating Init, an action, a `CONSTRAINT` or `ACTION_CONSTRAINT`, a `[][A]_v` property, or an invariant on a successor a `CONSTRAINT` or `ACTION_CONSTRAINT` prunes; comparing a finite set with `Nat`, `Int`, `STRING` or `Seq(S)`; an error evaluating an invariant on an initial state (outside `--simulate`) |
| 76 | An error evaluating an invariant on a later state that the constraints keep, when TLC's replay of the step that reached it raises nothing (else that replay's error gives the exit: 75 for a core error, 255 for a standard module's, 14 for a false `Assert`; the replay ends quietly at a false invariant or `[][A]_v` outside `-continue`); under `--dfid`, the same error when the replay TLC runs at the next depth fails no check, or the depth was the last (a check the replay fails gives its own exit: 12, 13, 76, or 255 for an error computing a successor); any such error on a later state in `--simulate`; an `INVARIANT` that is not a state predicate (it has primes or temporal operators), refused before any state |
| 77 | An empty bounded universal when TLC splits a configured `PROPERTY`, including in simulation. Breadth-first search also reports 77 if temporal simplification leaves no liveness checks. Simulation continues with the assumptions and traces in that case |
| 255 | A set in the cfg longer than `--max-set-size` allows, or a declared constant's cfg set whose members TLC cannot compare; A `POSTCONDITION` TLC rejects at startup as a constant value, such as `Post == FALSE`, reported once a breadth-first search ends; an error a standard module's operator raises (`\div` or `%` by zero, `Head(<<>>)`, `Tail(<<>>)`, `SubSeq` out of range, integer overflow) evaluating an action, a `CONSTRAINT` or `ACTION_CONSTRAINT` on a successor, a `[][A]_v` property, or an invariant on a pruned successor, in a breadth-first search; under `--simulate` or `--dfid`, any error computing a successor, a false `Assert` included; under `--simulate`, any error computing the initial states or checking them; another error evaluating a temporal property's atom; a constant part of a temporal `PROPERTY`, of a fairness condition or of the `SPECIFICATION`'s temporal conjuncts that fails to evaluate or is not a Boolean, which TLC evaluates once before any state |
| 150 | A spec SANY rejects, or a missing spec file |
| 151 | A cfg TLC rejects: malformed, missing, or naming what the spec does not define |
| 1 | Anything else that stopped the check: a usage error, an unsupported construct, a full table, a build failure, a value outside warpspec's state encoding (`encoding_overflow`, a limit of warpspec's own that TLC does not share) |

The interpreter sorts the members of a set such as `{1, "a"}` before it evaluates a filter or a quantifier over that set. TLC cannot compare these members. The error occurs even if the filter would discard every member. A filter over `SUBSET S` can stay unevaluated until an operation needs its members.

After an error in an initial state, TLC runs `Init` again to locate the error. A failure during fingerprinting can increase the generated count if that second pass visits more states. The distinct and queued counts still stop at the error. If the interpreter cannot determine the final generated count, it omits the totals.

An error checking an initial state, such as an `INVARIANT`, `CONSTRAINT` or state-level `PROPERTY` that applies `<<1>>` to `2`, is reported with that state and then a stack from the second pass. TLC prints a fingerprint error when the failing operation reads a value built during that pass, by the check itself or by `Init` (such as `x` after `Init == x = <<1>>`), and the nested positions otherwise. A `VIEW` builds its own values with no source, but one it reads from the state keeps the source `Init` gave it. The interpreter tracks a value that `Init` assigns directly as a tuple or record. A value from a constant definition has no source, as in TLC, so a failure on it shows the nested positions. So do the errors TLC raises itself, wherever they occur: a condition that is not a Boolean (`IF 1 THEN ...`, `~1`), a `CASE` with no arm true, a field of a value that is not a record (`<<1>>.a`), a key outside a function's domain (`[i \in {1} |-> i][2]`), and an operation on a number, string, Boolean or model value (`1 = {1}`, `\A y \in 1 : P`). Each example stops TLC's second pass at the failing state. Printing an operand can itself fail, even inside a tuple, record or function. For example, with `Init == x \in {0, 1}`, TLC reports one state for `1 = {1, 2}` but two for `1 = {1, "a"}`. If printing can force a lazy value and the count depends on the source, WarpSpec stops with exit 1 and no answer. It also stops when printing the value TLC formats in the error raises its own error—the receiver for a missing index or field such as `[a |-> {1, "a"}]["b"]`, or the key for a wrong-kind key such as `<<1>>[{1, "a"}]`—because TLC reports that error instead. A wrong-kind key formats only the key, so `<<{1, "a"}>>["a"]` and `[a |-> {1, "a"}][1]` report the fingerprint error without formatting the receiver. When an operation on a set, tuple or record fails and the interpreter cannot tell where that value was built, such as a member of a set `Init` picks from, it gives TLC's exit and counts if `Init` gives no initial state after the failing one. Otherwise TLC's count depends on where it built the value, so the check stops with exit 1. After a fingerprint error, TLC's second pass goes on through the rest of `Init`, counting each initial state, and its stack also lists every expression `Init` evaluates after the failing state; warpspec's report does the same. A compiled backend's claim of such an error is checked against the interpreter's first pass, and the interpreter's second pass then gives the report, so every backend prints the same stack and totals or stops with exit 1. The same applies to an error evaluating `Init` itself.

A tuple or record raises a key of the wrong kind itself, as it does a missing index or field: `<<1>>["a"]` gives `Attempted to access tuple at a non integral index: "a"`, and `[a |-> 1][1]` gives `Attempted to access record by a non-string argument: 1`. When the tuple or record was built during the pass, as a literal in the check, in `Next` or in `Init`, TLC reports it as a fingerprint error with the literal's position.

For `f == [y \in {1, "a"} |-> 0]`, TLC can evaluate `<<f, 1>>[2]` and `[f EXCEPT ![1] = 2][1]` without sorting the domain. The target of an application passes this behavior to its operands. For example, `[a |-> f, b |-> 1]["b"]` returns `1`, but `[a |-> f, b |-> 1].b` raises an error. `DOMAIN f`, `Len(<<f, 1>>)`, and an unapplied `[f EXCEPT ![1] = 2]` require the function value. Sorting its domain raises an evaluation error.

Sequence operators convert a function on `1..n` to a tuple when they need its elements. For example, `Append([i \in 1..2 |-> i], 3)[3]` returns `3`. The conversion evaluates both entries. An error in either entry stops the check even if you read only the appended value.

To list a lazy difference `S \ T`, the interpreter enumerates `S` and tests each member against `T`. It need not list `T`. A Cartesian product checks factors for emptiness from left to right, stopping at the first empty factor. A constraint that discards a successor without reading the set can avoid a membership error that would occur when storing the successor.

In a breadth-first search, `Cardinality(Nat)` exits 255 because the FiniteSets module rejects a value that it cannot enumerate. `Cardinality(SUBSET Nat)` exits 75 because the power set passes that check and fails when TLC computes its size. The same rule applies when TLC replays a step after an invariant error. The trace still ends at the state that failed the invariant.

`Cardinality(UNION {Nat})` and `Cardinality(Nat \cup Nat)` exit 75. TLC accepts the union and fails when it tries to list its members. An empty set in `{} \cup Nat` returns `Nat` itself, so `Cardinality` exits 255. `RandomSubset(1, UNION {Nat})` exits 75 because TLC must list the union to print the rejected argument.

Compiled backends can stop with exit 1 when they cannot determine the order of these operations. Examples include `Cardinality(UNION {Nat, {}})` and `Cardinality({1} \cup Nat)`.

`Permutations` sorts its input before it builds the permutations. In a successor, `Permutations({1, TRUE})` exits 75 because TLC cannot compare the two members. The same error in an assumption exits 10.

`Cardinality` sorts a set when it needs the size of that set. For example, `Cardinality(SUBSET {1, TRUE})` exits 75 during successor evaluation. But `Cardinality([{1, TRUE} -> {1}])` returns 1 because a function with a single possible output does not require a count of its inputs.

Sequence operators print an invalid argument when they report an error. For example, `SubSeq(<<UNION {Nat}>>, 2, 2)` exits 75 during successor evaluation because the range error makes TLC print the sequence. An empty slice with the bounds 2 and 1 succeeds.

Printing a rejected argument can require TLC to sort a set inside it. For example, `Len({1, TRUE})` exits 75 because the comparison fails. With `Len({1, 2})`, printing succeeds and TLC reports the sequence error with exit 255. Only members of the selected set affect the result.

TLC can print a binary union by printing each operand. For example, `Len((SUBSET {1}) \cup {TRUE})` exits 255. But `Len(UNION ((SUBSET {1}) \cup {{TRUE}}))` exits 75 because `UNION` must list the result and compare `1` with `TRUE`. If printing a function or filter requires an evaluation the backend cannot perform, the check stops with exit 1 and gives no verdict.

`SelectInSubSeq` and `SelectLastInSubSeq` check the bounds before testing any element. A reversed range returns 0. `RandomSubset` checks the source set even for a sample of size zero. For example, `ASSUME RandomSubset(0, SUBSET {1, TRUE}) = {}` exits 10 when TLC tries to size the power set.

If a lazy filter divides by zero in `Next`, the interpreter normally exits 255. TLC can wrap the error and exit 75 when it replays the action. This requires a set with a source location in the action and an operation that catches the error. A cached constant or a previous state has no such source, even for sets captured inside a filter or left unlisted by a `VIEW`. If TLC cannot sort a constant set at startup, it builds the set again where the action uses it.

Set operators give their result a source even when they return an operand. For example, if `C == Nat \X {1}`, testing `<<TRUE,1>> \in C` in the action gives exit 255. Testing the same tuple in `C \cup {}` or `{} \cup C` gives exit 75. Reading `C` through a parameter, tuple or record preserves its original source.

For a set built in the action, exit 75 applies when the error occurs while TLC counts a union with `Cardinality`, sorts the outer set of a `UNION`, lists or tests membership in a `SUBSET`, or checks `\subseteq` on a newly built left operand. In a Cartesian product, the initial check for an empty factor also catches the error. A later error while listing tuples gives exit 255. So does a predicate error while `\E`, `\A` or `CHOOSE` walks a filter or a binary union directly. A compiled check stops without a verdict if it cannot determine which set caught a membership error.

Use `--cpu --cpu-backend interp` for records with field names that are not TLC identifiers. For example, TLC prints the JSON record `{"0":1}` as `[0 |-> 1]` and the equal function as `("0" :> 1)`. A cold default check that finishes in the interpreter keeps both forms. The interpreter preserves field names and their order in `ALIAS` traces and in `POSTCONDITION` values from `CounterExample`, `TLCGet`, and startup draws. TLC prints record fields without quotes. To prevent a change in meaning, replay stops with exit 1 for a field that contains `|->`, `]`, or a comma, or that starts or ends with whitespace. Empty names and internal spaces are supported. The JIT and GPU backends stop with exit 1 when they read such a record, even inside a set or a sequence. They still accept the string key `"0"` in a function.

If a JSON record introduces several new field names during the search, the compiled backends can stop with exit 1 because the field order depends on the search. The interpreter keeps the order that it observed in each state or register.

`Print` and `PrintT` normalize copies of records and functions. A print can fail if TLC cannot sort the keys of a function. Printing leaves the original function in its previous order for a later `ToString` call. A single key needs no comparison, so a record used as the only key keeps its field order.

Counterexample traces print a function on string keys as a record only if every key is a valid name. For example, a function with keys `"a"` and `"$x"` prints as `("a" :> 1 @@ "$x" :> 2)`.

In a `POSTCONDITION`, `PrintT` orders fields in `CounterExample` and `TLCGet("stats")` by the order in which TLC first saw each name. For example, an action normally prints `name` before `location`. A spec that mentions `location` first can reverse that order. For a completed breadth-first search, the default statistics order is `worker`, `duration`, `generated`, `diameter`, `distinct`, `initial`, `queue`. Calling `ToString` on a fresh record preserves the order in which TLC built it.

The interpreter preserves all record fields from `IODeserialize`, including `""` and `"a b"`. JSON trace dumps use the structured state, so a key such as `"a |-> 1, b"` stays one key. A dump reports an error if it needs the printed form of a function with composite keys and cannot read the record fields safely. If a trace describes a set such as `Nat` or `SUBSET (1..13)` and the dump cannot list its members, the dump reports an error and writes no JSON. The check still reports the violation.

TLC compares an empty JSON object as equal to `<<>>` but prints them differently. Checks stop on empty JSON objects. If an initial state violates an invariant, the JSON report keeps both the displayed ALIAS and the original state.

The SVG operators require records for points and elements, including child elements. `ToJsonArray` accepts a function on string keys and writes a JSON object, as TLC does. `ToJsonObject([i \in 1..1 |-> 10])` writes `[10]`. The interpreter can stop if `TLCGetOrDefault` returns a value that could be either a tuple or a function.

You can test any environment variable name with `k \in DOMAIN IOEnv`. The JIT can also list `DOMAIN IOEnv` when some names cannot be record fields. On Unix, the first call to an IOUtils Java operator, including `atoi` or a read of `IOEnv.HOME`, reserves names and values in OpenJDK’s environment order. This can affect `SetToSeq`. A definition such as `Env == IOEnv` makes that call at startup even if the spec never reads `Env`. Extending IOUtils alone makes no call. If the environment order is unknown, a check can still run `atoi` or read one field. It stops if it must order two new names that IOUtils may have interned. Compiled checks also stop if ordering two strings depends on which one the search created first.

`Serialize` and `Deserialize` initialize IOUtils before they evaluate their arguments. They read the options first. Operators such as `atoi` evaluate their arguments first. When an `ASSUME` reads JSON, field names and string values reserve their places in input order. If a compiled check needs a runtime value table that cannot preserve the environment order, it stops with exit 1. Use `--cpu --cpu-backend interp` to keep that order without copying the process environment into generated code.

A function with a domain such as `{1, "a"}` can return a value for one key without sorting the domain. Inside an application target, `DOMAIN` also leaves the function lazy. For example, `<<DOMAIN [x \in {1, "a"} |-> 1], 2>>[2]` returns `2`. Outside the target, constructing that function raises a TLC comparison error. If a backend cannot reproduce that error, it stops with exit 1.

By default, `warpspec check` uses checked signed 64-bit integers in the configuration, loaded modules, constant definitions, assumptions, state checks, properties, views and finalizers. For example, `2147483647 + 1` gives `2147483648`. A larger result than the implementation can hold stops the check without an answer (exit 1). Automatic selection can use the interpreter if the compiled integer encoding is too narrow. An explicit JIT selection stops instead (exit 1). `--int-bits` changes storage, not arithmetic.

Some Java operators require signed 32-bit inputs or sizes. In default mode, Bitwise, TLC fingerprints (including GraphViz), IOSerialize, CBOR encoding, SVG coordinates, vector clock host keys, JSON integer reads and `atoi` stop with exit 1 if a required field exceeds this range. For example, `TLCFP(0..2147483647)` stops because the interval contains 2147483648 members.

A set TLC must list in full keeps TLC's 32-bit size limit in both modes. Storing a `SUBSET` of 31 or more members in a state, using it as a function's domain or drawing from it with `RandomElement` is TLC's error. So is a function set such as `[1..80 -> BOOLEAN]`, which a `CHOOSE` or quantifier lists too. Nothing lists an interval to choose, quantify or draw from it, so the default mode allows one of any size there: `RandomElement(0..2147483647)` draws a value, and `--tlc-ints` gives TLC's error.

With `--tlc-ints` or `warpspec tlc`, an oversized module numeral gives `TLC can’t handle a number this big`. An oversized positive configuration integer gives TLC’s general error. Both exit 255. The JSON result is `error` with kind `number_too_big`, the numeral text and its source (`spec` or `cfg`). Unlike TLC, WarpSpec accepts negative configuration integers within the selected range, including arguments and results in operator tables such as `F(-5) = -2`. The first matching row supplies the result. A replacement such as `F <- G` takes precedence over the table. Outside that range it stops without an answer (exit 1), not a Java number format error. Arithmetic overflow in `Next` or a constraint also exits 255. TLC reports a failed assumption or postcondition with exit 10, an initial evaluation error with exit 75 and a later invariant evaluation error with exit 76. An ALIAS evaluation error appears in the trace and does not replace the original verdict.

For a continued search, a later invariant evaluation error on a kept successor uses the error that TLC records last. If replay raises no error, a false `Assert` gives 14 and other errors give 255. A check that cannot establish the error class stops without a verdict.

Differences from TLC remain. An error that the generator raises through one of its generic checks, rather than at the standard module's operator, exits 75 where TLC may exit 255. Under `--dfid`, an error evaluating an invariant on a kept initial state stops with exit 1 (unsupported) rather than exiting 0 on a later pass as TLC does, while an error on a constraint-pruned initial state exits 75 as in TLC. See [Exit codes and TLC's command line](architecture.md#exit-codes-and-tlcs-command-line).

`warpspec sany` uses SANY's codes ([above](#warpspec-sany)), and `warpspec conform` its own ([conform.md](conform.md)).
