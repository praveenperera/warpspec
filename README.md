<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.svg">
    <img alt="warpspec" src="assets/logo-light.svg" width="377">
  </picture>
</p>

An explicit-state model checker for TLA+ that runs on every CPU core, Apple silicon GPUs, and NVIDIA GPUs. Small specs run on a built-in interpreter for fast startup; larger ones run on a Cranelift JIT or the GPU.

`warpspec` matches TLC's distinct states, generated states, depth, traces, and exit codes except where documented in [docs/tlc-compatibility.md](docs/tlc-compatibility.md) and [docs/architecture.md](docs/architecture.md#exit-codes-and-tlcs-command-line). On `PaxosCommit`, with ~1.36 billion distinct states, search drops from 4 h 40 min in TLC to 74.9 s on a 24-core CPU and 3.65 s on an RTX 5090. See [docs/benchmarks.md](docs/benchmarks.md) for benchmarks and TLC parity results.

A check prints only the output of the run that supplied its verdict. Startup runs once, on the interpreter, whichever engine searches after it: its writes and processes happen once, in TLC's order, and the compiled search or the interpreter's fallback starts from what startup left. If a state does not fit the compiled layout, automatic selection can retry on the interpreter without repeating startup writes or processes. An encoding limit can show the path to the limit without repeating the effects of a TLC counterexample. A stopped check keeps output from the selected run's startup and discards buffered search prints, state dumps, and the raw runner report. Partial compiled search counts can appear in `compiled_bfs`. Files already written by an authoritative startup and processes already started cannot be undone.

By default, integers are signed 64-bit, so a check accepts values past TLC's 32-bit range. An overflow past 64 bits stops the check without a verdict (exit 1). `--tlc-ints` keeps TLC's 32-bit range instead, where an overflow in `Next` is a TLC module error (exit 255). An untaken branch cannot raise an arithmetic error.

For a temporal property, warpspec checks specification assumptions before it checks the property. A postcondition can read a numbered register set by an assumption if the search leaves it unchanged. See [Liveness](docs/architecture.md#liveness) for when each type of property runs.

A `VIEW` lets the checker keep one state for each distinct view. If the view merges states with different successors, the search can miss a violation. See [counterexamples, VIEW and SYMMETRY](docs/cli.md#counterexamples-view-and-symmetry).

Use `warpspec check --dfid N` or `warpspec tlc -dfid N` to check safety along paths of up to N states (at least 2) on one CPU worker. The [CPU storage options](docs/cli.md#the-interpreter-and-the-cpu-backends) let a breadth-first search use compact buckets, wider fingerprints or a visited index that spills to disk.

With [depth-first search](docs/architecture.md#depth-first-iterative-deepening), TLC can select a different initial state on each run. If two paths fail for different reasons, the exit code depends on which path fails first. warpspec visits initial states in the order that `Init` generates them.

Use `warpspec check tests/specs/Jugs.tla --simulate --seed 7` to sample behaviors, on the GPU when one can walk the model. To repeat a failure, add `--replay N` with the reported behavior number. The worker count does not change the choices. Use `--generate` instead to check one randomly selected successor per step, retrying if a constraint excludes it. A successful sample does not prove the whole model safe. Leave CPU selection on automatic for behavior files and checks that need the interpreter. See [simulation and replay](docs/cli.md#simulation-and-replay).

Beta. The CLI and supported TLA+ subset are still changing.

## Install

```bash
# Linux and macOS
curl -LSfs https://github.com/praveenperera/warpspec/releases/latest/download/install.sh | sh
```

```powershell
# Windows x64
& ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1)))
```

```bash
# Cargo
cargo binstall warpspec           # prebuilt binary
cargo install --locked warpspec   # build from source
```

```bash
# npm
npm i -g warpspec
npx warpspec check Spec.tla
```

<<<<<<< HEAD
The prebuilt binary needs no Java, Rust toolchain, or CUDA toolkit. To build from source or use `--cpu-backend rustc`, install stable Rust with Cargo. Apple silicon GPUs require macOS 15 or later. Run `warpspec doctor` to see what this machine can check on, without creating a cache.
||||||| 3e86a7b80
The prebuilt binary needs no Java, Rust toolchain, or CUDA toolkit. To build from source or use `--cpu-backend rustc`, install stable Rust with Cargo. Apple silicon GPUs require macOS 15 or later. Run `warpspec doctor` to check CPU support and cached code without writing files.
=======
The prebuilt binary needs no Java, Rust toolchain, or CUDA toolkit. To build from source, install stable Rust with Cargo. Apple silicon GPUs require macOS 15 or later. Run `warpspec doctor` to check CPU support and cached code without writing files.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

For CI, use the [GitHub Action](docs/github-action.md) at `praveenperera/warpspec@v0.5.0`. The [install script](scripts/install.sh) installs the [agent skill](skills/warpspec/SKILL.md) when you pass `--skill-dir DIR`.

## Quickstart

```bash
warpspec check skills/warpspec/examples/Lock.tla
```

```
No error has been found.
49 states generated, 20 distinct states found, 0 states left on queue.
```

`warpspec check` picks up a matching `.cfg` beside the spec. A small spec finishes on the interpreter; a larger one runs on the GPU when the model fits there, and on the Cranelift JIT otherwise. `Bags`, `CommunityModules`, `TLCExt`, and `Randomization` are built in. For example, `Cardinality(SubBag([a \in {"S"} |-> 2]))` gives 3, one subbag for each possible count from 0 to 2. A nested module with the same name uses its own definitions.

By default, `warpspec check` uses checked signed 64-bit integers. For example, `2147483647 + 1` gives `2147483648`. Use `--tlc-ints` for TLC’s signed 32-bit arithmetic. `warpspec tlc` always uses this mode.

Long interpreter searches report progress even when you redirect output. Use `WARPSPEC_PROGRESS_INTERVAL=5` for reports every 5 seconds. See [progress and interruption](docs/cli.md#output).

When a check fails, `--no-trace` hides the counterexample. The checker still runs the recovery checks that can affect TLC’s result. If it cannot establish that result, it stops with exit code 1.

A parameterized `INSTANCE` can take operators as arguments. For example, `P(k, F(_, _)) == INSTANCE Sub WITH K <- k, Op <- F` takes a value and a binary operator. The same form works inside `LET`.

An unscoped configuration override such as `Nat <- Small` applies to the root declaration. A module that extends `Naturals` shares that declaration. A module with its own `LOCAL INSTANCE Naturals` keeps its own declaration. If the root has no matching declaration, a value assignment is ignored and a replacement is rejected with exit code 151, as in TLC. The default check gives TLC's answer for these models. A compiled backend or a `--compact` or `--spill` search may instead stop with exit code 1 and no result.

Use `I!Foo = 2` or `I!Foo <- Two` to select a named instance's definition. Use `G(1) = [M] 2` to set a table entry for the body that module `M` selects. A private definition in another module does not take the value of a root constant with the same name.

If a constant replacement reads an unassigned state variable during startup, the configuration fails with exit code 151. A failed constant-level expression is evaluated again when the model uses it.

The interpreter uses the definitions in a local `TransitiveClosure` module when no Java method replaces them. It can search a model whose `ALIAS` alone uses `SVG!NodesOfDirectedMultiGraph`. It stops without a verdict if a trace needs the layout coordinates, or if the spec never mentions an option name the layout reads, such as `view_height`.

Module-scoped config values apply when the Java operator has a different parameter count and TLC keeps the source definition. For example, `CONSTANT factorial = [Combinatorics] 7` assigns the function value itself. The `SequencesExt` replacement operators use Java string rules for strings and the module definitions for other sequences.

`AllSubSeqs` requires a sequence. For example, `AllSubSeqs([a |-> 1])` fails with a TLC argument error.

`JsonDeserialize` and `ndJsonDeserialize` keep numeric field names such as `"0"` as strings. They accept bare field names and single-quoted strings, such as `{a: 'x', b: 1}`. If the checker cannot determine how TLC reads the input, it stops without a verdict.

`Print` and `PrintT` write a line only after TLC can format every argument. This includes constant bag differences at startup. A comparison error during formatting fails the assumption or search step that called the operator. A line longer than 80 columns wraps as TLC wraps it, on every CPU backend.

With `F <- G`, a constant definition `G` runs in the startup position of `F`. If `G` comes first, its body runs twice during startup. A direct read of `G` uses the last result. A definition that `G` reads before its own position still runs at that position. Each use of `F` evaluates the body of `G` again. For example, a print in that body can appear at startup and again during the search.

The interpreter treats operations that depend on model names, the current trace, or the run as state dependent. It also tracks random draws separately from register access. This limits when the interpreter can reuse a value or defer its evaluation.

Use `warpspec check --continue` to get a shortest trace and a count for each violated invariant. The CPU search continues past false invariants but stops at a deadlock or evaluation error. With only false invariants, `check --continue` exits 12 and `warpspec tlc -continue` exits 0. The TLC command prints each violation in order with the model output. A diagnostic replay does not increase the violation count. When an error or deadlock ends a continued search, the JSON report gives the closing counts in `stopped_bfs` or `compiled_bfs`, not `stats`.

For ordered file writes in `Init`, `Next`, and invariants, use `--cpu-backend interp` with exact storage. The interpreter supports `JsonSerialize`, `CSVWrite`, `CSVWriteRecord`, and `CBORSerialize`. With automatic selection, the interpreter can also resolve a stop request during `--continue` if it can retry without repeating external effects. A call to `TLCSet("exit", TRUE)` finishes the current initial states or the current parent’s successors. The JSON field `stats.queue` gives the number of states left. If a failure interrupts `Init`, `stats.init_generated` counts only the states generated through that failure, including repeats and states removed by constraints. The interpreter holds runtime writes in memory until the search and its final checks give a result. Later reads in the same check see pending replacements and appends in order, including reads in a postcondition. They also see new parent directories and writes through hard links or symbolic links. Replacing a write-only file keeps it write-only. If final checks stop the run, the interpreter discards pending writes. It checks all destinations before it writes the first file and completes the writes before it prints the answer. If a write fails, the check reports a fault with only the startup prints. Files already written can still have changes. It refuses a trace that can repeat those writes, a process that could read unpublished files, or a liveness check on a stopped graph. A `POSTCONDITION` of a check without a counterexample can run a process once every held write is on disk.

A writer that cannot open its file fails as TLC's Java override fails, with the same message. That happens when the path is a directory, or, for `IOSerialize`, `CSVWrite` and `CSVWriteRecord`, when its parent directory is missing. `JsonSerialize`, `ndJsonSerialize` and `CBORSerialize` create missing parent directories, as TLC does.

A trace shows `SUBSET S` when the base set has at least seven elements. A compiled check can finish without a trace. If a packed trace cannot distinguish a powerset from a listed set, the compiled backend stops. Use `--cpu-backend interp` to keep the original expression.

If WarpSpec cannot evaluate an `ALIAS` on a looping or stuttering counterexample, it stops without a trace. Remove the `ALIAS` entry to see the original state variables.

An `ALIAS` can write a file for each state in a counterexample. For example, `SVGSerialize(doc, "frame", TLCGet("level"))` writes `frame001.svg`, `frame002.svg`, and so on in the directory where you run the check. A passing check writes none. Like TLC, the interpreter (`--cpu-backend interp`) evaluates the `ALIAS` twice on each state: once while it prints the trace, then again while it builds the counterexample. An `ALIAS` that appends to a file therefore adds each state's line twice. Every check writes the files only once it has TLC's answer, so a check that stops writes none. Compiled checks stop when an `ALIAS` appends to a file.

The CPU JIT also supports packed sets stored inside interned values, such as a sequence of sequences of sets. These models run on the CPU. With `SYMMETRY`, the checker compares interned values, not their allocation order. If it cannot determine whether TLC would reach a comparison error, it stops without a verdict.

The GPU can check safety with `VIEW` or `SYMMETRY`. Temporal checks with either option use the CPU. With `SYMMETRY`, WarpSpec checks temporal properties on the full state graph and reports reduced safety counts. With `VIEW`, it checks that a reported cycle closes on a concrete state. With both `VIEW` and active `SYMMETRY`, it stops without a temporal verdict. Use `--skip-liveness` for safety only. See [TLC compatibility](docs/tlc-compatibility.md).

## Commands

```bash
warpspec check Spec.tla                              # check a spec
warpspec check Spec.tla --gpu-report                 # report model eligibility and device availability
warpspec check Spec.tla --build-only                 # compile without searching
warpspec tlc -workers auto -config MC.cfg Spec.tla   # TLC-compatible CLI
warpspec sany Spec.tla                               # parse and check without Java
warpspec pcal -wf Spec.tla                           # translate PlusCal without Java
warpspec conform Spec.tla Spec.cfg run.jsonl         # check a JSONL trace against a spec
warpspec java -cp tla2tools.jar tlc2.TLC Spec.tla    # drop-in shim for java TLA+ scripts
warpspec gen Spec.tla Spec.cfg Out.rs                # write a Rust model and its manifest
warpspec cache status                                # the cache's size by area and its limit
warpspec upgrade                                     # update to the latest release
```

`warpspec tlc` shows source locations for evaluation errors and warns once for each state-level property. The interpreter reports how many new states each expansion found. See the [TLC command options](docs/cli.md#warpspec-tlc) for output formats and CPU backends.

WarpSpec prints a function with a nonempty domain as a record when every key is a string that TLC accepts as a field name. For example, `"a" :> 1` prints as `[a |-> 1]`. An empty key keeps the function form `("" :> 1)`.

`PrintT(CounterExample)` orders action fields by when TLC first encountered their names. For example, `name` usually precedes `location`. If the spec introduces `location` first, that field prints first. When a check ended in an evaluation error, the record also has `console |-> FALSE`, as in TLC. The interpreter stops on the `CounterExample` of a temporal property's loop. If `Init` fails before it assigns every variable, a check with a `POSTCONDITION` or `_POSSIBLE` stops without a verdict, because TLC evaluates them over the partial state.

The interpreter preserves record fields from JSON, CSV, CBOR, and TLC binary files. For example, it prints `{"0":1}` as `[0 |-> 1]`. JSON trace dumps keep the original keys, including spaces and empty names. Aliases and postconditions keep the field order from the trace, even for names first read during search. If a field name makes the printed record ambiguous, replay stops with exit 1. A cold default check can run this model in the interpreter. JIT and GPU checks stop with exit 1 when a record field is not a TLC identifier. Use `--cpu --cpu-backend interp` for these records. Empty JSON objects are unsupported. Compiled checks stop if they cannot determine the order of strings created during search.

The interpreter accepts functions on `1..n` as sequences. For example, `Tail([i \in 1..2 |-> i])[1]` returns `2`. Like TLC, `DOMAIN` keeps a function lazy inside an application target. JSON trace dumps preserve TLC’s record field order.

IOUtils calls such as `atoi` can run even when the order of the environment variables is unknown. If a check needs that order to sort two new strings, it stops with exit 1. Compiled checks also stop if runtime string ordering would require embedding private environment names in generated code. Use `--cpu --cpu-backend interp` for these models.

If the search cannot identify the first failure in TLC’s order, it stops with an error instead of reporting a different failure.

See [docs/cli.md](docs/cli.md) for all flags, exit codes, and cache controls, plus [docs/pcal.md](docs/pcal.md) and [docs/conform.md](docs/conform.md).

## Limits

A set can have more than 64 members. A sparse set such as `{1, 1000000}` stores the two members in TLC order. A filter can reduce a larger temporary before storage. For example, `--set-cap 2` lets the compiled search keep a sparse set of two members. The compiler uses proven bounds to size the state. If no bound is known, a candidate that exceeds the sparse set capacity stops the compiled search even if a constraint would discard it.

The `--int-bits`, `--seq-words` and `--set-cap` options set the room of variables with no proven bound. A proven bound always keeps the room it needs, with or without `--no-auto-widen`. If a value exceeds the selected room, automatic selection uses the interpreter and preserves startup effects. A forced compiled search or a search with `--compact` or `--spill` stops with `encoding_overflow`.

Compiled checks need a finite storage layout for each variable. The compiler can infer it from a `TypeOK`-style invariant or from `Init` and `Next`. If it cannot, automatic selection can use the interpreter. Checkpointing, coverage, and TLC runtime operators run on the CPU.

The CPU can store nested values in an arena. Keep the complete checkpoint directory when you move a saved search between the JIT and the standalone Rust runner. The state words need the saved arena to identify their values.

## Docs

[CLI reference](docs/cli.md) · [Benchmarks and TLC parity](docs/benchmarks.md) · [TLC compatibility](docs/tlc-compatibility.md) · [Architecture](docs/architecture.md) · [Formal models and proofs](formal/README.md) · [TLA+ syntax](docs/syntax.md) · [PlusCal](docs/pcal.md) · [Trace conformance](docs/conform.md) · [GitHub Action](docs/github-action.md) · [Releasing](docs/releasing.md)

To change the code, read [AGENTS.md](AGENTS.md) for the rules, then [where each rule lives](docs/architecture.md#where-each-rule-lives) for its owner and tests. Each crate has a README, listed in the [repository layout](docs/architecture.md#repository-layout).

## License

Copyright 2026 Praveen Perera. Licensed under the [Apache License, Version 2.0](LICENSE). Bundled TLA+ modules, the SANY port, and third-party specs keep their own licenses; see [THIRD_PARTY_LICENSES.md](THIRD_PARTY_LICENSES.md).
