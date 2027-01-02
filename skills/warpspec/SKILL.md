---
name: warpspec
description: Model-check a protocol, state machine or concurrent algorithm by writing it as a TLA+ spec and running `warpspec check --json`, which explores every reachable state on the CPU, an Apple silicon GPU or an NVIDIA GPU. Use when designing or debugging distributed protocols, locks, consensus, caches, queues or any logic where interleavings matter and tests can't cover every ordering.
---

# Model checking with warpspec

`warpspec check Spec.tla` explores every reachable state of a TLA+ spec and checks its invariants. It reports TLC's distinct, generated and depth counts and uses TLC's exit codes. Use it to find interleavings that break a design before writing or changing the code.

## Install

```bash
# --skill-dir also installs this skill, as DIR/warpspec
curl -LSfs https://github.com/praveenperera/warpspec/releases/latest/download/install.sh | sh -s -- --skill-dir ~/.claude/skills
# on Windows x64 (PowerShell):     & ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1)))
# or with npm (Node 18 or newer):  npm install -g warpspec
# or without installing:           npx warpspec check Spec.tla --json
```

A CPU check needs nothing else: a cold check of a small model runs in-process on the built-in interpreter, and larger models compile in-process with the Cranelift JIT, liveness `PROPERTIES` included, with no Rust toolchain. On Apple silicon (macOS 15 or later) the GPU check runs through Metal, also with no toolchain. On an NVIDIA GPU warpspec writes the kernels as PTX itself (`--simulate` included on `sm_70` and newer), so a check needs only the driver. An older GPU, or a model the PTX emitter refuses, needs NVIDIA's NVRTC: warpspec uses an installed one, or downloads it only with `--install-nvrtc`, `WARPSPEC_INSTALL_NVRTC=1` or a yes at its prompt, and otherwise checks on the CPU. Ask the user before you pass `--install-nvrtc`: it downloads 51 to 330 MB under NVIDIA's license. `WARPSPEC_CUDA_BACKEND=nvrtc` compiles every model with it.

Automatic selection can fall back to the interpreter if the compiler refuses a layout or a value exceeds its default capacity. The JIT and rustc runner share `warpspec_abi::MAX_WORDS`, a limit of 512 64-bit words per state. Only the interpreter handles wider states. Selecting `--cpu-backend rustc` requires a stable Rust toolchain from https://rustup.rs (and on Windows the Visual Studio C++ build tools).

## Workflow

1. Write `Spec.tla` and `Spec.cfg` in their own directory (template below).
2. Run `warpspec check Spec.tla --json` with small constants first, such as 2–3 processes and messages bounded at 2–3. The report's fields are described by the JSON Schema in docs/schema/check-v1.json of the warpspec repository, versioned by the report's `schema_version`.
3. Read `result` and `exit_code`:

| exit | `result` | Meaning | What to do |
|---:|---|---|---|
| 0 | `ok` | Every reachable state satisfies every invariant and property | Increase the bounds, or add invariants / liveness properties |
| 12 | `violation` | `violation.property` (an invariant or a `[]P` property) failed; `trace` holds a shortest counterexample | Inspect `trace` to see the exact failing interleaving and fix the design (or the invariant) |
| 13 | `violation` | `violation.kind` is `initial` (a property false in an initial state), `action` (a `[][A]_v` property broken by a step; `trace` holds a shortest behavior through that step) or `temporal` (`violation.lasso` gives the `stem` and `cycle` lengths, `lasso_trace` their states) | Inspect `trace` or `lasso_trace`, then fix the step, check fairness (`WF`/`SF`), or fix the liveness bug |
| 11 | `deadlock` | A reachable state has no successor; `trace` holds a shortest path to it | Inspect `trace`, add the missing action, or `CHECK_DEADLOCK FALSE` (or `--no-deadlock`) if stopping is intended |
| 10 | `violation` | A `POSTCONDITION` was false or failed to evaluate, or a `_POSSIBLE` predicate was never witnessed. `postcondition.checked` lists the outcomes | Inspect the failed check and its name |
| 10 | `error` | `error.kind` is `assumption`: an ASSUME is false, not a Boolean, or raises an error | Fix the constants in the cfg, or the ASSUME |
| 14 | `error` | A false `Assert` in a breadth-first search evaluating an action, a `CONSTRAINT`/`ACTION_CONSTRAINT`, a `[][A]_v` property, a pruned-successor invariant, or a temporal atom | Inspect `trace` and the failing `Assert` |
| 75 | `error` | Core evaluator error (such as a function applied outside its domain) evaluating `Init`, an action, a constraint, a `[][A]_v` property, a pruned-successor invariant, an initial-state invariant, or a `VIEW` | See `error.hint` and `trace` |
| 76 | `error` | `error.kind`: `evaluation` (an invariant raised an error on a kept later state) or `invariant_level` (an INVARIANT with primes or temporal operators, refused before any state) | See `error.hint`; check a temporal formula as a PROPERTY |
| 77 | `error` | `error.kind` is `tautology`: the PROPERTYs' temporal conjuncts simplify to TRUE, refused before any state | Fix the PROPERTY so it says something |
| 255 | `error` | Standard-module operator error (`\div`/`%` by zero, `Head(<<>>)`, integer overflow, unset `TLCGet`), `action_property_evaluation`, `temporal_evaluation`, or any successor/initial error under `--simulate` or `--dfid` | Fix the expression `error.message` names |
| 3 | `paused` | Ctrl-C or SIGTERM paused a `--checkpoint` run; `stats` count the search so far and `checkpoint.dir` holds it | Rerun the same command with `--recover DIR` in place of `--checkpoint DIR` to finish it |
| 150 | `stopped` | `error.kind` is `spec`: the spec file is missing or SANY rejects it; the message gives SANY's error and location | Fix the syntax or the missing module |
| 151 | `stopped` | `error.kind` is `config`: the cfg is missing, malformed, or names what the spec does not define (an operator, a CONSTANT left without a value) | Fix the cfg |
| 1 | `stopped` | `error.kind`: `generation` (unsupported construct; message names it), `encoding_overflow` (compiled layout or encoding limit), `capacity` (table or GPU frontier full), `build` (including `--cpu-backend rustc` with no cargo found), `gpu_unavailable`, `recount_limit` (a level failed past the replay limit, so TLC's totals there are unknown), `runner` or `usage` | Rewrite the construct, widen bounds or pass `--int-bits`/`--tlc-ints`, raise `--slots` / use `--compact` (or `--frontier` for a full frontier), install Rust for `--cpu-backend rustc` or drop that flag, pass `--cpu`, or for `recount_limit` rerun with `--threads 1` and without `--compact` or `--spill` |

4. On success, `stats.distinct`, `stats.generated` and `stats.depth` match TLC exactly. Use them to check that the model explores what you meant: a tiny `distinct` usually means the guards are too strict. Every ASSUME is checked before the search, as TLC checks them: one the generator cannot evaluate stops the check with a `generation` error naming it, so rewrite it as a constant expression the generator can evaluate (or confirm it with TLC).

5. On invariant, deadlock and `[][A]_v` violations, and errors evaluating an invariant (exit 76) or computing a successor (exit 14, 75, or 255), `warpspec` reconstructs a shortest counterexample trace (`trace` in `--json`, TLC-style state dump in human output; pass `--no-trace` to skip or `--trace-limit N` to cap). To keep searching past the first violation, pass `--continue` (CPU only): the search covers the whole state space, and `violations` in `--json` lists each failing invariant (on an initial state the CONSTRAINT keeps, every invariant that fails, as TLC's `-continue` checks them, except in a model that runs `Print`, `PrintT`, `TLCGet` or `TLCSet` as it explores, which reports the first; on a pruned initial state and in each later state, the first that fails), deadlock or encoding overflow with how many states failed that way (`states`), the length of its shortest trace (`depth`) and that `trace`; the exit code is the highest-ranked failure's. Liveness violations print a lasso: `lasso_trace.stem` leads from an initial state into `lasso_trace.cycle`, which repeats forever, and `lasso_trace.back_to` names the step that closes the cycle (`action` is `Stuttering` when the last state stays put forever). Each state has the same `vars`/`tla` shape as a `trace` step. When the cfg names an `ALIAS`, each step's `vars`/`tla` hold the ALIAS record's fields as TLC prints them, `unaliased` holds the state's own variables, `alias.warnings` names states TLC prints unaliased (an evaluation error or a non-record), and `alias.error` names states warpspec could not alias and why.

## Spec template

`examples/Lock.tla` and `examples/Lock.cfg` next to this file check a simple lock across three processes (20 distinct states, exit 0). Delete the `~lock` guard from `Acquire` and the check exits 12 with `violation.property = "MutualExclusion"`.

```tla
---- MODULE Lock ----
EXTENDS Naturals

CONSTANTS Procs              \* model values, set in the cfg

VARIABLES pc, lock

\* one conjunct per variable gives the checker each variable's type
TypeOK == /\ pc \in [Procs -> {"idle", "waiting", "cs"}]
          /\ lock \in BOOLEAN

Init == pc = [p \in Procs |-> "idle"] /\ lock = FALSE

Request(p) == /\ pc[p] = "idle"
              /\ pc' = [pc EXCEPT ![p] = "waiting"]
              /\ UNCHANGED lock

Acquire(p) == /\ pc[p] = "waiting"
              /\ ~lock
              /\ lock' = TRUE
              /\ pc' = [pc EXCEPT ![p] = "cs"]

Release(p) == /\ pc[p] = "cs"
              /\ lock' = FALSE
              /\ pc' = [pc EXCEPT ![p] = "idle"]

Next == \E p \in Procs : Request(p) \/ Acquire(p) \/ Release(p)

\* the safety property: never two processes in the critical section
MutualExclusion == \A p, q \in Procs : (pc[p] = "cs" /\ pc[q] = "cs") => p = q
====
```

```
CONSTANTS Procs = {p1, p2, p3}
INIT Init
NEXT Next
INVARIANTS TypeOK MutualExclusion
```

## Modelling rules that matter here

- Give every variable a type in a `TypeOK`-style invariant (`x \in S`, `f \in [D -> R]`, `s \in Seq(S)` together with a length bound such as `Len(s) <= 3`, `m \in SUBSET Msgs`). Otherwise the generator infers types from Init and Next.
- Keep the state finite. Bound counters with a `CONSTRAINT` (`StateConstraint == clock[p] <= MaxClock`) or in `TypeOK`. The compiler uses proven bounds and lays out the state before search. Open integer bounds use 5 bits by default. Set the budget with `--int-bits N`. A proven bound keeps the room it needs whatever `--int-bits`, `--seq-words` or `--set-cap` you select, with or without `--no-auto-widen`. A value past a guessed bound starts the search again with more room, without repeating startup, and the `auto_widen` report field lists each step. Past the widest layout, or with `--no-auto-widen`, automatic selection continues on the interpreter, and a forced compiled check or a check with `--compact` or `--spill` stops with `encoding_overflow`. `--tlc-ints` uses TLC’s signed 32-bit open bounds and arithmetic, with TLC’s overflow diagnostics (`int_overflow`, exit 255 in an action).
- Use model values (`p1`, `p2`) for process ids, and `SYMMETRY` in the cfg to cut the state space when the processes are interchangeable.
- Liveness properties, `WF`/`SF` fairness, and initial/action `PROPERTY` checks run on the CPU, on Metal and on an NVIDIA GPU with the default direct PTX kernels; with `VIEW`, `SYMMETRY` or a liveness graph that does not fit on the device, the default backend runs such a model on the CPU (pass `--skip-liveness` to check safety only). Under `SYMMETRY`, temporal properties are checked over every state, so their verdict and counterexample can differ from TLC's (TLC checks the reduced graph, which can miss or invent violations); counts still match TLC's reduced search. With both `VIEW` and active `SYMMETRY`, temporal checks are unsupported; use `--skip-liveness` for safety only. `warpspec tlc` also checks them over every state, and prints no TLC symmetry warning.
- `VIEW` is supported: fingerprints are taken over the view, as TLC takes them, so states with the same view count once. Safety checks under a VIEW run on every CPU backend and on the GPU, and liveness `PROPERTIES` under a VIEW run on the interpreter, the Cranelift JIT and the rustc runner. Use a compiled CPU backend for `--spill`, the interpreter for safety `--simulate`, and an identity `VIEW` for `--dfid`. CPU `--continue` supports `VIEW`. `--compact` refuses `VIEW`, and temporal simulation with `VIEW` is unsupported.
- `ALIAS` in the cfg changes how counterexamples print, as in TLC (step 5 above).
- `TLCGet("level")`, `TLCSet(i, v)`, `TLCGet(i)`, `Print` and `PrintT` during search require the CPU. Read printed lines in the JSON `prints` field. Register writes can require a single worker. Numbered registers set by an `ASSUME` are available to `Init` and the search. State counters such as `TLCGet("distinct")` are unavailable during breadth-first exploration. During `--dfid`, these counters return `-1` and each iteration starts with fresh worker registers.
- `CommunityModules`, `TLCExt` and `Randomization` are built in. Point `--lib DIR` at an existing directory for local or custom modules.
- A `generation` error names the construct the generator couldn't lower. Rewrite that expression in plainer TLA+ (an explicit set, a bounded quantifier, no unbounded `Seq(S)` membership without a length bound) and rerun.

## Scaling up

- Increase one constant at a time; distinct states usually grow geometrically. The JSON gives `stats.seconds` and `stats.distinct_per_s` so you can extrapolate.
- `--threads N` sets the CPU thread count. The default uses all cores for CPU searches. The compiled CPU search keeps its visited index in memory by default. Use `--slots N` to limit discoveries or `--compact 2^k` for a compact index of 64-byte buckets. `--slots`, `--compact` and `--compact` with `--spill DIR` also size a GPU search. `--frontier N` sizes only a GPU search, and a CPU search ignores it.
- To spill to disk, use `--spill DIR` on a fast disk. Set the memory budget with `--spill-ram BYTES` (default half the available memory). Alternatively, `--auto-ram BYTES` uses the system temporary directory and requires a growing table without `--compact` or `--slots`.
- For a long compiled CPU safety check without runtime effects, `--checkpoint DIR` saves the search at level boundaries every `--checkpoint-interval` seconds (default 300) and when Ctrl-C or SIGTERM pauses it (exit 3). Start with a new or empty directory. Resume with `--recover DIR` and the same model and configuration. Checkpoints from earlier releases cannot be restored.
- `--dfid N` checks only behaviors of at most N states (N must be at least 2), depth first on one CPU thread, as TLC's `-dfid N` does. It finds a shallow bug in a model too large to check in full, with no frontier to hold. `stats.dfid.complete` is `false` when states deeper than N were left unexplored, so a pass covers only that depth, and a deadlock only one state short of it. Its `generated` count includes every state each deepening iteration expanded again.
- When a model is too large to search, `--simulate` walks random behaviors instead (TLC's `-simulate`) to hunt for deep bugs: `--num-traces N` behaviors (default 10000) of up to `--depth N` steps (default 100). It checks invariants, deadlock and `PROPERTIES` on each behavior (on the GPU via Metal or direct PTX when the model has no `PROPERTIES`, or with `--skip-liveness`, and on the CPU otherwise). A failure exits with the usual code and its behavior as `trace`. The report prints the `--seed` it used (`simulation.seed` in `--json`); rerun with that seed to repeat the same behaviors on any thread count. A pass only means no sampled behavior failed.
- `--coverage` reports generated and new states per action, including pruned successors in the generated count. An action with zero generated states may have a guard that never holds. `--dump-dot PATH` writes a Graphviz graph for small models and stops with exit 1 under `ALIAS`. Use `--dump-states PATH` to list the state variables. Both dumps and coverage run on the CPU.
- `--gpu` runs on the GPU: Metal on an Apple silicon Mac (macOS 15 or later), otherwise the first NVIDIA GPU (`--gpu-device N` picks another). On large models it is many times faster than the CPU, and the kernels compile in-process, usually in about a second. When the model or the flags cannot run on the GPU, `--gpu` stops and lists each reason (`gpu_ineligible` in `--json`) with how to fix it. If the GPU meets a failure it cannot put in TLC's order, the CPU settles the check (`outcome` is `cpu_settled`). Without `--cpu` or `--gpu`, the checker uses the GPU when one is usable and the model can run there, and the CPU otherwise, with a note saying why.
- `warpspec tlc [-option] Spec[.tla]` takes TLC's own command line (`-config`, `-workers`, `-deadlock`, `-continue`, `-dfid`, `-simulate`, `-checkpoint`, `-recover`, `-tool`, ...), prints TLC's messages and exits with TLC's codes, for scripts and tools written for `java tlc2.TLC`. `warpspec tlc -help` lists the options. Prefer `warpspec check --json` when reading results yourself.
- `warpspec sany [--lib DIR]... [--json] Spec.tla...` only parses and checks specs, as SANY does, in milliseconds and with no Java. It exits 0 when every spec is accepted, 4 for a semantic or level error and 255 for a parse error, printing each error and warning as `FILE:LINE:COL` and stopping at the first spec rejected. Use it to check an edit before running a model. `warpspec java [JVM options] tlc2.TLC|tla2sany.SANY|pcal.trans ...` runs a `java` command line written for the TLA+ tools.

## Useful flags

```
warpspec check Spec.tla [Spec.cfg] [--cpu|--gpu] [--cpu-backend auto|jit|interp|rustc]
              [--gpu-device N] [--install-nvrtc]
              [--threads N|auto] [--slots N] [--compact BUCKETS] [--auto-ram BYTES]
              [--frontier N] [--spill DIR [--spill-ram BYTES]] [--dfid MAX_DEPTH]
              [--checkpoint DIR [--checkpoint-interval SECS]] [--recover DIR]
              [--skip-liveness] [--no-deadlock] [--no-trace]
              [--trace-limit N] [--continue] [--lib DIR]... [--int-bits N | --tlc-ints]
              [--seq-words N] [--seq-cap-room] [--set-cap N] [--no-auto-widen]
              [--max-code-mb MB] [--max-temps N]
              [--simulate|--generate] [--num-traces N] [--depth N] [--seed N] [--replay N]
              [--coverage] [--dump-dot PATH|--dump-states PATH]
              [--json] [--cache-dir DIR] [--no-cache] [--build-only]
warpspec tlc [-option] Spec[.tla]          # TLC's command line, messages and exit codes
warpspec sany [--lib DIR]... [--json] Spec.tla...   # parse and check only, as SANY does
warpspec java [JVM options] MAIN_CLASS ...  # a java command line for tlc2.TLC, tla2sany.SANY or pcal.trans
warpspec pcal [-options] Spec.tla          # translate PlusCal byte-for-byte like pcal.trans, no Java
warpspec conform Spec.tla Spec.cfg log.jsonl # check a JSON Lines trace against the spec
warpspec gen Spec.tla Spec.cfg OUT         # emit model code and a manifest
             [--target rust|lir|gpu-lir|msl|cuda|wscode]...
             [--emit-lir FILE.lir] [--emit-msl FILE] [--emit-cuda FILE] [--emit-wscode FILE]
             [--manifest FILE] [--lib DIR]... [--int-bits N | --tlc-ints]
             [--seq-words N] [--seq-cap-room] [--set-cap N] [--skip-liveness]
             [--cache-dir DIR] [--max-code-mb MB] [--max-temps N]
warpspec doctor [--json]                   # what this machine can check on, and what to fix
warpspec cache status|clean|prune [--json] # the cache's size; empty it or drop old models
warpspec upgrade [--check] [--version TAG] # install or check for a newer warpspec release
```

`warpspec gen` accepts a Rust file or directory as `OUT` and defaults to Rust output. Repeat `--target` or pass a comma-separated list. `--emit` is an alias for `--target`.

`--no-deadlock` changes the cache key for compiled CPU checks and GPU kernels (Direct PTX, NVRTC, and Metal) alike, even though GPU launches also pass deadlock checking as a runtime flag.

Compiled models are cached in `~/.cache/warpspec`, or `%LOCALAPPDATA%\warpspec` on Windows (override with `--cache-dir` or `WARPSPEC_CACHE_DIR`). `warpspec cache clean` empties it but keeps downloaded NVRTC, and `warpspec cache prune --max-bytes 2G` drops the least recently used models.
