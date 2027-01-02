# Trace conformance

`warpspec conform Spec.tla Spec.cfg log.jsonl` checks that a log of a real system's execution is a behavior of the spec. Each observation can include all or part of a state and the action that led to it. The command answers with an exit code and, when the log does not conform, the first line no behavior of the spec explains, the spec states matched just before it and the spec states nearest to what the log says.

To compare WarpSpec with TLC on a suite of models, use [`cargo xtask verify-conformance --suite tlc-test-model`](../xtask/README.md#conformance-suites). It compares checker results, including traces and printed output. Use `--backend` for that command and `--cpu-backend` for log matching.

<<<<<<< HEAD
`warpspec conform` reads the log and evaluates the spec configuration and assumptions once. It walks the log on one CPU thread. With `--cpu-backend auto`, it tries the Cranelift JIT. If the compiler cannot represent the model or refuses a layout that exceeds the room allowed by `--no-auto-widen`, the interpreter checks the log from the first observation with the same startup values. It also restarts from the recorded startup if a compiled check cannot finish, a value exceeds the encoding, or an error leaves out the steps that could explain the log. An explicit `--cpu-backend jit` or `--cpu-backend rustc` stops with exit 1 in these cases and gives no partial result. Use `--cpu-backend interp` to select the interpreter directly.
||||||| 3e86a7b80
`warpspec conform` reads the log and evaluates the spec configuration and assumptions once. It walks the log on one CPU thread. With `--cpu-backend auto`, it tries the Cranelift JIT. If the compiler cannot represent the model or refuses a layout that exceeds the room allowed by `--no-auto-widen`, the interpreter checks the log from the first observation with the same startup values. It also restarts from the recorded startup if a compiled check cannot finish, a value exceeds the encoding, or a successor walk is incomplete. An explicit `--cpu-backend jit` or `--cpu-backend rustc` stops with exit 1 in these cases and gives no partial result. Use `--cpu-backend interp` to select the interpreter directly.
=======
`warpspec conform` reads the log and evaluates the spec configuration and assumptions once. It walks the log on one CPU thread. With `--cpu-backend auto`, it tries the Cranelift JIT. If the compiler cannot represent the model or refuses a layout that exceeds the room allowed by `--no-auto-widen`, the interpreter checks the log from the first observation with the same startup values. It also restarts from the recorded startup if a compiled check cannot finish, a value exceeds the encoding, or a successor walk is incomplete. An explicit `--cpu-backend jit` stops with exit 1 in these cases and gives no partial result. Use `--cpu-backend interp` to select the interpreter directly.
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

If compilation exceeds a limit you set with `--max-temps` or `--max-code-mb`, the command stops with exit 1 even under `auto`. These limits do not apply to `interp`.

```sh
warpspec conform specs/ewd998/EWD998.tla specs/ewd998/EWD998_N3_safety.cfg run.jsonl
warpspec conform MCKVS.tla MCKVSSafetySmall.cfg commits.jsonl --hidden 2 --behavior --json
warpspec conform DynamicSpec.tla DynamicSpec.cfg trace.json --cpu-backend interp
```

## Options

| Flag | Default | Meaning |
|---|---|---|
| `--hidden N` | `0` | Allow up to `N` unobserved `Next` steps before each observation after the first. The first must match `Init` |
| `--no-stutter` | off | Require each observation after the first to advance by a step of `Next` (disallow stuttering) |
| `--no-invariants` | off | Skip invariants and initial-state / `[][A]_v` properties along the log |
| `--behavior` | off | Print a full-state matching spec behavior when the log conforms (also populated in JSON `behavior`) |
| `--max-frontier N` | `1048576` (`2^20`) | Maximum distinct states per observation or hidden step (minimum 1). Exceeding it stops the check with exit 1 |
| `--nearest N` | `3` | Number of matched states and nearest candidate states shown on a mismatch |
| `--skip-liveness` | off | Skip liveness, initial-state and `[][A]_v` properties. State predicates written as `[]P` still run as invariants |
| `--int-bits N` | `5` | Set room for open integer bounds (1 to 32). Conflicts with `--tlc-ints` |
| `--tlc-ints` | off | Use TLC’s signed 32-bit literals, arithmetic and open bounds |
| `--seq-words N` | one or two words, depending on element width | Reserve 64-bit words per unbounded sequence (1 to 16) |
| `--seq-cap-room` | off | Reserve one extra element in sequences capped by a constraint |
| `--set-cap N` | `16` | Set member capacity for unbounded sparse sets (1 to 64) |
| `--no-auto-widen` | off | Give an open sequence of handles fixed slots instead of one handle of any length. Proven bounds keep their own room |
| `--max-temps N` | `4000000` | Stop with exit 1 if compiling the model needs more than `N` temporaries. Without this flag, `auto` uses the interpreter above the default. `0` removes the limit. Ignored by `interp` |
| `--max-code-mb MB` | none | Stop with exit 1 if the generated Rust exceeds `MB` MiB. `0` removes the limit. Ignored by `interp` |
| `--cpu-backend <auto\|jit\|interp>` | `WARPSPEC_CPU_BACKEND` or `auto` | Select the CPU engine. An explicit flag overrides the environment |
| `--lib DIR` | none | Add a module search directory. Repeat for more directories |
| `--cache-dir DIR` | `WARPSPEC_CACHE_DIR` or the OS cache directory | Set the compiled model cache directory |
| `--cache-max SIZE` | `WARPSPEC_CACHE_MAX` or `128M` | Limit the managed cache size, e.g. `2G`, `0` or `unlimited` |
| `--no-cache` | off | Build without reading or writing the model cache |
| `--json` | off | Print a single structured JSON object on stdout |

## The log

Supply at least one observation. The log is either **JSON Lines** (one JSON object per non-blank line; blank lines are skipped while preserving file line numbers) or a single **JSON array** of JSON objects (`[{...}, {...}]`, numbered from `1`). Each observation takes one of two forms:

```jsonl
{"x": 1, "msgs": [], "action": "Send"}
{"state": {"x": 1, "msgs": []}, "action": "Send", "timestamp": 1700000001}
```

In the flat form, every key is a variable of the spec, except `action`, which names the action unless the spec has a variable called `action`. The second form is an envelope: an object with a `"state"` object (for a spec with no variable named `state`) and an optional `"action"` string or `null`. Extra non-spec top-level metadata keys in an envelope (such as `"timestamp"` or `"trace_id"`) are ignored, while top-level keys naming a spec variable outside `"state"` or mistyping `"action"` (such as `"Action"`) are rejected so misplaced constraints never silently become wildcards. A spec with a variable named `state` reads every observation in the flat form.

A variable a line leaves out matches any value, so a log may observe only part of the state: `{"token": {"pos": 0, "q": 0, "color": "black"}}` matches every state with that token. A line with no variables matches any state.

An unknown variable in a flat observation or inside `state` stops the command with exit 1. An unknown action also stops it, even on the first line. The error identifies the line and lists the spec’s variables or actions. Malformed JSON or a non-object observation stops the command before model generation.

### Values

A value matches the TLA+ values whose JSON forms it has, as `warpspec check --json` writes a trace state's `vars`, so a state copied from a counterexample is a valid line.

| JSON | Matches |
|---|---|
| an integer | that integer |
| `true`, `false` | that Boolean |
| a string | the string, or the model value of that name |
| an array | a sequence, or a function on `1..n`, with these elements in order; or a set with the matching entries in any order; or, when every element is a `[key, value]` pair, a function with exactly these pairs |
| an object | a record with exactly these fields, a function whose domain prints as these keys (integers in decimal, Booleans as `TRUE` and `FALSE`, strings and model values as themselves), or a sequence whose indices print as these keys |
| `{"#tup": [...]}` | a sequence or a function on `1..n` only |
| `{"#set": [...]}` | a set only. Repeated entries can match distinct members with the same JSON spelling, such as the string `"a"` and the model value `a` |
| `{"#map": [[k, v], ...]}` | a function (or a record or sequence) with exactly these pairs, for keys an object cannot hold. Each pair must match a distinct entry, even when a string and a model value have the same JSON spelling |
| `{"#bigint": "123"}` | that integer |

The `#` forms are the [Informal Trace Format](https://apalache-mc.org/docs/adr/015adr-trace.html)'s. Only an object whose one key is `#set`, `#tup` or `#map` holding an array, or `#bigint` holding a string, is read as one. Any other key starting with `#` is a plain field or key, as is a tag holding anything else: `check --json` writes the function `"#set" :> 1` as `{"#set": 1}`. Sets and records compare in any order, nested ones included. Numbers with a fraction or beyond 64 bits, and `null`, are refused.

For an array or `#set` that represents a set, each member needs a separate entry. Each extra entry must match a member. For example, `{"a", a, "b"}` needs two copies of `"a"` in JSON. The log `["a","b","b"]` lacks one. Repeats can have different spellings. Both entries in `[[1,2],[2,1]]` match the single member of `{{1,2}}`.

The command applies TLC’s fingerprint rules before it compares a state with the log. If TLC cannot prepare the state, the command stops even if the log omits the variable or another state matches. For example, `x = Nat` normally stops the command. A constant `VIEW` can let TLC fingerprint the state. In that case, a log can omit `x`. An observed value must have a finite representation.

### Action names

An action is named as TLC names the actions of `Next` and as counterexamples print them. `Send` matches every step `Send` takes, and the call `Send(p1, 0)` only the step with those arguments, where TLC splits `Next` into one action per constant argument. TLC splits `Next` no further than an `\E` over a set known only at run time: in KeyValueStore, `\E t \in tx : CloseTx(t)` is part of the action `Next`, not an action `CloseTx`, while `\E t \in TxId : OpenTx(t)` gives `OpenTx(t1)`, `OpenTx(t2)` and `OpenTx(t3)`. The error for an unknown action lists the names the spec has.

For example, `{"x": 1, "action": "Step(1)"}` selects the call with argument 1. The matching behavior shows `"action": "Step"` and `"call": "Step(1)"`. On the first line, the action name must resolve, but it does not filter `Init`. The report includes a note when this happens.

## Matching

The first line is matched against `Init`'s states (those the `CONSTRAINT` keeps), all of them even under a `VIEW`, where `check` keeps only the first state with each view, as the system may start in any. Each later line is matched against the states the previous line's matches step to:

- by one step of `Next`, after up to `--hidden N` steps the log did not record (0 by default). A line's action applies to its own step, not to the hidden ones before it
- by a stuttering step, which repeats the state, unless `--no-stutter`. A line that names an action never matches a stuttering step

States that fail a `CONSTRAINT` or `ACTION_CONSTRAINT` are not states of the model. They cannot match, and no check runs on them. `warpspec check` differs: as TLC does, it checks the invariants on a pruned state too. Matching keeps distinct full states even when `VIEW` or `SYMMETRY` gives them the same fingerprint.

The `explored` count includes every generated successor copy, including copies that constraints prune. Repeated copies can lead to one frontier state. Stuttering and work to find the nearest states after a mismatch do not increase the count.

A spec that calls TLC's runtime operators runs as `check` runs it. The `ASSUMEs`' and `Init`'s register writes (`TLCSet`) happen before the first line is matched, and nothing the spec prints is shown. `TLCGet("level")` is the length of the behavior up to the state, counting hidden steps but not stuttering ones, with `Init`'s states at level 1, so a `CONSTRAINT` on the level bounds the log as it bounds the search. A state reached at two levels is matched at each. A spec that writes registers in `Next` reads the values left by the order in which `conform` explores the steps. This order can differ from the system’s or TLC’s order. The matcher keeps a shortest path to each state for each outcome, so a later observation can distinguish a clean path from one that failed a check. A spec that reads `TLCExt!Trace` or `TLCExt!PickSuccessor`, or a configuration with `_POSSIBLE`, stops with exit code 1 on every engine, even where matching would never evaluate it: `conform` keeps no behavior prefix or seen-state set for each state and checks no `_POSSIBLE` witness.

`--max-frontier N` (default 2^20) limits the number of distinct states one line may match or one hidden step may reach. Duplicate initial states count once for this limit and for `init_states` in a mismatch report. The command stops with exit code 1 if the count exceeds the limit.

## Checks along the log

The cfg's invariants are checked on every matched state and on every hidden state on any path of at most `--hidden` hidden steps to it. A hidden state that leads to no match is not checked, so an evaluation error or encoding overflow there does not stop the run, on any CPU backend. The initial-state `PROPERTIES` are checked on the first line's matches. The `[][A]_v` `PROPERTIES` are checked on every step of `Next` on those paths.

Under partial observations or hidden steps, a log prefix may be consistent with multiple spec behaviors where some satisfy all checks and others violate a check. `warpspec conform` reports a violation (exit code 22) only when **every** spec behavior consistent with the log up to that observation violates a check; if at least one consistent behavior remains clean, matching continues along both clean and violating paths and a conforming run emits a note naming the undecidable check. A line that pins down the hidden variables resolves the ambiguity.

Temporal `PROPERTIES` (`<>P`, `~>`, fairness) are not checked: no finite log violates them. The report lists them under `unchecked_properties`. Each state's checks run in TLC's order. On an initial state, TLC evaluates the temporal atoms needed to build the initial tableau, then invariants, then initial-state properties in cfg order, then the remaining temporal state atoms. On a successor, the invariants come before the action properties. The first failing check determines the report. A check fails when it is false or when evaluating it raises an error that TLC raises too, such as a division by zero. The report then gives `invariant evaluation error` or `property evaluation error` as its kind, also for a state predicate of a temporal property. A check WarpSpec itself cannot decide, such as one whose value exceeds the encoding, never counts as a failure: `auto` uses the interpreter, and an explicit compiler stops with exit 1. A `PROPERTY` of the form `[]P`, with `P` a state predicate, is an invariant to `warpspec`, as it is to TLC, so it is checked as one and stays checked under `--skip-liveness`. `--no-invariants` checks neither the invariants nor the `PROPERTIES`, and `--skip-liveness` drops the other `PROPERTIES` from the model, as for `check`.

## When the log does not conform

The report names the first line no state matches, what it observed, and the candidates nearest to it: `Init`'s states for the first line, else every state the previous line's matches reach as the matching does (stuttering, and up to `--hidden` + 1 steps). Candidates are ranked by how many observed variables they get wrong, plus one when their action is not the one the line names; on a tie, one with the line's action comes first, then a step of `Next` before a stuttering step, then the order the search met them. A state reached more than once is listed once, at its best rank. For each it gives the actions from the matched state (each with its constant arguments, as in `Step(1)`), its state, and each wrong variable with the log's value and the spec's. A transition mismatch also gives the states the previous line matched and the behavior up to the state the nearest candidate steps from, or up to the first state the previous line matched when there is no candidate (as when that state deadlocks under `--no-stutter`). `--nearest N` (default 3) sets how many matched states and candidates are shown.

If `Init` or `Next` raises an error, the states it gave before the error and those of the other actions can still explain the log. The command then exits 0, with a note that names the error. It reports no mismatch and no violation after such an error, since a missing step might have explained the log, and stops with exit 1.

A mismatch requires a complete search for matching states. If automatic selection retries an incomplete compiled run, only the interpreter’s result is used. A stop returns exit 1 with no match counts, mismatch, violation, or behavior.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | The log conforms |
| 20 | The first line matches no initial state |
| 21 | A later line matches no state the spec reaches |
| 22 | Every matching path fails an invariant, an initial-state property or a `[][A]_v` property |
| 1 | A usage, log, spec, build or evaluation error, an incomplete check, or a limit exceeded |

## JSON output

`--json` prints one object on stdout. Command-line errors return only `tool`, `command`, `verdict`, `exit_code` and `error`. Once the command starts, the report also identifies the WarpSpec `version` and the input files.

| Field | Meaning |
|---|---|
| `verdict` | `conforms`, `init_mismatch`, `transition_mismatch`, `violation` or `error` |
| `exit_code` | The exit code above |
| `spec`, `cfg`, `log`, `cpu_backend` | Input paths and the selected engine (`jit` or `interp`). The engine can be `null` on an early error |
| `observations`, `matched` | Observations in the log and observations matched (the failing one included for a violation) |
| `hidden`, `stutter` | Hidden step limit and whether stuttering is allowed |
| `explored` | Generated successor copies, including pruned copies, counted once |
| `frontier_max`, `frontier` | The most spec states one line matched, and those the last line matched when the log conforms |
| `checked` | The `invariants` and `properties` checked along the log |
| `unchecked_properties` | Temporal properties not checked |
| `mismatch` | Exits 20 and 21 include `line`, `expected` (`vars`, `action`), `nearest` and either `init_states` or `last_matched` (`line`, `total`, `states`). The report omits absent `trace` and empty `notes` |
| `violation` | For exit 22: `line`, `hidden` (whether the failing state was a hidden step before `line`), `kind` (`invariant`, `action property`, `initial-state property`, `invariant evaluation error` or `property evaluation error`), `name` and `trace` |
| `behavior` | For exit 0 with `--behavior`: one full-state matching spec behavior (array of trace steps) |
| `error` | `null` on a completed check. Exit 1 gives `kind`, `message` and `hint`, plus `reason` for runner faults |
| `notes`, `cache`, `timings` | Model and engine notes, a `null` cache report, and `generate_s`, `build_s`, `run_s` and `total_s` in seconds. Completed checks also report `seconds` for the log walk |

Each `nearest` entry includes `distance`, `action`, `action_matches`, `steps`, `state` and `diff`. It includes `call` for an action with arguments and `from_line` for a transition.

Each state in `trace`, `nearest` and `last_matched` has `vars` (JSON values, as the log writes them) and `tla` (TLA+ text). Each trace step also has `state` (its number from 1), `line` (the log line it matched, `null` for a hidden step) and `action`, with `call` for an action with arguments.
