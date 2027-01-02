# Changelog

## [0.5.0] - 2027-01-01

This release replaces the compiler. Every compiled backend now runs the same typed, verified intermediate code, so more specs compile. The interpreter follows TLC's evaluation order in many more cases, and a check that cannot establish an answer stops instead of guessing.

### Upgrading from 0.4.0

- `--unsafe-symmetry-liveness` is gone and is a usage error. Temporal checks under `SYMMETRY` always use the full state graph and keep the reduced safety counts, so drop the option. `warpspec tlc` checks them this way too, as it did with `--sound-symmetry-liveness`, which it still accepts.
- A temporal check with both `VIEW` and an active `SYMMETRY` stops with exit 1. Use `--skip-liveness` to check safety alone. `warpspec tlc -lncheck off`, which searches for no cycle, still answers, unless the merged states disagree on a safety part such as `~<>P`.
- `warpspec check --dfid 1` is a usage error. The bound must be at least 2 states.
- `WARPSPEC_CUDA_BACKEND` accepts `ptx` or `nvrtc`. The cuda-oxide backend is gone.
- Checkpoints saved by earlier versions are refused. Start those checks again.
- `warpspec upgrade --version`, the install scripts and the GitHub Action refuse releases before v0.3.0, which ran a separate `tla-gpu-gen`. `upgrade --remove-legacy-gen` is gone; delete a leftover `tla-gpu-gen` by hand.
- `--dump-dot` under an `ALIAS` labels each state with the value of the `ALIAS`, as TLC does. It wrote the variables. The `ALIAS` is evaluated for each state, so its prints and register writes count. A forced `jit` or `rustc` stops with exit 1 if the `ALIAS` reads more than the state and its level.
- `WARPSPEC_ISOLATE_RUNNER` has no effect any more, and a check that finds it set says so in a note. Every compiled CPU search runs inside `warpspec`, so unset the variable.
- The separate program `warpspec-gen` is gone. Run `warpspec gen Spec.tla Spec.cfg Out.rs` instead, which takes the same paths and its options `--int-bits`, `--tlc-ints`, `--seq-words`, `--seq-cap-room`, `--set-cap`, `--lib`, `--skip-liveness`, `--max-code-mb`, `--max-temps`, `--emit-lir`, `--emit-msl` and `--emit-cuda`. Use `warpspec check --gpu-report` for `--gpu-eligibility`. The options that `warpspec check` alone passed to it, such as `--meta-out` and `--explain-error`, are gone with it.
- The C interface of the `warpspec-intern` crate is gone. Call the Rust methods of `InternArena` instead, which each C function wrapped.
- The public Rust interfaces of `warpspec-abi`, `warpspec-cachefile`, `warpspec-cranelift`, `warpspec-gen`, `warpspec-gpu`, `warpspec-interp`, `warpspec-lir`, `warpspec-ptx`, `warpspec-sema`, `warpspec-syntax`, `warpspec-tableau` and `warpspec-value` changed without replacements for the old names. A program built on them can run `warpspec check --json` or `warpspec gen`, or pin `=0.4.0`.
- Model libraries loaded with the runner's `gen-cpu-bfs --lib PATH` use model ABI version 21, and versions 1 to 17 still load. Some answers hang on a fact an older library leaves out. The run then names the fact and gives no verdict, or leaves out the counts, where 0.4.0 answered. `warpspec check` on the spec itself gives the full answer. These are the cases:
  - Before version 3, computing a successor fails. The library does not say which successors come first.
  - Before version 12, a breadth-first search checks initial states and Init prints or writes registers. The library does not say which state each print follows. A simulation still answers.
  - Before version 12, an initial state fails a check and the `CONSTRAINT` discards others. The library does not say which came first.
  - A library without the `pruned` table discards a state that an invariant or property would check. Nothing says the check was made.
  - Versions 7 to 17 with an `intern` table: the library's code raises an error. Nothing says the error is TLC's.
  - Versions 5 to 17: the library reports the failure of a discarded successor apart from that successor. Nothing says which checks come before it.
  - Before version 21, the model prints and a safety check fails. TLC prints again as it rebuilds the trace, and the library does not say what.
  - Before version 21, the model prints and a `gen-cpu-dfid` check fails. The library does not say in which order TLC prints.
  - Before version 21, a `gen-cpu-dfid` check fails and two actions have one name. The library does not say whether they are one action for TLC. The run leaves out the counts that depend on it, and gives no verdict where the verdict depends on it.

### Compiler and backends

- Automatic selection runs `--coverage`, `--dump-dot` and `--dump-states` on the JIT. A compiled search logs its steps in a byte or a few each. A dump with a set TLC may write by its definition, such as `1..3`, still comes from the interpreter.
- `--coverage` counts what TLC counts after the search: the states it generates again when it checks temporal properties, rebuilds a counterexample or replays an error. Init's row gives every state `Init` gave and, as `generated`, those with the candidates it rejected. With a temporal property, `--dump-states` writes each expanded state again after its successors, as TLC does. After an evaluation error, `--dump-states` and `--dump-dot` also write what TLC's replay of the error writes: the steps of the failing state once more and the states only the replay reaches.
- The Cranelift JIT, the rustc runner, Metal and CUDA (direct PTX and NVRTC) all compile from one verified intermediate representation, built from the typed spec.
- On Apple silicon, generated Metal shaders compare 64-bit and 128-bit integers in 32-bit parts. Testing wide packed fields for equality no longer crashes Apple's shader compiler (`MTLCompilerService`). A state whose fingerprint cannot be computed stops the search instead of being taken for a state already seen.
- On CUDA, generated code that fails while a kernel runs no longer ends the launch with a driver error. The search keeps what it did before the failure and stops with the reason, as on Metal.
- Unions such as `TLCEval(SUBSET S) \cup TLCEval(SUBSET S)` now compile and produce TLC's state counts.
- Sets of more than 4,096 members that the compiler knows, such as `{k * k : k \in 1..100000}` or a filter over `1..3000000`, compile in `Init`, `Next` and invariants, with `--compact`, `--spill`, `--slots` and `--checkpoint` too. They are walked in TLC's order from a constant table instead of being written out member by member. A filter, `\cap` or `\` over a listed set tests every member before it uses one, as TLC does.
- A definition that names another in both arms of an `IF` no longer stops the compiler with `unsettled` after about 14 levels.
- The compiler stops folding constant sequences when `\o` or `Append` would produce more than 4,194,304 entries. Under an address-space limit (`ulimit -v`) it stops sooner, at one entry for each KiB of the limit. This prevents repeated doubling from exhausting memory during compilation. Automatic selection falls back to the interpreter. A forced `jit` or `rustc` check stops with exit 1.
- More models run on the JIT or GPU, including `MultiPaxos_MC_small`, `MCQuicksort`, `TransitiveClosure`, `SmallLive` and `MCCheckpointCoordinationFailure`.
- Every compiled backend, on a CPU or a GPU, runs models that store functions whose domain changes between states, such as bags that gain and lose messages, and functions on tuples. `SetToBag`, `BagToSet` and `EmptyBag` compile.
- The CPU compilers store functions with a fixed domain of up to 4,096 keys. A function over a set that changes can have as many possible keys. Checks with `--cpu-backend jit`, `--compact` or `--spill` no longer stop at a function of more than 64 keys.
- A compiled state packs each value into the first word with room for it, and gives each element of a fixed-length sequence or function its own width, where that makes the state smaller. `[i \in 1..2700 |-> i]` needed 540 words at one width for all and was refused.
- A compiled set of integers from a closed range of up to 4,096 takes one bit for each integer where that is less than its members would take. A set or sequence of no known size gets room for the values Init gives. `x = 1..3000` needed 601 words and was refused.
- A set of no known size that grows past 64 members during a compiled search is kept whole outside the state, and the search starts again. `x' = 1..(Cardinality(x) * 2 + 1)` had room for 64 members and stopped.
- Sets, functions and sequences of more than 4,096 parts compile. `\E y \in 1..10000 : P`, `CHOOSE`, filters and functions over such a constant set run as one loop instead of code for each member.
- A compiled sequence or interval whose length only the state tells, such as `[i \in 1..n |-> i]` or `1..n`, has room for the largest `n` the checker proves. It no longer stops at 64 or 256 elements.
- A compiled `\E` or `\A` over a product or a record set walks its parts instead of building the set first. It no longer stops where the parts could together have more than 4,096 members.
- A compiled `Cardinality` of an interval, a power set, a function set, a product or a record set multiplies the sizes of its parts, as TLC does, and lists no member. A test of each member, as in `{E \in SUBSET S : \A e \in E : P}`, narrows `S` before the compiler lists its subsets.
- A compiled model looks a record with a sequence up in a set that holds records of more than one shape, whatever the sequence's length. Such a lookup was declined, or stopped the run with an unsupported construct.
- Sequences, sets and functions with hundreds of slots compile in a fraction of the time and no longer pass the limit on a model's size. A loop over a table of their places reads and writes them.
- Compiled models copy the variables an action leaves alone once per successor instead of one by one, and the JIT moves large values as bytes. Models with many variables or large sets generate less code and compile faster.
- A sequence or set with room for many alike elements is checked and compared by loops, not by code for each slot.
- The compiler knows how TLC holds a set chosen from a `SUBSET`, the elements `SelectSeq` keeps and the integers `Bitwise` operators give, so it no longer stops at membership tests and unions of them.
- The compiler writes the work after an `IF` or `CASE` once where the branches assign the same variables, evaluates a definition once on a path that reads it again, and compiles the body of a long function on a fixed range or set of keys once for all of them. Recursion over data read from the state is unfolded as far as the data can go. Recursion on arguments known when the model is compiled, or on one of a few integers the state decides, is evaluated up to 4,096 calls deep. An operator that calls itself only as its last act runs as a loop of up to 1,048,576 calls. `LeastCircularSubstring`, `BufferedRandomAccessFile` and both `SDP_Verification` models compile within the limit.
- Functions, records, tuples and sequences with more than 256 distinct values compile key by key. A variable can start from a function set such as `[1..4 -> 0..5]` or be tested against one too large to list.
- These also compile: definitions such as `D == 1..3`, intervals whose ends the state decides, actions under a `\A` of several bounds, `SubSeq` with bounds computed at run time, action composition (`\cdot`) without effects, in `ENABLED`, fairness, properties and action constraints too, and the CommunityModules predicates on sequences, functions and graphs, such as `IsPrefix` and `IsInjective`.
- A `\A` in an action walks its contexts in TLC's order where the set is known only at run time, such as one a variable holds. A false test no longer hides an error TLC meets first, and such a `\A` can assign variables.
- Operators accept a value whose kind only the run decides. A function over `1..n` is a sequence to `Len`, `Head`, `Tail`, `SubSeq`, `Append`, `\o`, folds, `Seq(S)` and `\X`. A record can be read or updated at a key the state chooses, and a set of functions can range over a set the state chooses. An operand of the wrong kind gives TLC's error where TLC evaluates it, and an invariant that is no Boolean exits 75 or 76 as in TLC.
- An action passed to another definition as an argument, or through the operator of an `INSTANCE`, compiles whatever it assigns.
- The CPU backends run models that step to a set TLC cannot list, such as `x' = SUBSET (1..32)` or `x' = Nat`. They give TLC's error (exit 75, or 255 under `--dfid`) for that successor, or go on where a constraint excludes it. Where the excluded successor breaks an invariant, the trace ends at the state before it, as TLC's does. `CHOOSE` over such a `SUBSET` compiles where one of its first 4,096 subsets satisfies the predicate.
- `SYMMETRY` over sets of model values and larger permutation groups runs on packed states.
- A `SYMMETRY` of more than 40,320 permutations, such as `Permutations(A) \cup Permutations(B)` over 6 and 5 model values, is checked on every engine, the interpreter included, and in every storage mode where no value of a state relates model values of two sets permuted apart. Otherwise the check stops with exit 1 and gives the number of permutations.
- `--cpu-backend jit` and `--cpu-backend rustc` check models whose startup draws a random value, such as `C == RandomElement(1..3)`. They keep the value startup drew, as the interpreter does.
- A compiled backend declines a comparison that needs a record told apart from an empty function, such as looking up `<<>>` in a function keyed by records, because TLC can fail on it. Automatic selection uses the interpreter.
- Functions keyed by tuples from a small Cartesian product, such as `[{a, b} \X (1..2) -> BOOLEAN]`, compile with exactly the keys of that product, and `EXCEPT` at a whole tuple key updates that one entry.
- When a `CONSTRAINT` excludes an initial state whose invariant overflows the compiled state encoding, automatic selection falls back to the interpreter. A forced backend stops with exit 1 and shows that state. Both stopped with an internal fault before.
- A GPU check that cannot order a failure within 2^26 states, or within a higher `--trace-limit`, goes to the CPU. So does one that lacks the memory to. This holds with `--gpu` too, and the report names the GPU that searched and the CPU that settled the check (`gpu_ineligible.outcome` is `cpu_settled`).
- A GPU search that fills a table, a frontier or a compact set that cannot grow is run again on the CPU under the same options. `--gpu` stops and names the option to raise. A violation found in the same level is still reported.
- A check with `--frontier` that runs on the CPU says in `notes` that the option sizes only a GPU search.
- `--gpu --threads 1` runs under a `VIEW`. GPU searches keep the state TLC keeps for each view.
- NVRTC now compiles the search of a model with `PROPERTIES` too, under `WARPSPEC_CUDA_BACKEND=nvrtc`. Direct PTX kernels check its liveness.
- An NVRTC download replaces a damaged copy in the cache.
- Set operations on a constant the cfg binds to a model value, such as `V \cup S`, `S \ V` and `{e \in V : P}`, compile. They stay unlisted as in TLC, so `a \in S \cup V` is TRUE, and listing one or asking it for a member exits 75.
- A forced backend that stops on an operation it cannot follow before expanding a state has the interpreter check the initial states first, and reports a failure there.

- The compiled CPU backends compare values of different kinds as TLC does. `{FALSE, 1}` or `{<<1>>, [a |-> 1]}` raises TLC's error where TLC sorts the set, and nowhere else: `{} = ({FALSE, x} \X {})` is TRUE and `x \in {x, FALSE}` finds `x`. `--cpu-backend jit`, `--compact` and `--spill` stopped on such specs.
- A successor or a `VIEW` that holds a set TLC cannot sort stops the check with TLC's error and totals, also where the `VIEW` leaves the set out.
- `EXCEPT` on a member of a set in the state compiles, as in `{[m EXCEPT !.seen = TRUE] : m \in msgs}`.

### Interpreter

- The interpreter sorts the keys of a function as TLC does, so `TLCEval([k \in {<<0>>, [a |-> 0, b |-> 0]} |-> 5])` raises TLC's error.
- Models with temporal properties share their search among the interpreter's workers, including the second search under `SYMMETRY`. Counts, errors, effects and traces are those of one worker.
- Members of a lazy filter are tested one at a time as TLC's walk reaches them, so `Print`, `TLCSet` and errors in a predicate come in TLC's order. The check stops if a filter whose predicate has an effect is read again after it was listed.
- `{e \in V : P}`, `\cup`, `\cap`, `\` and `UNION` over an operand that is no set stay unlisted until TLC lists them or asks for a member, and then exit 75.
- `x \in {p \in S : P}` where `S` is itself a filter, `\`, `\cap` or `UNION` of listed sets runs `P` on every member, as TLC does. An error on another member no longer goes unreported.
- The interpreter checks a parameterized `INSTANCE` of a module that declares variables, such as `I(y) == INSTANCE M WITH x <- y`, and computes `Any`.
- An `EXCEPT` at an untyped model value leaves a function built on listed keys, such as `[i \in {1, 2} |-> 0]`, unchanged.
- `S \subseteq T` walks an enumerated `S` in TLC's sorted order where `T` may fail on a member.
- A local copy of a module whose operators TLC computes in Java, such as a `Bags.tla` that defines only `IsABag`, keeps TLC's Java operators. A copy that defines none of them runs as written.
- A whole `IOExec`, `IOEnvExec`, `Serialize` or `Deserialize` result prints, compares and goes into sets with its fields in TLC's order. The check stops only where the spec reads a field of a second such result that TLC reads wrongly, after it sorted the first.
- `TLCEval` of a record prints it in TLC's order of the fields from then on, also where the argument reads a bound name.
- `Print` and `PrintT` of a set leave the records and functions in it in TLC's order, so a later `ToString` or `ToJson` of one of them gives TLC's text.
- The first `IOUtils` call fixes the order of the environment's names against strings made later, as in TLC, even from a constant definition nothing uses.
- `SYMMETRY` with a `VIEW` that leaves out a stored function is refused where the answer depends on the order TLC compares variables in.

### Checks and TLC parity

- A cfg set with more entries than `-maxSetSize` allows, or a declared constant's cfg set whose members TLC cannot compare, exits 255 at startup, as in TLC. Repeats written in a cfg set or an `INSTANCE ... WITH` count toward the limit wherever TLC keeps them. The size error comes before any later cfg error and every error in the spec, including a syntax error.
- With `VIEW`, a pass requires merged states that remain in a temporal check to agree on its predicates. If only the view of a reported cycle repeats, and not the state, the check stops without a verdict, unless the cycle only makes logs grow behind a prefix, or moves numbers by a fixed amount, and nothing in the model can measure how far.
- `UNCHANGED v` in the second action of a composition (`\cdot`) leaves `v` unassigned where the first did, as TLC does in Next.
- `UNCHANGED` across substitutions, such as `UNCHANGED I!vars` with `I == INSTANCE L WITH v <- x`, follows TLC's evaluation order, inside `ENABLED` too.
- `TLCEval` of a set too large for TLC to list, such as `SUBSET (1..32)` or `[1..90 -> BOOLEAN]`, exits 75, as in TLC.
- An `ENABLED`, `WF` or `SF` stated in a module that a parameterized instance copies, such as `P(x)!CanGo` for `P(k) == INSTANCE D WITH c <- k, d <- k`, now gives TLC's answer. 0.4.0 refused it. It primes the module's own variables rather than the argument, through nested instances, operator arguments and `LET` operators too. The same holds for fairness a `SPECIFICATION` takes from an instance that substitutes its variables implicitly.
- In an instantiated module, a fair action that passes the module's variables to an operator stating its own `ENABLED`, such as `SF_c(Two(c, d) /\ c' \in 0..1)` with `Two(v, w) == ENABLED (v' = 1 /\ w' = 2)`, is read in a step as TLC reads it. 0.4.0 could pass such a property, which TLC reports as violated.
- A conjunct of the `SPECIFICATION` such as `~E` with `E == LET S == x' = 1 IN ~ENABLED S` exits 151, as in TLC, which cannot handle a conjunct whose `LET` defines an action. Where the `LET` defines a temporal formula, the conjunct no longer prunes initial states. 0.4.0 took both for initial predicates.
- In an instantiated module, a guard of `Next` such as `LET S == c' = 1 /\ d' = 2 IN ENABLED S` now reads `S` as TLC does, priming the module's own variables. An invariant still reads the substituted ones, also as TLC does. 0.4.0 read both the same way and could miss or add states.
- A `PROPERTY` that unfolds a parameterized instance's property to another definition, as `P(x)!T` with `T == U`, is checked and named as through an instance without parameters, also where the instance takes an operator that the definition reads in an `ENABLED`.
- A violated `Always(P)` with `Always(F(_)) == [](F(x))` is reported as `Always`, as TLC names it. The interpreter reported the parameter, `F`.
- `TLCEval(2*x) = 2*x` in an invariant fails with exit 75, as in TLC. SANY takes `2*x` for a constant, so TLC computes it once and without a state.
- Comparing `Nat`, `Int`, `STRING`, `Seq(S)` or `Any` with a set or value TLC cannot compare it with exits 75. So does `EXCEPT` at a key of the wrong kind, such as `[f EXCEPT !["a"] = 0]` for a function over `1..3`.
- An error raised while TLC builds a function, such as `[i \in {1, 2} |-> 1 \div 0]`, exits 75, and `<`, `<=`, `>` and `>=` on an operand that is no integer, such as `x < TRUE`, exit 255 on every backend.
- When a constraint excludes a successor, a check still reports an assertion failure in an action property (exit 14) or a standard module error such as division by zero (exit 255).
- An evaluation error on an initial state that a function raises is reported with exit 75 and TLC's counts: a key outside its domain or of another kind, an `EXCEPT` at such a key, or a comparison of two functions or sets that fails between scalars. So is an error on a part of a value drawn from a set of functions, records or subsets, such as `x[1] = 5` for `x` in `[1..2 -> SUBSET {1, 2}]`, and arithmetic on a value that is no integer, which 0.4.0 mostly reported without counts. Where a tuple, record or set inside the function raises it and `Init` gives more states, TLC's count can change when a set gets a name, and the check stops with exit 1. 0.4.0 could report a wrong count there, and for a function that `{} \cup f` returned.
- Building a function on a listed set sorts its keys as TLC does, so `[k \in {[a |-> 0], <<1, 2>>} |-> 0]` exits 75. TLC cannot compare that record with that tuple.
- Errors inside a filter TLC keeps lazy, such as `F == {k \in Nat : 1 \div y = k}`, keep TLC's exit code and state counts. Where the interpreter cannot tell which apply, the check stops with exit 1.
- A filter over a value that is no set fails only where something lists it, as in TLC, so `{} \cap {i \in 1 : TRUE} = {}` holds. `IsFiniteSet` is true of a filter over a function or a tuple, and of `SUBSET <<1, 2>>`. 0.4.0 exited 75 for these. A forced compiled run stops with exit 1 where such a filter reads the state.
- In a step, `x' \subseteq S` with `x'` already assigned fails as TLC's membership test in `SUBSET S` does.
- A recursive function that reads the state only through an operator argument, such as `f[i \in {0, 1}] == IF i = 0 THEN App(LAMBDA n : x) ELSE f[i - 1]`, keeps no state. An entry that reads the state is an evaluation error (exit 75).
- A `PROPERTY` that folds to `FALSE`, such as `IF FALSE THEN <>FALSE ELSE FALSE`, is violated on the first state with exit 12. One that is a state predicate but no Boolean, such as `x + 1`, exits 75 and names the conjunct.
- `--cpu-backend interp` answers an invariant that is no Boolean on a successor the `CONSTRAINT` leaves out with TLC's error and exit 75. It stopped with exit 1 before.
- Temporal properties with deeply nested `~>` and `[]<>` start without a long expansion before `Init`.
- `--dfid` starts each depth with fresh worker registers, and when TLC repeats a step to locate an error, the first failed check on replay determines the exit code. The trace still ends at the original error. An error on an initial state that TLC's second pass over `Init` misses stops the check with exit 1, where TLC exits 0.
- With `--continue`, checks report invariant violations in discovery order and stop at the first deadlock or error in TLC's order.
- `--continue` and `warpspec tlc -continue` accept an `ALIAS`, `POSTCONDITION` or `-postCondition`. Every trace shows the `ALIAS` rows, and postconditions run where the search ends. An `ALIAS` that reads `TLCGet("generated")` or `TLCGet("queue")` gets TLC's counts at each violation.
- An `ALIAS` whose `_format` Java rejects no longer hides which state it fails on. `warpspec tlc` prints the states before it and TLC's exception, and `warpspec check` gives Java's exception in `alias.error`. The exit code stays the violation's. `%b`, `%h`, `%c`, `%n`, `%%` and widths up to 1,048,576 print as in Java.
- An `ALIAS` that recurses without end keeps the verdict, as in TLC, and no `POSTCONDITION` runs after it. 0.4.0 ran them, and left out what the `ALIAS` had printed.
- After `--simulate` or `--generate`, a `POSTCONDITION` runs however the behaviors ended, also after an evaluation error, and `CounterExample` holds the failing behavior. A `POSTCONDITION` that does not resolve exits 151.
- `CounterExample` in a `POSTCONDITION` includes each action's name and location, the step that closes a lasso, and `console |-> FALSE` after an evaluation error. An action that no definition names is `UnnamedAction`, and a simulated lasso holds the values its `ALIAS` showed.
- A helper module's `LOCAL` definition named like a standard operator, such as `LOCAL Len(s) == 0`, stays in its module.
- `-dumpTrace` works with `-continue`, and writes the files where a deadlock ends the search. `-difftrace` diffs the trace of every violation there.
- A simulation whose initial state holds a set TLC cannot sort, such as `{1, "a"}`, exits 255 with TLC's error before the first behavior, also where nothing reads the set.
- `-maxSetSize` counts the repeats TLC lists while it walks a nested lazy set, as well as its members. `UNION {(SUBSET {1, 2}) \cup (SUBSET {1, 2}), {{5}, {6}, {7}}}` has 7 members but lists 11 entries, so a check with `-maxSetSize 10` exits 75, as in TLC. A product, set of records or set of functions over such a set counts every combination of its repeats.
- PlusCal macros can return inside a procedure, also when a procedure is named `null`. A bound name that shadows a recursive function is no longer read as a call to it.

[TLC compatibility](docs/tlc-compatibility.md) lists the known TLC soundness bugs and each case WarpSpec refuses.

### CLI and reports

- `check --json` gives `tier0.fallback_kind` when the interpreter answers in place of the compiled pipeline: `declined`, `unsupported`, `unsettled`, `encoding` or `limit`. An `encoding` fallback can also name its trap in `tier0.fallback_trap`.
- JSON reports include `error.reason` to identify why a check stopped, and `invariants_before_stop` for violations a `--continue` check found before it stopped. `threads` gives how many threads the interpreter searched on. A stopped report never presents a partial search as a result.
- Internal failures stop with `error.reason: "fault"` and exit 1 without a retry. Cyclic subscript overrides and invalid action casts stop as unsupported instead of reporting JVM crashes.
- A check names an environment setting it cannot read, such as `WARPSPEC_TIER0=maybe` or `WARPSPEC_CACHE_MAX=5Q`, in a note and runs with the default. It used to ignore most of them without a word.
- A temporal check that only the interpreter can run says in a note that `WARPSPEC_LIVE_SPILL_RAM` or `--spill` had no effect, since the interpreter keeps the state graph in memory.
- A check that needs rustc on a machine without `cargo` stops with `error.kind: "build"` and says how to run without it.
- `warpspec tlc -tool` gives configuration errors TLC's message codes, such as 2229 for an undefined name, and reports the worker's level separately from graph depth. An unwitnessed `_POSSIBLE` predicate has TLC's message and its code 2780.
- `warpspec tlc -userFile` clears the log before the model first writes to it or starts a process at startup, even if the check is later refused.
- Long searches show progress with several threads and with redirected output. On Unix, SIGTERM reports partial counts when possible and exits without a verdict.
- On Unix, an interrupted check tries to remove its temporary spill directories before it exits.
- A spec, cfg or imported module can be a named pipe or another input that can be read only once. `check`, `check --gpu-report`, `gen` and `warpspec tlc` read each file once, where they waited forever for a second copy.
- A source edited during a check, or a `_TLCTrace.tla`, `_Possible.tla` or Java override class added, no longer leaves tier 0 or the code cache with an answer for other files, even if the change is undone before the check ends.
- `warpspec tlc -tool -simulate` prints the messages about the initial states before the first progress message on every backend.
- `warpspec tlc --cpu-backend jit` and `rustc` stop with exit 1 when only the interpreter can answer. A breadth-first search used to run the interpreter instead without saying so. `WARPSPEC_CPU_BACKEND` still lets the interpreter answer such a search.
- When an evaluation error stops `Init`, `-dump` keeps the initial states accepted before the error, as TLC does.
- Trace and state dumps are written whole or not at all. A failed write leaves what the path held before.
- `check`, `gen` and `warpspec tlc` refuse an output that is the spec, the cfg, an imported module or another output, through links too, or a new file that would hide a module. `check --dump-dot Spec.tla` used to replace the spec. See [output paths](docs/cli.md#output-paths).
- `warpspec doctor` also says when the cache layout is unusable, and lists damaged code images in `cache.corrupt`. It no longer fails for missing runtime sources, which only `--cpu-backend rustc` needs. The cuda-oxide fields are gone.
- `warpspec cache status --json` names every entry in `entry_list`.
- The reports of `warpspec doctor --json` and `warpspec cache --json` have [published schemas](docs/schema).
- File writers that cannot open their file fail with TLC's message. `IOSerialize` no longer creates missing parent directories.
- `warpspec check --gpu-report=cuda` and `--gpu-report=metal` report on that GPU from any system. A Linux machine can say whether a Mac's GPU would take a spec. Without a value the report is for the GPU a check on the system uses, as before.

### Speed and memory

- The CPU search runs in parallel in the order of a single worker, so its counts, first violation and trace do not depend on the number of threads.
- Searches drop each breadth-first level once it is expanded and rebuild counterexamples from a compressed log, which reduces memory use.
- A model with many initial states needs less memory.
- The interpreter frees temporary functions during a search and stores values repeated across states and `VIEW` keys once. Models that build many functions, such as `MCNanoMedium`, peak at much less memory.
- A repeated check of an unchanged model can start from a verified cache entry without parsing the spec again.
- Release binaries are built with ThinLTO.

## [0.4.0] - 2026-12-11

warpspec is now in beta. This release supports more TLA+ specs, reduces memory use on large searches, and lets you check GPU compatibility on a machine without a GPU.

### Checking specs

- The built-in interpreter now searches in parallel and supports more uses of `ENABLED`, `\cdot`, `_POSSIBLE`, `TLCGet`, `TLCSet`, and local modules written in TLA+.
- Lazy sets and recursive functions now evaluate on demand. This prevents errors and extra output from expressions that TLC never evaluates.
- You can use `VIEW` with `SYMMETRY`. CPU and GPU searches now count generated states consistently under symmetry.
- Compiled checks support more unions, intersections, and differences of filtered sets. They also detect set size and sequence length errors that could previously go unnoticed.
- Traces now identify actions more accurately. Depth-first searches with `--dfid` follow TLC’s error order when they repeat a step.
- `--compact` stops printing at the first failure. To prevent duplicate or missing output, `--spill` rejects specs that print in `Next`, a constraint, or an invariant. Specs that print only in `Init` can still spill to disk.

### Speed and memory

- CPU searches generate large sets of initial states in parallel. A compressed search queue reduces memory use and disk writes. Use `--auto-ram BYTES` to set the memory budget for an automatically sized CPU search.
- Eligible models with up to 28 bits of state use one bit per possible state on CPU, Metal, and CUDA. Use `--no-dense-bitmap` to disable this option.
- Use `--fp128` on the CPU to reduce the risk of fingerprint collisions in large searches. This doubles the storage per table slot from 8 to 16 bytes. Older model libraries still work without `--fp128`.
- Two CPU threads checked `MCDisruptor_SPMC` in 0.032 s and `MCDisruptor_MPMC` in 0.029 s.

### CLI and GitHub Action

- `warpspec check Spec.tla --gpu-report` lists what prevents a GPU check and where to change the spec. It does not run the model. Add `--json` for machine-readable output.
- The [GitHub Action](docs/github-action.md) accepts `spec`, `config`, and `check-args` and reuses a cached installation on the runner.
- You can restart an interrupted `--cpu-backend rustc` build without clearing its cache.

### Compatibility

warpspec matched SANY’s verdict on all 9,514 conformance cases and agreed with TLC on all 414 Stock FuzzTLA cases.

On TLC’s 579 test models, warpspec matched 544 with two threads and 2 more with one thread. Excluding 4 TLC timeouts and 14 known differences, that gives **546 of 561 matches (97.3%)**. The other 15 checks stopped without a verdict. See the [benchmark results](docs/benchmarks.md#conformance-and-parity-suites-v040) for details.

## [0.3.2] - 2026-12-09

- Removed the top-level `warpspec install-nvrtc` subcommand. On-demand NVRTC downloads still run through `warpspec check --install-nvrtc`, `WARPSPEC_INSTALL_NVRTC=1`, or the interactive prompt when direct PTX declines a model or on GPUs older than `sm_70`, and NVRTC hints now follow the selected backend and GPU architecture.
- Included `README.md` in the `warpspec` crates.io package, and updated `install.ps1`, `install.sh`, and the npm wrapper to install from crates.io (`cargo install --locked warpspec`) unless a custom `--git` fork is specified.
- Cleaned up CLI output and documentation: simplified interpreter wording in CLI output, dropped the redundant built-in generator line and hid `cuda-oxide` in `warpspec doctor` unless `WARPSPEC_CUDA_BACKEND=oxide` is set, fixed `warpspec gen --help` and `POSTCONDITION` / `conform` / benchmark docs, and tightened `README.md` and `skills/warpspec/SKILL.md`.
- Fixed `cargo xtask install-oxide` to invoke `rustup run` ([#151](https://github.com/praveenperera/warpspec/pull/151)) and added TLC-checked regression specs and cross-backend audits for `ENABLED <<A>>_v` subscripts ([#161](https://github.com/praveenperera/warpspec/pull/161)).

## [0.3.1] - 2026-12-08

- Published to crates.io: `cargo install --locked warpspec` builds from source with embedded runtime sources, and `cargo binstall warpspec` installs the prebuilt release binary. `warpspec upgrade` and `install.sh` now point cargo installs to crates.io, while `warpspec upgrade --version` still falls back to git tags for releases before 0.3.1.
- Automatic legacy cache cleanup ([#201](https://github.com/praveenperera/warpspec/issues/201)): checks that write to the cache sweep pre-0.3 entries once nothing under an entry has changed for 7 days, skipping while an older `warpspec` holds a lock. `warpspec cache status` shows expired legacy bytes and expiry times, and `warpspec cache clean --legacy` still deletes them immediately.
- Shorter `--help` text for every command, plus fixes for `conform --cpu-backend` and `--cache-dir` default labels.
- `cargo xtask fuzz diff` no longer excuses a deadlock reported beside a deeper invariant violation, since `warpspec` now matches TLC's verdict there.

## [0.3.0] - 2026-12-08

warpspec now ships as a single `warpspec` binary with the `tla-gpu-gen` generator built in. Cold checks of small specs run on tier 0, an in-process TLA+ interpreter that follows TLC's search order, and the default CPU backend never starts cargo or rustc. NVIDIA GPUs check liveness, Metal and CUDA check states pruned by a `CONSTRAINT`, and `VIEW` runs on every backend. Across the 191 exhaustive-search models in `tlaplus/Examples`, 174 check with TLC's exact verdict and counts on 4 CPU threads within 120 s, with 0 wrong verdicts. That covers 122/122 of the ≤ 5 s models and 161/161 of the ≤ 60 s models, including `EWD998ChanTrace` via `warpspec tlc -fp 0` and `MCDieHardest` under `--threads 1`. This release also adds `warpspec pcal`, `warpspec conform`, `warpspec upgrade` and a GitHub Action, and fixes a long list of places where warpspec differed from TLC.

### Breaking changes

- Release archives, npm platform packages and install scripts hold only `warpspec`. `cargo install --locked --git https://github.com/praveenperera/warpspec warpspec` is the whole source install. An older `tla-gpu-gen` beside `warpspec` is no longer used; `warpspec upgrade --remove-legacy-gen` removes it.
- The C99 CPU backend is gone (`--cpu-backend c`, `WARPSPEC_CPU_BACKEND=c`). Use `jit` or `rustc`; a checkpoint saved under `c` resumes under either.
- `--cpu-backend auto` no longer falls back to the rustc runner. Only `--cpu-backend rustc` compiles with rustc; see `docs/cli.md`.
- When a value outgrows warpspec's state encoding past every widening, the check stops with exit 1 instead of TLC's evaluation-error exit 75 (`result` `stopped`, `error.kind` `encoding_overflow`, `1000:1` under `warpspec tlc -tool`).
- The cache now lives under `v1/` in the cache directory, so the first check after upgrading rebuilds it. Entries that 0.2 and earlier wrote directly in the cache directory are never trimmed; `warpspec cache status` lists them as legacy, and `warpspec cache clean --legacy` removes them once no older warpspec is running.
- `check` and `tlc` go on without a cache they cannot use and print one warning with the reason on stderr. With `--cpu-backend jit`, 0.4.0 stopped with a usage error.
- Model libraries loaded with the runner's `gen-cpu-bfs --lib PATH` use model ABI version 15. Versions 1 to 14 still load, with the limits listed in `docs/architecture.md`.

### Backends and performance

- Tier 0 answers cold checks of small models, even where a GPU could run them, checks specs the generator refuses or whose encoding overflows past every widening, and races beside slow generation on cold default checks so models with huge constant sets finish without blocking on codegen. It checks temporal `PROPERTIES` and `WF_`/`SF_` fairness, including `SYMMETRY`, `VIEW`, `VIEW` with `CONSTRAINT`/`ACTION_CONSTRAINT` and `ENABLED` through `INSTANCE` substitutions, and computes the CommunityModules operators TLC implements in Java: IOUtils, CSV, Json, CBOR, SVG, `DyadicRationals!Reduce`, `ConnectedComponents` and `LongestCommonPrefix`. Module-scoped `LOCAL` definitions and parameterized constant-module `INSTANCE`s stay separate, and cfg replacements of standard operators and module-scoped values work. Where tier 0 cannot match TLC, it hands the spec to the compiled pipeline instead of answering. `--compact` and `--spill` skip tier 0. See [docs/cli.md](docs/cli.md#the-interpreter-and-the-cpu-backends).
- Larger searches go to the GPU when one can run them, and otherwise to the Cranelift JIT. CPU checks cache compiled code and run in-process, so repeat checks start faster. The JIT also checks liveness up to 25% faster (`cf1s_folklore`: 2.0 s down from 2.7 s).
- NVIDIA GPUs check liveness `PROPERTIES`, initial-state properties and `[][A]_v` properties with direct PTX kernels. CUDA traces violations on the GPU, grows its fingerprint table and frontiers as levels widen, and inlines `ws_emit` in direct PTX BFS kernels to keep occupancy high (`PaxosCommit_rm3`: 1.36B distinct states checked in 2.79 s on an RTX 5090). `--simulate` no longer needs NVRTC, `--no-deadlock` runs on the GPU, `--gpu-device N` picks the GPU through the CUDA driver, and a GPU run whose table fills stops promptly instead of spinning.
- Metal and CUDA check states pruned by a `CONSTRAINT` or `ACTION_CONSTRAINT`, as TLC does. Metal also checks 128-bit integers, preserves the Metal backend across CPU trace/settling handoffs, and caches compiled kernels. On an M4 Pro with a cold OS shader cache, a later check of the 75,000-line `WideSeq` model compiles in 3.5 s down from 134 s.
- Safety under `VIEW` runs on the JIT, Metal, direct PTX and NVRTC, and liveness under `VIEW` runs on tier 0, the JIT and the rustc runner. The JIT and Metal handle states up to 512 words wide (up from 64). `--checkpoint`, `--recover` and `--continue` grow their fingerprint table and spill past the memory budget.
- Models whose values don't fit a packed layout, such as sets of sets under `SYMMETRY`, check on the JIT without a Rust toolchain. The CPU liveness pass spills to disk past its budget and uses up to `--threads` workers. Independent `SYMMETRY` groups canonicalize factor by factor, and constant `Init` sets are filtered once instead of per state.
- Managed cache areas stay within 128 MiB by default (`WARPSPEC_CACHE_MAX` or `--cache-max`); a check that wrote to the cache trims it when it finishes.

### CLI and tools

- `warpspec pcal` translates PlusCal as pcal.trans 1.12 does, byte for byte, with no Java. See [docs/pcal.md](docs/pcal.md).
- `warpspec conform` checks that a JSON Lines log of a real system is a behavior of the spec. See [docs/conform.md](docs/conform.md).
- `warpspec sany` checks specs as SANY does, and `warpspec java` stands in for `java` when scripts run `tlc2.TLC`, `tla2sany.SANY` or `pcal.trans`.
- `warpspec upgrade` installs the latest release (or `--version TAG`) after checking its SHA-256, and `--check` only reports whether a newer release exists. Releases include `SHA256SUMS.txt`. See [docs/cli.md](docs/cli.md#warpspec-upgrade).
- `warpspec doctor` reports whether this machine can check specs, and `warpspec cache status|clean|prune` manages the cache.
- `warpspec check` shows a long search's progress on stderr (`--quiet` turns it off). `--json` reports carry a `schema_version`, with a JSON Schema in [docs/schema/check-v1.json](docs/schema/check-v1.json).
- `warpspec check --dump-states`, `--dump-trace-json`, `--dump-trace-tla` and `--diff-trace`, and `warpspec tlc -dump`, `-dumpTrace`, `-coverage` and `-difftrace`, write TLC's formats. `warpspec tlc` also takes `-postCondition`, `-userFile`, `-view`, `-fp` and `-maxSetSize`.
- `--tlc-ints` uses TLC's 32-bit integers and reports overflow as TLC does. `--simulate` checks the cfg's `PROPERTIES` on each behavior, and `--replay N` walks only behavior `N` of a seeded run.
- `warpspec check` widens the state layout and checks again when a value outgrows its encoding: integers up to 32 bits (`--int-bits`), sequences past 128 bits (`--seq-words`, [#26](https://github.com/praveenperera/warpspec/issues/26)) and one element past a CONSTRAINT's length cap (`--seq-cap-room`). `--no-auto-widen` turns it off.
- A GitHub Action installs warpspec and can run it. See [docs/github-action.md](docs/github-action.md). A Homebrew formula template is in `packaging/homebrew/`; the tap is not published yet.
- `cargo xtask verify tlc-suite` runs TLC's own test models against warpspec, and `cargo xtask fuzz` plugs warpspec into [FuzzTLA](https://github.com/tlaplus/model-checker-hardening).

### TLC parity

- Search order, counts and exit codes follow TLC where warpspec used to differ: the first violation TLC meets in a level (kept or pruned by a `CONSTRAINT`), its closing totals at a failure, the order `Init` generates and checks initial states, and the evaluation order of `Print`, `TLCGet` and `TLCSet`. An error raised by a standard-module operator exits 255, and a failed `Assert` in an action exits 14.
- Strings, model values and record fields are ordered as TLC interns them, so traces, `ToString`, `ToJson`, `CSVWrite`, `CHOOSE` and `SYMMETRY` orbits agree with TLC's.
- Startup checks follow TLC's order and exit codes: cfg overrides of operator symbols, standard operators and module-scoped names; `INVARIANT` and `PROPERTY` levels (76); tautologies (77); splitting `SPECIFICATION` as TLC does; skipping named `THEOREM` and `ASSUME` statements during startup evaluation; and allowing unseeded startup `RandomElement` draws.
- Membership and comparison of values of different kinds (`1 \in {"a"}`, a record tested against a product, sets of functions) raise TLC's error where TLC raises one, on every backend.
- Liveness `PROPERTIES` are checked under a cfg's `VIEW`, including concrete replay under `CONSTRAINT`/`ACTION_CONSTRAINT`. `\cdot` and an `ALIAS` reading `TLCGet("level")` follow TLC's levels, and `POSTCONDITION`, `_POSSIBLE` predicates, trace validation (`EWD998ChanTrace` under `warpspec tlc -fp N`) and TLCExt's `CounterExample`, `ToTrace` and `Trace` work.
- Subexpression selectors (`Q!(2)`, `Q!@`), recursive operators over a state's values, named instances of standard modules and more CommunityModules and Randomization operators evaluate as in TLC. `MCbtree` and `TLCSailfish1` now check.

### Fixes

- GPU `--compact` and `--spill` checks under `SYMMETRY` no longer report a false invariant violation. A CUDA check whose fingerprint table fills stops instead of spinning (thanks to Pablo Opazo). GPU simulation matches TLC's `states_generated` count when `Next` fails before producing a successor.
- An action that forks one successor `2^30` times or more no longer drops the transition and its invariant violation. Interval set representations stop cleanly on guard overflow instead of panicking or dropping branches.
- A string in a spec can no longer change a verdict by mimicking the generator's output. A sequence bound past `2^16` no longer wraps the layout into a false pass. A local copy of a standard or CommunityModules module is accepted only when token-identical to the built-in module and otherwise refused instead of silently replaced.
- `--compact` and `--spill` no longer check an initial state that `SYMMETRY` folds into an earlier one.
- Prints and file writes in constant definitions and `ASSUME`s happen once, a speculative run has no side effects, and `--build-only` skips them.
- Closed-node expression memoization preserves `PrintT`, `TLCSet`, `RandomElement` and IO side effects. Interval differences and `RandomElement` draws handle `i64::MIN`/`i64::MAX` and wide intervals without overflow. The `--tlc-ints` narrower-room fallback restores its overflow site table before code emission. Multi-arm `SUBSET` family loops fold into a single bounded slot instead of exploding generator memory.
- Child processes started by IO operators are cleaned up on `SIGTERM` and `SIGINT`, and with Job Objects on Windows.

## [0.2.1] - 2026-12-03

- The five platform binary npm packages moved to the `@warpspec` scope: `@warpspec/linux-x64-gnu`, `@warpspec/linux-arm64-gnu`, `@warpspec/darwin-arm64`, `@warpspec/darwin-x64` and `@warpspec/win32-x64-msvc`. npm's spam check refused the unscoped Windows package name, so scoped names let Windows npm installs work. `npx warpspec` and `npm install -g warpspec` are unchanged.

## [0.2.0] - 2026-12-03

Most checks no longer need a Rust toolchain. CPU checks compile the model in-process with Cranelift, NVIDIA GPU checks need only the driver, and Apple silicon Macs check on the GPU through Metal. This release also adds TLC's command line (`warpspec tlc`) and exit codes, a pure-Rust front end that matches SANY, and most of TLC's other search modes: simulation, depth-first iterative deepening, `-continue`, checkpoints, state-graph dumps and coverage. New prebuilt binaries cover Intel Macs and Windows x64.

### Breaking changes

- Exit codes now follow TLC wherever TLC defines one. A PROPERTY that fails in an initial state or on a step (`[][A]_v`) exits 13, as TLC files it with liveness; 0.1.0 exited 12. A spec SANY rejects, or a missing spec file, exits 150, and a cfg TLC rejects exits 151; both used to exit 1. The full table is under TLC compatibility below.
- The default CPU backend is now the Cranelift JIT, not a runner compiled with rustc. Pass `--cpu-backend rustc` (or set `WARPSPEC_CPU_BACKEND=rustc`) for the old path.
- NVIDIA GPU checks no longer compile Rust kernels. warpspec writes the kernels as PTX itself and uses NVRTC only when needed (see below).
- Without `--slots`, CPU runs size the fingerprint table themselves. The table starts at 2^20 slots (8 MiB), grows as it fills and spills to disk past a memory budget; 0.1.0 always reserved 2^27 slots (1 GiB). `--slots N` still fixes the size.
- `--int-bits` accepts only 1 to 32, matching TLC's 32-bit integers, and `--slots` accepts at most 2^32.
- Counterexample steps are named by the bare operator, as TLC prints them (`RMPrepare`, not `RMPrepare(r1)`). `--json` keeps the full call in each step's new `call` field.
- Inputs TLC rejects are now rejected too: cfg substitutions of a variable or of an undefined name, substitution chains and cycles, and INSTANCEs that leave a constant or variable unsubstituted or substitute one twice.
- Model libraries loaded with the runner's `gen-cpu-bfs --lib PATH` (not `warpspec check --lib DIR`, which adds a module search directory) use model ABI version 6. Versions 1 to 5 still load, but `--dump-dot` and `--coverage` need version 3 or later.
- `--json` reports no longer carry `unchecked_assumptions`. An ASSUME the generator cannot evaluate now stops the check (exit 1) instead of passing with a warning.

### Zero-toolchain execution and backends

- `warpspec check` compiles a CPU check's model in-process with Cranelift, with no cargo, rustc or C compiler involved. A small spec's first check into an empty cache takes about 0.1 s (it took about 7 s with rustc), and a warm check of a small spec starts in about 10 ms. Search speed is within about 10% of a rustc build.
- The JIT runs every CPU search mode and counterexample traces. It also runs the liveness pass (`PROPERTY`, `WF`, `SF`, `~>`, initial-state and `[][A]_v` conjuncts), including under SYMMETRY, with the same verdicts, counts and lasso counterexamples as the rustc runner.
- `--cpu-backend auto|jit|c|rustc` (or `WARPSPEC_CPU_BACKEND`) picks the compiler. `auto`, the default, tries the JIT first. A model the JIT cannot compile goes to a C compiler if one is on the machine (optional; `WARPSPEC_CC`, then `clang`, `gcc`, `cc` or `zig cc`), and otherwise to the rustc runner, with a note saying why. An explicit `jit` or `c` stops with the reason instead.
- A few models still need the rustc runner. These are models with a VIEW, a state wider than 64 words, or liveness atoms the lowering cannot translate. With no cargo on `PATH`, such a check stops and explains why it needs Rust.
- A checkpoint saved under one CPU backend resumes under any other.
- When a check cannot use the GPU, stderr lists every reason with how to fix it, naming the variable, PROPERTY or flag and its location, and `--json` reports them in `gpu_ineligible`.
- If the spec, cfg, modules and flags are unchanged, a cached check skips the generator (`generate cached` in the summary, `cache.inputs_hit` in `--json`).
- Killing `warpspec` now kills the runner, compiler and generator it started. On Linux this holds under `kill -9` too.

### NVIDIA direct PTX and Apple silicon Metal

- **NVIDIA:** warpspec writes the model's CUDA kernels as PTX in pure Rust, and the NVIDIA driver compiles them, so a GPU check needs only the driver. This covers `sm_70` and newer, including states wider than 64 bits and Windows. Against NVRTC-compiled kernels, the search ran 1.6 to 1.8 times faster on PaxosCommit and LamportMutex, and within 6% on EWD998. The LamportMutex and EWD998 runs predate the GPU's refusal of CONSTRAINT checks on pruned states, so `--gpu` now refuses those configs and the default backend checks them on the CPU. `--compact` and `--spill` run on the GPU, and the PTX is cached per model.
- NVRTC is needed only for `--simulate`, GPUs older than `sm_70`, and models the PTX emitter refuses. If no toolkit, Python wheel or cached copy is found, `warpspec install-nvrtc`, `--install-nvrtc`, `WARPSPEC_INSTALL_NVRTC=1` or a yes at an interactive prompt downloads NVIDIA's redistributable NVRTC (13.5.37 or 12.9.86, whichever compiles for the GPU), checked against pinned SHA-256s. warpspec itself ships nothing of NVIDIA's. `WARPSPEC_CUDA_BACKEND=ptx` or `nvrtc` forces one compiler. See [Direct PTX](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#direct-ptx) and [Finding and installing NVRTC](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#finding-and-installing-nvrtc).
- **Apple silicon:** on macOS 15 or later, `--gpu` and the default backend lower the model to Metal and search it in-process, with no Rust toolchain or Xcode. Metal checks safety and liveness (`PROPERTY`, `WF`/`SF`) and prints invariant, deadlock and lasso counterexamples from the GPU. It also runs `--compact`, `--spill` and `--simulate`, and the fingerprint table grows in place. See [Metal](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#metal) and [Metal liveness](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#metal-liveness).
- `--frontier N` sizes the GPU frontier buffers. A full buffer stops with a hint to raise it.
- The default backend falls back to the CPU, and `--gpu` refuses, for anything the GPU does not run. That includes liveness PROPERTIES on NVIDIA, a VIEW, CONSTRAINT checks on pruned states, TLC's runtime operators, `--no-deadlock`, `--continue`, `--dfid`, `--checkpoint`, `--dump-dot` and `--coverage`. On NVIDIA, counterexample traces are rebuilt on the CPU. See [When a check cannot use the GPU](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#when-a-check-cannot-use-the-gpu).

### TLC compatibility and `warpspec tlc`

- `warpspec tlc [-option] Spec[.tla]` takes TLC's command line, so scripts written for `java tlc2.TLC` can run warpspec instead. It reads TLC's search, checkpoint and output options and prints TLC's messages in TLC's order, framed with TLC's message codes under `-tool`. Options that only tune TLC are accepted with a warning, and options whose output warpspec cannot produce are refused by name.
- `warpspec check` and `warpspec tlc` exit with TLC's codes:

  | Outcome | Exit |
  |---|---:|
  | No error | 0 |
  | Paused by Ctrl-C or SIGTERM under `--checkpoint` | 3 |
  | An ASSUME that is false, not a Boolean, or raises an error | 10 |
  | Deadlock | 11 |
  | An invariant, or a `[]P` PROPERTY, violated | 12 |
  | A temporal PROPERTY, or one that fails in an initial state or on a step (`[][A]_v`), violated | 13 |
  | An error evaluating an action or computing a successor | 75 |
  | An error evaluating an invariant | 76 |
  | A spec SANY rejects, or a missing spec file | 150 |
  | A cfg TLC rejects | 151 |
  | Anything else that stops the check (usage, unsupported construct, capacity) | 1 |

  Four differences from TLC remain. A failed `Assert` in an action exits 75 where TLC exits 14. An error evaluating Init exits 1 where TLC exits 75. An error evaluating a `[][A]_v` property exits 76 where TLC exits 14. `--continue` exits with its highest-ranked failure's code where TLC exits 0. See [Exit codes and TLC's command line](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#exit-codes-and-tlcs-command-line).
- TLC's `TLCGet("level")`, `TLCGet(i)`, `TLCSet(i, v)`, `Print` and `PrintT` run during the CPU search, where TLC runs them. Printed lines appear before the result and in `--json`'s `prints`. A model that calls `TLCSet` searches on one worker. Combinations whose effects TLC orders around a CONSTRAINT or ACTION_CONSTRAINT in a way warpspec cannot match are refused, naming the operator. See [Runtime builtins](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#runtime-builtins).
- The Java-implemented operators of TLC and the CommunityModules are evaluated in ASSUMEs and constant definitions instead of being refused. This covers `ToString`, `SortSeq`, `IOEnv`, the JSON and CSV operators and a seeded `RandomElement`, among others. A call that depends on the state is refused, with its location.
- Counterexamples print through the cfg's `ALIAS`, as in TLC, in text and `--json`. See [ALIAS](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#alias).
- False ASSUMEs are reported in TLC's words. ASSUMEs that fail an `Assert`, raise an error or are not Boolean exit 10 instead of being left unchecked.
- Values are ordered as TLC orders them, so `CHOOSE` and iteration order match TLC. Evaluation errors such as a `CHOOSE` with no match, comparisons across incompatible kinds, an error computing a quantifier's domain, and errors inside `ENABLED` are raised where TLC raises them.

### Language coverage and builtins

- `warpspec-syntax` is a pure-Rust TLA+ parser and semantic checker ported from SANY. It accepts and rejects what SANY does, including user-defined operators, indentation-sensitive `/\` and `\/` lists, proofs, unicode and modules declared after the root in the same file. Its verdicts agree with SANY on 873 modules. The generator now uses it, so a spec SANY rejects is reported with SANY's message and location, and the TLAPS proof modules are built in. See [docs/syntax.md](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/syntax.md).
- The cfg reader matches TLC's and goes further. It reads operator tables (`F(1, 2) = 7`), negative integers, tuples and module-scoped values (`X = [M]v`). POSTCONDITION is refused.
- `VIEW` is supported for safety checking, with fingerprints taken over the view as in TLC.
- SYMMETRY covers sequences of records, nested values and variant records. Canonicalization is much faster, for example 12x on `SimplifiedFastPaxos/Paxos.cfg` and 61x on `FastPaxos.cfg`. Temporal PROPERTIES under SYMMETRY are checked over every state, which avoids verdicts TLC can get wrong over orbits; `--skip-liveness` keeps the reduction for safety.
- Wider instance support, including parameterized instances of modules with variables and `LAMBDA` substitutions.
- New data support:
  - Sparse sets over universes larger than 4,096 values, sized by a `Cardinality(v) <= k` bound.
  - Set filters, maps and `UNION` over runtime sets.
  - Functions whose domain changes at run time, such as bags and zero-based sequences.
  - Records whose fields differ by kind.
  - Sequences up to 128 bits wide.
  - Constant sets larger than 4,096 values.
  - `SelectSeq` with a test that reads state.
  - `RECURSIVE` operators evaluated up to 4,096 calls deep.
- `[][]P` is checked as `[]P`.
- Of the 191 exhaustive tlaplus/Examples models, 153 now generate. 149 of those match TLC's counts or violation (136 exact counts and 13 violations), and none differs; the other 4 have no comparable TLC result. See [docs/benchmarks.md](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/benchmarks.md#tlaplusexamples-coverage).

### Search modes, spilling and checkpointing

- `--simulate` walks random behaviors, as TLC's `-simulate` does, with `--num-traces` (default 10,000), `--depth` (default 100) and `--seed`. A seed gives the same behaviors on the CPU, Metal and NVIDIA. See [Simulation](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#simulation).
- `--dfid MAX_DEPTH` searches by depth-first iterative deepening, as TLC's `-dfid` does, with matching distinct counts at every depth. See [Depth-first iterative deepening](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#depth-first-iterative-deepening).
- `--continue` keeps searching past invariant violations, deadlocks and overflows. It then reports each failure with its count and a shortest trace, and `--json` lists them under `violations`. See [Continuing past violations](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#continuing-past-violations).
- `--checkpoint DIR` saves the CPU search at level boundaries, every `--checkpoint-interval` seconds (300 by default), and on Ctrl-C or SIGTERM, which exits 3. `--recover DIR` resumes it to the exact counts and verdict of an uninterrupted run. See [Pausing and resuming](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#pausing-and-resuming).
- `--compact BUCKETS --spill DIR` moves the visited set and frontier into host memory and then files once they outgrow the compact table or GPU memory, with exact counts, on the CPU, Metal and NVIDIA. `--spill-ram` bounds host memory; it defaults to half of available memory, within a container's cgroup limit on Linux. See [Spilling to host memory and disk](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#spilling-to-host-memory-and-disk).
- `--dump-dot PATH` writes the state graph as Graphviz DOT in the form TLC's `-dump dot,actionlabels` writes. `--coverage` prints TLC-style per-action `distinct:generated` counts. See [State graph and coverage](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/architecture.md#state-graph-and-coverage).
- `--no-deadlock` turns deadlock checking off at run time and reuses the cached model.
- Counterexamples now cover more cases:
  - A liveness violation prints its lasso states as TLC does (`lasso_trace` in `--json`), using the shortest stem and cycle.
  - A violated `[][A]_v` PROPERTY prints a shortest behavior through the failing step.
  - Errors evaluating an invariant (76) or computing a successor (75) print the trace that leads to them.
- `--json` adds `mode`, `cpu_backend`, `prints`, `alias`, `simulation`, `coverage` and `stats.dfid`.

### Correctness and verification

- Fixed:
  - `\div` by a negative divisor now floors, as TLC does.
  - A negative constant before an operation such as `(-1) + (IF ...)` is no longer evaluated as the negation of the whole sum.
  - A state past an invariant's integer bound now reports the invariant violated (12), not an encoding overflow (75).
  - CONSTRAINT and ACTION_CONSTRAINT now behave as in TLC: invariants and properties are also checked on the states and steps they prune, and several constraints are evaluated in cfg order.
  - `[x \in S |-> e][k]` evaluates `e` at `k` alone, so an error at another key no longer stops the run.
- Every counterexample can be checked against TLC with `cargo xtask verify validate-traces`, which replays each trace step by step with TLC as an independent oracle.
- Differential fuzzing against TLC runs nightly (`cargo xtask fuzz diff`), and `cargo xtask fuzz` plugs warpspec into [FuzzTLA](https://github.com/tlaplus/model-checker-hardening). See [docs/fuzzing.md](https://github.com/praveenperera/warpspec/blob/v0.2.0/docs/fuzzing.md).
- A cross-backend differential test holds the Cranelift, C, Metal and CUDA lowerings to rustc's results bit for bit, under UBSan and ASan.
- Chaos, metamorphic, stress and sanitizer suites cover table sizing, spilling and thread counts, and CI runs on every pull request.

### Packaging and platforms

- Prebuilt binaries ship for Linux x64 and arm64 (glibc 2.28 or newer), macOS on Apple silicon and Intel (new), and Windows x64 (new).
- Install with `install.sh` on Linux and macOS:

  ```sh
  curl -LSfs https://github.com/praveenperera/warpspec/releases/latest/download/install.sh | sh
  ```

  On Windows, use `install.ps1` in PowerShell:

  ```powershell
  & ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1)))
  ```

  You can also use `npx warpspec` or `npm install -g warpspec` (new `warpspec-darwin-x64` and `warpspec-win32-x64-msvc` packages).
- On Windows the cache defaults to `%LOCALAPPDATA%\warpspec`, and bundled modules checked out with CRLF line endings are still recognized.

## [0.1.0] - 2026-12-01

- Add the `warpspec` command: `warpspec check Spec.tla [Spec.cfg]` generates the model, compiles it into a cached runner (`~/.cache/warpspec`) and checks it on an NVIDIA GPU or every CPU core, printing a TLC-style summary (and shortest counterexample trace on safety/deadlock violations) or, with `--json`, one JSON object. Its exit codes are TLC's: 0 for no error, 12 for a violated invariant or safety/action property, 13 for a violated liveness property, 11 for deadlock, 10 for a false assumption, 76 for an error evaluating an invariant and 75 for one computing a successor, and 1 when the check couldn't run. `warpspec gen` writes only the generated Rust.
- Add shortest counterexample traces with decoded TLA+ states for invariant and deadlock violations (`--no-trace`, `--trace-limit N`), in both TLC text output and `--json`
- Add CPU liveness, `WF`/`SF` fairness, and initial/action `PROPERTY` checking via generalized Büchi automata over the explored state graph (pass `--skip-liveness` for safety only)
- Bundle `CommunityModules`, `TLCExt` and `Randomization` into `tla-gpu-gen`, removing the need for `--lib` on specs that extend them
- Each GitHub release ships `warpspec` and `tla-gpu-gen` for Linux x86_64 and arm64 (glibc 2.28 or newer) and Apple silicon, with SHA-256 checksums, an `install.sh` that installs them into `~/.local/bin` (`curl -LSfs https://github.com/praveenperera/warpspec/releases/latest/download/install.sh | sh`), and `cargo binstall` metadata
- Publish `warpspec` to npm: `npx warpspec check Spec.tla` or `npm install -g warpspec`. The `warpspec` package runs the binaries from `warpspec-linux-x64-gnu`, `warpspec-linux-arm64-gnu` or `warpspec-darwin-arm64`, which each hold the release's `warpspec` and `tla-gpu-gen`, and needs no install script
- Add the `skills/warpspec` agent skill for modelling a design in TLA+ and reading `warpspec check --json`
- Replace the 26 Python and shell maintenance scripts in `scripts/` with `cargo xtask` (including sharded parallel PTX compilation for GPU corpus verification)
