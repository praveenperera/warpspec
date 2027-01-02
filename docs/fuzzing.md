# Differential fuzzing with FuzzTLA

[FuzzTLA](https://github.com/tlaplus/model-checker-hardening) generates random TLA+ modules and checks each one with several model checkers, then flags the modules on which they disagree. warpspec plugs into it as FuzzTLA's *generic checker*, a third checker beside TLC and Apalache. Every generated module is checked by all three, and `cargo xtask fuzz report` compares warpspec's answer with TLC's.

FuzzTLA, Maven, and the JDK it builds with are dev-time oracles. `cargo xtask fuzz setup` downloads them into `~/.cache/tla-gpu/fuzztla`, and nothing warpspec ships uses them.

## Running a campaign

```sh
# once: Temurin JDK 25, Maven 3.9.11 (both checked against their published digests) and
# FuzzTLA at the pinned commit, built with `mvn -DskipTests package`
cargo xtask fuzz setup

# the warpspec binaries the adapter runs
CARGO_TARGET_DIR=~/.cache/tla-gpu/target-fuzz cargo build --release -p warpspec

# a pbt corpus that runs TLC, Apalache and warpspec on every entry
cargo xtask fuzz init --corpus ~/.cache/tla-gpu/fuzz-corpora/c1 --max-entries 6000 --seed 1

# hours of CPU time: run it as a background job rather than in an interactive shell
cargo xtask fuzz run --corpus ~/.cache/tla-gpu/fuzz-corpora/c1 --max-cpus 6

# classify every entry and write results/fuzz/c1/
cargo xtask fuzz report --corpus ~/.cache/tla-gpu/fuzz-corpora/c1

# rerun TLC and warpspec on the candidates TLC rejected a FALSE invariant or property on
cargo xtask fuzz recheck --corpus ~/.cache/tla-gpu/fuzz-corpora/c1

# the module and cfg warpspec checked for one entry, to reproduce or reduce it
cargo xtask fuzz extract --corpus ~/.cache/tla-gpu/fuzz-corpora/c1 6a93c60e ~/.cache/tla-gpu/repro
```

`fuzz init` passes FuzzTLA a `[generic]` table whose executable is the xtask binary itself, running `cargo xtask fuzz adapter`. FuzzTLA copies that binary into the corpus's `tools/`, and `init` copies `warpspec` into `<corpus>-bin/`, so rebuilding the checkout during a run cannot change the checker. Beyond FuzzTLA's defaults, `init` sets:

- `checkers = ["tlc", "apalache", "generic"]`.
- `apalache = false` in the generic table, because warpspec reads neither the `Apalache` nor the `Variants` module. FuzzTLA then generates no folds or variants for any checker.
- `label` in `[generator] ignore`, unless `--labels` is passed. Labels with parameters (`l(p) :: e`), which FuzzTLA generates inside quantifiers and actions, were 10 of the 17 refusals in a 20-entry trial run, when warpspec's generator still parsed with `tla-mc`. It now parses them as SANY does, so `--labels` puts them back in the comparison.
- A warpspec limit per check (`--warpspec-timeout`, default 240 s) below FuzzTLA's own limit for the generic stage, and a memory scope of 8 GB per invocation, because each check builds a runner with rustc.
- `--archive <corpus>-warpspec-checked` for the adapter (see below).

## The adapter

FuzzTLA writes each module and its TLC cfg (`SPECIFICATION Spec`, `INVARIANT Inv`, and `PROPERTY Prop` when its generator made a property) into a fresh directory and runs:

```sh
xtask fuzz adapter --warpspec <bin> --cache-dir <dir> --timeout 240 --archive <dir> FuzzInput.cfg FuzzInput.tla
```

For JSON checks, the adapter uses `result`, `error.kind` and the optional `error.reason`. An unsupported backend or an unsettled search gives no answer. An initial encoding failure is an encoding stop. An unclassified runner failure is a fault. Diagnostic text does not select the result.

The adapter replaces any `CHECK_DEADLOCK` line with `CHECK_DEADLOCK FALSE`, because FuzzTLA runs TLC with `-deadlock`. It then runs `warpspec check --cpu --tlc-ints --threads 1 --json --no-trace --no-cache --slots 2^24` using the pinned `--warpspec` binary (a bare name is looked up on `PATH` first, as a shell would, skipping files this user may not execute) and turns the JSON report into what FuzzTLA reads from a TLC-compatible tool. It trusts the report only when warpspec exits with the code the report names:

| warpspec result | Adapter exit status | FuzzTLA verdict |
|---|---:|---|
| `ok` | 0, plus TLC's `N states generated, M distinct states found, 0 states left on queue.` line | `pass`, with M compared against TLC's distinct states |
| false assumption | 10 | `counterexample` |
| deadlock | 11 | `counterexample` |
| invariant or `[]P` property violated | 12 | `counterexample` |
| temporal, initial-state or action property violated | 13 | `counterexample` |
| a false `Assert` in an action or a `[][A]_v` property | 14 | `fail` |
| an action whose evaluation failed (`next_evaluation`), or an error evaluating Init | 75 | `fail` |
| an invariant whose evaluation failed | 76, or 75 on an initial state or where TLC's replay of the step fails another invariant evaluation | `fail` (spec_eval) |
| another error evaluating a `[][A]_v` property | 75 | `fail` |
| `property_evaluation`: a PROPERTY's initial predicate, or a temporal state predicate as TLC computes Init again after another raised, failed to evaluate on an initial state | 75 | `fail` |
| `temporal_evaluation`: a constant part of a PROPERTY failed to evaluate as TLC built its tableau, or a temporal PROPERTY's state predicate failed to evaluate on an initial state, and TLC's second pass over Init raised nothing | 75 | `fail` |
| `invariant_level`: an INVARIANT with primes or temporal operators, refused before any state | 76 | `fail` |
| `tautology`: PROPERTY temporal formulas that simplify to a tautology, refused before any state | 77 | `fail` |
| `init_evaluation`: computing the initial states, or a constant-level INVARIANT or PROPERTY, raised an error TLC raises too | 75 | `fail` |
| `view_evaluation`: the cfg's VIEW failed to evaluate on an initial state | 75 | `fail` |
| `possible_evaluation`: a `_POSSIBLE` predicate failed to evaluate on an initial state | 75 | `fail` |
| a spec SANY rejects, or a cfg TLC rejects (`error.kind` `spec` or `config`) | 150 or 151 | `fail` |
| `encoding_overflow`: a successor or invariant value outside the state encoding, a compiled runner encoding-class trap (`capacity`, `outside_universe`, `interval_room`, `recursion_depth`) during forced compiled BFS/DFID search, or a generation stop on an initial value outside the encoding (`initial value N does not fit …`) | 5 | `crash`: never compared |
| refused: generation error, full table | 1 | `crash`: never compared |
| generator crash: a generation stop whose message is a Rust panic, or none (`no error message`, as after a signal) | 3 | `crash`: never compared, reported as a `fault` |
| warpspec fault: build failure, runner crash, unreadable output, or an exit status other than the one its report names (such as a signal after a complete report) | 3 | `crash`: never compared |
| ran past the adapter's limit | 4 | `crash`: never compared |

The checker exits 255 for arithmetic overflow in an action and 75 for overflow in Init. Both adapter modes send 75 for an evaluation error with exit 255 unless the diagnostic says “TLC can't handle a number this big.” Stock FuzzTLA recognizes 255 only with that message. The diagnostic keeps the original exit code.

warpspec raises `encoding_overflow` for a successor or invariant value outside its state encoding, and during forced compiled BFS/DFID search for compiled runner encoding-class traps (`capacity`, `outside_universe`, `interval_room`, `recursion_depth`); an action whose evaluation failed is reported as TLC reports it (`next_evaluation`, or `assert` for a false `Assert`), and the adapter retains the checker exit code in its diagnostic. `warpspec check` chooses its layout once, before the search ([Widening the layout](architecture.md#widening-the-layout)). When a value outgrows it or hits a compiled trap, default `auto` selection falls back to the interpreter, so the adapter sees an encoding stop only where the interpreter gives no answer either. Under a forced compiled backend, non-encoding traps report a `runner` stop with `unsupported` (`Unsupported`, `MixedKinds`, `CoupledSymmetry`) or `unsettled` (`SetOrder`, `SetCharge`) disposition rather than `encoding_overflow`, and `--simulate` reports a `runner` stop (`unsupported` or `unsettled`) when a walk stops early. An encoding stop is never passed on as a TLC failure, which FuzzTLA would compare with TLC's evaluation errors. A report from an older warpspec, which raised `encoding_overflow` for a failed action too, is still filed as unconfirmed rather than as agreement. `fuzz report` sorts it out from the tag line. An initial value outside the encoding is the same stop in the first state: Init produced the value, so the range or shape warpspec inferred is wrong, and filing it as a refusal would hide a wrong encoding (such as a range tightened from an invariant that Init already violates).

FuzzTLA treats an exit status outside TLC's table as a crash and leaves that entry out of every comparison, so a refusal can never count as agreement. The adapter's first output line is a tag such as `warpspec-fuzz: refused unsupported: <message>` or `warpspec-fuzz: encoding: <message>`. FuzzTLA saves that line in the entry's `.stacktrace` file, and `fuzz report` reads it back.

FuzzTLA keeps no copy of the cfg it wrote, and whether it names `PROPERTY Prop` follows its generator's state, which the module does not show (a module can name `Prop == TRUE` as its property). One module text can therefore be checked under two cfgs. With `--archive`, the adapter keeps each check under a digest of the module's text and then of the cfg's, together with the verdict FuzzTLA records for it (`verdict`). Both digests take the text as checked, layout included, since indentation decides which conjunction list a TLA+ line belongs to and a line break ends a cfg comment. Only the module's `EXTENDS` line is left out, because `fuzztla print` names more modules there than the file FuzzTLA checks. `fuzz extract` and `fuzz report` copy an entry's module and cfg from there. If several cfgs were checked with the module, they take the one whose recorded verdict matches the entry's warpspec verdict. When that still leaves several, the extract fails rather than guess, and `summary.json` lists the entry with an `extract_error`.

## Classes

`fuzz report` merges every copy of an entry across the corpus's directories and compares warpspec's record with TLC's:

| Class | Meaning |
|---|---|
| `agree` | Same verdict as TLC, on the evidence both records hold (`agree_by_basis` in `summary.json`). There are four bases. `states`: both passed with the same number of distinct states. `code`: both exited with the same counterexample code. `failure_class`: both failed in the same class, either rejecting the spec (codes 150 and 151) or failing an evaluation (codes 75 to 77); the codes within a class may differ, as TLC and warpspec number errors differently. `category`: the verdict alone; FuzzTLA keeps no exit code for a counterexample, so a safety violation (12) and a liveness violation (13) are not told apart there. A pass without TLC's distinct-state count is `tlc_inconclusive`, and one without warpspec's is a `fault` |
| `refused/unsupported`, `refused/capacity` | warpspec declined the module. A documented limit, not agreement |
| `encoding_unconfirmed` | warpspec stopped on `encoding_overflow` where TLC's evaluation failed. Plausibly the same error, but warpspec cannot say, so it is not agreement either |
| `disagree` | A different verdict, failures of different kinds, different distinct-state counts, different counterexample codes, an encoding stop where TLC gave a verdict, or an answer TLC gave no verdict to compare with. Every one is a candidate bug |
| `fault` | warpspec itself failed: a build error, a runner or generator crash, or output the adapter could not read. A bug in warpspec |
| `timeout` | The check ran past the adapter's limit |
| `tlc_inconclusive` | warpspec answered but TLC crashed or timed out, so there is nothing to compare against |
| `unchecked` | warpspec never saw the entry: the parser rejected it, it matched a FuzzTLA known-defect signature, or the run stopped first |

Each `disagree` entry also gets a triage label:

| Triage | Meaning |
|---|---|
| `tlc_rejects_false_invariant` | TLC fails with code 150 ("The invariant of Inv is equal to FALSE") before the search, and warpspec reports a counterexample, an evaluation error or an encoding stop. Apalache's counterexample does not settle it, because Apalache's may violate the invariant where warpspec's violates the property. `fuzz recheck` compares the two without that invariant, and an empty set of reachable states makes warpspec's counterexample wrong |
| `tlc_rejects_false_property` | The same for a property ("The property of Prop is equal to FALSE", or "The spec is trivially false because FALSE is false." for one TLC reduces to FALSE). TLC then gives no verdict on the invariant either, and FuzzTLA records no detail of warpspec's answer, so a wrong `Inv` result could hide here. `fuzz recheck` compares the two without the property |
| `tlc_integer_limit` | TLC fails with "TLC can't handle a number this big" or "Overflow when computing …" (its integers are 32-bit). warpspec's wider integers may carry on, or it may fail too; TLC's overflow is no evidence either way, so a warpspec failure is not counted as agreement unless it names the same limit, as `warpspec tlc` does with TLC's 32-bit integers (the adapter prints warpspec's `Error:` line so FuzzTLA records it beside TLC's; both exit 255, which FuzzTLA records as 75). No oracle; check by hand |
| `encoding_stop` | warpspec stopped on `encoding_overflow` where TLC passed, found a counterexample or rejected the spec |
| `verdict` | Any other verdict mismatch, including a warpspec pass against a FALSE invariant or property TLC rejected |
| `state_count` | Both pass with different distinct-state counts |
| `violation_kind` | Both found a counterexample, with different codes, such as a safety violation (12) against a liveness one (13) |
| `failure_kind` | Both fail, but one rejected the spec before the search where the other's evaluation failed |

The report writes `summary.json` (counts, refusals by TLC's verdict, the commonest refusal messages, and the candidate bugs), `entries.tsv` (one row per entry with its class, triage, each checker's verdict, exit code and distinct count), and, for each candidate bug (every `disagree` entry and `fault`), the checked module and cfg under `bugs/<hash prefix>/`, a directory each run rebuilds. Apalache's verdict appears as a column for context only, because TLC and Apalache already differ on many generated modules (FuzzTLA's [conformance reports](https://github.com/tlaplus/model-checker-hardening/tree/main/conformance) list the known differences).

`fuzz recheck` runs on the report's `bugs/`. It takes each `tlc_rejects_false_invariant` or `tlc_rejects_false_property` candidate and removes the rejected `INVARIANT` or `PROPERTY` line (every `PROPERTY` for "trivially false"). TLC names one constantly FALSE invariant or property at a time, with code 150 in FuzzTLA and 151 on its command line. So while TLC rejects another one, recheck removes that line too and runs TLC again. The `removed` column of `recheck.tsv` lists every line it took out.

It then runs both checkers again:

- TLC is the build FuzzTLA copied into the corpus and ran in the campaign (`<corpus>/tools/tla2tools.jar`, with `-deadlock`). That snapshot bundles neither mailapi, which TLC's command line loads at startup, nor Gson, so `fuzz setup` fetches both from Maven Central with pinned digests into `<tools>/tlc-deps/`.
- The adapter runs the warpspec build `fuzz init` pinned in `<corpus>-bin/`.

It classifies the pair as `fuzz report` would and writes `recheck.tsv`, with TLC's version line in each row. TLC's command line exits 255 on some evaluation errors that FuzzTLA's in-process TLC reports as 75, so those rechecks come out `tlc_inconclusive`.

## Comparison accounting

`fuzz diff` and the stock FuzzTLA matrix record every comparison they attempt as exactly one terminal outcome, and every total in their summaries comes from those outcomes:

| Outcome | Meaning |
|---|---|
| `matched` | Both sides answered and everything compared matched |
| `mismatched` | Both sides answered and something differed, or warpspec faulted. A candidate bug |
| `refused` | warpspec gave no answer it stands behind: a safe stop, such as a successor outside the encoding or an uncertain replay |
| `unsupported` | The requested backend or mode cannot run the model, or the interpreter supplied a matching answer after a fallback |
| `timed_out` | A side ran past its time limit |
| `no_reference` | The reference gave no verdict. This includes matching input rejections and TLC crashes |
| `skipped` | Not run by design: the template skips the check, or warpspec never saw the entry |

`compared` is `matched + mismatched`, and `attempted` is everything but `skipped`. Coverage is `compared / attempted`. A refusal or a timeout is an attempt that compared nothing, so it never counts toward agreement. Each tally is written with both its counts and its derived totals, and a summary whose totals disagree with its counts is rejected when read back.

### Stock FuzzTLA matrix

`.github/workflows/fuzztla-matrix.yml` splits a stock FuzzTLA campaign into shards (`cargo xtask fuzz matrix-plan`). Shard `i` generates its entries from the base seed plus `i`, so a different shard count checks different specs. Each shard runs `cargo xtask fuzz matrix-shard`, which writes `shard-summary.json`, and `cargo xtask fuzz matrix-aggregate` merges the shards. Only a TLC-valid entry can be compared: TLC accepted the spec and gave a verdict, rather than crashing or rejecting the spec or cfg before the search (150/151). Each TLC-valid entry's class becomes one outcome: `agree` is `matched`; `disagree` and `fault` are `mismatched`; `refused` and `encoding_unconfirmed` are `refused`; `timeout` is `timed_out`; `tlc_inconclusive` is `no_reference`; `unchecked` is `skipped`. Each shard's `comparisons` must agree with its per-class TLC-valid counts, or the aggregator stops with an error.

The aggregate fails when any of these holds:

- a shard is missing, or a shard compared no TLC-valid entry, even if it checked every one (all refused, timed out or unchecked);
- any TLC-valid comparison mismatched, warpspec faulted anywhere, or warpspec disagreed with a TLC rejection in a way that matters for soundness;
- the campaign compared fewer than `--min-compared` entries (default 1) or under `--min-coverage` percent of those attempted (default 25).

`summary.json` and `summary.md` list each reason under `failures`.

## Generated campaigns (`fuzz diff`)

FuzzTLA draws from TLA+ at large, so most of what it generates is either something warpspec refuses or plain integers and sets. It rarely reaches the features warpspec added since, and it never runs warpspec's other search modes. `cargo xtask fuzz diff` covers both. It has its own generator (`xtask/src/fuzz/spec.rs`), and it compares TLC with warpspec in every mode a spec can run in. It needs no FuzzTLA, Maven or Apalache: only `java`, a `tla2tools.jar` and a release warpspec.

```sh
CARGO_TARGET_DIR=~/.cache/tla-gpu/target-fuzz cargo build --release -p warpspec

# 500 specs, 8 at a time; exits 1 when any check disagrees or a mandatory check
# compares too few specs
TLA2TOOLS_JAR=~/tools/tla2tools.jar cargo xtask fuzz diff --count 500 --seed 7 --jobs 8 --out /tmp/diff-7

# one spec of that campaign again, with its working directory kept
cargo xtask fuzz diff --seed 7 --only 123 --keep-work --out /tmp/diff-7-123

# compare Cranelift directly with TLC
cargo xtask fuzz diff --count 500 --checks jit --out /tmp/diff-backends

# 100 specs from one adversarial family
cargo xtask fuzz diff --template symmetry --count 100 --seed 7 --out /tmp/diff-sym
```

The TLC jar must match the pinned TLC revision. Differential checks and minimization always load the verified CommunityModules jar. Replay uses the same jars and requires a JDK with `javac` or the `jdk.compiler` module. Setup follows symlinks and rejects stale jars listed in the TLC manifest beside the target jar.

`--warpspec` defaults to `~/.cache/tla-gpu/target-fuzz/release/warpspec`, and `--tla2tools` (or `TLA2TOOLS_JAR`) to `tools/tla2tools.jar` or the main checkout's. The seed names the campaign, and spec `i` is generated from the seed and `i` alone, so `--only i` reproduces it on any machine.

### What it generates

Each spec has one to three variables, one to three actions (some under `\E p \in lo..hi`), up to two invariants, and the module's `TypeOK`. Its features:

- integers, booleans, records `[a : Int, b : BOOLEAN]`, and variant records `[tag : {"A"}, n : Int] \cup [tag : {"B"}, ok : BOOLEAN]`, whose fields are read only under their tag
- sequences, with `Append`, `Tail`, `Head`, `SubSeq`, `SelectSeq`, `\o`, `Len`, `DOMAIN` and guarded indexing
- functions `[1..n -> Int]`, with `EXCEPT` and function literals
- `CHOOSE`, `\A` and `\E` over ranges and domains, `LET`, `IF`
- definitions with a parameter, most of them `LOCAL`
- `+`, `-`, `*`, `\div` by a nonzero divisor of either sign, and `%` by a positive one, on negative values too
- nondeterministic `Init` (`x \in lo..hi`) and updates (`x' \in e..e+1`, `b' \in BOOLEAN`)
- a `Bounds` CONSTRAINT, sometimes a second CONSTRAINT and an ACTION_CONSTRAINT, and `CHECK_DEADLOCK TRUE` in a quarter of specs

The generator steers clear of evaluation errors, which the `lazy-function`, `infinite-compare` and `subseq` templates aim at instead. It avoids a zero divisor, an index outside a sequence or domain, a `CHOOSE` with no witness, and a field of the other variant. Every expression renders fully parenthesized, so TLA+ precedence never decides what a generated spec means. In most specs `TypeOK` widens each variable's range by 12 past `Bounds`. warpspec infers its encoding from `TypeOK`, and TLC checks invariants on a successor before the CONSTRAINT prunes it, so the wider `TypeOK` leaves room for the values an action computes past `Bounds`. In the rest `TypeOK` is tight and fails there itself.

### Adversarial templates

`--template` swaps the generator for one of the hand-shaped families (`xtask/src/fuzz/templates.rs`), each aimed at a bug class in AGENTS.md. They render straight to text, since they use syntax the typed generator never draws, and their mismatches shrink as text (see [Minimization](#minimization)).

| Template | What it draws |
|---|---|
| `override` | Two of every three cases exercise function updates with integer or string keys, including `@@`, `:>`, `EXCEPT`, key removal, swaps and comparisons with tuples and records. Every third case draws from the full family, including mixed keys, evaluation order, bag counts and nested and top-level `Bags` modules. |
| `module-overrides` | Scoped function values, Java callbacks that fall back to configured TLA+ helpers, and operator arguments to a parameterized instance. Replay checks the global value or definition selected by the config and follows scoped overrides on calls inside it. |
| `symmetry` | `SYMMETRY Permutations(Procs)` over two or three model values, with asymmetric invariants and either a nested queue with mixed values or a hand-off action with an optional CONSTRAINT. Half the specs list the model values out of their text order (`zb, ya`), so the orbit member TLC keeps depends on TLC's own order of them; those specs carry the `unordered_names` feature. The `dfid` check is skipped: TLC's `-dfid` takes successors in a random order, so which orbit member it keeps, and an asymmetric invariant's verdict, changes between TLC's own runs |
| `hostile-text` | variables, operators, parameters and record fields named after Rust, CUDA and MSL keywords or generated helpers (`fn`, `self`, `match`, `kernel`, `sp_build_9_9`), and strings and comments holding quotes, backslashes, comment and raw-string syntax, `\t` and `\n` escapes and non-ASCII text, all of which reach generated code through `crates/lir/src/rust_emit/` and the GPU emitters |
| `multiplicity` | Primeless `\E`, `\/`, `\A`, `IF` and `CASE` forks, nested and multi-path `EXCEPT`s, self-loops and duplicated primed branches. An operator argument evaluated as a value then guards two action paths, directly and through another operator. A short-circuited alternative must not add successors, print or raise an assertion. Assignment cases cover bare and nested `UNION`, named sets, intervals and operator calls |
| `runtime-set-tuple` | tuples of runtime sets of booleans or integers lengthened by `Append` and `\o`, shortened by `Tail` and updated by `EXCEPT`, so `Init`'s tuple fixes no length, checked against `Seq(SUBSET S)` and length, cardinality and image invariants |
| `set-quantifier` | tuple bounds over functions in filters, maps, function graphs, `CHOOSE` and quantifiers; packed and sparse sets whose first witness or counterexample can precede or follow an evaluation error. Within `ENABLED`, assigning a union to `s'` and then choosing from it tests whether the first operand gives a witness or raises an error in exact, compact and spill searches |
| `lazy-function` | `[t \in S \|-> body]` whose body fails, held in a tuple, a record, `DOMAIN` or an operator argument that TLC never forces, or applied only where it is safe, beside a record `.a` read and a late `IF` that do force it, in actions and invariants; after `EXCEPT` updates a function over `P \cup P`, walking its `DOMAIN` must still generate each key twice |
| `stored-function` | A variable holds `[s \in SUBSET {k} \|-> n]`. Invariants look up an entry, test its `DOMAIN` or apply `EXCEPT` at a model value, with and without a `CONSTRAINT`, an `ACTION_CONSTRAINT` or a `VIEW` that leaves the function out. One case in sixteen stores a lazy set in about 8,192 initial states, where TLC's queue writes its first page |
| `stored-guard` | An action applies a function that `Init` stores: a recursive one, one of a `LET` or operator argument, one with a pending `EXCEPT` at another key, alone or inside a tuple or record. Its body can hold in two ways or fail on one. A `VIEW`, a `SYMMETRY`, a comparison in `Init` or an invariant decides whether TLC has built the function by then. The variables take names that SANY's symbol table orders differently |
| `made-strings` | Strings built with `\o` during the search, from a constant or a state variable, put in a set and picked with `CHOOSE`. The answer depends on the order TLC first made each string. Checks that require a compiler skip this family. The default checks that run are `interp`, `threads-interp` and `cold-auto` |
| `infinite-compare` | runtime sets of integers or sequences compared with `Nat`, `Int` or `Seq(Nat)` by `=`, `#`, `\in` and `\notin` an enumerated set holding the infinite set first or last, which TLC fails on unless it decides first, sometimes under a guard, a `TypeOK` or in `Next` |
| `subseq` | `SubSeq(q, m, n)` with bounds drawn from the state (`0`, `Len(q) + 1`, `x`), which TLC's Sequences module fails on outside the sequence, in `Init`, actions and invariants |
| `temporal` | Temporal formulas with labels, nested operators, constant folds, fairness conditions and failing predicates. This family skips `dfid` and all continuation checks |
| `community` | Sequence folds over valid and invalid index domains and ALIAS traces with nested SVG elements. The differential runner checks verdicts and trace length; the ALIAS regression tests also compare the text. |
| `tlcget-key` | `TLCGet` of an argument that is no string or nonnegative integer, a constant (`TRUE`, `<<1>>`, `-1`, `{}`) or a value drawn from the state (`x = 1`, `{x}`, `[a \|-> x]`), read in an invariant on a kept or a pruned successor, a CONSTRAINT, an ACTION_CONSTRAINT or `Init`, which TLC's `TLCGetEval` fails on with its core error |
| `runtime-class-set` | empty-domain functions tested against record sets, tuple and record membership in newly built sets, and a filter over a state variable's set of pairs (`{p \in s : P}`), joined by `\cup`, `\cap` and `\` with built sets and products, under an `IF` that a cfg constant or the state decides, and assigned back to the variable. TLC builds the filter where the variable holds a built set and keeps it lazy where it holds an unbuilt one (an initial `{<<0, 0>>} \cup ({1} \X (0..1))` or a product), and merges a union or keeps its repeats the same way, so the predicate is pure, fails or prints, and the new set is enumerated, mapped or counted in the same step or left out of a `VIEW`. Other cases test cached filters over powersets and products, unions with an empty set on either side, and successful and failed membership tests through bindings and projections |
| `continued-deadlock` | A bounded counter violates an invariant before or at a deadlock. In some cases the only route to the deadlock leaves `x = 2`, which the invariant excludes. Both continuation checks must expand that state and find both failures |
| `mixed-failures` | A failing invariant and a deadlock compete with division by zero, integer overflow, an action property, or `_POSSIBLE` and `POSTCONDITION` |
| `community-io` | `JsonSerialize`, `CSVWrite`, `CSVWriteRecord`, `CBORSerialize`, `FromCBOR` with mixed sets, nested function domains and lookups at 31 and 32 keys, CSV keys with record fields in their original order, IOUtils text output, `IOExec` and `IOEnvExec` with values that fail to print |
| `statement-cache` | A definition writes a CSV row at startup. Repeated reads in `ASSUME`, `Init` and `Next` test memoization and write order |
| `simulation-order` | Ordered successors, seeded `RandomElement`, bounded walks, finite traces and a deadlock with a liveness property |
| `bitwise` | Signed `&`, `\|`, `^^`, `Not` and `shiftR` in constraints, invariants and actions, including masked shift distances and invalid arguments |
| `bag-queries` | `IsABag`, `BagCardinality`, `BagIn` and `CopiesIn` on valid bags, invalid counts, missing keys and non-functions. `BagToSet` returns the domain even with invalid counts, but a non-set function bound can fail even when the action discards the result |
| `query-overflow` | A Bitwise operand or bag total reaches the largest signed 32-bit integer or exceeds it by one |
| `init-order` | A late `Init` branch fails after earlier states, checks fail on pruned initial states, or `TLCEval` raises in `Init`, an invariant or `VIEW` |
| `pruned-action` | A `[][A]_x` property returns false, fails an `Assert` or divides by zero on a step that `CONSTRAINT` or `ACTION_CONSTRAINT` prunes. Constraints can also keep, discard or inspect a lazy intersection, difference or product |
| `filter-fault` | Nested filters over listed pairs or lazy products, forced by membership, set operations, `SelectSeq` or `SortSeq`. A predicate can fail on a member other than the one queried |
| `model-or-set` | A value that is a model value in some states and a set in others, under `\cup`, `\cap`, `\` and `UNION`. An invariant, a guard or an update tests the result by `=`, `#`, `\in` or `\subseteq` |
| `value-source` | An error checking the first of several initial states, raised by applying, updating, comparing or testing a tuple at a model value or against a string. `Init` builds the tuple, reads it from a constant or gets it from a module, which decides how many initial states TLC counts. One case in four holds a state TLC cannot sort, fingerprint or print, such as a set of a number and a string, a recursive function with a failing entry or a function over `Nat`, or compares a constant set TLC cannot list |

For `community-io` and `statement-cache`, each run starts with a separate copy of the spec and cfg. The comparison includes the names and bytes of the files the templates write.

`--template random`, the default, is the typed generator above. Each template's spec `i` comes from the seed and `i` alone, like the random generator's.

### The checks

Each check uses pinned TLC (`faafd17`) as its reference. Checks that need the same TLC search share its result. Worker and storage checks do not use another WarpSpec run as the reference.

Native checks pass `--tlc-ints` for TLC's signed 32-bit arithmetic, including cold automatic selection. The compatibility CLI already uses TLC integers. The separate `default-ints` check runs the interpreter without `--tlc-ints`, using checked signed 64-bit arithmetic. If TLC reports an out-of-range literal or arithmetic overflow, this check records `no_reference` instead of comparing the wider result with the 32-bit error. The other checks still compare that error. Random campaigns include both integer modes. Use `--checks interp,default-ints` to compare them on any template.

| Check | Reference | warpspec | Compared |
|---|---|---|---|
| `bfs` | TLC, `-workers 1` | `--cpu --threads 1 --cpu-backend rustc` | verdict; on a pass, distinct and generated states and depth; on a violation, the state sequence and the invariant |
| `threads`, `threads-jit`, `threads-interp` | TLC, `-workers 1` | `--threads 4` with `--cpu-backend rustc`, `jit` or `interp` | same as `bfs` |
| `compact` | TLC, `-workers 1` | `--compact 2^14` | same as `bfs` |
| `spill` | TLC, `-workers 1` | `--compact 64 --spill DIR --spill-ram 0`: every state past 64 buckets goes to files | same as `bfs` |
| `continue` | TLC `-continue -deadlock` | `--continue --no-deadlock` | the counts, and every violated invariant with its shortest trace |
| `dfid` | TLC `-dfid D`, D from 2 to 5 | `--dfid D` | verdict; on a pass, distinct and generated states; on a violation, shortest trace and invariant, with replay for ties |
| `jit`, `interp` | TLC | `--cpu-backend jit` or `--cpu-backend interp` | same as `bfs` |
| `default-ints` | TLC within its integer range | `--cpu-backend interp --threads 1` with default integers | same as `bfs` |
| `cold-auto` | TLC | default backend with one thread, tier 0 enabled and an empty cache | same as `bfs` |
| `continue-deadlock` | TLC `-continue` | `check --continue` | verdict, counts, depth, deadlock trace and the invariants reported before the deadlock |
| `continue-tlc` | TLC `-continue` | `tlc -continue` | TLC's final verdict, counts and shortest traces |
| `simulate`, `generate` | TLC `-simulate` or `-generate` | `warpspec tlc` with the same options | verdict, generated count and ordered counterexample states |

TLC's `-dfid` can omit the final state of an invariant violation. The comparison accepts one missing successor only when the printed states are an exact prefix of WarpSpec's trace, replay succeeds and breadth-first TLC reports the same invariant with the complete, identical trace.

When a continued search stops on an evaluation error, the native comparison checks the fatal trace and the invariants reported before the error, even when that list is empty. TLC can print additional violations while replaying the error. The `continue-tlc` check also compares those diagnostics.

Deterministic breadth-first checks compare every variable in every state, from the initial state to the failure. TLC also replays native invariant and deadlock traces. For a liveness failure, TLC checks the reported stem, cycle, closing step, fairness and property violation. Different fair cycles can prove the same violation. If replay cannot run, the comparison still reports any difference in verdicts, states or counts. Otherwise it counts as unanswered.

Replay runs TLC on the original module and config. TLC resolves overrides, substitutions and property clauses. The driver reads events rather than the text of diagnostics. An exact search witness is sufficient. For a different path, TLC must generate each reported step, check the reported failure in order and, for a lasso, check the loop and fairness. A different failure in the search does not confirm the reported one. A tied invariant needs independent evidence from a continued search at the same depth.

Replay cannot reconstruct search history, random draws or external effects on an alternative path. If a search times out, a path alone cannot confirm a violation under `VIEW` or `SYMMETRY`. See [Validating counterexamples with TLC](architecture.md#validating-counterexamples-with-tlc).

Completed breadth-first searches, including liveness checks and searches with a failed postcondition, require generated and distinct state counts and depth. A missing count is a mismatch. TLC gives no depth for depth-first search.

TLC selects initial states and successors at random in depth-first search, even with a fixed seed. A different finite failure path is acceptable only if the verdict kind and trace length match and TLC successfully replays the WarpSpec trace. For an action property, TLC must report the same failing clause and the exact sequence of states, including the final step. If the invariant name differs, TLC `-continue` must find that invariant at the same shortest depth.

Expanding different parents at the same depth can produce different verdicts in one DFID iteration. A deadlock trace ends at the parent. An invariant or action failure includes the failing successor. If the verdict alone differs, the check requires a successful replay and distinct paths to the parents before sampling TLC again.

For these competing verdicts and for different evaluation error codes on divergent paths, the check runs TLC up to 12 more times without the cache. It compares the first run with the same state sequence as WarpSpec. A missing trace, a shorter prefix, or different codes on the same path leave the mismatch in place. If every run takes a different path, the check counts as unanswered.

When the checker cannot determine which error TLC encounters first, it stops with exit 1 and sets `error.reason` to `unsettled` in the JSON report. This stop and a refused postcondition count as refusals. Neither counts as agreement.

Each walk uses one worker, one trace, depth 6 and seed 7. The campaign seed varies the spec. A walk that cannot reproduce TLC's random draws counts as a refusal. A model that needs an unsupported operation counts as unsupported.

Use `--checks` to select checks. Selecting `threads` also selects `threads-jit` and `threads-interp`. A match requires the requested backend, search mode and `threads: 4` in the JSON report. The report measures how many workers took work in the same batch (`workers_ran`, the peak) and how many batches they shared (`parallel_batches`). A serial run reports 1 and 0. An initial failure before the pool starts can omit both. Missing one field, reporting more workers than configured or giving inconsistent counts is a fault.

When a campaign includes a designated wide search, each mandatory worker check must have at least one match with `workers_ran >= 2` and `parallel_batches > 0`. A helper can miss a short batch. No individual case has to share work, and a campaign with only narrow cases has no such requirement.

If the interpreter selects a serial search and reports `threads: 1`, the answer still goes through the TLC comparison. A wrong answer fails. A correct answer does not count as a match for the four-worker configuration.

The four backend checks are `bfs,jit,interp,cold-auto`. Each family has these defaults, subject to template skips:

| Family | Default checks |
|---|---|
| `simulation-order` | `simulate,generate` |
| `query-overflow` | Only `continue-tlc`, so arithmetic uses TLC's signed 32-bit range |
| `community-io`, `statement-cache` | Four backend checks |
| `mixed-failures` | Four backend checks plus `continue-tlc` |
| `continued-deadlock` | Four backend checks plus `continue-deadlock,continue-tlc` |
| `init-order` | Four backend checks plus `threads` |
| `pruned-action` | Four backend checks plus `threads,compact,spill` |
| `stored-function` | Four backend checks plus `compact,spill,continue,continue-tlc,simulate,dfid` |
| `stored-guard`, `value-source` | Four backend checks plus `threads-interp` |
| `random` | Four backend checks plus `default-ints,threads,compact,spill,continue,dfid` |
| All others, including `bitwise`, `bag-queries`, `filter-fault` and `model-or-set` | Four backend checks plus `threads,compact,spill,continue,dfid` |

A report that names a different backend from the one requested is a fault. The cache counts come from the JSON report's `cache.hit`. The `warpspec tlc` commands use a private cache and one worker. Their text output omits the backend and cache status, so both are `unreported`. A miss can occur in an existing directory when a different backend compiles the model. Only new model directories under `<cache>/v1/models/` are removed after the spec. Ctrl-C (SIGINT, SIGTERM or SIGHUP) stops the TLC and warpspec processes running at the time along with the campaign. Each process group gets SIGTERM first, so warpspec can stop the compilers it started, and SIGKILL 500 ms later. A run past its time limit is stopped the same way.

Each check of each spec ends in one [terminal outcome](#comparison-accounting):

| Result | Outcome | Meaning |
|---|---|---|
| `agree` | `matched` | Everything compared matched |
| `mismatch` | `mismatched` | A candidate bug. Every warpspec fault (a crash, a build failure, a report its exit status contradicts) is a mismatch. So is a stop on an initial value outside the encoding warpspec inferred where TLC gave a verdict, because Init produced that value and the inference is wrong |
| unanswered | `refused`, `unsupported`, `timed_out` or `no_reference` | A side had no answer: a refusal or encoding stop on a successor (`refused`), a model the backend cannot lower (`unsupported`); a timeout (`timed_out`); a spec TLC rejects, or a TLC exit 255 the JVM itself raised, such as a `java.lang.` failure (`no_reference`). A standard module's error, also exit 255, compares as an evaluation error. Each check runs independently |
| skipped | `skipped` | The template skips the check before running it |

A spec's class in `specs.tsv` and `totals` is `mismatch` when any check mismatched. Otherwise it is `agree` only when every check that ran matched, and `partial` when some matched and others compared nothing. A spec where `bfs` agreed and `continue` timed out is `partial`, not `agree`.

Every selected check that the template does not skip is mandatory unless `--optional-checks` names it. The campaign fails when any check mismatched or any mandatory check falls short of the threshold:

- it compared no spec, whatever it attempted, so 40 `bfs` matches beside 40 `continue` timeouts fail;
- it compared fewer than `--min-compared` specs (default 1);
- it compared under `--min-coverage` percent of the specs it attempted. The default is 50% with the exceptions below.
- on a mix of wide and original cases, it compared only wide cases. This rule applies even with an explicit percentage. It excludes `threads-interp`, because all original cases can require serial evaluation.

These defaults account for models a backend cannot check. An explicit `--min-coverage` overrides them. Every mismatch still fails the campaign. Release records independently require at least 25 comparisons and 25% coverage for each mandatory check.

| Template | Check | Minimum coverage |
|---|---|---|
| `lazy-function`, `stored-guard` | All checks requiring JIT or rustc | 15% |
| `module-overrides` | All checks requiring JIT or rustc | 20% |
| `runtime-class-set`, `mixed-failures` | All checks requiring JIT or rustc | 25% |
| `mixed-failures` | `continue-tlc` | 25% |
| `subseq` | `dfid` | 35% |
| `set-quantifier` | `dfid` | 15% |
| `infinite-compare` | `interp` | 20% |
| `tlcget-key` | `continue` | 35% |

For `threads-interp` on `temporal` and `tlcget-key`, liveness graphs and stateful registers can require serial evaluation. By default the check requires comparisons with the four-worker configuration on at least half the eligible inputs, rounded up, and at least `--min-compared`. An answer with `threads: 1` or an evaluation error before search is ineligible only if it agrees with TLC. It remains `unsupported/no_workers` in the totals. The summary expresses this requirement as a minimum count. An explicit `--min-coverage` applies to all attempts.

Wide cases use five levels. Each of the first four levels has 3,072 to 3,200 states and 16 choices per state, so helpers can share later batches even if one worker finishes the first batch alone. Every eighth case starting at index 3 in `init-order`, `multiplicity` and `bag-queries` uses overlapping initial choices, action guards or malformed bag counts, respectively.

Every fourth `temporal` case checks a state or action property without a liveness graph. Only the fifth level can violate the property. This gives each 25-case campaign six wide searches.

Every fourth `tlcget-key` case, starting at index 0, sends multiple parents to the same successors and varies the number of distinct states at the fifth level. A postcondition checks `TLCGet("level")` and the initial and distinct counts in `TLCGet("stats")` without a shared register. The other cases cycle through groups of invalid keys, registers and startup effects. All templates select cases by seed and index before any check runs. A rerun with `--only` generates the same model.

Compiled `continue` compared 93 of 500 original `tlcget-key` cases sampled before grouping. Properties and runtime effects required the interpreter in 341 of those 500 cases. With a quarter of the cases wide, the 35% minimum requires at least two original comparisons in a 25-case run and 20 in a 200-case run, even if every wide case matches.

The same threshold applies to a `--only` rerun, so a rerun of one refused spec exits 1. Pass `--optional-checks` to report a check without enforcing its threshold. A campaign with zero comparisons still fails.

`summary.json` reports, for each check under `per_check`:

- `mode`: the reference, the search, the storage, the requested CPU backend, the integer policy and the requested thread count;
- `outcomes`: `attempted`, `compared`, `matched`, `mismatched`, `refused`, `unsupported`, `timed_out`, `no_reference` and `skipped`;
- `reasons`: why each uncompared check went uncompared;
- `actual_backend`: the backend each warpspec run reported (`unreported` for a run that stopped first, `not_run` for a check with no run of its own);
- `cache`: whether each run `built` its model, `reused` one already in the cache, or omitted `cache.hit` (`unreported`);
- `threshold` for that check, `mandatory`, and `shortfall` when a mandatory check fell short.

`comparisons` sums every check, and `passed` and `failures` give the verdict. The top-level `workers` map gives `measured_runs`, `parallel_runs`, `max_workers_ran` and total `parallel_batches` for matches on each worker check. The peak is null if no match reported measurements. The `execution` column in `specs.tsv` includes both measurements for each run.

When TLC and warpspec name different invariants violated at the same depth, the name stands if TLC's `-continue` run finds warpspec's invariant violated at that depth too, as [architecture.md](architecture.md#errors-and-refusals) allows. For an empty search, TLC depth 1 matches warpspec depth 0. Both reports must give a depth.

### Minimization

Every mismatch is shrunk before it is written out (`xtask/src/fuzz/minimize.rs`). The predicate is that the same check still fails on the same field, between the same kinds of verdict for a verdict mismatch. Each round tries the spec's one-step shrinks, largest reduction first, and keeps the first that still fails:

- drop an action, an invariant, `TypeOK`, `Bounds`, a CONSTRAINT or an ACTION_CONSTRAINT
- drop a variable nothing else reads, or a definition nothing calls
- drop a guard; make an update `UNCHANGED`; drop an action parameter, or narrow its range
- turn `CHECK_DEADLOCK` off
- narrow a variable's range by one at either end, or lower a sequence's cap
- replace a nondeterministic `Init` with one value
- replace any subexpression with the plainest value of its type, or with a subexpression of its own of the same type that reads no name it would leave unbound
- halve an integer literal

A template's spec has no syntax tree, so it shrinks as `fuzz minimize` shrinks text (below), and a candidate counts only while TLC still parses it: dropping a line can leave the cfg naming a definition that is gone, which every warpspec run stops on as a fault.

It stops when no shrink keeps the failure, or after `--minimize-budget` predicate runs (150 by default), each under `--minimize-timeout` (30 s), since a shrink that drops a bound can leave a search with no end.

A reproducer is published only after a replay under the full time limit still shows its signature. When the minimized spec does not, the original is replayed and published in its place. When neither does, the case goes to `<out>/unreproduced/` instead.

Each reproducer goes to `<out>/mismatches/<seed>-<index>-<check>-<field>/`. It holds the published `Fuzz.tla` and `Fuzz.cfg` (the minimized spec unless `published` says otherwise), the generated spec under `original/`, and `repro.json`. That file records the mismatch, its signature, every run's outcome and counts for the original and the minimized spec, the minimizer's tests and steps, and the commands that reproduce it. The campaign writes `summary.json` (the verdict and its failures, totals by class, each check's mode, outcomes and coverage, how many specs used each feature, the commonest reasons `bfs` went unanswered, and every mismatch) and `specs.tsv` (one row per spec).

`cargo xtask fuzz minimize MODULE.tla [CFG] --check bfs --out DIR` does the same for any module and cfg, such as a FuzzTLA candidate from `fuzz extract`. Lacking a syntax tree, it shrinks the text: it drops runs of module lines (from half the body down to one line) and cfg lines, and halves integer literals. The other `.tla` modules beside the module go along into every candidate and into the output, so a module that EXTENDS or INSTANCEs one still parses. It builds warpspec's models in a private directory under `--out` and deletes it when done, so it never touches `--cache-dir`'s models. Like the campaign, it replays the minimized spec and then the original, and writes `repro.json` with `published: unreproduced` to `<out>/unreproduced/` and exits 1 when neither still fails.

### Nightly

`.github/workflows/nightly-soundness.yml` calls `.github/workflows/fuzztla-nightly.yml` nightly on master. You can also run the fuzz workflow on `workflow_dispatch` with the spec count, seed, parallelism and minimizer budget as inputs. It never runs on pull requests. It does the following:

1. Builds TLC from source at a fixed tlaplus commit (`TLAPLUS_REV`, rev `faafd17`, the TLC of the first campaign), with an Apache Ant checked against its SHA-512. The v1.8.0 release jar is a rolling pre-release whose bytes change under the same URL, and a fetch by full commit SHA is checked by git.
2. Builds release binaries of warpspec and xtask, and xtask's TLC-backed tests. Every later job uses this one build.
3. Runs the TLC-backed tests (`xtask/tests/fuzz_diff.rs`).
4. Runs a random campaign of 300 specs with every check, seeded from the run ID unless a seed is given. `cargo xtask fuzz diff-plan` splits it into four index ranges that run in parallel with `--first` and `--count`. A spec depends only on the seed and its index, so the ranges check the same specs as one run would.
5. Combines the ranges' `specs.tsv` files with `cargo xtask fuzz diff-cases`, which fails unless every index from 0 to 299 ran exactly once with the campaign's seed.
6. Runs a campaign of 25 specs for each adversarial template.
7. Uploads each campaign job's `summary.json`, `specs.tsv`, reproducers and any unreproduced cases, and the combined `specs.tsv`, as artifacts kept for 30 days.

A campaign job fails when any check finds a mismatch or a mandatory check falls short of its coverage threshold. Each random range must meet the thresholds itself, which is stricter than meeting them over the whole campaign.

## Results

The results of each campaign are in `results/fuzz/<corpus>/`.

### `fuzz diff` campaigns

| Campaign | Specs | Agree | Mismatch | Deviation | Refused | Encoding | Timeout | Bugs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [diff-2026-12-03](../results/fuzz/diff-2026-12-03/README.md) | 1,000 | 754 | 89 | 29 | 80 | 45 | 3 | 4 |

The 89 mismatches come from four warpspec bugs, each with a minimized reproducer. Three are fixed, with regression fixtures in `specs/regress/`:

- 32 from an encoding inferred from an invariant that leaves out a value Init assigns, fixed (`InitPastBound`)
- 5 from `\div` by a negative divisor giving the Euclidean quotient where TLC floors (soundness), fixed (`FloorDiv`)
- 1 from `(-c) + (IF ...)` evaluated as `-(c + IF ...)` (soundness), fixed (`NegLiteral`)

The other 51 come from `--continue` checking only the first failing invariant of an initial state, since fixed for initial states the CONSTRAINT keeps and those it prunes ([Continuing past violations](architecture.md#continuing-past-violations)).

`threads`, `compact` and the Cranelift JIT agreed with warpspec's `bfs` on every spec both answered.

### FuzzTLA campaigns

| Campaign | Checked | Agree | Refused | Encoding unconfirmed | Candidates | Confirmed bugs | Fault | Timeout |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [cpu-2026-12-02-v2](../results/fuzz/cpu-2026-12-02-v2/README.md) | 4,000 | 1,777 | 1,849 | 37 | 326 | 113 | 0 | 0 |
| cpu-2026-12-02 (superseded, archive removed) | 4,000 | 1,811 | 1,903 | (in agree) | 88 | 48 | 0 | 3 |

The second campaign reran the first one's seed with the current adapter and report. Its 326 candidates break down as follows:

- 113 confirmed bugs;
- 197 that agree once TLC's rejected FALSE invariant or property is removed;
- 2 where both answers are real (evaluation order);
- 11 with no answer on recheck;
- 3 with no TLC verdict (an integer overflow).

The 1,777 agreements rest on the same distinct-state count (606), the same failure class (132), or, for 1,039 counterexamples, the verdict alone, since FuzzTLA keeps no counterexample code. Of the 1,788 entries where both checkers gave a verdict, 99.4% agree. That base leaves out the encoding stops; counting them as answers too gives 1,911 entries, of which 93.0% agree and 5.0% are confirmed bugs.

The 113 bugs fall into six families, each with a minimal regress candidate in `results/fuzz/cpu-2026-12-02-v2/regress-candidates/`. The largest was an integer range tightened from an invariant bound that excluded the violating state (71 entries; in 53 of them that state was the initial one, which the first campaign filed as a refusal). That family has since been fixed: 64 of the 71 entries now report the violation TLC reports, and the other 7 are refusals. The empty-`CHOOSE` and empty-`\E`-domain soundness families are also fixed on their regress candidates, and an evaluation error inside `ENABLED` now fails in the same class as TLC (evaluation error, exit 76 against TLC's 75; see the campaign README).

Three of the families are soundness bugs, where warpspec reports a pass or a violation that TLC does not:

- a `CHOOSE` with no witness;
- an evaluation error inside an empty `\E` domain;
- an evaluation error inside `ENABLED`.
