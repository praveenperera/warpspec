# Changelog

## [Unreleased]

- A filter that TLC keeps lazy, such as `{p \in s : 6 \div (p[1] - 1) > 0}` over an unbuilt set, or a filter whose base set representation is not known to be listed (such as an `IF` or `CASE` expression), no longer raises its predicate's error, or runs its prints, where the filter is written. TLC runs a lazy filter's predicate only where it later lists or tests the set: in the same step, when the state is fingerprinted, or never under a `VIEW` that leaves the variable out or a later conjunct that disables the step. The exit depends on who lists it (75 through a union, intersection, difference, `Cardinality` or `=`, 255 when the step lists the filter itself). The compiled checks now stop without an answer on such an error, where they used to exit 255 when TLC exits 75 or passes, and refuse a lazy filter whose predicate prints. A `v' \in` walk that tests a member of such a filter raises 75 as TLC does ("Cannot decide if element ... is in the set"), and membership in a filter over a listed base that the generator cannot build (such as `Permutations(1..9)`) now refuses instead of testing only the single queried element.
- Tier 0 and the frontend now handle five previously refused TLA+ patterns to match TLC: cyclic `SPECIFICATION` `[][Next]_vars` subscripts exit 255 (`SYSTEM_STACK_OVERFLOW`, code 1005) at the box conjunct's position; recursive function definitions (`f[x \in S] == ...`) and lazy function targets (`EvalControl.KeepLazy`) evaluate only requested entries and lazy domains without eagerly building every entry; `NEXT` formulas containing temporal operators match TLC's runtime evaluation (`EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` only when evaluated); prefix calls to built-in operator symbols such as `\in(1, {1})` and `\cup({1}, {2})` lower to their built-in operators across all backends; and `LET`-scoped `INSTANCE` declarations expand in lexical scope to capture surrounding `LET` bindings while refusing effectful `WITH` substitutions where per-definition `SubstInNode` caching diverges.
- `--dfid` exits as TLC's depth-first search does after an invariant fails to evaluate on a successor. TLC replays the step at the start of the next depth with its stop cleared, so the replay's first failed check sets the exit: 255 when a later action raises an error computing a successor (such as a lazy function forced there), 12 when a sibling successor violates an invariant, 76 when the replay finds nothing or the depth was the last. warpspec exited 76 in every case. Where the model cannot tell which failure TLC meets first, such as two slots of one TLC action, the check stops with an error instead. A CONSTRAINT error on a later successor of the failing action no longer comes first, as TLC checks each successor before it evaluates the CONSTRAINT on the next.
- The generator names Next's actions as TLC splits Next (`Tool.getActions`): only through `\/`, `\E`, LET, a label, a call and an INSTANCE without substitutions. A call splits only where SANY levels every argument constant, as the module declares it, and TLC can evaluate it with no state; an `\E` splits only over a domain TLC can compute with no state. So `Step(IF TRUE THEN 0 ELSE x)`, a conjunction list of one, `<<A>>_v`, an action-valued function and a definition copied by an INSTANCE with substitutions are each one action, and their traces and coverage name the action as TLC does. Under `--dfid` an error computing a later successor of such an action now comes before a failed check of an earlier one; where warpspec cannot tell whether TLC splits, such as a call whose argument the cfg replaces with one that reads a variable, it stops with an error instead.
- The fuzz harness files a `warpspec tlc` generation stop, and the stops where warpspec cannot tell what TLC's replay or depth-first search meets, as refusals rather than faults: `warpspec tlc` prints a fixed hint under every generation stop. It counts a failure on the same TLC integer limit ("TLC can't handle a number this big.") on both sides as agreement.
- A `--cpu-backend rustc` build cut short (Ctrl-C, a timeout, a killed check) no longer leaves its build directory refused as contaminated. rustc's codegen objects (`*.rcgu.o`), the files LLVM and the linker write in place of an artifact (`*.temp-stream-*`, `*.temp-archive-*.a`, lld's `*.tmpXXXXXXX`, mold's `.<artifact>.<pid>`) and rustc's metadata, linker and archive scratch directories count as the build's own, so the next check builds over them and `cache status`, `cache prune` and `cache clean` manage the directory as before. A foreign file or a symlink anywhere in it still makes it refused and kept.
- Packed the plain CPU search's frontier (`crates/store/src/packed.rs`) and the spill tier's frontier chunks (in memory and on disk) as XOR-delta blocks of up to 1,024 states, cutting frontier memory and spill traffic by roughly an order of magnitude on large models.
- Kept the spill tier's runs and frontier chunks in whatever host memory `--auto-ram` leaves beside its tables and working buffers, and exposed `warpspec check --auto-ram BYTES`.
- Kept a full 2^32-slot auto-sized fingerprint table's keys in memory inside a growable compact hot tier (~6 bytes/state, releasing vacated Linux pages via `madvise`) whenever the budget leaves room, instead of spilling straight to sorted runs on disk.
- `warpspec check --gpu-report` says whether this build's GPU backend can check a spec without checking it, listing every reason it cannot with its place in the spec and how to make the spec GPU-eligible, and whether this machine has a usable GPU. It works on machines without a GPU, never performs the spec's prints, writes or processes, and `--json` prints one object described by `docs/schema/gpu-report-v1.json`. A spec the GPU cannot check for several reasons now lists them all, in `--gpu-report` and in a check's `gpu_ineligible`, instead of only the first.
- A cold check finds a large Init's states on several threads, so a spec whose Init lists most of its states (such as a check of an inductive invariant) reaches its verdict sooner, with the same verdict, counts and trace as before. The generator orders and types initial states without copying them, which cuts the cold start of models with many initial states.
- The GitHub Action takes `spec`, `config` and `check-args` inputs to check one spec without writing `args`, and keeps its install in the runner's tool cache, so a later use in the same job, or a later job on a self-hosted runner, downloads nothing.
- `warpspec check --fp128` keys the visited set on 128-bit fingerprints: each generated model gains `fingerprint_hi`, a second hash of the words its 64-bit `fingerprint` hashes with an unrelated seed and mixer, and every set that tells states apart in the run (the table, the counterexample search, the liveness graph, `--continue`, `--dfid`, checkpoints) keys on the pair. CPU only on the plain table; `--gpu`, `--compact`, `--simulate` and `--generate` refuse it. Model libraries use model ABI version 17, which appends `fingerprint_hi`; versions 1 to 16 still load and run without `--fp128`.
- A model whose state packs into one word of at most 28 bits, with no VIEW or SYMMETRY, keeps its visited set as a bitmap of one bit per possible state on the CPU, CUDA and Metal when the table would size itself: no hashing, probing or growth, and the same verdict, counts and trace. `--slots`, `--compact`, `--spill`, `--fp128`, checkpoints, `--continue`, coverage and state dumps, and liveness keep the table, and `--no-dense-bitmap` turns it off.
- The CPU and GPU generators now compile a union, intersection or difference of a filter over a state variable with a built set, such as `{x \in seen : x > now} \cup {now}`, alone or in an `IF` arm chosen by a constant, a named constant or a state variable ([#240](https://github.com/praveenperera/warpspec/issues/240)). They match TLC's verdict, counts and trace. A later step that enumerates such a set, or a filter that prints, raises an error or runs a TLC runtime operator, is refused, since TLC builds that filter eagerly or lazily depending on the run. Such a filter over a lazy union of built sets is refused too, where warpspec used to evaluate it eagerly and could print or fail where TLC does not. So is one whose predicate repeats a TLC operator the step already ran, such as a second `PrintT`. A union, intersection or difference built while the model runs, whose possible members pass `-maxSetSize`, is refused by the compiled checks, where they used to pass a step on which TLC stops with "too many elements". An `IF` or `CASE` on a constant keeps the order TLC stores its chosen arm in.
- A CPU search under the memory budget now checks it when a level ends too. The level's last states could queue enough successors to pass the budget after the last check, so a run finished over it, or a register-writing model passed where it should stop, and one worker and several could disagree.
- A cold check of Bitwise's `&`, `|` or `^^` with an operand that is not an integer exits as TLC does: 255, from the `>=` comparison their TLA+ definitions make first, rather than 75 as if a Java override had failed to cast it.
- `--compact` on several workers no longer prints from a state's later actions after it fails, where TLC prints nothing: after an error computing a successor, a deadlock, a pruned successor's failed check, or a new successor that violates an invariant. A search under the memory budget that checks its waiting successors as a level ends stops printing at the first that fails.
- `--spill` refuses a model that prints in Next, a CONSTRAINT or an invariant, and a search under the memory budget stops at it rather than spilling one. The spill tier ran a span of states again when it overflowed its level table, printing its lines twice or dropping the line at a failure, and could not stop the prints where TLC stops. A model whose only prints are Init's still spills.

- The compiled checks read the full length of a sequence an `Append` or `\o` stages past its capacity, instead of the length field that wraps there, so a check such as `1 \div (Len(s') - 16)` beside `CONSTRAINT Len(s) <= 15` is no longer folded away: they stop with TLC's division error where they used to pass. An error check whose condition reads the elements of such a sequence stops the run on the encoding first, and so does a length read from a value built from it, or a membership, comparison or `Range` that the capacity alone would decide, such as `a \in [1..16 -> 0..15]`.
- An operator argument read in an expression, and a LET definition, is cached for that one call or LET, as TLC's `LazyValue` is, so a second call reading `TLCGet` after a `TLCSet` sees the new value. The compiled checks reused the first call's read and could report a violation TLC does not find. One that reads a register or has an effect, read first inside a branch the run decides (in one arm or in both) and again where that branch may have run, is refused by the compiled checks, which cannot carry the first value across the branch.
- A union that holds guarded runtime members, such as a built set of records beside a record with a sequence field, counts those members against `-maxSetSize` and is refused past it, where it used to pass a step on which TLC stops with "too many elements". A union of interned sets counts its members as the model runs: past the bound it raises TLC's error where TLC surely lists it and stops where it may not. Any other runtime set TLC lists whose size the generator cannot bound is refused.
- A quantifier's domains past an empty one are still checked, as TLC asks each for its members before binding any name: `\A i \in {}, j \in Nat : TRUE` stops with TLC's "non-enumerable quantifier bound" error (exit 75), where the compiled checks passed it. A domain TLC cannot sort, such as `{1, "a"}`, stops with TLC's error there too, and a domain built at run time with a part TLC may not enumerate, such as `{x} \X Nat`, is refused by the compiled checks.
- The generator no longer slows down or runs out of memory staging large models. It found which values a guard or check reads by walking every staged statement again for each value it tested, so `AllocatorRefinement` took 24 s to generate, and the liveness step of `MCWriteThroughCache` repeated the checks of each reused definition at every level it was used, which grew past 45 GB. The generator now indexes its statements and walks a guard's reads once. In a liveness step, which keeps TLC's left-to-right error order, a check raised again into a run of checks of the same kind is merged with its first copy, and a reused definition's run of errors of one kind is folded into one check where the run stood. Checks of another kind never move past them. `AllocatorRefinement` generates in under 3 s and `MCWriteThroughCache` in under 1 s, its generated Rust down from 10 MB to 2.7 MB, with the same verdicts and counts. The LIR lowering also looks names up in a map instead of scanning every binding in scope, which cuts the JIT's build of large models.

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
- Model libraries loaded with the runner's `gen-cpu-bfs --lib PATH` use model ABI version 15. Versions 1 to 14 still load, with the limits listed in `docs/architecture.md`.

### Backends and performance

- Tier 0 answers cold checks of small models, even where a GPU could run them, checks specs the generator refuses or whose encoding overflows past every widening, and races beside slow generation on cold default checks so models with huge constant sets finish without blocking on codegen. It checks temporal `PROPERTIES` and `WF_`/`SF_` fairness, including `SYMMETRY`, `VIEW`, `VIEW` with `CONSTRAINT`/`ACTION_CONSTRAINT` and `ENABLED` through `INSTANCE` substitutions, and computes the CommunityModules operators TLC implements in Java: IOUtils, CSV, Json, CBOR, SVG, `DyadicRationals!Reduce`, `ConnectedComponents` and `LongestCommonPrefix`. Module-scoped `LOCAL` definitions and parameterized constant-module `INSTANCE`s stay separate, and cfg replacements of standard operators and module-scoped values work. Where tier 0 cannot match TLC, it hands the spec to the compiled pipeline instead of answering. `--compact` and `--spill` skip tier 0. See [docs/cli.md](docs/cli.md#tier-0-and-the-cpu-backends).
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
- `--tlc-ints` uses TLC's 32-bit integers and reports overflow as TLC does. `--unsafe-symmetry-liveness` checks liveness over the symmetry-reduced graph, as TLC does. `--simulate` checks the cfg's `PROPERTIES` on each behavior, and `--replay N` walks only behavior `N` of a seeded run.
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
