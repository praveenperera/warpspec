WORKING

# One rule for comparing any two values

## Setup

- Clone, fetch and push work.
- Toolchain: rustc 1.100.1 stable, new enough for the workspace.
- TLC: `tools/tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Java 21 and ant 1.10.15, as the nightly workflow does; `tools/CommunityModules-deps.jar` is the pinned 202612012002 jar (SHA-256 checked).
- WarpSpec v0.4.0: the release binary runs and prints `warpspec 0.4.0`.
- Free disk at the start: 60 GB; now 56 GB.
- `cargo check --locked -p warpspec --tests`: 59.5 s once its downloads were done. Debug build of the binary: 51.7 s.

## Status

The design is in `DESIGN.md` beside this file. The rule is written in `crates/value/src/canon/order.rs`, pushed on `cloud/jit-comparisons` in small commits.

Rows that match TLC's exit, generated, distinct, depth, trace and printed lines, of 92 (the 91 of the brief with the configurations of `MapClash` counted apart):

| Engine | before | now |
|---|---|---|
| forced `jit`, also with `--compact` and `--spill` | 0 | 88 |
| default with `--compact`, `--spill` or `--checkpoint` | | 88 |
| `interp`, default, `--slots` | | 92 |

`SubMembers` is answered (0, 2/1).

## Rows still stopping on `jit`

| Row | TLC | v0.4.0 forced `jit` | Why |
|---|---|---|---|
| `OutputA`, `OutputB` | 75 1/1 | 0 2/1 (wrong) | compiled prints, which another branch owns |
| `SubOrder` | 0 2/1 | 75 (wrong) | the order decides, see below |
| `FilterOrder` | 0 2/1 | stopped | the order decides, see below |

None of the four was answered correctly by v0.4.0's forced `jit`.

## `EWD998Chan`

- v0.4.0's forced `jit` gets past compiling. A model of the same shape (N = 2, counters and channels bounded) gives 2206 generated, 540 distinct, depth 13 there and in TLC.
- It stopped for two reasons, both fixed: a second update in one `EXCEPT` of a record whose fields are known only at run time, and `SelectSeq` over a sequence with no known bound, which got a register with no room.
- Now forced `jit` and the default give 2206/540. With N = 3 forced `jit` gives TLC's 155390/23596, also with `--compact 4096`. v0.4.0 does not finish N = 3 in the time allowed (600 s is enough for TLC, `jit` needs about 12 s).

## TLC's answer changes with a meaningless edit

Found with TLC runs, for the owner to decide. Each stops on `jit` alone; `interp` and `auto` answer. v0.4.0's forced `jit` answered none of them.

| Spec | TLC | After the edit | TLC |
|---|---|---|---|
| `~IsInjective(20 :> x @@ 30 :> 1 @@ 10 :> TRUE)` | 0 | `20 :> x @@ 10 :> TRUE @@ 30 :> 1` | 75 |
| `Absent(P) == [a |-> 1] \notin P /\ Cardinality(P) = 2` with `{<<x, 2>>, <<2, 3>>}` | 0 | the two conjuncts swapped | 75 |
| `x \ {zz}` with `x = {A_1, zz, 1}` a state value | 0 | the same set written in place of `x` | 75 |
| `[k \in d |-> 0] /= <<0>>` with `d = {m}` | 75 | `<<0>>` written `[i \in {1} |-> 0]` | 0 |

## Wrong answers found and fixed on every engine

- `[k \in {A_1, zz, 1} |-> 0]` (TLC 75) and the domain `{[a |-> 0], <<1, 2>>}` of `MapSortShapesMixed` (TLC 75, 2/2) passed. TLC sorts the keys of a function again, in another order than the set's own sort, and that sort fails.

## Open

- **A loss outside this rule**, present at the commit this branch started from: `x' = {[z EXCEPT !.q = 1] : z \in x}` with `x = {[t |-> "a", q |-> 0]}` stops on forced `jit` ("a set map without a returning body"), and so does `\E z \in x : x' = {[z EXCEPT !.q = 1]}`. v0.4.0 and TLC give 0. The compiler does not know that a member of a set in the state is no unbuilt function. Not a comparison; being looked at last.
- The four v0.4.0 tests of `jit-comparisons.tsv`: three are back, `constant_view_deep_normalize_and_fingerprint_match_tlc` is not looked at yet.
- Not run on the latest code yet: the root suites, `soundness_audit` modules, clippy, `check-arch`, `check-internal-ids`.
- Environment, not this change: `warpspec-cranelift --test compile_fail` differs in the wording of rustc 1.100.1, and `warpspec-lir --test diff_fuzz` needs clang's ASan runtime, which this machine has not.
