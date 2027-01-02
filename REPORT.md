HANDOVER: c9d3f3b6a9c6474d7418dceb1d99ed5d2a857d6e

# The work between the simplified modules

Written for a session that knows nothing of the one before it. The brief itself is not repeated here, only its steps.

**In one paragraph.** Nothing is finished. All the work so far is one commit, `c9d3f3b6` ("Unfinished: name values by room, does not
build"), on top of `0082eb865`, the commit the session started from. It has 4 compile errors, listed below. No `cargo test`, clippy, fmt
check or architecture check has been run on any commit of this session. The version of the edits just before the last round did
build, and the seven-case table below is from that build.

## State of each step of the brief

| Step | State |
| --- | --- |
| 1a. `each_value_that_outgrows_its_room_is_named` (`tests/trap_reasons.rs`) | in progress. 5 of 7 cases right at the last build, edits for 2 of the other kinds written but not compiled, `SeqFun` not started |
| 1b. `internal_failures_cannot_enter_the_retry_policy` (`src/dispatch/tests.rs`) | cause read from the source, not changed, not run |
| 2. Fixture for every reader of the site number | the checkpoint already added `crates/ptx/fixtures/NumberedMisfit.tla` and `.cfg`; nothing was run or checked by this session |
| 3. The second search still widens | conflict with `cloud/jit-representation` found by reading, resolution designed, no trial merge made |
| 4. Every suite the branch reaches | nothing run |
| 5. Release comparison of `bcastFolklore` and the corpus | nothing run, corpus not fetched |
| Docs, changelog, schema text | nothing written |

## Commits

| Commit | What |
| --- | --- |
| `0a50f420` | (not mine) the checkpoint: a typed table `Meta.sites`, its number in `t[0]` |
| `0082eb865` | (not mine) base of this session |
| `c9d3f3b6` | (mine) all edits described below, unfinished, does not build. History may not be rewritten, so the next commits build on it |

`c2e01a667` and its revert `aef98e5e8` are in the history and must stay.

## What the commit holds

Aim: a value that does not fit is named by one rule, as v0.4.0 named it, with the limit that was really broken.

- `crates/gen/src/pipeline/lower/state/room.rs` (new): `Room`, what an encoding has room for (`Integer`, `Elements { most, full }`,
  `Members`, `Range`, `Universe`, `Forms`), and `Field::outgrown`, which on the cold path finds which limit a value broke.
  `Field::fits` stays the only owner of whether a value fits. At most 16 O(1) tests are made, because the program has a node budget
  (`NODE_LIMIT` = 250,000, `crates/lir/src/budget.rs`). `Field::is_full` says whether a stored sequence's words have no room for one more.
- `lower/walk/made.rs` (new): `Made::by(program, fields)` records for each temporary its operator, whether `Append` or `\o` lengthened
  it (also through `EXCEPT`, records and tuples), and its `Home`: the one variable it flows into and whether it is full there.
  `Step` follows a value into the part of the variable's `Field` that holds it.
- `lower/walk/fail.rs`: `Lowering::misfit(making, room)` is the owner of the naming rule. `Ctx::unfit` and `Ctx::misfit` report through it.
- `lower/state/write.rs`: `has_keys` split out of `fits`. `cloud/jit-representation` changed the same lines to
  `u.present(*k).is(...)`: expect a small conflict.
- `lower/rep/packed.rs`, `rep/sequence.rs` (`Universes::seq_room`), `walk/{access,action,coerce,construct,unary,varying}.rs`, `lower.rs`:
  callers. A failed element range is no longer reported as a length. `lower/parts.rs`: `stored_whole` removed, `Made` replaces it.
- `crates/lir/src/ir.rs`: `Misfit.stored: Option<u32>`, the index of the variable whose storage was too small, a typed link for the
  second search. `Display` for `MisfitKind`. `admission.rs`: `EncodingLimit::kind()`.
- `src/report/draft.rs`: `misfit_cause` builds the JSON cause for both kinds of stop, so `stored` never reaches the report.
  `src/report/stop.rs`: the compile-time message is now `Encoding overflow: {kind} in {name} ({limit})`, the form the test reads.

### The 4 compile errors

`cargo check --locked -p warpspec-gen`:
1. `walk/fail.rs`, in `misfit`: the arm `(None, Making::Value { operator, variable, .. }) => match variable { Some(var) => name(var)?, .. }`
   must become `home` and `Some(home) => name(home.variable)?`.
2. `walk/made.rs:75`: compares a `String` field name with a `canon::Name`. `tree.names().get(text)` gives the `Name` (see
   `lower/rep/bounds.rs:282`).
3. `walk/made.rs:208` and 4. `:211`: `CanonValue::int` and `CanonValue::str` do not exist, they are methods of the tree
   (`crates/value/src/canon/tree.rs:199`). Either pass the tree to `Made::by`, or, simpler, give `Step` its own variants for a position
   (`u32`) and a field name (`String`) and keep `CanonValue` only for the key of `EXCEPT` and `Insert`.

More errors may show once these are gone.

## The seven cases

Forced `jit`, `--seq-words 1 --no-auto-widen`, tier 0 off. "Last build" is the edits without the last round.

| Case | v0.4.0 | `0082eb865` | Last build | What is left |
| --- | --- | --- | --- | --- |
| SeqAppend | `seq_len` `Append` (8) | wrong | `Append` (10) | nothing |
| SeqAppendTwo | `seq_len` `q` (64) | right | `Append` (64), **wrong** | edit written (`Home.full`), not compiled |
| SeqConcat | `seq_len` `\o` (12) | wrong | `\o` (64) | nothing |
| SeqInRec | `seq_len` `r` (64) | wrong | `r` (64) | nothing |
| SeqFun | `seq_len` `Append` (58) | wrong | refused before the search, "a sequence in f (needs 2 sequence entries, has 1)", **wrong** | not started, see below |
| SetGrow | `value` `s`, "members of its universe" | right | `int` `s` "0 to 3031", **wrong** | edit written (`Room::Range`, kind `value`), not compiled |
| SeqBig | `int` `n` (at most 31) | right cause, message not in the tested form | `int` `n`, "needs 20 integer bits, has 5" | nothing |

Limits may differ from v0.4.0 because the encodings do; kind and name may not. TLC has no such stop: these specs are unbounded.

- **SeqAppendTwo, why**: registers of one sort are shared by `q` and `r`, so a register's elements take 1 bit and look full, while `q`'s own
  stored elements take 0 bits. Whether words are full must be asked of the variable that will hold the value, not of the register.
- **SetGrow, why**: a member outside the range of a sparse set was reported as an integer that does not fit.
- **SeqFun is a real loss, not only a name.** `admit` (`crates/gen/src/pipeline/schema/repr.rs`, around line 186) charges `--seq-words` to
  a function on `1..2` that is stored as a sequence of fixed length. `FunSeqD` below is answered by TLC and v0.4.0 and refused by
  `0082eb865` with `--seq-words 1 --no-auto-widen`. Without `--seq-words 1` it is answered correctly.

### Admission probes (`--seq-words 1 --no-auto-widen`, forced `jit`), generated/distinct/depth

| Spec | TLC | v0.4.0 | `0082eb865` |
| --- | --- | --- | --- |
| FunSeqC | not run | 19/9/5 | 19/9/5 |
| FunSeqD | 1015/169/5 | 1015/169/5 | **refused: a loss** |
| RecSeq | 82/27/7 | 82/27/7 | 82/27/7 |
| TwoBig | 376/125/13 | 376/125/13 | 376/125/13 |
| CapTen | not run | stops, with an internal-looking error | stops |
| BndInt, BndTen | not run | stop, `int` `n` | stop, `int` `n` |

## Decisions and reasons

1. **v0.4.0's naming rule is kept**, read from its `stage.rs`. `\o` always names itself. `Append` first widened the result by one
   element, so the store into the variable failed and named the variable; only where the variable's word had no room for one more element
   did `Append` itself fail. A member outside a set's universe is kind `value` and an integer kind `int`, both naming the variable.
2. **The diagnosis runs only after `fits` said no**, and never decides whether a value fits. Two owners could disagree.
3. **`Misfit.stored` is typed and separate from `at`**, because `at` can be an operator and the second search needs a variable.
   It stays out of the JSON report. `SiteRef`, `Stop`, fault codes and packed values are unchanged, as the approved design demands.
4. **Shared statements (`Repeats::Called` regions) still leave `NO_SITE`**, and the report then lists every misfit as "possibly …". That is the
   approved design, held by `a_shared_statement_leaves_no_number_for_a_value_that_does_not_fit` in `lower.rs`.
5. **SeqFun is to be fixed with a `fixed: bool` on `Bounds::SeqLen`**, in the text `cloud/jit-representation` already uses, so that the merge
   is clean. Not started.
6. **`internal_failures…` is to be made stronger, not weaker.** Its stop carries `site: NonZeroU64::new(1)` but `UNLISTED` lists no sites, so
   `Places::misfit` returns `UnknownSite` and the stop is a `Stop::Fault`. The unnamed stop must carry `NO_SITE`, and a new assertion should say that
   site 1 with no listed sites is `Stop::Fault`. Confirm by running before and after.
7. `origin/cloud/data:close-seams.tsv` does not exist, so there are no extra tests for this session.

## The conflict with `cloud/jit-representation` (at `d22ac0548`)

Its second search (`684171a7`) has `guard_store(.., site_of(var))` write the variable's index + 1 into `t[0]` and `Guesses::at(site)` read it. Here
`t[0]` holds the number of an entry of `Meta.sites`. Merged as they are, the second search would read one as the other and widen the
wrong variable. A merge that only resolves text conflicts will not show this.

Resolution: drop `site_of` and `guard_store`. Look the number up with `meta.misfit(site)`, take `stored`, and widen that variable's `Guess`; with no
number or no `stored`, use `guesses.all()`. `ROW_SITE` (`u32::MAX`) is used only with the `Capacity` reason, which `claim_decline` handles
without `places.misfit`. This branch has no second search itself, so this can only be proved in a trial merge.

Its `admit` also matches `Size::Within(len), ..` and so charges fixed lengths: it needs `fixed: false` in that pattern.
`gpu-maps` changes the same lines of `walk.rs` and `walk/fail.rs`.

## Learned, not visible in the code

- A register's cap is usually the stored cap + 1 (SeqAppend: register 11, field 10, 6-bit elements). A sequence that is too long therefore fails
  in the store, and there `Field::fits` is one Boolean for the whole variable. This is why the checkpoint lost the details.
- `t[0]`: 0 is an evaluation error, then the table's numbers, then `GENERATED`, `COMPOSED`, `INCOMPLETE`, `FORK`, `TRUNCATED`, `NO_SITE`.
  A site number is the index in `Meta.sites` + 1, the core's sites first, then the lowering's `FaultSite`s with `misfit: Some(..)`.
- Only `Role::Slot(Delivery::Build(_))` leaves a number. A region loses it. The VIEW check is inline in a build, so it has one.
- An `IF` arm's result is not linked to its destination in `Made`. `Append` under `IF` may be named differently from v0.4.0: compare it.
- The repository's own git configuration names another author than the brief demands. Set `GIT_AUTHOR_*` and `GIT_COMMITTER_*` from
  `git log -1 --format='%an%n%ae' 0082eb865` before each commit.
- `tools/` in the checkout is ignored by Git.

## Checks

| Check | Commit | Result |
| --- | --- | --- |
| `cargo check --locked -p warpspec --tests` | `0082eb865` | pass, 55.5 s |
| `cargo build --locked -p warpspec` | `0082eb865` | pass, 47 s |
| `cargo build -p warpspec` | edits before the last round, never committed apart | pass, no warnings |
| `cargo check --locked -p warpspec-gen` | the content of `c9d3f3b6` | **fails, 4 errors** |
| Seven cases, v0.4.0 | release binary | as the test expects |
| Seven cases, last build | as above | 5 of 7 |
| Admission probes | `0082eb865` | one loss, FunSeqD |
| v0.4.0 archive SHA-256, CommunityModules checksum | | match |

**Not run, all of it still to do:** every `cargo test` (the two named tests included), `cargo fmt --all -- --check`, clippy with `-D warnings` for
the workspace and for `xtask`, `cargo xtask check-arch`, `cargo xtask check-internal-ids`, the `--lib` and integration tests of each changed crate
(`warpspec-gen`, `warpspec-lir`, and `warpspec`, plus `warpspec-ptx` and `warpspec-cranelift` for the fixture), the root suites, the filtered `soundness_audit`
modules, the release comparisons, and anything on a GPU.

## Remaining steps, in order

1. Fix the 4 compile errors, rebuild, run the seven cases. SeqAppendTwo and SetGrow should then be right.
2. Add `fixed` to `Bounds::SeqLen` with the text of `fd88e466` ("Store no length that never varies") and `dedfdac1` ("Keep one length through an
   update") of `cloud/jit-representation`: the doc in `schema/sort.rs`; three sites in `analysis/shape/project.rs` (`fixed: !has_mixed_seq_lens(&vs)`,
   `fixed: false`, `fixed: true`); the patterns in `schema/decision.rs`, `schema.rs` and `analysis/shape.rs`. Let `admit` charge only `fixed: false`.
   Add FunSeqD as a regression test with 1015/169/5.
3. Run `cargo test --test trap_reasons`. Do not loosen `each_value_that_outgrows_its_room_is_named`.
4. Fix `internal_failures_cannot_enter_the_retry_policy` as in decision 6.
5. Compare neighbors with v0.4.0: `Append` under `IF`, `EXCEPT` of a record field and of a function entry, a VIEW misfit, a sequence bounded by
   `TypeOK`, a function of integers stored whole.
6. Unit tests for `Room`, `Made` and the naming rule, each shown failing without its fix.
7. Update `docs/architecture.md` ("Where each rule lives"), `CHANGELOG.md`, and `docs/schema/check-v1.json` if its text is now wrong.
8. Commit in small commits and push.
9. Check `NumberedMisfit` in each reader: JIT (`crates/cranelift/tests/traced.rs`), LIR interpreter (`numbered_misfits` in
   `crates/lir/tests/diff_fuzz/traces.rs`), PTX simulator (`crates/ptx/src/tests/trace_sim.rs`), and the Metal and NVRTC text. Name the runs for real
   hardware: Metal on a Mac, direct PTX and NVRTC on an NVIDIA GPU, each on this fixture. None can run on this VM.
10. Trial merge with `cloud/jit-representation` in a separate worktree, resolved as above. Run its `tests/widen.rs`. Report the exact resolution. Do
    not push the merge.
11. Run every suite the branch reaches, in background parts of at most 20 minutes, with `WARPSPEC_REQUIRE_TLC=1` where TLC is compared.
    Push the report after each part. Never run the unfiltered `soundness_audit`. 98 test groups never ran on these commits.
12. On a release build compare `bcastFolklore` with v0.4.0 under forced `jit`, and list each corpus config that v0.4.0 answers within 120 s and
    this branch does not. The corpus is `tlaplus/Examples` at `286420be1`, for `corpus/examples`. `cloud/corpus-budget`'s report may cover some.
13. The final checks listed under "Not run". Say what `results/release-inventory.json` needs, and do not edit it. Not looked at so far.

## Messages received after the brief

Nobody answered a question or gave a new task, with one exception: the handover. It arrived as an automated message sent from the
owner's account. Full text:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

The tool environment, not the owner, also sent this notice four times:

> One of your commands was slow. From now on, make slow commands finish sooner. Still run every test and check you normally would, just as often, including the slow ones. Split slow commands, such as test suites, into parts that don't depend on each other and run them at the same time in one tool call. When you write a script to check or measure something, make it finish in about a minute, unless you need a longer run to get a reliable answer. Don't save time in a way that could overload the computer, damage the user's project, or make the results less reliable. Before deleting something you didn't create, look at what it contains, and ask first if it holds anything the user didn't mention. Still ask for authorization when you normally would, and keep working if the user asked you to.

The brief allows only one cargo command at a time in a checkout, so the parts to run together are built test binaries, not cargo commands.

## Setup to rebuild on a new machine

Nothing outside the two branches survives this VM.

- Rust 1.100.1 stable. `export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=3 CUDA_VISIBLE_DEVICES= WARPSPEC_NO_GPU=1`
- TLC: `tools/tla2tools.jar`, built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, and `tools/CommunityModules-deps.jar`.
- The v0.4.0 release binary, checked against its SHA-256.
- The probes. Each `.cfg` is `INIT Init`, `NEXT Next`, `CHECK_DEADLOCK FALSE`, and the additions noted. Each module starts with
  `EXTENDS Integers, Sequences`. Run with
  `WARPSPEC_TIER0=off BIN check X.tla X.cfg --json --no-cache --cpu-backend jit --seq-words 1 --no-auto-widen` and read `error.cause` and `stats`.

```tla
---- MODULE SeqAppend ----
VARIABLE q
Init == q = <<>>
Next == q' = Append(q, Len(q))
====
---- MODULE SeqAppendTwo ----
VARIABLES q, r
Init == q = <<>> /\ r = <<>>
Next == (q' = Append(q, 1) /\ r' = r) \/ (r' = Append(r, 2) /\ q' = q)
====
---- MODULE SeqBig ----
VARIABLES q, n
Init == q = <<>> /\ n = 1
Next == n' = (n * 7) % 1000003 /\ q' = Append(q, n)
====
---- MODULE SeqConcat ----
VARIABLE q
Init == q = <<1>>
Next == q' = q \o q
====
---- MODULE SeqFun ----
VARIABLE f
Init == f = [i \in 1..2 |-> <<>>]
Next == \E i \in 1..2 : f' = [f EXCEPT ![i] = Append(@, i)]
====
---- MODULE SeqInRec ----
VARIABLE r
Init == r = [log |-> <<>>, n |-> 0]
Next == r' = [r EXCEPT !.log = Append(@, 3)]
====
---- MODULE SetGrow ----
VARIABLES s, n
Init == s = {} /\ n = 0
Next == n' = n + 1 /\ s' = s \cup {n * 1000}
====
---- MODULE BndInt ----
VARIABLE n
Init == n = 1
Next == n' = (n * 7) % 1003
====
---- MODULE BndTen ----
VARIABLE n
Init == n = 1
Next == n' = (n * 7) % 1000003 /\ n < 300
====
---- MODULE CapTen ----
VARIABLE q
Init == q = <<>>
Next == q' = Append(q, Len(q) * 1000)
C == Len(q) < 10
\* .cfg: CONSTRAINT C
====
---- MODULE FunSeqC ----
VARIABLE f
Init == f = [i \in 1..2 |-> <<>>]
Next == \E i \in 1..2 : f' = [f EXCEPT ![i] = Append(@, i)]
C == \A i \in 1..2 : Len(f[i]) < 3
\* .cfg: CONSTRAINT C
====
---- MODULE FunSeqD ----
VARIABLE f
Init == f = [i \in 1..2 |-> <<>>]
Next == \E i \in 1..2, k \in 1..3 : f' = [f EXCEPT ![i] = Append(@, k * 30000)]
C == \A i \in 1..2 : Len(f[i]) < 3
\* .cfg: CONSTRAINT C
====
---- MODULE RecSeq ----
VARIABLE f
Init == f = [i \in 1..3 |-> [a |-> 0, b |-> 0, c |-> 0]]
Next == \E i \in 1..3 : f' = [f EXCEPT ![i].a = (@ + 1) % 3]
TypeOK == f \in [1..3 -> [a : 0..1000, b : 0..100000, c : 0..1000000]]
\* .cfg: INVARIANT TypeOK
====
---- MODULE TwoBig ----
VARIABLE f
Init == f = <<0, 0, 0>>
Next == \E i \in 1..3 : f' = [f EXCEPT ![i] = (@ + 7) % 1000]
C == f[1] < 30 /\ f[2] < 30 /\ f[3] < 30
\* .cfg: CONSTRAINT C
====
```
