# Search models and proofs

- [Compact sets and GPU counters](compact-set/) checks fingerprint recovery, slot packing and buffer limits.
- [Compiler expression growth](lir-growth/) checks local sharing and expansion limits.
- [Compiler soundness](compiler-soundness/) checks expansion bounds, ordered witnesses and packed family counts.
- [GPU initial-state evidence](tla/gpu-init-fallback/) checks CPU fallback, counts and failure order after pruning.
- [GPU protocols](tla/gpu-protocols/) checks symmetry retries, split fingerprints and ordered failure replay.
- [Parallel search](tla/parallel-search/) checks CPU work order, fingerprint publication and GPU capacity handling.
- [CPU admission and cancellation](tla/cpu-spill-cancel/) checks spill visibility, duplicate requests and speculative effects.
- [Ranked breadth-first search](ranked-bfs/) shows when a search can discard earlier layers.
- [Stopped reports and DFID](tla/report-dfid/) checks which results a stop can retain, when search is complete and which failure comes first.
- [Symmetry and liveness](sym-liveness/) shows how to recover fair cycles from a reduced graph.

The optional [Lean proofs workflow](../.github/workflows/lean.yml) checks all Lean files with warnings treated as errors and replays the symmetry examples. It runs on proof, toolchain or workflow changes and can also run manually.

Run these examples from the repository root with WarpSpec and Lean 4.37.1.

```sh
warpspec check formal/tla/parallel-search/CpuParallelOrderedSearch.tla --cpu --cpu-backend interp --json
lean -DwarningAsError=true formal/ranked-bfs/lean/RankedBfs.lean
```

Run `cargo test --test protocol_models` to check all twelve baseline configurations and thirty injected faults.
Each directory gives the full commands and the limits of the results.

## CPU admission and cancellation

In [CpuSpillAdmission](tla/cpu-spill-cancel/CpuSpillAdmission.tla), two workers
each request the same key and then one more key each. Both can miss the first
lookup. One owner checks again before it adds a request to the frontier.
A full one-key buffer can stop the search or flush to a disk run. Readers must
still see every admitted key during the flush. The model represents the logical
contents of the index. An exclusive writer can move keys to a private buffer
while it blocks readers. The model omits file layout, merging and hash collisions.

[Tier0SpeculativeGate](tla/cpu-spill-cancel/Tier0SpeculativeGate.tla) lets a probe
finish before or after the main run is ready. It tries each of print, write and
random draw at most once. Only a complete probe that skipped no effects can
supply the answer. Otherwise the main run starts, cancels any unfinished probe
and keeps its startup print even if it stops. This checks the selection rule
under concurrent schedules. It does not require the CLI to launch a probe.

Run either model from the repository root. Set `model` and `config` to the same
name for a baseline. For a fault, use the configuration in the table.
Both checkers return 0 for a baseline and 12 for a fault.

```sh
dir=formal/tla/cpu-spill-cancel
model=CpuSpillAdmission
config=ClearBeforePublish
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```

| Model | Configuration | First failed invariant |
| --- | --- | --- |
| CpuSpillAdmission | ClearBeforePublish | Retained |
| CpuSpillAdmission | IgnoreFlushError | FailClosed |
| Tier0SpeculativeGate | ReuseSkippedEffect | CleanReuse |
| Tier0SpeculativeGate | LeakProbePrint | Private |

## Bounded Rust trace proofs

Run the optional proofs with Kani 0.68.0 and CBMC 6.11.0.

```sh
set -euo pipefail
unset CARGO_TARGET_DIR
export CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=1
cargo kani -p warpspec-abi --no-default-features
cargo kani -p warpspec-trace
cargo kani -p warpspec-gpu
cargo kani -p warpspec-store
```

The sequence proof compares each ordered record with the serial result for three
builds across two parents. Each build has zero to two input copies. Zero means
fork overflow for an enabled build. A failed check keeps its own site even when
the copy count overflows. Separate proofs cover full-width counter saturation,
the byte and record limits, row splitting, and cursors of one to three words.

The host rejects a copy that continues across a parent boundary and a fork with
a second copy. A fork can account for at most one extra kept copy or one failed
prune. The first parent may exceed the byte budget. The host rejects a column
that cannot fit in memory before it asks the device to emit records.

The key proofs use arbitrary 64-bit halves with a nonzero upper half. They run
the display and evidence search code with bounded collection models for two
keys with the same lower half. They exclude the standard library hash table,
its allocation and its SIMD instructions.

Kani checks Rust packing, offsets and host decoding. The ordered emission loop
is a Rust reference for the shared trace walk. The proofs do not execute the
generated walk, Cranelift machine code, CUDA, Metal or PTX.

## Search counts and failure codes

The ABI proofs compare Rust counts with 128-bit sums for all unsigned 64-bit
inputs. Init covers six modes, immediate and batch tails, and generation,
incomplete assignment and check stops. Only BFS and continuation accept an
immediate tail. DFID requires a batch and credits its unchecked suffix. A
generation error in DFID requires an empty vector. A visit can settle, stop
after insertion but before queueing, or end with one incomplete assignment.
The proofs check invalid counts and overflow at each stop, without advancing
the search through multiple levels.

The decoder proofs cover all 31-bit codes with the canonical flags and all
host codes with bit 31 set. The host keeps that bit in the one-based index.
The checks include empty indices, truncation alone or mixed with other bits,
both error flags together, fatal errors, violations and simulation with
property checks on and off. Custom flag masks are outside these bounds.

## GPU batches and compact storage

The optional [Kani workflow](../.github/workflows/kani.yml) runs both the GPU
and store suites. On a 64-bit host they check these Rust operations.

- CUDA search rounds any unsigned 64-bit thread count up to 256-thread
  blocks and clamps the grid to 1 through `u32::MAX`. Buffer sizing rejects
  word or byte overflow for any such count and 0 through 512 words per entry.
  Ordered trace offsets use two unsaturated 32-bit counts, an unlimited
  record budget and power-of-two widths from 1 through 2³² words. The byte
  limit is `isize::MAX`.
- Spill insertion partitions zero through six keys at any positive batch
  limit, with optional states of one through three words. Each successful
  device call can miss zero through all keys in its batch. The proof checks
  slice boundaries, exact coverage in order and the total miss count.
- Plain fingerprints round-trip through one or two nonzero 64-bit words.
  Compact buckets use a count for occupancy. A zero entry can hold a key.
  For 16 through 2³² buckets, both choices and distances 0 through 7, the
  bucket and entry recover the home and remainder. This assumes a common
  alternate displacement in 1 through `nb - 1` for equal remainders. The
  actual alternate calculation and inverse run for all homes at 2²⁸ buckets
  with zero and maximal remainders. At 16, 17, 2²⁷ and 2²⁸ buckets the lookup
  proof packs two distinct nonzero keys with the same home into the first
  two slots and checks arbitrary queries before and after the second insert.

Seeded faults test whether the assertions detect incorrect results. They
are removed before verification. TLA+ and Lean check separate models.
Kani checks Rust host code, including compact geometry. It does not check
the Metal slot-relative encoding, emitted MSL or PTX, or device execution.

## Checked integers and state layouts

The optional [Kani workflow](../.github/workflows/kani.yml) also checks integer
arithmetic and the state reader. Run these proofs with Kani 0.68.0.

```sh
set -euo pipefail
unset CARGO_TARGET_DIR
export CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=1
cargo kani -p warpspec-value
cargo kani -p warpspec-sema
cargo kani -p warpspec-trace
```

The policy proofs compare addition, subtraction, multiplication and negation
on arbitrary signed 64-bit inputs with signed 128-bit results. They check both
policy ranges, including a missing machine result. An out-of-range result
must give `Fault::Unsupported` in math mode or `Fault::Overflow` in TLC mode.
The proofs evaluate diagnostic arguments and check the fault variants. They
omit message formatting.

The division proofs check all pairs of signed 8-bit inputs against a wider
floor quotient and positive-divisor remainder. For arbitrary 64-bit dividends,
the policy checks cover divisors −2, −1, 0, 1 and 2 for division, and 2 and
every nonpositive divisor for modulo. They also check −1 modulo every positive
64-bit divisor. This includes division of both signed minima by −1, division
by zero and invalid modulo arguments.

The layout proofs use fields of 1 through 64 bits. They write two disjoint
fields in a two-word state with the layout mask and check that each field
retains its value. Signed values use the offset from a symbolic lower bound.
A separate proof writes a field across either word boundary in a three-word
state and checks the adjacent bits. The writes model the encoding. The reads
use the Rust trace reader, including its signed integer decoder. The proofs
exclude generated code and recursive collection destruction.

The adjacent-field proof places a Boolean immediately before a signed
offset and an unsigned byte immediately after it. The offset occupies the
last 1 through 4 bits of one word and the first 0 through 4 bits of the next.
The lower bound and value are arbitrary signed 64-bit integers whose
difference fits the field. Each masked write must preserve both other fields.

## Raw set entries and growth

Run the [Kani workflow](../.github/workflows/kani.yml) checks with Kani
0.68.0 and CBMC 6.11.0. To run only the entry proofs locally, use

```sh
unset CARGO_TARGET_DIR
cargo kani -p warpspec-value --harness entries::proofs
cargo kani -p warpspec-gen --harness entries::proofs
```

TLC checks `-maxSetSize` when a full `ValueVec` needs another slot. At
bound 10, `{1,1,1,1,1,1,1,1,1,1,1}` fits its preallocated vector.
`{1 : i \in 1..11}` evaluates the eleventh body and then fails to grow,
even though the two expressions have the same mathematical members.
Replacing the body with `1 \div (11-i)` raises division by zero first.

- `warpspec_value::entries::Allocation::start` selects the literal length
  or `VALUE_VEC_INITIAL` (10). `append_growth` checks `ValueVec::append`,
  `ValueVec::limit` and `kind::value_vec_limit` against unsigned 128-bit
  arithmetic for arbitrary 64-bit counts, capacities and bounds. The count
  fits the capacity, which is at least the initial allocation. The check
  includes full and spare capacity above the bound, zero capacity, overflow
  and TLC's preferred array length of 2,147,483,639. `literal_vs_growing`
  checks the two eleven-entry constructions at bound 10 (unwind 13).
- In `warpspec-gen`, `pipeline::specialize::entries::proofs` checks
  `union_entries`, `intersection_entries` and `difference_entries` through
  `copy_entries`, used by `Spec::combine_sets` for statically listed operands
  whose copies may exceed the limit. The receiver can be raw or already
  normalized. Union enumerates distinct right members after the receiver
  copies. An empty receiver returns the right operand in its prior form.
- `set_map` and `set_filter` call `warpspec_value::entries::{map, filter}`,
  the traversal functions used by `canon::ops::{map, filter}`. Their
  append callback uses `ValueVec::append`. Body results can repeat,
  each predicate can pass or fail, and any one evaluation can fault.

The five stream proofs use unwind 14, zero to twelve events, three ordered
atoms and bounds 1, 9, 10 and 11. Each input list has at most twelve entries.
For union the receiver copies plus enumerated right members total at most
twelve. An independent list fold compares the ordered successful prefix,
the sequence of evaluations, probes and appends, the first stop and the
normalized members. Covers require success, growth failure, prior
normalization, empty union and a body fault at the growth boundary.

The proofs assume a selected reducible receiver and total membership on
comparable atoms. They model normalization with a presence table and atom
mask. They exclude the sorting implementation, alias and cache history,
lazy-set evaluation, allocation failures, JVM array limits, dynamic
compiler analysis, generated instructions and execution of TLA+ bodies.

## Register representation joins

Run `cargo kani -p warpspec-gen` with Kani 0.68.0 and CBMC 6.11.0.
The harnesses in `pipeline::lower::rep::join::proofs` call the decision
and rank functions used by `meet_rep` and mask conversion.

- `mask_joins` checks both orders of two independently ordered lists of
  zero to four distinct atoms drawn from four possible atoms. A selected
  mask must cover both domains. Otherwise the member list must have room
  for either full domain.
- `rank_conversion` moves arbitrary valid subset masks between those
  domains. Decoding must give exactly the intersection with the target
  domain, with no rank collisions. The conversion fits precisely when
  that intersection is the entire source value.
- `member_joins` checks masks against lists and lists against lists with
  capacities through four. It encodes and decodes both subsets in both
  operand orders, including exact fits and empty lists.
- `scalar_joins` checks Boolean, integer, string, model, symbol and handle
  decisions with and without an arena. String and model ranks round-trip
  through the combined symbol domain, assuming it fits in a 32-bit index.
  Identity conversions preserve the original register. A handle denotes
  the interned value, assuming a lossless arena.
- `boolean_padding` distinguishes an empty list's unused slot from a live
  Boolean, including refusal of incompatible forms.
- `nested_sequences` checks sequences of up to two sets, with member
  capacities two and four, in both operand orders.

The proofs model sorted member storage, sequence payloads and bit moves.
They exclude arena allocation, emitted instructions and the recursive
construction of arbitrary register trees. Cover checks require reachable
successes, refusals, empty inputs, overlaps and reordered ranks.

## Memory checks

The optional [Miri workflow](../.github/workflows/miri.yml) uses a separate
nightly toolchain. Run these checks with Miri isolation and leak checks on.

```sh
set -euo pipefail
unset CARGO_TARGET_DIR
export CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=1
export RUSTUP_TOOLCHAIN=nightly-2026-08-21
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal --component miri,rust-src
cargo miri setup
cargo miri test --locked -p warpspec-intern --lib -- compiled::tests::literals_slices
cargo miri test --locked -p warpspec-abi --no-default-features --lib -- --skip effect_gate:: --skip trace_recovery::
cargo miri test --locked -p warpspec-store --test word_bytes
cargo miri test --locked -p warpspec-store --lib -- dense::tests::insert_sets_each_key spill::tests::par_sort
```

These tests cover handle slices held across arena growth, atomic bitmap
storage, word and byte views, and parallel sorting. Miri tests use 64 items
and a matching cutoff to exercise the parallel writes. Ordinary tests sort
300,000 items with the normal cutoff of 65,536. Miri checks the executions it
observes. The ABI selection leaves file system effects and the large trace
recovery matrix to the ordinary Rust tests.
