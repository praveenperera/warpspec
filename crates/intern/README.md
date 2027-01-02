# warpspec-intern

The arena compiled checks keep their dynamic values in. Equal TLA+ values get one 32-bit
handle, so a state holds handles in fixed-width words and compares by them. The canonical
values, their order and their operators are `warpspec-value`'s. Both the JIT's
search drivers and the runners of `crates/reference` link both crates.

## Ownership

| Type | Owns | Lives |
|---|---|---|
| `SeedImage` | The constants' steps and names and the table layout, all immutable | As long as anything refers to it |
| `Model` | One run's arena, seeded on first use | One run |
| `InternArena` | The values a run's threads intern | As long as its `Model` |
| `Bound` | Nothing: a handle checked against the arena it borrows | Within the borrow |

- `SeedImage::open` leases the image to a run. `SeedImage::leases` counts runs opened and
  ended, so a test or a report can tell whether a run was left open.
- A bare `Handle` means something only to the arena that gave it. Use `InternArena::bind`
  where a handle might be read through another arena or outlive its own.
- A seed that does not replay publishes an empty arena that answers nothing. The run is
  unanswered, and no partly seeded arena can be reached.

## Checkpoints

`Model::checkpoint` takes a snapshot for another run of the same image. It refuses an arena
whose seed failed, one that could not answer an operation, and one that does not match the
image. `Model::install` restores a snapshot before the run first uses its arena.

`SeedImage::check` compares the seed, the order of TLC's names and the table layout, and
`SeedMismatch` says which differs. `install` then replays the seed and requires the snapshot to
extend it without renumbering an entry.

The generated runner and the Cranelift JIT hand `crates/host` the bytes of a checkpoint or its
refusal. `InternHooks::checkpoint` there asks for unanswered operations once more after the copy,
for a model library whose own export does not.

## Counters

`Model::occupancy` gives what the arena held when the run began and holds now: distinct values,
strings and model values, the bytes their parts take, and the bytes of the tables. They are
counted when an entry is inserted, under the lock that insert already holds, so finding a value
that is already there costs nothing more. Interning a value again changes no counter.

## Source map

| To change | Read |
|---|---|
| Interning, handles and decoding | `src/arena.rs` |
| The sharded table and its locks | `src/table.rs` |
| What outlives a run, and what may cross between runs | `src/seed.rs` |
| The snapshot format and its validation | `src/snapshot.rs` |
| The canonical store over the arena | `src/canon.rs` |
| The operations generated Rust calls | `src/gm.rs` |
| The arena every compiled backend calls | `src/compiled.rs` |
| Permutations under SYMMETRY | `src/symmetry.rs` |

`tests/seed_runs.rs` covers repeated runs, failed seeds, mismatched checkpoints and full
tables. `tests/checkpoint_symmetry.rs` covers the snapshot format. Run
`cargo bench -p warpspec-intern` after a change to the table or the arena.
