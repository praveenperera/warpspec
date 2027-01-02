# How much room a compiled value gets: design

Every stop in the brief's table comes from one of five places that gave a value room by a constant or from the wrong
source. Each rule below has one owner. No row gets a case of its own and no limit is raised to fit one.

## 1. A guessed size is a guess (rows 7, 8, `Ind`, `IndInt`, `Ninety`): written
- **Owner:** `src/dispatch/widen.rs`.
- The layout pass records which sizes it guessed (`schema/guess.rs`, `Guesses`): integer bits, sequence words, sparse
  set members, room past a CONSTRAINT's cap. A proven size is never in it, so it is never widened and never retried.
- A store that overflows names its variable. Only that variable's guesses grow. The user's options are kept apart from
  the added room (`CompileOptions::wider: Room`), so a report can say what was asked and what was added.
- The next layout is compiled before the stopped search is given up. No wider layout means the same typed stop.
- **One function for the walks:** `Widening::wider`. The random walks' thread calls it with the stop it got.

## 2. A temporary's members are its own (rows 11, 13): written
- **Owner:** `Stored::set_members` in `specialize/stored.rs`, beside `set_integers`, which already did this for integers.
- Wrong inference: a set computed on the way got the universe of the *state variables* of its sort. `SUBSET X` beside a
  variable holding subsets of `{1, 2}` had no bit for `{3}`.
- Now the universe also has the members the proven shape of each temporary lists, when at most 256 are new.
  More than that keeps the stored universe and its checked stop.

## 3. An action is read where it is used (row 12): written
- **Owner:** `analysis/infer/reads.rs`, over `CallFacts`, the one walker of what a call reaches.

## 4. Keys of a function (rows 1-6): next
Today `Rep::Fun` holds `(u64, [value; keys])`. The `u64` says which keys are present, so 64 keys is the most.
- **Owner:** a type `Present` in `lower/mask.rs`. It alone knows how many words the presence takes: a plain `u64` up to
  64 keys, so today's code does not change, and `[u64; words(n)]` past it. It gives `ty`, `zero`, `of(key positions)`,
  `has`, `add`, `bits` and `same`. No other file shifts or masks a presence word. About 20 sites do now.
- **What is deleted:** `MAX_UNIVERSE`, `check_universe`, and the shifts at those sites.
- **Room follows from the value.** A function on a fixed domain has as many words as its keys need, and the existing
  budget for register parts (`NodeBudget`) is the only ceiling.
- **Run-time domains over a large universe** (row 1: `[m \in msgs |-> ...]`, at most 4 of 10,000 records). A slot per
  possible key would be 10,000 slots for 4 entries. It needs a second form, a sorted list of `(key, value)` with the
  capacity of the set it ranges over, as v0.4.0 had (`stage/rtfun.rs`). Chosen where the domain set is itself held as a
  member list, never by a key count.

## 5. A fixed length is not stored (rows 9, 10): next
- **Owner:** `Bounds::SeqLen` in `schema.rs`. It keeps only the longest length. A function on `1..1024` is stored as a
  sequence with a length of 11 bits that never changes, which makes 512 words 513.
- It gets a shortest length too. The stored length is its distance from that, so a fixed one takes no bits.

## 6. `-maxSetSize` (rows 14, 15, 16): next
- **Owner:** `RawEntries` in `specialize/entries.rs`.
- Prove first: removing members cannot add repeats, so `@ \ {id}` keeps what was known of `@`.
- Count second: where the entries have no proven bound, the run counts the entries TLC lists while it builds the set,
  and stops only past TLC's limit.

## States of more than 512 words
Nothing here needs them: rows 9 and 10 need exactly 512 once the length is gone. The session that measures wider states
only has to keep `MAX_WORDS` in `crates/abi/src/lib.rs` the single limit. A layout past it must stay
`DeclineReason::LayoutLimit`, because the retry reads that as "no wider layout" and keeps the typed stop.
