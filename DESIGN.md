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
- **One function for the walks:** `Widening::search_again`. The random walks' thread calls it with the stop it got.

## 2. A temporary's members are its own (rows 11, 13): written
- **Owner:** `Stored::set_members` in `specialize/stored.rs`, beside `set_integers`, which already did this for integers.
- Wrong inference: a set computed on the way got the universe of the *state variables* of its sort. `SUBSET X` beside a
  variable holding subsets of `{1, 2}` had no bit for `{3}`.
- Now the universe also has the members the proven shape of each temporary lists, as far as a set of bits holds them
  (`MAX_SET_BITS`) and the node budget compiles them. There is no constant of its own. Past that the stored universe
  and its checked stop stay.
- A shape knew the most members its sets have and did not use it: sets of at most 2 of 12 tuples counted as 4,096, not
  79. `Shapes::count` and `list` read the bound now. Without that the larger universe took over a minute to compile.

## 3. An action is read where it is used (row 12): written
- **Owner:** `analysis/infer/reads.rs`, over `CallFacts`, the one walker of what a call reaches.

## 4. Keys of a function (rows 1-6): written
Today `Rep::Fun` holds `(u64, [value; keys])`. The `u64` says which keys are present, so 64 keys is the most.
- **Owner:** a type `Present` in `lower/mask.rs`. It alone knows how many words the presence takes: a plain `u64` up to
  64 keys, so today's code does not change, and `[u64; words(n)]` past it. It gives `ty`, `zero`, `of(key positions)`,
  `has`, `add`, `bits` and `same`. No other file shifts or masks a presence word. About 20 sites do now.
- **What is deleted:** `MAX_UNIVERSE`, `check_universe`, and the shifts at those sites.
- **Room follows from the value.** A function on a fixed domain has as many words as its keys need, and the existing
  budget for register parts (`NodeBudget`) is the only ceiling. Such a function stores no presence in the state.
- **Run-time domains over a large universe** (row 1: `[m \in msgs |-> ...]`, at most 4 of 10,000 records). A slot per
  possible key would be 10,000 slots for 4 entries. It needs a second form, a sorted list of `(key, value)`. v0.4.0 had
  one (`stage/rtfun.rs`) and called `RuntimeFcn` eligible for the GPU, which the interned arena is not.
  - One place chooses the form of a sort. Where a list and a slot form of one sort meet (`=`, `IF`, `CASE`, a union,
    `EXCEPT`, a store), that owner converts or declines. There is no second comparison.
  - Keys are kept in TLC's order, so equal functions have equal words whatever order their keys arrived in.
  - Its capacity is the capacity of the set it ranges over. Where that is a guess, an overflow is the typed stop that
    names the guess, so the retry of section 1 widens it.
  - As written: `Rep::shape` chooses. The list is taken past 64 possible keys where `1 + cap * (key + value)` words are fewer
    than a slot for each key and its presence. `Rooms::funs` holds the capacity, which follows the set the function ranges
    over. `lower/walk/graph.rs` owns the list (find, insert, replace, convert), and `coerce.rs` the conversion between both
    forms.
- **Building.** Up to 64 possible keys the body is unrolled for each key, as before. Past that, one loop over the members puts
  a key at a time (`CoreExpr::Put`), so the code does not grow with the number of keys.
- **Finding a slot.** Integer keys in a row are found by subtraction. Any other key past 64 is found in a constant table of
  the keys (`Universes::key_table`), by binary search.
- **Readers.** Cranelift, the LIR interpreter, Metal, PTX and NVRTC read the form through the shared trace walk and
  change together. A GPU form that cannot be run here stays refused.

## 5. A fixed length is not stored (rows 9, 10): written
- **Owner:** `Bounds::SeqLen` in `schema.rs`. It keeps only the longest length. A function on `1..1024` is stored as a
  sequence with a length of 11 bits that never changes, which makes 512 words 513.
- It says whether every sequence has its longest length (`fixed`). Then the state stores none (`Length::Fixed`).
- That counts only where the bounds settled before any widening and no CONSTRAINT lets a pruned successor have another
  length. Everywhere else the length is stored as before.
- A store still compares the length with the one length, so a shorter or longer sequence is the checked stop.
- A saved state or cached model of the other layout has another code hash, so it is refused or compiled again.

## 6. `-maxSetSize` (rows 14, 15): written
- **Owner:** `RawEntries` in `specialize/entries.rs`.
- Prove first: removing members cannot add repeats, so `@ \ {id}` keeps what was known of `@`.
- Count second: where the entries have no proven bound, the run counts the entries TLC lists while it builds the set,
  and stops only past TLC's limit.
- A register that is full before TLC's limit is WarpSpec's typed stop, never TLC's error.

## 7. A product a bound walks (row 16): written
Row 16 needed no room at all. `\E tup \in (0..a) \X (0..b) \X (0..c)` built the whole set first, with room for every combination
the widths of `a`, `b` and `c` allow.
- **Owner:** `BoundWalk` in `specialize/sets/binds.rs`. What a bound ranges over is a domain, or parts joined to one value
  (`Joined`): a product or a record set. The loop has one bound for each part, the last fastest, which is TLC's order, and
  joins one member at a time. `product_factors` and `record_factors` evaluate the parts once, for a walk and for a
  set that has to be built.
- TLC lists such a set before it walks it (runs at `-maxSetSize` 11, 35, 36, 60 and 143), so the run counts
  the members and raises TLC's error past the limit (`charge_walk`), where no bound settles it first.
- The `SetRoom` type proposed here earlier is not written. The sets that are really built and pass 4,096 entries
  (`Cardinality` of a product of large counters, a map over one) are refused by v0.4.0 as well, so it would be new capability.

## 8. Widths of a layout (`Near512`): written
v0.4.0 fits `[i \in 1..2700 |-> i]` in 460 words and this branch needs 540. Two rules differ, and both can push a model past 512:
- **A width for each slot.** v0.4.0 gave each entry the width of its own bound. Here all entries share the widest.
- **First fit, widest first.** v0.4.0 put every leaf of the state in the first word with room, widest leaves first. Here
  leaves go in the order they are read, and one that would span two words leaves the rest of its word empty. 600 entries of
  `<<a 32-bit integer, a Boolean>>` take 600 words here and 310 there.

- **Owner:** `StateSchema::pack`, which already tried two orders and keeps the one with fewer words. It has a third: each slot's own
  width, every leaf placed first fit, widest first, as in v0.4.0. It is taken only where it saves a word, so other states
  and their code stay as they are.
- **Types.** `Slots<T>` in `schema/sort.rs` is what a sequence or function says of its slots: the form all share, which it
  dereferences to, and optionally each slot's own. Registers read the shared one. Only the
  placement and the state fields call `own()`. `Parts::Listed` is a placement whose leaves are not in a row.
- **An own form is the same kind of form as the shared one, with no part that holds more** (`VarRepr::narrows`), so the register always
  holds it. A side of an integer the analysis left open stays as all slots have it, since a retry widens that guess for all.
- **Own widths need no proof.** Every store is checked against its slot, so a wrong width is the typed stop and never a wrapped value.
  The seeded mutations of the analysis mutate own shapes too.
- **Where the widths come from.** `Shape::Fun` keeps the shape at each key (`own`) beside the one for all. `SYMMETRY` joins the shapes of
  the keys it swaps. A constructor over more than 256 members is read once for each of 64 runs of neighbouring keys.
- **The layout check** tests each leaf against every other, since the variables share words now.

## 9. The first size of a guessed set: written
- **Owner:** `Seen` in `analysis/shape/project.rs`. It keeps two readings of a variable: every shape before widening, which
  tells the range of its integers, and the initial states alone, which tell how large its sets and sequences start.
- A set of a few members drawn from many starts at Init's size plus room, and the retry grows it. How many members it could be
  drawn from says nothing about how many it has.
- Where the guess stops, the retry first tries one bit for each integer of a closed range, then a longer list.
- **The last step** (`Room::set_whole`). A set that outgrows 64 members goes whole into the run's arena. v0.4.0 held such a set as a handle
  only where the analysis knew its range to be too wide for bits. `schema::whole_sets` changes the *sort* to `Dynamic` with the bounds, so that every
  operator already takes the set by its handle. Changing only the storage was tried and declined: a register of 64 members cannot read a handle.
  With it, an interval with an end nothing bounds is made in the arena too (`ArenaOp::Interval`).
  Small sets keep the packed form, since only a search that stopped gets this step. Not on a GPU, which has no arena.

## 10. Values of many slots: written
- **Lowering.** `state/table.rs`: from 64 scalar slots on, the fields of a sequence or function are read, written and compared by
  one loop over a constant table of word, offset, mask and bounds, not by code for each slot. Packed sequences and maps with a presence
  keep their own code.
- **JIT.** A value of more than 64 scalars lives in memory and is copied by loops (`Val::Mem` in `crates/cranelift/src/lower.rs`).
  Its time was quadratic in the register allocator before.

## 11. How many parts get code of their own, and how many exist: written
`MAX_UNROLL` (4,096) answered two questions: how many members the compiler writes code for, and how many a value may have. Only the first is a matter of code size.

- **Code for each part:** `MAX_UNROLL`, unchanged. Above it `unrolled_sets`, `MemberTests` and `walked` choose a loop.
- **Parts a constant may have:** `MAX_LISTED`, which is the interpreter's own `LIST_LIMIT`. `INIT_LISTED` is deleted.
- A computed set over such a constant takes a bit for each member. `Universes::universe_room` owns how many bits: no more words than listing the members would take, and never more than `LIST_LIMIT` members.
- A filter over a large constant set is first decided at compile time, in every mode. Only if a test needs the state does it become a loop. The existing memo of probe answers remembers it, so a definition read in many places is decided once.
- `[i \in 1..n |-> e]` over a large `1..n` is a loop that appends. Its length is recorded as `n`, so `DOMAIN`, `Append` and `\o` after it have the right room.
- A length both operands prove is the room of `Append` and `\o`. Only a loop's accumulator, which may grow each turn, keeps the old cap.
- A loop that appends to a sequence or puts a key into a function does so in place (`Block::growth_of`). It copied the whole value each turn.
- An interval with two proven ends is as large as they say. The guess of 256 is left for an end nothing bounds.

- **Counting** (`specialize/sets/count.rs`). `Cardinality` of an interval, power set, function set, product or record set is worked out from the sizes of
  its parts, as TLC does. No member is listed. Past 32 bits it follows the integer policy of the run.
- **A filtered power set** (`narrowed_power` in `specialize/sets/filter.rs`). `{E \in SUBSET S : \A e \in E : P(e)}` is `SUBSET {e \in S : P(e)}`. It applies where `P`
  reads neither `E` nor the state and answers for every member of `S`. Where `P` fails on a member, the filter keeps its form, since TLC may never test that member.
- **Is it a set?** (`enumerable` in `specialize/sets.rs`). A bound over a value of varying kind asks the arena for its size first, which is TLC's error for a value
  that is no set. Before, the walk reached a conversion, which is a typed stop.

## 12. A value looked up in a set of another form: written
- **Field counts first** (`whole_record` in `specialize/sets/structure.rs`). TLC answers that a record of two fields is not one of three before it tests a field.
  Testing the fields both have gave a stop on a field of another kind.
- **One conversion** (`place_form` in `lower/walk/sets.rs`). A value looked up in a universe is brought to the form the universe holds, whatever its parts. Only parts that
  were sets were converted. A sequence longer than the universe's, or with an integer past its bits, is no member (`fits`), not an overflow.

## States of more than 512 words
Nothing here needs them: rows 9 and 10 need exactly 512 once the length is gone. The session that measures wider states
only has to keep `MAX_WORDS` in `crates/abi/src/lib.rs` the single limit. A layout past it must stay
`DeclineReason::LayoutLimit`, because the retry reads that as "no wider layout" and keeps the typed stop.
