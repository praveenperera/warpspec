# warpspec-value

The canonical value core: immutable TLA+ values in their one normalized form, TLC's order
and equality where they are proven to be TLC's, printing, and TLC's operators. It has no
dependencies, so every runner a check compiles embeds this crate's own sources and manifest,
and nothing else of warpspec's values. `warpspec-intern` builds its arena on it; the TLC
object model (`warpspec-tlc-value`) builds on it too and reaches it through
`Value::to_canon`.

- A value proves its representation valid. Compound values are built only from checked
  collections (`CheckedSet`, `CheckedSeq`, `CheckedFields`, `CheckedGraph`), whose members or
  keys are strictly ordered, unique and of one sort across the whole collection. A store's
  constructors for compound values take a `Sealed` token that only the core makes.
- A comparison proves its operands comparable. `cmp` and `eq` take a `ComparablePair`, made
  only where the operands' sorts join; there they agree with TLC's `compareTo` and `equals`
  whichever operand is the receiver. A pair of kinds TLC never compares, a Boolean, integer
  or string against a value of another kind, is TLC's error whichever is the receiver
  (`OpFault::KindClash`, from `Sorts::clash`); so is a probe of such a kind into a set or a
  function's keys. Any other pair is declined (`Decline`), never reported as TLC's error.
  Sequences, records and other functions keep apart in their sorts and meet only at the
  empty function, so a set holding a tuple and a function on other keys is declined even
  where TLC sorts it, and so is a set of two kinds, which TLC may search in insertion order.
- `EXCEPT` declines a key wherever the classes TLC may hold the function in part on it: an
  untyped model value on a sequence or record, and any non-integer key on
  `<<>>`. TLC fails there on a
  tuple or record but leaves a function with the same graph as it is. `operation` states
  which classes those are, and `GraphDomain::agree_at` decides.
- Operands, field names and collections of another store are declined before the store
  reads their sorts or ranks (`Store::owns`, `Store::owns_str`).
- Operators return `OpError`: TLC's own error (`OpFault`), a decline, or a store's limit
  (`ResourceStop`). A caller that cannot carry the three apart must not report a decline or a
  stop as TLC's error: the intern arena keeps the first one it meets for the run to read.
- Strings and model values compare by their rank in TLC's table of names (`NameTable`). A
  name gets a rank once, and a name ranked after the table first made one of its own is
  declined, since TLC's rank for it is not known. A rank TLC gives stops at `i32::MAX`, as
  TLC numbers its names with Java `int`s, leaving the ranks above for names the table makes.
- `Read`, `Store` and `Build` describe where values live: the intern arena holds them as
  handles, and `Tree` holds `CanonValue`s as owned trees. Order, printing (`write_tlc`) and
  operators (`ops`) are written once over any store.

`error`, `integer`, `kind` and `text` hold what every evaluator shares: TLC's faults and
their classification, its 32-bit integer rules, value kinds and how they clash, and string
literal printing.

## Where a rule lives

| Question | Owner |
|---|---|
| What TLC's function and set classes do that equality cannot tell | `src/operation.rs` |
| Which kinds of value compare, and which pairs are TLC's error | `src/kind.rs`, `src/canon/order.rs` |
| The operators on canonical values | `src/canon/ops.rs` |
| Which collections are valid canonical values | `src/canon/checked.rs` |
| TLC's faults, refusals and resource stops | `src/error.rs` |
| 32-bit integer rules | `src/integer.rs` |
| Entries a growing set is charged | `src/entries.rs` |

`src/operation.rs` reads no value. It names how a definition binds its argument (`Binder`),
the class that receives a call (`FcnKind`), the kinds of key each class refuses
(`KeyRefusal`), how a lookup visits keys (`LookupStrategy`), what a key outside the domain
does (`Access`) and which uses sort a set (`SetUse`). An evaluator that holds TLC's objects
reads the rule for the object it holds. One that holds only canonical values asks
`GraphDomain::agree_at` first and declines where it says no.
`crates/tlc-value/tests/operation_rules.rs` checks the table against both.
