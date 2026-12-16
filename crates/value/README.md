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
  whichever operand is the receiver. Any other pair is declined (`Decline`), never reported
  as TLC's error. Sequences, records and other functions keep apart in their sorts and meet
  only at the empty function, so a set holding a tuple and a function on other keys is
  declined even where TLC sorts it.
- Operators return `OpError`: TLC's own error (`OpFault`), a decline, or a store's limit
  (`ResourceStop`). A caller that cannot carry the three apart must not report a decline or a
  stop as TLC's error: the intern arena keeps the first one it meets for the run to read.
- Strings and model values compare by their rank in TLC's table of names (`NameTable`). A
  name gets a rank once, and a name ranked after the table first made one of its own is
  declined, since TLC's rank for it is not known.
- `Read`, `Store` and `Build` describe where values live: the intern arena holds them as
  handles, and `Tree` holds `CanonValue`s as owned trees. Order, printing (`write_tlc`) and
  operators (`ops`) are written once over any store.

`error`, `integer`, `kind` and `text` hold what every evaluator shares: TLC's faults and
their classification, its 32-bit integer rules, value kinds and how they clash, and string
literal printing.
