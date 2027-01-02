# One rule for comparing any two values

## Owner

`compare(store, receiver, arg)` in `crates/value/src/canon/order.rs` walks two canonical values as TLC's `equals` and `compareTo` do and returns a closed type:

| `Compared` | Meaning |
|---|---|
| `Less`, `Equal`, `Greater` | TLC's answer |
| `Fails` | TLC raises an error |
| `Unfixed` | The answer depends on which Java class holds a value |

Only `Unfixed` lets a caller refuse. The first value is the receiver, since TLC's answer can change with the operands swapped (`[a |-> x] = <<1, k>>` fails, `<<1, k>> = [a |-> x]` is FALSE).

The walk checks kinds first, then sizes, then parts up to the first that differs. An untyped model value compares with everything. Values whose sorts join take the fast path they took before.

## Functions

TLC holds a function as a tuple, a record, a listed function or a function on an interval. A canonical value does not say which. The walk goes over every pair of classes its domain allows; if all agree that is the answer, else it is `Unfixed`. A store may state which classes its program can build (`Held`), which leaves fewer.

## Sets

`ValueVec.sort` is an insertion sort, and each pair adjacent in its output was compared directly. So if two values adjacent in TLC's order never compare, every sort fails whatever the order of the members. `Sorting` is:

| `Sorting` | Meaning |
|---|---|
| `Succeeds` | Every pair compares, so every order gives one result |
| `Fails` | Two neighbours never compare |
| `Unfixed` | Only a pair further apart fails, or a pair fails in one direction, so the order written decides |

TLC raises nothing for a set it never sorts. Such a set is a value of its own, `Node::Unsorted`. A consumer that lists, counts, compares or stores it raises TLC's error; `\in` walks it from the start, as TLC does.

## Searching a set

TLC searches a sorted set in halves with the element as receiver, and an unsorted one in order with the member as receiver. Which one it holds depends on what ran before, so a shared set answers only where both agree. A set literal evaluated afresh is known to be unsorted and is searched as written.

## Deleted

`ComparablePair`, `Probe`, `structural_clash`, `unjoined` and `Sorts::clash`, which each made the decision for themselves.
