# warpspec-tlc-value

This crate is TLC's runtime object model: `Value`, lazy sets, receiver-dependent
comparison, the standard modules, file I/O and the output formats. It builds on
`warpspec-value`, the canonical core, which holds TLC's order, printing and
operators for canonical values. No runner embeds this crate: the code a check
compiles links only the core, through `warpspec-intern`.

- `Value::to_canon` is the one way from the object model to canonical values. It
  admits a value only where its canonical form is TLC's answer, and declines
  (`AdmissionError::Decline`) otherwise: lazy sets (intervals too), values still in
  insertion order, functions TLC holds as a tuple or record while the canonical
  form holds another class, records whose fields are not identifiers, names whose
  rank in TLC's order is not yet known, and collections whose members do not all
  share one sort. It never forces a lazy value. A budget stop comes back as
  `AdmissionError::Stop`.
- `Fault::split` (in the core) sorts a failure into a `TlcError`, which TLC reports
  too and must be reproduced, a `Refusal`, where warpspec cannot answer, and a
  `ResourceStop`, such as a full table or the time limit. Only a `TlcError` may
  be caught as TLC's fault. A refusal or a stop never becomes a verdict.

## Source map

Start from the facade (`src/val.rs`, `src/formats.rs`), which lists its modules and holds
every public path.

| To change | Read |
|---|---|
| The forms a value has, and how each is built | `src/val.rs` |
| `=` and `<` as TLC's objects answer them | `src/val/compare.rs` |
| Equality, order and hashing of states and keys | `src/val/identity.rs` |
| `\in` and `\subseteq` | `src/val/member.rs` |
| The order `elements()` walks a set in | `src/val/iterate.rs`, `src/val/first.rs` |
| Listing a set or building a function | `src/val/convert.rs` |
| Sets kept unlisted, and what their listing has come to | `src/val/lazy.rs` |
| What TLC can tell about a set without listing it | `src/val/classify.rs` |
| `Cardinality` and the size TLC counts | `src/val/size.rs` |
| Sorting whose comparisons can fail | `src/val/sort.rs` |
| `DOMAIN` and application | `src/val/graph.rs`, `src/function.rs` |
| Time, memory and `-maxSetSize` limits | `src/val/budget.rs` |
| Printed text and JSON of a value | `src/val/write.rs` |
| Errors TLC defers until it prints or fingerprints | `src/val/report.rs` |
| The source a fault picks up as it leaves a value | `src/val/receiver.rs` |
| Functions and filters the evaluator owns | `src/val/closure.rs` |
| When a list TLC holds as written becomes sorted | `src/order.rs` |
| The class a call dispatches on | `src/runtime.rs` |
| JSON, CSV, SVG, ChiSquare and `Print` layout | `src/formats.rs`, `src/formats/` |

`src/order.rs` alone changes a list from written to normalized, and `src/val/lazy.rs` alone
changes what a set's listing has come to. Other modules ask them.

## When TLC converts a lazy set

- **Must hold:** until TLC converts a set in place, a walk of it meets every entry its parts
  walk, repeats included, and `-maxSetSize` bounds those entries rather than the set's members.
  After, every alias walks the sorted listing.
- **Enforced by:** `LazySet::conversion`, `converted` and `mark_converted` in `src/val/lazy.rs`. A
  held set answers for the set TLC holds. `walk` in `src/val/iterate.rs` is the only walk, for
  nested parts and for the set itself. Only sizing a set, fingerprinting it or comparing it as
  the receiver marks it, as `convertAndCache` does.
- **On failure:** too many entries are `Fault::Method`, TLC's exit 75. A speculative budget marks
  nothing.
- **A change reaches:** `src/val/convert.rs`, `src/val/size.rs`, `src/val/compare.rs`, the
  evaluator's own walks in `crates/interp/src/eval/members.rs`, and the flag a worker sends in
  `crates/interp/src/par/wire.rs`. The tests are in `src/val/tests.rs` and
  `crates/interp/tests/baseline_interp_core.rs`.

What a class does with a key or a set is `warpspec-value`'s `operation` table.
`src/function.rs` applies it to a value: `Value::fcn_kind` names the class,
`Value::key_refusal` gives the reason it rejects a key by kind, and `Value::select_slot`
looks the key up. A tuple and a record raise their refusal inside `select_slot`. A function on
an interval does not, because an evaluator may have built early a function TLC holds unbuilt,
so the evaluator asks `key_refusal` itself.

## Use

Use one interner and evaluation budget for all values in a check.

Use `Value::normalize_constant` before caching a definition. If a nested
comparison fails, this restores the order of all entries already visited.

Use `Value::with_print_copy` to print as TLC does. TLC copies a tuple, record or
function, whose own order stays as it was, and prints a set as it is, which
leaves what the set holds normalized. Use `Value::with_undone_copy` for a
comparison TLC does not make: `OrderLog::isolated` in `src/order.rs` undoes each
normalization made inside. An `EXCEPT` update takes `Order::copied`, the current
order with a normalization state of its own.

Use `Value::sharing_record` for records whose names one Java array holds. The
first of them that is normalized sorts the names under the others. A read of a
field that then stands beside another field's value is noted in `SharedNames`,
whose `check` refuses the answer. Use `Items::stored` for a walk that no answer
of TLC's depends on, which notes nothing.

- Use `Value::runtime_class`, `domain_form`, and `normalization` for TLC dispatch.
  A tuple and a function on the same integers can share their storage.
  `LazySet::source` reports whether TLC attaches a source to a fault.
- Use `Value::insertion_function` for a function built in key order supplied by
  the caller. `snapshot` reads the current order. `graph` reads canonical order.
  TLC comparison, equality, domain access and fingerprinting normalize shared
  functions. Rust structural equality and hashing leave the order unchanged.
- `function` owns TLC's function semantics. `Value::fcn_spec` gives the receiver
  class and key-order evidence. `Value::select_slot` and `Value::select` are
  TLC's lookup for every engine. `prepare_insertion` lays out the keys of a
  function built in insertion order by TLC's comparisons, and falls back to
  `Ord` only to store keys TLC cannot sort, whose error it keeps as
  `Order::Unsortable`. `Value::hash_runtime_identity` hashes the runtime
  snapshot, including nested keys and images. Normalization can change this
  hash. `Value::domain` raises a pending sort error as soon as TLC reads a
  domain it sorts. `Budget::for_storage` serves a comparison that only lays out
  storage: it raises the same errors but normalizes and converts nothing. Set
  equality compares every pair of members it reaches, even of a set compared
  with itself.
- Use `cmp`, `eq`, and `member` for fallible TLC operations. `Value::force`
  builds the outer value. `fingerprinted` in `src/order.rs` normalizes a value
  TLC has fingerprinted, and the values nested in it, in place and marks each
  set TLC lists on the way as converted. A speculative budget refuses a listing
  past `-maxSetSize` when the evaluator cannot tell if TLC will need that
  listing.
- Use `Value::to_tla_string` for strict printing and `module_argument` when
  constructing a Java module error. A printing error takes precedence.
  In a successor evaluation, an evaluation fault has exit code 75 and a
  module fault has exit code 255. A refusal supplies no verdict.
- `bags` evaluates Bags and FoldBag. `stdlib` supplies set, sequence, function,
  bitwise and vector clock operators. Callbacks receive arguments in TLC order.
  `formats` handles JSON, CSV, SVG, ChiSquare and pretty printing, one module each.
  `tlc_ext` supplies fingerprints, model values, AssertError and ToTrace.
  The caller owns file access and the evaluation of expressions.

`Lazy::Any` and `Lazy::Perms` are always available. Pass the check's interner
to `longest_common_prefix` for string results. Integer function keys print
in sorted order without changing the order seen by bag operators.

Use `Value::insertion_record` to retain JSON or CSV field order. A duplicate
CSV column name causes a refusal. Use `Items::snapshot_iter` to read values
in their current order. CSV output calls `Value::deep_normalize` before
formatting. SVG requires a record for each element and reads attributes in
snapshot order. `Value::tuple_items` converts an empty record to an empty
tuple without changing the original record.

The CBOR decoder keeps the order from TLC's duplicate check for set
members and function keys. It moves each value with its key. Repeating the
comparison in reverse can fail for a tuple and a longer record.

Use `Value::to_fcn_rcd` for Java operators that convert arguments to
functions. It materializes lazy functions and normalizes records in place.
An insertion-ordered function keeps its order. `Value::snapshot` reads the
current order without normalizing a record. Worker state equality treats
empty records and sequences as equal while preserving their classes for
operations that require exact identity.

CSVWrite reads arguments in tuple index order and normalizes only their
contents. Range normalizes the function domain and applies the set size
limit before removing duplicate images. Function snapshots with duplicate
keys are refused. Rust ordering places empty records and empty sequences
at the same position. Use the fallible `cmp` for TLA+ comparisons.

`LazyEval::fun_source` can supply the original function expression for
IsFiniteSet diagnostics when the domain cannot be enumerated. Without that
source, the diagnostic uses the opaque function label.

A cached function lambda keeps its runtime class. IsFiniteSet reports a
function error for that class even after evaluation builds its graph.
DOMAIN, Range and FoldFunction leave record fields in their current order.
Membership in function sets and permutation sets normalizes the candidate
before comparing domains. Rust collection order uses canonical entries and
ignores changes to snapshot order.

Use `Fault::message_provenance` to check whether TLCExt!AssertError can
compare an exception message. Only typed faults with verified text can
decide a match. The current exact cases are division by zero and zero
raised to zero. String-only diagnostics cause a refusal even if the text
matches. This restriction does not change a fault's exit classification.

Deep normalization visits a lazy function's domain and a permutation
set's base. CSVWrite therefore updates shared record order inside both.
Permutation membership checks domain size before requiring integer keys
for interval functions and tuples. ChiSquare converts both arguments
before reading the counts. TLCFP uses the same interval size check as
other value operations.

PointOnLine checks argument types before reading coordinates. A missing
coordinate is a module error. A coordinate of the wrong type is an
evaluation error. ChiSquare accepts Java hexadecimal significances down
to the smallest positive double and rejects repeated signs.

Binary union copies the left enumeration in written order and enumerates
the right operand. A symbolic permutation set has TLC's enumeration
class before its items are stored. Use `Value::members` to obtain those
items when `set_enum_items` returns `None`.

Concrete values can have different tuple lengths, record fields or
function domains. A linear scan checks their order. If necessary, a
stable sort orders indices so the first equal member keeps its domain
form. If a comparison fails, the original order remains available for
TLC's binary insertion algorithm.

Literals with untyped model values, lazy values or unnormalized members
keep their written order, including inside tuples and records. Membership
asks each stored member whether it equals the incoming value. After
Cardinality or fingerprinting lists the set, binary search asks the
incoming value to compare itself with the stored member. This change
can force a lazy function. Permutations share this state across aliases.
Adding one untyped model value to a listed set of such values keeps
the new member last until listing. Even a duplicate starts a new
membership scan. Removing a member keeps the listed order.
Worker messages preserve both orders. Fingerprinting also forces the
members themselves. BagToSet checks deferred key errors and normalizes
keys it compares without changing the bag's iteration order.
