# warpspec-value

This crate owns TLC's value semantics. Its canonical core (`canon`, `error`,
`integer`, `kind`, `text`) has no dependencies. `warpspec-intern` builds on it
with default features off, so every runner gets the same order, equality,
operators and printing as the evaluator. The default `object-model` feature adds
`Value`, lazy sets, the standard modules and file I/O.

- `canon::Store` and `canon::Build` describe where canonical values live. The
  intern arena holds them as handles, and `CanonValue` holds them as owned trees.
  TLC's `compareTo`, `equals`, printing and operators are written once in
  `canon` and run on both.
- `Value::to_canon` is the only way from the object model to canonical values.
  It refuses with `IdentitySensitive` when the answer depends on TLC's heap
  history: lazy sets (intervals too), unnormalized insertion order, members
  that TLC's order cannot compare pairwise, and Java classes that the canonical
  form doesn't keep. `CanonValue::to_value` converts back to a value with the
  same runtime identity.
- `Fault::split` sorts a failure into a `TlcError`, which TLC reports too and
  must be reproduced, a `Refusal`, where warpspec cannot answer, and a
  `ResourceStop`, such as a full table or the time limit. Only a `TlcError` may
  be caught as TLC's fault. A refusal or a stop never becomes a verdict.


Use one interner and evaluation budget for all values in a check.

Use `Value::normalize_constant` before caching a definition. If a nested
comparison fails, this restores the order of all entries already visited.

Use `list::isolated_order` around speculative evaluations that share values
with the caller. Comparisons can change the order seen inside the evaluation.
The caller sees the original order when the evaluation ends. An `EXCEPT`
update copies the current order and keeps its own normalization state.

- Use `Value::runtime_class`, `domain_form`, and `normalization` for TLC dispatch.
  A tuple and a function on the same integers can share their storage.
  `LazySet::source` reports whether TLC attaches a source to a fault.
- Use `Value::insertion_function` for a function built in key order supplied by
  the caller. `snapshot` reads the current order. `graph` reads canonical order.
  TLC comparison, equality, domain access and fingerprinting normalize shared
  functions. Rust structural equality and hashing leave the order unchanged.
- `function` owns TLC's function semantics. `Value::fcn_spec` gives the receiver
  class and key-order evidence. `Value::select_slot` and `Value::select` are TLC's
  lookup for every engine. `Items::normalized_graph` and `tlc_order` lay out keys
  by TLC's comparisons, never by `Ord`. `Value::same_runtime_identity` tells
  equal values TLC holds apart. `Value::hash_runtime_identity` hashes the
  same snapshot, including nested keys and images. Normalization can change
  this hash. `Value::domain` and `Items::listed_domain` share the rule that
  raises a pending sort error as soon as TLC reads the domain.
  `Budget::with_storage_sets` serves a caller that
  holds sets sorted by `Ord`: set comparisons, including one against a described
  set, sort them as TLC does first. Set equality compares every pair of members
  it reaches, even of a set compared with itself.
- Use `cmp`, `eq`, and `member` for fallible TLC operations. `flat_comparable`
  identifies values that permit structural equality without forcing.
  `Value::force` builds the outer value. `normalized_for_fingerprint` also
  processes nested values. A speculative budget refuses a listing past
  `-maxSetSize` when the evaluator cannot tell if TLC will need that listing.
- Use `Value::to_tla_string` for strict printing and `module_argument` when
  constructing a Java module error. A printing error takes precedence.
  In a successor evaluation, an evaluation fault has exit code 75 and a
  module fault has exit code 255. A refusal supplies no verdict.
- `bags` evaluates Bags and FoldBag. `stdlib` supplies set, sequence, function,
  bitwise and vector clock operators. Callbacks receive arguments in TLC order.
  `formats` handles JSON, CSV, SVG, ChiSquare and pretty printing.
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
