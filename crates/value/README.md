# warpspec-value

Use one interner and evaluation budget for all values in a check.

- Use `Value::runtime_class`, `domain_form`, and `normalization` for TLC dispatch.
  A tuple and a function on the same integers can share their storage.
  `LazySet::source` reports whether TLC attaches a source to a fault.
- Use `Value::insertion_function` for a function built in key order supplied by
  the caller. `snapshot` reads the current order. `graph` reads canonical order.
  TLC comparison, equality, domain access and fingerprinting normalize shared
  functions. Rust structural equality and hashing leave the order unchanged.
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

The optional `symbolic` feature adds `Lazy::Any` and `Lazy::Perms`. Cargo
unifies features across consumers. Enable it only when all consumers in a
build handle these variants in exhaustive matches. Test the extended API with
`cargo test --locked -p warpspec-value --features symbolic`.
