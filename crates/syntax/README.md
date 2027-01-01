# warpspec-syntax

The TLA+ front end: a port of SANY that reads a spec's files, checks them as SANY does and
lowers them to the tree the engines evaluate. It also parses TLC's `.cfg` files. It decides
nothing about evaluation; `warpspec-sema` does. `docs/syntax.md` describes the behavior it
matches and how it is compared with SANY.

## Entry points

| To | Call |
| --- | --- |
| Read a spec's files once and ask about them | `Snapshot` in `src/snapshot.rs` |
| Put a PlusCal translation in the root module's place | `Snapshot::translate_root` |
| Parse, load and check a spec | `Snapshot::check`, or `check_file` in `src/lib.rs` |
| Parse one module's text | `parse` in `src/lib.rs` |
| Parse a `.cfg` | `cfg::parse` in `src/cfg.rs` |
| Lower a parsed module | `lower::lower` in `src/lower.rs` |
| Read the checked semantic graph | `Checked::spec` in `src/resolved.rs` |

## Who decides what

| Rule | Owner |
| --- | --- |
| Which file a module name finds, and where it came from (`ModuleOrigin`) | `src/sema/load.rs` |
| Which names a module can see while the loader looks for the next file | `src/sema/load/context.rs` |
| Circular modules and the order files are analyzed in | `src/sema/load/order.rs` |
| The standard modules built in, parsed once per thread | `src/sema/load/standard.rs` |
| A module copied out of the root file's own text | `src/sema/load/extract.rs` |
| The PlusCal fault SANY reports as a parse error | `src/sema/load/pcal.rs` |
| Whether two texts are the same module (`same_module_text`) | `src/lib.rs` |
| Which inputs may be opened, and how often (`ReadPolicy`) | `src/snapshot.rs` |
| Duplicate names, arities and instances | `src/sema/generate.rs` |
| SANY's levels | `src/sema/level.rs` |
| Instances and their substitutions in the lowered tree | `src/lower/instance.rs`, `src/lower/pinst.rs` |

The parser (`src/parser.rs`) splits by grammar: `src/parser/cursor.rs` holds the token stream,
and `src/parser/decl.rs`, `src/parser/expr.rs`, `src/parser/instance.rs` and
`src/parser/proof.rs` hold the forms of those names.
The lowered tree's types are in `src/lower/tree.rs` and its walks in `src/lower/walk.rs`.

## Tests

`tests/parse.rs`, `tests/sema.rs`, `tests/lower.rs`, `tests/cfg.rs`, `tests/resolved.rs`,
`tests/intern.rs` and `tests/same_text.rs` each cover the module of that name. Loading from a
snapshot is tested in `src/snapshot.rs`.
