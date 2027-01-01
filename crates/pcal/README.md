# warpspec-pcal

A port of `pcal.trans`, TLC's PlusCal translator, that writes the same text. `docs/pcal.md`
describes the command and the compatibility it keeps.

## Entry points

| To | Call |
| --- | --- |
| Translate a module's text in memory | `translate_source` in `src/lib.rs` |
| Rewrite a file and its `.cfg` | `translate_file` in `src/file.rs` |
| Read the translation as one module | `Translation::text` in `src/trans.rs` |
| Find the source line a translated line came from | `SourceMap::origin` in `src/trans.rs` |

`perform_translation` in `src/trans.rs` runs the stages in order:

| Stage | Owner |
| --- | --- |
| Find the algorithm, remove comments and read its options | `src/trans.rs`, `src/parse/source.rs` |
| Parse the algorithm | `src/parse.rs`, `src/parse/statements.rs`, `src/parse/declarations.rs` |
| Expand macros | `src/parse/macros.rs` |
| Check labels and add missing ones | `src/parse/labels.rs` |
| Rename clashing symbols | `src/symtab.rs`, `src/fix_ids.rs` |
| Turn control flow into `pc` and `stack` assignments | `src/translate.rs` |
| Write `Init`, `Next` and the variables | `src/tlagen/declarations.rs` |
| Write each label's action | `src/tlagen/statements.rs`, `src/tlagen/changed.rs` |
| Write `Spec` and its fairness | `src/tlagen/fairness.rs` |
| Place the translation and its checksums | `src/trans.rs`, `src/checksum.rs` |

The crate does not depend on `warpspec-syntax`. A caller that checks the translation passes its
text to `Snapshot::translate_root`, so the loader reads it as it reads any module.

## Tests

`tests/golden.rs` compares each module in `tests/fixtures` with what pcal.trans wrote for it and
checks the source map. `tests/corpus.rs` does so over the corpus by digest, and
`tests/macro_returns.rs` covers returns inside macros. `src/parse/tests.rs` and
`src/tlagen/tests.rs` compare single stages with pcal.trans's own classes.
