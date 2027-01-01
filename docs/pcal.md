# The Rust PlusCal translator

`warpspec pcal` translates PlusCal to TLA+ without Java. The [Rust translator](../crates/pcal/src/) ports `pcal.trans` 1.12 from the [TLA+ tools](https://github.com/tlaplus/tlaplus), including the translation checksums and configuration file.

## Using it

```sh
warpspec pcal Spec.tla                 # translate, keep Spec.old, write Spec.cfg
warpspec pcal -wf -termination Spec    # use the single-dash aliases
warpspec pcal --nocfg --noold Spec.tla
warpspec pcal --check Spec.tla         # exit 1 if the translation is out of date
warpspec pcal --json Spec.tla          # one JSON object on stdout
```

Pass `Spec` or `Spec.tla`. If the name contains a dot, include the extension, as in `S.copy.tla`. The translator reads the algorithm in a `(* --algorithm ... *)` or `(* --fair algorithm ... *)` comment. Both P-syntax (`begin`/`end`) and C-syntax (braces) work.

A normal run rewrites the module even if the translation is unchanged. It replaces the text between `\* BEGIN TRANSLATION` and `\* END TRANSLATION`, adding the markers after the algorithm comment if needed. It saves the original as `Spec.old` unless you pass `--noold`.

Unless you pass `--nocfg`, the translator then writes `Spec.cfg`. It preserves the section starting at `\* Add statements after this line.` or puts the whole existing file below a new delimiter. Above it, the translator adds `SPECIFICATION Spec` unless already present, `PROPERTY Termination` with `--termination`, and `CONSTANT defaultInitValue = defaultInitValue` for uninitialized variables. If reading the configuration fails with permission denied, the translator leaves it alone and prints a message. Other read errors, such as a directory at that path, fail the command.

Use `--check` in CI with the same translation options. It compares the entire regenerated module, including line endings, with the file on disk. It writes nothing and never reads or checks the `.cfg`. A stale translation exits 1 and the text output suggests a repair command.

Choose at most one of `--wf`, `--sf`, `--wf-next` and `--nof`.

A `PlusCal options (...)` statement anywhere in the module adds options, as it does for pcal.trans. The first fairness option there overrides the command line. A malformed statement is reported and the module is still translated, with the options read before the error, as pcal.trans does. A `spec` or `myspec` option there is refused, since the port does not run TLC.

| Option | pcal.trans | Meaning |
| --- | --- | --- |
| `--wf` | `-wf` | Weak fairness of each process's next-state action |
| `--sf` | `-sf` | Strong fairness of each process's next-state action |
| `--wf-next` | `-wfNext` | Weak fairness of the whole next-state action |
| `--nof` | `-nof` | No fairness, even with `-termination` |
| `--termination` | `-termination` | Add `PROPERTY Termination` to the `.cfg`; the default fairness becomes `-wf` |
| `--nocfg` | `-nocfg` | Do not write the `.cfg` |
| `--noold` | `-noold` | Do not keep the old text as `.old` |
| `--label` | `-label` | Add missing labels instead of reporting them |
| `--report-labels` | `-reportLabels` | Add missing labels and list them |
| `--label-root ROOT` | `-labelRoot ROOT` | Name added labels `ROOT1`, `ROOT2`, ... (default `Lbl_`) |
| `--line-width N` | `-lineWidth N` | The width translated lines try to fit, at least 60 (default 78) |
| `--no-done-disjunct` | `-noDoneDisjunct` | No stuttering step once every process is done |
| `--pcal-version V` | `-version V` | The PlusCal version the algorithm is written for |
| `--check` | | Check the module without writing files |
| `--json` | | Print one JSON object instead of lines of text |

pcal.trans's TLC-driven modes (`-spec`, `-myspec`, `-spec2`, `-myspec2`), `-writeAST`, `-debug` and `-unixEOL` are not supported; files are always written with `\n` line ends.

### JSON and errors

`--json` writes one object to stdout. A completed translation includes `file`, `ok` and `messages`.

- A normal run adds `changed` for the module and the paths `old` and `cfg`. A path is `null` if the file was skipped.
- A check adds `up_to_date`. A stale module sets both `ok` and `up_to_date` to `false` and has no `error` object.
- An error returns `file`, `ok: false` and a nested `error` with `kind`, `message`, `file`, `line` and `column`. Unavailable locations are `null`. The kinds are `options`, `layout`, `tokenize`, `parse`, `symbol_table`, `translate`, `unsupported`, `bug` and `io`.

Text errors with a position use `Spec.tla:LINE:COL: error: MESSAGE`. When loading a module, `warpspec sany` can report a parse error if it cannot process the algorithm comment. A stale recorded checksum produces a warning. Use `pcal --check` to catch edits even when the module has no checksums.

## How the port is laid out

Each module ports one or two of pcal.trans's classes and keeps their control flow, so a difference from pcal.trans can be traced to the Java line it came from:

| Module | pcal.trans |
| --- | --- |
| `crates/pcal/src/trans.rs` | `trans.performTranslation`, `PCalTLAGenerator`, the checksum line and the `.cfg` |
| `crates/pcal/src/char_reader.rs` | `PcalCharReader` |
| `crates/pcal/src/tokenize.rs`, `crates/pcal/src/builtin_symbols.rs` | `Tokenize`, `PcalBuiltInSymbols` and the parts of tla2tex's symbol tables they use |
| `crates/pcal/src/parse.rs` | `ParseAlgorithm`: parsing, macro expansion, label checking and added labels |
| `crates/pcal/src/symtab.rs` | `PcalSymTab`: declarations and the renaming that keeps names apart |
| `crates/pcal/src/fix_ids.rs` | `PcalFixIDs` |
| `crates/pcal/src/translate.rs` | `PcalTranslate.Explode` |
| `crates/pcal/src/tlagen.rs` | `PcalTLAGen`: the TLA+ text |
| `crates/pcal/src/expr.rs`, `crates/pcal/src/token.rs`, `crates/pcal/src/ast.rs` | `TLAExpr`, `TLAToken`, `Region`, `PCalLocation`, `AST` |

pcal.trans keeps its state in static fields; the port keeps it in a context value per stage, so one process can translate many modules. Its untyped vectors become typed fields; statement sequences stay `Vec<Stmt>` because pcal.trans changes what a sequence holds as parsing proceeds. pcal.trans shares expressions and AST nodes by reference. Inside one expression the port does too: a line's anchor, the token it lines up under, is a shared token, so widening an earlier line moves the later ones as in pcal.trans. Across nodes it copies, and each stage reproduces the in-place updates pcal.trans makes visible elsewhere, such as the symbol table seeing renamed declarations.

The `chksum(pcal)` in the `BEGIN TRANSLATION` line is the CRC-32 of pcal.trans's `AST.toString()` after translation, so `crates/pcal/src/ast.rs` prints the AST exactly as that method does, including its indentation stack. `chksum(tla)` is the CRC-32 of the translation's lines joined. A line with no checksums gets none, and one with `\in STRING` keeps it, as with pcal.trans. The Toolbox's TLA+-to-PlusCal source mapping (`TLAtoPCalMapping`) is not ported, since it never changes the text.

## Parity with pcal.trans

Run `cargo xtask verify pcal-parity` with Java and `tools/tla2tools.jar` installed. It finds PlusCal algorithms in `corpus/examples` and `specs`, translates each with both translators and writes `results/pcal/parity.tsv`. Use `--tools DIR` for a different JAR directory and `--tsv PATH` for a separate report.

By default, a module passes if both translators produce identical module and configuration bytes or both refuse it. With `--sany --tlc`, different bytes also pass if SANY accepts both translations and TLC checks both to the same verdict and state counts. Two parse failures or two incomplete checks cannot establish that agreement. A failed comparison exits 1 unless you pass `--no-fail`.

Repeat `--extra DIR` to add directories or `--only TEXT` to select paths containing any of the given strings. The defaults are four concurrent modules (`--jobs 4`) and 60 seconds per TLC run (`--tlc-timeout 60`). Use `--no-cache` to rerun the oracle instead of reusing `target/pcal-oracle-cache`.

On 2026-12-03, against pcal.trans 1.12 from `tla2tools.jar` (rev `40a7882`), all 125 modules matched under the parity rules. These were the 40 PlusCal modules in `corpus/examples` (`specs` holds none) and the 85 in the TLA+ tools' `test-model/pcal`, run as `--extra`. The oracle translates 124 of them, and both translators refuse the remaining one, `bug-05-12-10.tla`, with the same message. With `--sany --tlc --tlc-timeout 180`, SANY accepted both translations of 123 of them and rejected both of `DiningPhilosophers2.tla`, which TLC therefore never checked. TLC checked 96 to the same verdict and state counts. It stopped on 24 before checking, the same way for both translations, because their `.cfg` gives no value to a constant, and 3 (`BPConProof.tla`, `PConProof.tla` and `AddTwo.tla`) ran past the limit, as they did with 600 seconds. See the [parity report](../results/pcal/parity.tsv). A further 500 modules, made by blanking a line, deleting or doubling a token, or swapping two adjacent lines inside these algorithms, also matched. Of these, 229 translated identically and both translators refused 271 with the same message.

`crates/pcal/tests/` holds the tests that need no Java: small PlusCal modules with pcal.trans's output beside them, and, when the corpus is checked out, a manifest of the SHA-256 of pcal.trans's output for each corpus module that the port must reproduce.
