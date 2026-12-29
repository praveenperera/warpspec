# The Rust PlusCal translator

`crates/pcal/` is `warpspec-pcal`, a PlusCal translator written in Rust that needs no Java. It is a port of `pcal.trans` 1.12, the translator in the [TLA+ tools](https://github.com/tlaplus/tlaplus) (rev `40a7882`, the `tla2tools.jar` 2.0 build of 2026-11-28 that the oracle scripts use). The goal is to write exactly the text pcal.trans writes: the same translation, the same checksums and the same `.cfg`. `warpspec pcal` runs it.

## Using it

```sh
warpspec pcal Spec.tla                 # translate, keep Spec.old, write Spec.cfg
warpspec pcal -wf -termination Spec    # pcal.trans's options work as written
warpspec pcal --nocfg --noold Spec.tla
warpspec pcal --check Spec.tla         # exit 1 if the translation is out of date
warpspec pcal --json Spec.tla          # one JSON object on stdout
```

Like pcal.trans, `warpspec pcal` reads the algorithm in the module's `(* --algorithm ... *)` or `(* --fair algorithm ... *)` comment, in either syntax (P-syntax with `begin`/`end`, or C-syntax with braces). It replaces whatever lies between the `\* BEGIN TRANSLATION` and `\* END TRANSLATION` lines with the new translation, or adds both lines after the comment when the module has none. It renames the old file to `Spec.old` unless `--noold` is given, and writes `Spec.cfg` unless `--nocfg` is given. Both names are the module's path without `.tla`, so `S.copy.tla` gets `S.copy.old` and `S.copy.cfg`. A `.cfg` without read permission is left as it is, with a message; one that cannot be read for another reason, such as a directory of that name, is an error. The `.cfg` keeps everything from the line `\* Add statements after this line.` on (or the whole existing file, under a new delimiter line, when it has none) and puts `SPECIFICATION Spec`, `PROPERTY Termination` with `-termination` and `CONSTANT defaultInitValue = defaultInitValue` when a variable has no initial value above it. An existing `SPECIFICATION` line is kept rather than duplicated.

A `PlusCal options (...)` statement anywhere in the module adds options, as it does for pcal.trans. A fairness option there replaces the command line's. A malformed statement is reported and the module is still translated, with the options read before the error, as pcal.trans does. A `spec` or `myspec` option there is refused, since the port does not run TLC.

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
| `--check` | | Translate in memory and exit 1 if the file's text would change; write nothing. The hint it prints repeats the run's options |
| `--json` | | Print one JSON object instead of lines of text |

pcal.trans's TLC-driven modes (`-spec`, `-myspec`, `-spec2`, `-myspec2`), `-writeAST`, `-debug` and `-unixEOL` are not supported; files are always written with `\n` line ends.

Errors print as `Spec.tla:LINE:COL: error: MESSAGE` when the message names a position, with pcal.trans's message text. With `--json` the error is an object with `kind` (`options`, `layout`, `tokenize`, `parse`, `symbol_table`, `translate`, `unsupported`, `bug`, or `io` for a file that cannot be read or written), `message`, `file`, `line` and `column`. A successful run's object has `file`, `ok`, `changed`, `old`, `cfg` and `messages`, or `up_to_date` with `--check`.

## How the port is laid out

Each module ports one or two of pcal.trans's classes and keeps their control flow, so a difference from pcal.trans can be traced to the Java line it came from:

| Module | pcal.trans |
| --- | --- |
| `trans.rs` | `trans.performTranslation`, `PCalTLAGenerator`, the checksum line and the `.cfg` |
| `char_reader.rs` | `PcalCharReader` |
| `tokenize.rs`, `builtin_symbols.rs` | `Tokenize`, `PcalBuiltInSymbols` and the parts of tla2tex's symbol tables they use |
| `parse.rs` | `ParseAlgorithm`: parsing, macro expansion, label checking and added labels |
| `symtab.rs` | `PcalSymTab`: declarations and the renaming that keeps names apart |
| `fix_ids.rs` | `PcalFixIDs` |
| `translate.rs` | `PcalTranslate.Explode` |
| `tlagen.rs` | `PcalTLAGen`: the TLA+ text |
| `expr.rs`, `token.rs`, `ast.rs` | `TLAExpr`, `TLAToken`, `Region`, `PCalLocation`, `AST` |

pcal.trans keeps its state in static fields; the port keeps it in a context value per stage, so one process can translate many modules. Its untyped vectors become typed fields; statement sequences stay `Vec<Stmt>` because pcal.trans changes what a sequence holds as parsing proceeds. pcal.trans shares expressions and AST nodes by reference. Inside one expression the port does too: a line's anchor, the token it lines up under, is a shared token, so widening an earlier line moves the later ones as in pcal.trans. Across nodes it copies, and each stage reproduces the in-place updates pcal.trans makes visible elsewhere, such as the symbol table seeing renamed declarations.

The `chksum(pcal)` in the `BEGIN TRANSLATION` line is the CRC-32 of pcal.trans's `AST.toString()` after translation, so `ast.rs` prints the AST exactly as that method does, including its indentation stack. `chksum(tla)` is the CRC-32 of the translation's lines joined. A line with no checksums gets none, and one with `\in STRING` keeps it, as with pcal.trans. The Toolbox's TLA+-to-PlusCal source mapping (`TLAtoPCalMapping`) is not ported, since it never changes the text.

## Parity with pcal.trans

`cargo xtask verify pcal-parity` finds every `.tla` file under `corpus/examples` and `specs` that holds an algorithm, translates it with `warpspec-pcal` and with pcal.trans (`tools/tla2tools.jar`, a dev-time oracle only), and compares the rewritten modules and the `.cfg` files byte for byte. A module both translators refuse counts as a match. `--extra DIR` adds a directory, such as the TLA+ tools' own `test-model/pcal`. `--sany` parses both translations with SANY, and `--tlc` model-checks both with TLC using the `.cfg` each translator wrote and compares the verdicts and state counts, so a byte difference could be told apart from a semantic one. It writes `results/pcal/parity.tsv` and exits 1 if a module has no byte parity, unless SANY accepted both translations and TLC checked both to the same verdict and state counts. Two translations that both fail to parse, or that TLC stops on before checking, do not count as matching. Oracle runs are cached under `target/pcal-oracle-cache`.

On 2026-12-03, against pcal.trans 1.12 from `tla2tools.jar` (rev `40a7882`), all 125 modules matched byte for byte. These were the 40 PlusCal modules in `corpus/examples` (`specs` holds none) and the 85 in the TLA+ tools' `test-model/pcal`, run as `--extra`. The oracle translates 124 of them, and both translators refuse the remaining one, `bug-05-12-10.tla`, with the same message. With `--sany --tlc --tlc-timeout 180`, SANY accepted both translations of 123 of them and rejected both of `DiningPhilosophers2.tla`, which TLC therefore never checked. TLC checked 96 to the same verdict and state counts. It stopped on 24 before checking, the same way for both translations, because their `.cfg` gives no value to a constant, and 3 (`BPConProof.tla`, `PConProof.tla` and `AddTwo.tla`) ran past the limit, as they did with 600 seconds. The results are in `results/pcal/parity.tsv`. A further 500 modules, made by blanking a line, deleting or doubling a token, or swapping two adjacent lines inside these algorithms, also matched byte for byte: 229 translated identically, and both translators refused 271 with the same message.

`crates/pcal/tests/` holds the tests that need no Java: small PlusCal modules with pcal.trans's output beside them, and, when the corpus is checked out, a manifest of the SHA-256 of pcal.trans's output for each corpus module that the port must reproduce.
