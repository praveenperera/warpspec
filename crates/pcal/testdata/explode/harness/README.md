# Oracle harness for the explode fixtures

The `.oracle` files one directory up are pcal.trans 1.12's own results, which the tests in
`src/translate/tests.rs` compare against the port stage by stage.

`PCalTLAGenerator.java` is pcal.trans's class of that name with dump calls added, and
`AstDump.java` writes the parsed AST as an s-expression. Put the compiled classes ahead of
`tla2tools.jar` on the classpath and they replace the jar's `PCalTLAGenerator`.

```sh
TLA2TOOLS_JAR=/path/to/tla2tools.jar JAVAC=/path/to/jdk17/bin/javac \
  cargo xtask pcal-oracle crates/pcal/testdata/explode/harness/specs/T1.tla \
    crates/pcal/testdata/explode/T1.oracle
```

`T1`..`T9` come from small specs written to cover renaming, labeled `if` and `either`,
calls, returns from macros, `while TRUE`, and the omitted `pc`. `T8` is `T7` translated with
`FORCE_OMIT_PC=1`, since the parser never leaves the `pc` omitted when labels are nested. The
other fixtures come from pcal.trans's `test-model/pcal` specs and the TLA+ examples corpus.

To check a whole directory of fixtures:
`PCAL_ORACLE_DIR=<dir> cargo test -p warpspec-pcal oracle_dir -- --ignored`
