WORKING
Mode:       1 permissionMode:auto

Continues the earlier session from `a5eec8c6a`. All 15 rows give TLC's answer on `jit`, `interp`, `auto`, `--compact` and `--spill`, and so do 214 of 225 neighbours; the other 11 are explained below or stop outside this task.

Code, docs and tests are pushed. `soundness_audit/composition_places.rs` (207 cases) passes on the interpreter, the cold default check, the JIT in memory, compact and spilled, and on rustc for the first case of each table. Direct PTX emits `AcCdot` and `AcCdotMemo` again (`tests/device_emission.rs`). The full suites and clippy are running.

## Commits so far
- `06e5c659e` Infer a composed Boolean as a guard
- `1dfbba3b5` Raise on UNCHANGED of an unassigned variable (gave a wrong "ok" before)
- `3e6de55f5` Keep the error class of ENABLED in Next
- `24b25d318` Compose over sets known only at run time
- `2a9014b10` Keep an unassigned variable UNCHANGED in Next (interpreter)
- `221ecf40f` Read an argument in the state a walk leaves
- `7860c7d34` Carry instance slots through a composition
- `3c5eafecc` Infer the conjuncts after a composition (a plain `A \cdot B /\ y' = x` stopped before)
- `a18360a56` Document composition in any action
- `023b469fa` Drop JIT exceptions for compositions that compile
