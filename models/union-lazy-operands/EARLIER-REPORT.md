# `fix/union-with-model-value` Final Report

## Goal Impact
Ready to merge into PR #724 for v0.5.0 freeze. The nightly fuzz mismatch (`53168184843-7-*`, minimized and original specs) and every remaining defect from `_scratch/union/STATUS.md` are resolved across `auto`, `jit`, `rustc`, and `interp`:
- **0 internal errors** across all 1,567 specs in `_scratch/union/{m,n,p,t,u,v,x}` (all 5 remaining forced-JIT internal errors fixed).
- **0 wrong answers** across all 1,567 specs on `jit`, `interp`, and `auto` (all 8 filter-over-non-set wrong answers fixed; the only 4 `v:nxt-*-asg` diffs are TLC's own Java trace-printing crash with exit 1, which WarpSpec intentionally does not emulate).
- **0 forced-JIT regressions** across all 1,567 specs (all 33/33 lost forced-JIT answers recovered, plus `x:a-filt-fold` and 5 more `FoldSet` cases now answered on `jit`, `interp`, and `auto`: `jit` 1,114/1,567 OK vs 715 baseline; `interp` & `auto` 1,368/1,567 OK).
- Both minimized repros (`min`, `min2`) and `orig` match TLC on `auto`, `jit`, `rustc`, and `interp` across `--threads 1`, `--threads 4`, `--compact 1024`, `--spill`, `--continue`, and `--dfid 3` (with `interp` intentionally declining `--compact`/`--spill`).

## Commits on `fix/union-with-model-value` (pushed to `origin`)
1. `0bdecea82` — `Keep set operations on non-sets lazy` (prior checkpoint, preserved untouched)
2. `30207d5c8` — `Keep filters over non-sets lazy in interpreter`
3. `f9550deba` — `Guard unlisted lazy sets over non-sets`
4. `257723e6d` — `Track ValueClass basis in DOMAIN and cap`
5. `ae383e372` — `Add lazy non-set soundness and fuzz tests`

## Root Causes (`path:line`) & TLC Bytecode Rules (`tools/tla2tools.jar`)
1. **Interpreter filter over non-set** (`crates/interp/src/eval/filter.rs:121,155,167`):
   - *TLC rule* (`Tool.evalImpl`, `SetPredValue`): `{x \in S : P}` tests only `val instanceof Reducible`. Any non-reducible value—including a non-set such as a model value `None` or integer—constructs `new SetPredValue(...)` without error; errors occur only when a later operation lists or tests membership in the `SetPredValue`.
   - *Cause*: `FilterSite::eval` required `set.is_set()` to keep a non-reducible filter lazy, eagerly faulting on `{e \in None : ...}` (`exit 76` vs TLC `exit 12` on `x:a-filt-*`/`x:a-w-filtt`, and triggering the `n:filt` compiled-vs-interpreter witness mismatch).
2. **Java higher-order fold on lazy `Enumerable` sets** (`crates/interp/src/builtins/higher_order.rs:39,264-298`, `crates/interp/src/eval/members.rs:154`):
   - *TLC rule* (`FiniteSetsExt.foldSet`, `MethodValue.eval`): `FoldSet` takes `Enumerable`; `SetPredValue`/`SetCupValue`/`SetCapValue`/`SetDiffValue` all implement `Enumerable`, so Java invokes `foldSet`, `set.elements()` raises TLC's `EvalException`, and `MethodValue.eval` always wraps/rethrows an unsourced `EvalException` (never `FingerprintException`).
   - *Cause*: `refuse_unlisted` rejected `is_unlisted(l)` (which includes lazy filters/set ops over non-sets) instead of `!tlc_enumerable(set)` (`UserValue`s), and `java_method` did not call `self.raised_here(&wrapped)` to clear nested filter sources.
3. **Unlisted lazy set constructors in compiled specializer** (`crates/gen/src/pipeline/specialize/builtin.rs:117-155`, `value.rs:247-300`, `value/build.rs:549-745`, `builtin/union.rs:133`, `sets/binds.rs:87`):
   - *TLC rule* (`Tool.evalImpl`, `SubsetValue`, `SetOfFcnsValue`, `SetOfRcdsValue`, `SetOfTuplesValue`, `UnionValue.union`): constructing `SUBSET S`, `[d -> r]`, `[a : S]`, `S \X T`, `UNION S` never checks whether operands are sets until listed/tested (`SetOfFcnsValue$Enumerator` skips `range` when `domain` is empty; `SetOfRcdsValue$Enumerator`/`SetOfTuplesValue$Enumerator` stop at the first empty factor).
   - *Cause*: `power_of` (`SUBSET`), `func_set` (`[d -> r]`, including `func_set_cases`), `record_set`, `product_set`, `big_union` (checking only `holds_sets(member)` and not `holds_sets(shape)`), and `domain_set` faulted with `EvalError` on non-sets even under `Demand::Value`, causing `x:{a,b}-w-{powt,fst}` compiled-vs-interpreter mismatches.
   - *Listing built-ins* (`crates/gen/src/pipeline/specialize/builtin/effects.rs:40`, `builtin.rs:119`): `TLCEval.convert` calls `val.toSetEnum()` then `val.toFcnRcd()` (leaving scalars alone), and `IsFiniteSet` calls `isFinite()` (failing on lazy sets over non-sets). Both now pass `Demand::Listed`, recovering all 12 `*-tlce` regressions and keeping `lazy_subset_nonset::IsFiniteSet(SUBSET x)` exact.
4. **`ValueClass` `Basis::IfSet` in `DOMAIN` and lazy `\cap` enumeration** (`crates/gen/src/pipeline/analysis/forms/{kinds.rs:119-250,class.rs:56,312,497-640,settle.rs:323}`, `forms.rs:908`, `specialize/value/compare.rs:133-167`, `specialize/sets.rs:747-774`, `specialize/entries.rs:860-1080`):
   - *TLC rule* (`Tool.evalImpl` `FcnLambdaValue`, `SetCapValue$Enumerator`): `[e \in S |-> body]` calls `toFcnRcd()` iff every domain is `Reducible` and `!KeepLazy`; otherwise it stays a `FcnLambdaValue` whose `getDomain()` returns `S` without evaluating `body`. `SetCapValue$Enumerator` opens `set1.elements()` if `set1 instanceof Enumerable`, else `set2.elements()` if `set2 instanceof Enumerable`, else fails.
   - *Cause*: `func_cons_builds` and `construction` checked `.class.reduces() == Some(true)` instead of `.always_reduces()`, and `domain_class` dropped `Basis`, preventing `domain_source` from returning `SetForm::IfSets` for `DOMAIN [e \in V |-> body]` (losing 10 `*-dom`/`*-fun` cases). Meanwhile `combine_sets` did not split `unsettled_choice` on the left operand of `\cap` and evaluated the fallback operand of `\cap` under `Demand::Value` instead of following `SetCapValue$Enumerator` under `Demand::Listed` (losing 11 `*-bothc` cases).

## Boundary Summaries (6 Fields per Changed Rule)

### 1. Interpreter lazy set filter construction
- **Invariant**: `{x \in S : P}` is listed eagerly iff `value::is_reducible(&S)`; any non-reducible value (including non-sets) stays a lazy `Lazy::Filter` (`SetPredValue`).
- **Sole enforcing owner**: `crates/interp/src/eval/filter.rs:117-170` (`FilterSite::eval`; membership and function-domain fast paths in `eval/member_of.rs:171` and `eval/filter.rs:481` already obeyed `is_reducible`).
- **Typed failure/fallback**: Returns `Value::Lazy(LazySet::new(Lazy::Filter(id)))`; later `member` raises `Fault::Eval` via `undecided_member`, and later `elements` raises `Fault::Eval` via `LazyFilterEntry::enumerable`.
- **Preserved info**: Captured `Bind`, raw `Value` base (`set`), predicate `Expr`, `Env`, `SnapCtx`, and `listed: Cell<bool>`.
- **Affected backends**: Interpreter (`warpspec-interp`), `auto` fallback, and compiled-witness replay verification (all CPU modes).
- **Verifying tests**: `tests/soundness_audit/lazy_set_ops.rs` (`FiltTuple`, `FiltUnion`, `FiltBothCap`, `FoldFilt`), `tests/soundness_audit/lazy_filter_errors.rs` (all 26 tests), `_scratch/union` `n:filt` + `x:a-filt-*` + `x:a-w-filtt`.

### 2. Interpreter Java higher-order set folds (`FoldSet`, `FoldFunctionOnSet`, `Quantify`)
- **Invariant**: Only values whose TLC class does not implement `Enumerable` (`!tlc_enumerable(set)` or `!set.is_set()`) are refused as Java reflection failures; every TLC `Enumerable` (including lazy filters and set ops) is walked via `Members::walk_in`, and any caught `EvalException` is recorded as unsourced (`MethodValue.eval`).
- **Sole enforcing owner**: `crates/interp/src/builtins/higher_order.rs:38-46,264-298` (`Machine::java_method`, `Machine::java_enumerable`, `refuse_unlisted`).
- **Typed failure/fallback**: `Fault::Unsupported` for non-sets and `UserValue`s (`Nat`, `Int`, `STRING`, `Seq(S)`); `signature.exception` (`Fault::Method`) + `self.raised_here` for `EvalException` inside `Enumerable.elements()`.
- **Preserved info**: Exact `WalkFault::UnionOrder` refusals and unsourced `CheckError` diagnostic state (`source: None`).
- **Affected backends**: Interpreter (`warpspec-interp`), `auto`, and compiled replay verification.
- **Verifying tests**: `tests/soundness_audit/lazy_set_ops.rs` (`FoldFilt`), `tests/soundness_audit/java_folds.rs` (all 8 tests), `_scratch/union` `x:{a,b}-*-fold`.

### 3. Compiled lazy set constructors & `Demand` propagation
- **Invariant**: A compiled lazy set constructor (`SUBSET`, `[d -> r]`, `[a : S]`, `S \X T`, `UNION S`, `{x \in S : P}` domain) may raise `FaultCause::EvalError` for a non-set operand only when `Demand::lists()` proves TLC enumerates/inspects the set immediately; otherwise it emits `TrapReason::Unsupported` (`kept_at_once` / `not_at_once`). `TLCEval` and `IsFiniteSet` pass `Demand::Listed`.
- **Sole enforcing owner**: `crates/gen/src/pipeline/specialize/entries.rs:1124-1149` (`Spec::kept_at_once`, `Spec::not_at_once`), called by `builtin.rs:119,130` (`power_of`, `IsFiniteSet`), `builtin/effects.rs:40` (`tlc_eval`), `builtin/union.rs:133` (`big_union`), `value/build.rs:549-745` (`func_set`, `func_set_cases`, `record_set`, `product_set`), `sets/binds.rs:87` (`domain_set`).
- **Typed failure/fallback**: `FaultCause::EvalError` when `d.lists()`; `TrapReason::Unsupported` (or compile-time `Decline::failed_guard`) when `!d.lists()`, letting `auto` fall back to `interp` cleanly.
- **Preserved info**: Exact `Demand` (`Value` vs `Listed`), empty-domain short-circuit for `[{} -> r]`, and earlier-empty-factor short-circuit for `[a : {}, ...]` / `{} \X T`.
- **Affected backends**: All compiled backends consuming Core IR (`warpspec-gen` -> Cranelift JIT, rustc runner, LIR interpreter; GPU/Metal/CUDA/PTX either inherit Core IR traps or decline dynamic arena ops via `needs_arena()`).
- **Verifying tests**: `tests/soundness_audit/lazy_set_ops.rs` (`PowerTuple`, `FuncSetTuple`, `RecSetTuple`, `ProdTuple`, `FiltTuple`, `TlcEvalCup`), `tests/soundness_audit/lazy_subset_nonset.rs`, `_scratch/union` `x:{a,b}-w-{powt,fst}` + `x:{a,b}-*-tlce`.

### 4. `ValueClass` `Basis` across `DOMAIN` and `SetCapValue$Enumerator`
- **Invariant**: `ValueClass::always_reduces()` (`class.reduces() == Some(true) && basis == Basis::Set`) is required before treating `[e \in S |-> body]` as eagerly built; `DOMAIN [e \in V |-> body]` wraps `SetForm::IfSets` with `expr = DOMAIN [...]` so `at_once == true` runs `body` and `at_once == false` tests lazy `V`. For `A \cap B`, when neither operand reduces at run time and `d.lists()`, enumeration follows `SetCapValue$Enumerator` (`is_enumerable(A)` -> list `A`, else list `B`, else fail).
- **Sole enforcing owner**: `crates/gen/src/pipeline/analysis/forms/{class.rs:56,497-640,kinds.rs:119-250}` + `forms.rs:908` for `ValueClass`/`SetForm`, and `crates/gen/src/pipeline/specialize/entries.rs:860-1080` + `sets.rs:747-774` for `\cap` specialization.
- **Typed failure/fallback**: `FuncKind::Unknown` / `DeclineReason::UnsupportedFeature` when build eagerness is unknown; `not_at_once(d, id)` (`TrapReason::Unsupported` under `!d.lists()`, `FaultCause::EvalError` under `d.lists()`) when neither `\cap` operand is enumerable.
- **Preserved info**: `ValueClass { class, basis }`, `SetForm::IfSets` with outer `DOMAIN [...]` expression/frames, and `SetVal::is_enumerable` classification.
- **Affected backends**: All compiled backends consuming `warpspec-gen` (`jit`, `rustc`, LIR interpreter, `--compact`, `--spill`, `--continue`, DFID; GPU declines arena dynamic values cleanly).
- **Verifying tests**: `tests/soundness_audit/lazy_set_ops.rs` (`DomCup`, `DomCap`, `DomMinus`, `DomDivZero`, `BothCap`, `IfBothCap`, `FiltBothCap`), `tests/soundness_audit/domain_forms.rs`, `_scratch/union` all 10 `*-dom`/`*-fun` + all 11 `*-bothc`.

## Verification Results (Live TLC Jar Present, 0 Skipped Comparisons)
- `cargo fmt --all -- --check`: **PASS**
- `cargo clippy --locked --workspace --all-targets -- -D warnings`: **PASS** (0 warnings)
- `cargo clippy --locked --manifest-path xtask/Cargo.toml --all-targets -- -D warnings`: **PASS** (0 warnings)
- `cargo xtask check-arch`: **PASS** (`no violations`)
- `cargo xtask check-internal-ids`: **PASS**
- `cargo test --locked -p warpspec-gen --lib`: **85 passed, 0 failed**
- `cargo test --locked -p warpspec-interp --lib`: **147 passed, 0 failed**
- `cargo test --locked --manifest-path xtask/Cargo.toml --lib --bins`: **526 passed, 0 failed, 4 ignored**
- `cargo test --locked --test shape_union_soundness -- --nocapture`: **6 passed, 0 failed** (0 TLC skips)
- `cargo test --locked --test soundness_audit -- lazy_set_ops:: lazy_subset_nonset:: lazy_filter_errors:: domain_forms:: java_folds:: tlc_eval:: --nocapture`: **57/57 passed, 0 failed** (0 TLC skips)
- `_scratch/union/modes.sh` on `min`, `min2`, `orig` across `auto`, `jit`, `rustc`, `interp` × `--threads 1`, `--threads 4`, `--compact 1024`, `--spill`, `--continue`, `--dfid 3`: **all pass, exact TLC match** (`orig` DFID counts are TLC-random by design; all 4 WarpSpec backends agree `28/9` violation)
- `_scratch/union/runall.sh` + `sum.sh` on 1,567 specs (`m n p t u v x`):
  - `jit`: **0 internal, 0 regressions, 0 wrong, 1,114/1,567 OK**
  - `interp`: **0 internal, 0 regressions, 0 wrong** (4 TLC Java crash `v:nxt-*-asg` excluded), **1,368/1,567 OK**
  - `auto`: **0 internal, 0 regressions, 0 wrong** (same 4 TLC Java crash cases), **1,368/1,567 OK**

## Unconfirmed / Out of Scope
- GPU, Mac, and cloud runs were excluded by standing constraints; GPU backends do not support dynamic arena handles (`needs_arena()` declines cleanly) and share the same Core IR lowering for non-arena paths.
- Unfiltered `soundness_audit` (40+ min release gate) and `rustc` across all 1,567 scratch specs were not run (rustc was verified on `min`, `min2`, `orig` across all 6 modes and on every `soundness_audit` test via `ALL_BACKENDS`).
