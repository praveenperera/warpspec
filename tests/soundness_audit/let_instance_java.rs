//! Java module overrides reached through `LET I == INSTANCE Mod` and `Graphs!AreConnectedIn`
//! argument validation (TLC 2026.12.01 with CommunityModules). Expanding a `LET`-scoped
//! `INSTANCE` into a local `LET` once dropped each expanded definition's `(origin_module,
//! origin_name)`, so the interpreter evaluated the pure TLA+ body instead of TLC's Java
//! override (failing `Graphs!AreConnectedIn` with `Seq(...) is not enumerable` exit 76 on
//! `MCEWD687a` instead of checking `TreeWithRoot` and finding the temporal violation, or
//! mis-evaluating `Bags!IsABag`, `BagsExt!FoldBag`, and `TLCExt!TLCDefer`). Unimplemented
//! Java overrides such as `Graphs!SimplePath` require a clean refusal of their unenumerable
//! `Seq(G.node)` definitions. Both `AreConnectedIn` overrides validate the `node` and `edge`
//! set fields up front as `AbstractGraphs.toGraph` does

use crate::support::{Verdict, assert_verdict, assert_verdict_past};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// `LET G == INSTANCE Graphs` dispatches `G!AreConnectedIn` (directly and inside
/// `G!IsTreeWithRoot`) to TLC's Java override: with `VARIABLE x`, `Graphs` defines operators
/// mentioning `x`, so TLC's `getLevelBound` treats `Inv` as state-level. With a non-colliding
/// variable `state`, startup folds the constant invariant. Confirmed with TLC: 2 distinct,
/// 3 generated states (exit 0)
#[test]
fn let_instance_graphs_dispatches_are_connected_in() {
    let tla = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \\/ (x = 0 /\\ x' = 1)
        \\/ (x = 1 /\\ UNCHANGED x)
Inv ==
  LET G == INSTANCE Graphs
      T == [node |-> {1, 2}, edge |-> {<<2, 1>>}]
      Bad == [node |-> {1, 2}, edge |-> {}]
  IN /\\ G!IsTreeWithRoot(T, 1)
     /\\ ~G!IsTreeWithRoot(Bad, 1)
     /\\ G!AreConnectedIn(2, 1, T)
     /\\ ~G!AreConnectedIn(1, 2, T)
====
";
    assert_verdict(
        "LET G == INSTANCE Graphs (state-level via VARIABLE x)",
        tla,
        CFG,
        &[],
        Verdict::Ok(2, 3),
    );
    let folded = tla
        .replace("VARIABLE x", "VARIABLE state")
        .replace("x = ", "state = ")
        .replace("x' = ", "state' = ")
        .replace("UNCHANGED x", "UNCHANGED state");
    assert_verdict(
        "LET G == INSTANCE Graphs (startup-folded via VARIABLE state)",
        &folded,
        CFG,
        &[],
        Verdict::Ok(2, 3),
    );
}

/// Nested `INSTANCE`: a helper module using `LET G == INSTANCE Graphs` instantiated by the
/// root module preserves `Def.origin` across `lower::expand` rewrites. Confirmed with TLC
/// 2026.12.01: 1 distinct, 2 generated states (exit 0)
#[test]
fn nested_instance_preserves_let_instance_java_origin() {
    let helper = "---- MODULE Helper ----
EXTENDS Naturals
TreeCheck(g, r) ==
  LET G == INSTANCE Graphs
  IN G!IsTreeWithRoot(g, r)
====
";
    let main = "---- MODULE M ----
EXTENDS Naturals
H == INSTANCE Helper
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == H!TreeCheck([node |-> {1, 2}, edge |-> {<<2, 1>>}], 1)
====
";
    assert_verdict(
        "nested INSTANCE of LET G == INSTANCE Graphs (VARIABLE x)",
        main,
        CFG,
        &[("Helper", helper)],
        Verdict::Ok(1, 2),
    );
    let folded = main
        .replace("VARIABLE x", "VARIABLE state")
        .replace("x = 0", "state = 0")
        .replace("UNCHANGED x", "UNCHANGED state");
    assert_verdict(
        "nested INSTANCE of LET G == INSTANCE Graphs (VARIABLE state)",
        &folded,
        CFG,
        &[("Helper", helper)],
        Verdict::Ok(1, 2),
    );
}

/// Value-level (`Bags!IsABag`), higher-order (`BagsExt!FoldBag`), and lazy-argument
/// (`TLCExt!TLCDefer`) Java overrides all dispatch through `LET I == INSTANCE Mod` in the
/// interpreter rather than evaluating the pure TLA+ bodies (where `IsABag(1)` fails on
/// `DOMAIN 1`, `FoldBag` gives 34 instead of 14, and `TLCDefer(1 \div 0)` divides by zero).
/// Confirmed with TLC 2026.12.01: each passes with 1 distinct, 2 generated states (exit 0);
/// `Bags` and `BagsExt` reference `x` so `VARIABLE x` checks `Inv` on states while a
/// non-colliding variable folds `Inv` at startup on every backend
#[test]
fn let_instance_dispatches_value_higher_order_and_lazy_java_overrides() {
    let bags = "---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET B == INSTANCE Bags IN ~B!IsABag(1) /\\ B!IsABag(1 :> 2)
====
";
    assert_verdict(
        "LET B == INSTANCE Bags IsABag (VARIABLE x)",
        bags,
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
    assert_verdict(
        "LET B == INSTANCE Bags IsABag (VARIABLE state)",
        &bags
            .replace("VARIABLE x", "VARIABLE state")
            .replace("x = 0", "state = 0")
            .replace("UNCHANGED x", "UNCHANGED state"),
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );

    let fold_bag = "---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET B == INSTANCE BagsExt IN B!FoldBag(LAMBDA a, k : a + k, 10, (1 :> 2) @@ (2 :> 1)) = 14
====
";
    assert_verdict(
        "LET B == INSTANCE BagsExt FoldBag (VARIABLE x)",
        fold_bag,
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
    assert_verdict(
        "LET B == INSTANCE BagsExt FoldBag (VARIABLE state)",
        &fold_bag
            .replace("VARIABLE x", "VARIABLE state")
            .replace("x = 0", "state = 0")
            .replace("UNCHANGED x", "UNCHANGED state"),
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );

    let defer = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET E == INSTANCE TLCExt IN E!TLCDefer(1 \\div 0)
====
";
    crate::support::assert_startup_verdict(
        "LET E == INSTANCE TLCExt TLCDefer",
        defer,
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// The unimplemented `Graphs!SimplePath` override stops cleanly (exit 1) both directly
/// and through `LET I == INSTANCE Mod`.
#[test]
fn unimplemented_graph_java_overrides_refuse_cleanly() {
    let direct = "---- MODULE M ----
EXTENDS Naturals, Graphs
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == SimplePath([node |-> {1, 2}, edge |-> {<<1, 2>>}]) # {}
====
";
    assert_verdict(
        "direct Graphs!SimplePath",
        direct,
        CFG,
        &[],
        Verdict::Refused,
    );

    let via_let = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET G == INSTANCE Graphs IN G!SimplePath([node |-> {1, 2}, edge |-> {<<1, 2>>}]) # {}
====
";
    assert_verdict(
        "LET G == INSTANCE Graphs SimplePath",
        via_let,
        CFG,
        &[],
        Verdict::Refused,
    );
}

#[test]
fn let_instance_undirected_graphs_dispatches_are_connected_in() {
    let undirected = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET U == INSTANCE UndirectedGraphs IN U!AreConnectedIn(1, 2, [node |-> {1, 2}, edge |-> {{1, 2}}])
====
";
    assert_verdict(
        "LET U == INSTANCE UndirectedGraphs AreConnectedIn",
        undirected,
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// `Graphs!AreConnectedIn` validates the graph record (`toGraph`, including both `node` and
/// `edge` being sets) before checking `m = n` or membership, and accepts string-domain
/// functions as graph records and `1..2`-domain functions as 2-tuple edges, matching
/// CommunityModules' `AbstractGraphs.java`. Confirmed with TLC 2026.12.01: bad `edge` fails
/// evaluation (exit 75), function-record + function-tuple edge passes (1 distinct, 2 generated)
#[test]
fn are_connected_in_matches_abstract_graphs_validation() {
    let bad_edge = "---- MODULE M ----
EXTENDS Naturals, Graphs
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == AreConnectedIn(1, 1, [node |-> {1}, edge |-> 42])
====
";
    assert_verdict(
        "AreConnectedIn non-set edge field",
        bad_edge,
        CFG,
        &[],
        Verdict::Error(75),
    );

    let fn_record = "---- MODULE M ----
EXTENDS Naturals, Graphs
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv ==
  LET g == [k \\in {\"node\", \"edge\"} |-> IF k = \"node\" THEN {1, 2} ELSE {[i \\in 1..2 |-> i]}]
  IN AreConnectedIn(1, 2, g) /\\ ~AreConnectedIn(2, 1, g)
====
";
    assert_verdict(
        "AreConnectedIn function record and 1..2 function edge",
        fn_record,
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// Unused `LET E == INSTANCE TLCExt` bindings (`E!Trace`, `E!CounterExample`) do not falsely
/// mark a constant `VIEW` as state-level or trigger trace collection. Confirmed with TLC
/// 2026.12.01: 1 distinct, 2 generated states (exit 0)
#[test]
fn unused_let_instance_tlcext_bindings_stay_inert() {
    let tla = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET E == INSTANCE TLCExt IN E!TLCDefer(TRUE)
====
";
    assert_verdict(
        "unused LET E == INSTANCE TLCExt",
        tla,
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// TLC evaluates 0-arity Java-overridden `LET INSTANCE` definitions differently in expression
/// context vs action context (confirmed with TLC 2026.12.01):
/// - `Inv` with `E!Trace`: TLC exits 12 (`E!Trace = TRUE`, pure TLA+ body)
/// - `Inv` with `IO!IOEnv`: TLC exits 75 (`[STRING -> STRING]` not enumerable, pure TLA+ body)
/// - `Next` with `"PATH" \in DOMAIN IO!IOEnv`: TLC exits 0 (2 generated, 1 distinct, via Java)
///
/// Every backend cleanly refuses referenced 0-arity Java-overridden `LET INSTANCE` definitions
/// (exit 1) rather than diverging in either context
#[test]
fn nullary_let_instance_java_overrides_refuse_cleanly() {
    let trace = "---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\\ (LET E == INSTANCE TLCExt IN ToString(E!Trace) # \"TRUE\")
====
";
    assert_verdict(
        "nullary LET E == INSTANCE TLCExt Trace in Inv",
        trace,
        CFG,
        &[],
        Verdict::Refused,
    );

    let ioenv_inv = "---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\\ (LET IO == INSTANCE IOUtils IN IO!IOEnv = [k \\in {} |-> \"\"])
====
";
    assert_verdict(
        "nullary LET IO == INSTANCE IOUtils IOEnv in Inv",
        ioenv_inv,
        CFG,
        &[],
        Verdict::Refused,
    );

    let ioenv_next = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (LET IO == INSTANCE IOUtils IN \"PATH\" \\in DOMAIN IO!IOEnv) /\\ UNCHANGED x
====
";
    assert_verdict(
        "nullary LET IO == INSTANCE IOUtils IOEnv in Next",
        ioenv_next,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Refused,
    );
}

/// A cfg replacement (`FoldBag <- Replacement` or `FoldBag <- [BagsExt] Replacement`) on an
/// operator called inside a `LET INSTANCE` must never be bypassed by local Java dispatch:
/// TLC runs `Replacement` (violating `H!Check # 34`, exit 12), so the interpreter refuses
/// cleanly (exit 1) rather than returning Java's `14` and passing
#[test]
fn let_instance_java_refuses_when_overridden_in_cfg() {
    let helper = "---- MODULE HelperBag ----
EXTENDS Naturals, TLC, BagsExt
Check == FoldBag(LAMBDA a, k : a + k, 10, (1 :> 2) @@ (2 :> 1))
====
";
    let unscoped = "---- MODULE M ----
EXTENDS HelperBag
VARIABLE x
Replacement(op(_,_), base, bag) == 34
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\\ (LET H == INSTANCE HelperBag IN H!Check # 34)
====
";
    assert_verdict(
        "LET INSTANCE with unscoped cfg replacement",
        unscoped,
        &format!("{CFG}CONSTANT FoldBag <- Replacement\n"),
        &[("HelperBag", helper)],
        Verdict::Refused,
    );

    let scoped = "---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Replacement(op(_,_), base, bag) == 34
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\\ (LET H == INSTANCE HelperBag IN H!Check # 34)
====
";
    assert_verdict(
        "LET INSTANCE with scoped cfg replacement",
        scoped,
        &format!("{CFG}CONSTANT FoldBag <- [BagsExt] Replacement\n"),
        &[("HelperBag", helper)],
        Verdict::Refused,
    );

    // plain (non-Java) definition overridden by a scoped or unscoped cfg entry: TLC violates
    // `Inv` (exit 12); every backend (including compiled JIT/rustc and auto) must refuse (exit 1)
    let plain_helper = "---- MODULE HelperPlain ----
EXTENDS Naturals
Foo == 1
Check == Foo + 1
====
";
    let plain_scoped = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Bar == 5
Init == x = 0
Next == UNCHANGED x
Inv == LET H == INSTANCE HelperPlain IN H!Check = 2
====
";
    assert_verdict(
        "plain LET INSTANCE with scoped cfg replacement",
        plain_scoped,
        &format!("{CFG}CONSTANT Foo <- [HelperPlain] Bar\n"),
        &[("HelperPlain", plain_helper)],
        Verdict::Refused,
    );

    let plain_unscoped = "---- MODULE M ----
EXTENDS Naturals, HelperPlain
VARIABLE x
Bar == 5
Init == x = 0
Next == UNCHANGED x
Inv == LET H == INSTANCE HelperPlain IN H!Check = 2
====
";
    assert_verdict(
        "plain LET INSTANCE with unscoped cfg replacement",
        plain_unscoped,
        &format!("{CFG}CONSTANT Foo <- Bar\n"),
        &[("HelperPlain", plain_helper)],
        Verdict::Refused,
    );
}

/// A module-scoped cfg override naming an inheriting module (`Origin` defines `Foo == 1`,
/// `Helper` extends or instantiates `Origin`, cfg sets `Foo = [Helper] 5` or
/// `Foo <- [Helper] Five`) overrides `H!Foo` inside `LET H == INSTANCE Helper` in TLC
/// (confirmed with TLC 2026.12.01: constant-level `Inv == LET H == INSTANCE Helper IN H!Foo = 1`
/// exits 151, state-level `x = 0 /\ ...` exits 12). Because `H!Foo` has origin `(Origin, Foo)`,
/// both the interpreter and generator must resolve `[Helper]` through `Scopes` to `(Origin, Foo)`
/// and refuse cleanly (exit 1) across every backend rather than passing
#[test]
fn inherited_module_scoped_cfg_override_inside_let_instance_refuses() {
    let origin = "---- MODULE Origin ----
Foo == 1
====
";
    let helper = "---- MODULE Helper ----
EXTENDS Origin
Check == Foo
====
";
    let const_val = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET H == INSTANCE Helper IN H!Foo = 1
====
";
    assert_verdict(
        "inherited scoped value override in LET INSTANCE (constant-level Inv)",
        const_val,
        &format!("{CFG}CONSTANT Foo = [Helper] 5\n"),
        &[("Origin", origin), ("Helper", helper)],
        Verdict::Refused,
    );

    let state_val = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\\ (LET H == INSTANCE Helper IN H!Foo = 1)
====
";
    assert_verdict(
        "inherited scoped value override in LET INSTANCE (state-level Inv)",
        state_val,
        &format!("{CFG}CONSTANT Foo = [Helper] 5\n"),
        &[("Origin", origin), ("Helper", helper)],
        Verdict::Refused,
    );

    let sub = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Five == 5
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\\ (LET H == INSTANCE Helper IN H!Check = 1)
====
";
    assert_verdict(
        "inherited scoped replacement override in LET INSTANCE",
        sub,
        &format!("{CFG}CONSTANT Foo <- [Helper] Five\n"),
        &[("Origin", origin), ("Helper", helper)],
        Verdict::Refused,
    );

    // bare INSTANCE inheritance (`HelperInst` instantiates `Origin` rather than extending it)
    let helper_inst = "---- MODULE HelperInst ----
INSTANCE Origin
Check == Foo
====
";
    let via_inst = "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\\ (LET H == INSTANCE HelperInst IN H!Foo = 1)
====
";
    assert_verdict(
        "bare-INSTANCE inherited scoped value override in LET INSTANCE",
        via_inst,
        &format!("{CFG}CONSTANT Foo = [HelperInst] 5\n"),
        &[("Origin", origin), ("HelperInst", helper_inst)],
        Verdict::Refused,
    );
}

/// Importing a module via both `EXTENDS Helper` (`origin: None`) and `INSTANCE Helper`
/// (`origin: Some(...)`) keeps identical definitions equal rather than marking them ambiguous.
/// Confirmed with TLC 2026.12.01: 1 distinct, 2 generated states (exit 0)
#[test]
fn extends_and_instance_of_same_module_stays_unambiguous() {
    let helper = "---- MODULE Helper ----
A == 1
====
";
    let main = "---- MODULE M ----
EXTENDS Naturals, Helper
INSTANCE Helper
VARIABLE x
Init == x = A
Next == UNCHANGED x
Inv == x = 1
====
";
    assert_verdict(
        "EXTENDS Helper and INSTANCE Helper",
        main,
        CFG,
        &[("Helper", helper)],
        Verdict::Ok(1, 2),
    );
}

/// IOUtils imports FoldLeft through a LOCAL INSTANCE. The lambda is an operator
/// argument to that binding, never a standalone value
#[test]
fn let_instance_sees_the_modules_own_imports() {
    let tla = r#"---- MODULE M ----
VARIABLE x
ASSUME LET IO == INSTANCE IOUtils IN IO!zeroPadN(3, 3) = "003"
Init == x = 0
Next == UNCHANGED x
====
"#;
    assert_verdict(
        "local IOUtils",
        tla,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Ok(1, 2),
    );
}

/// TLC writes the unused SVG definition before checking either assumption.
/// A missing file also returns a record, so comparing it to an empty success
/// record alone cannot detect the lost write
#[test]
fn svg_startup_write_precedes_both_assumption_polarities() {
    use crate::harness::{AUTO_COLD, counts, json, tier0};
    use crate::support::{BACKENDS, modes, tlc, write_spec};
    use std::fs;

    let setup = |op: &str| {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        let tla = include_str!("../specs/review/StartupEffects.tla").replace(
            r#"Deserialize("frame003.svg", O) # Ok("")"#,
            &format!(r#"Deserialize("frame003.svg", O).exitValue {op} 0"#),
        );
        write_spec(
            d,
            "StartupEffects",
            &tla,
            include_str!("../specs/review/StartupEffects.cfg"),
        );
        fs::write(d.join("t.txt"), "old").unwrap();
        fs::write(d.join("r.csv"), "y\n").unwrap();
        fs::write(d.join("c.cbor"), [1]).unwrap();
        dir
    };
    let files = |d: &std::path::Path| {
        assert_eq!(
            fs::read_to_string(d.join("frame003.svg")).unwrap(),
            "<svg xmlns:xlink='http://www.w3.org/1999/xlink' xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1 1'><g></g></svg>"
        );
        assert_eq!(fs::read(d.join("t.txt")).unwrap(), b"new");
        assert_eq!(fs::read(d.join("c.cbor")).unwrap(), [2]);
        let nl = if cfg!(windows) { "\r\n" } else { "\n" };
        assert_eq!(
            fs::read_to_string(d.join("r.csv")).unwrap(),
            format!("y\n\"z\"{nl}")
        );
        assert!(!d.join("e.txt").try_exists().unwrap());
    };
    for (op, exit) in [("=", 0), ("#", 10)] {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let spill = tempfile::tempdir().unwrap();
            let storage = modes(spill.path(), "startup");
            let n = if backend == "interp" || backend == AUTO_COLD {
                1
            } else {
                storage.len()
            };
            for extra in &storage[..n] {
                let dir = setup(op);
                let out = tier0(&[
                    "check",
                    "StartupEffects.tla",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--json",
                ])
                .args(extra)
                .current_dir(dir.path())
                .output()
                .unwrap();
                let v = json(&out);
                assert_eq!(
                    out.status.code(),
                    Some(exit),
                    "{op} {backend} {extra:?}: {v}"
                );
                // tier 0 runs without effects, so it cannot answer a check that writes
                assert!(v.get("speculative").is_none(), "{backend}: {v}");
                if exit == 0 {
                    assert_eq!(counts(&v), (1, 2, 1), "{v}");
                } else {
                    assert_eq!(v["error"]["kind"], "assumption", "{v}");
                    assert!(
                        v["error"]["message"]
                            .as_str()
                            .unwrap()
                            .contains("Assumption line 24"),
                        "{v}"
                    );
                    assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
                }
                files(dir.path());
            }
            let dir = setup(op);
            let (code, text) = tlc(dir.path(), backend, &["StartupEffects"]);
            assert_eq!(code, Some(exit), "{op} {backend}: {text}");
            if exit == 0 {
                assert!(
                    text.contains("2 states generated, 1 distinct states found"),
                    "{text}"
                );
                assert!(
                    text.contains("depth of the complete state graph search is 1."),
                    "{text}"
                );
            } else {
                assert!(text.contains("Assumption line 24"), "{text}");
                assert!(!text.contains("Computing initial states"), "{text}");
            }
            files(dir.path());
        }
    }
}

/// A qualified CSVWrite is the only effect. Append exposes a duplicate
/// attempt, and the optional read also detects a missing write by verdict
#[test]
fn qualified_csv_write_runs_once_even_when_unused() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, tlc, write_spec};

    let row = if cfg!(windows) { "1\r\n" } else { "1\n" };
    for read in [
        "",
        r#"ASSUME LET C == INSTANCE CSV IN C!CSVRecords("out.csv") = 1"#,
    ] {
        let fresh = || {
            let dir = tempfile::tempdir().unwrap();
            let tla = format!(
                r#"---- MODULE M ----
EXTENDS Integers
VARIABLE x
W == LET C == INSTANCE CSV IN C!CSVWrite("%1$s", <<1>>, "out.csv")
{read}
Init == x = 0
Next == UNCHANGED x
====
"#
            );
            write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
            dir
        };
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = fresh();
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(dir.path())
            .output()
            .unwrap();
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(counts(&v), (1, 2, 1));
            // tier 0 runs without effects, so it cannot answer a check that writes
            assert!(v.get("speculative").is_none(), "{backend}: {v}");
            assert_eq!(
                std::fs::read_to_string(dir.path().join("out.csv")).unwrap(),
                row
            );

            let dir = fresh();
            let (code, text) = tlc(dir.path(), backend, &["M"]);
            assert_eq!(code, Some(0), "{backend}: {text}");
            assert!(
                text.contains("2 states generated, 1 distinct states found"),
                "{text}"
            );
            assert_eq!(
                std::fs::read_to_string(dir.path().join("out.csv")).unwrap(),
                row
            );
        }
    }
}

/// Java TLC writes 1 then TRUE. No engine computes SimplePath, so startup stops there without
/// an answer, after the one append before it, which no fallback to another engine repeats
#[test]
fn an_unsupported_startup_write_cannot_pass_silently() {
    use crate::harness::{json, tier0};
    use crate::support::{BACKENDS, write_spec};
    let tla = r#"---- MODULE M ----
EXTENDS Integers, CSV, Graphs
VARIABLE x
Before == CSVWrite("%1$s", <<1>>, "before.csv")
Value == SimplePath([node |-> {1, 2}, edge |-> {<<1, 2>>}]) # {}
After == CSVWrite("%1$s", <<Value>>, "after.csv")
Init == x = 0
Next == UNCHANGED x
====
"#;
    for backend in BACKENDS {
        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", tla, "INIT Init\nNEXT Next\n");
        let out = tier0(&[
            "check",
            "M.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .current_dir(dir.path())
        .output()
        .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["kind"], "generation", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert!(v["stats"].is_null(), "{v}");
        let before = std::fs::read_to_string(dir.path().join("before.csv")).unwrap();
        assert_eq!(before.lines().collect::<Vec<_>>(), ["1"], "{backend}: {v}");
        assert!(!dir.path().join("after.csv").try_exists().unwrap());
    }
}

/// The same startup runs before any storage or search backend. Use a new
/// working directory each time so a missing write cannot inherit the last run
fn startup_case(extensions: &str, definitions: &str, exit: i32, file: Option<(&str, &str, &str)>) {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};
    let tla = format!(
        "---- MODULE M ----
EXTENDS Naturals, TLC{extensions}
VARIABLE x
{definitions}
Init == x = 0
Next == UNCHANGED x
====
"
    );
    for (backend, flags) in BACKENDS
        .into_iter()
        .chain(["interp"])
        .map(|b| (b, &[][..]))
        .chain([
            ("jit", &["--compact", "1024"][..]),
            (
                "jit",
                &["--compact", "1024", "--spill", "spill", "--spill-ram", "0"][..],
            ),
        ])
    {
        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        if let Some((path, initial, _)) = file
            && !initial.is_empty()
        {
            std::fs::write(dir.path().join(path), initial).unwrap();
        }
        let out = tier0(&[
            "check",
            "M.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .args(flags)
        .current_dir(dir.path())
        .output()
        .unwrap();
        let v = json(&out);
        let at = format!("{definitions} {backend} {flags:?}: {v}");
        assert_eq!(out.status.code(), Some(exit), "{at}");
        if exit == 0 {
            assert_eq!(counts(&v), (1, 2, 1), "{at}");
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(v["cpu_backend"], backend, "{at}");
            }
        } else {
            assert_eq!(v["error"]["kind"], "assumption", "{at}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
        }
        if let Some((path, _, expected)) = file {
            assert_eq!(
                std::fs::read(dir.path().join(path)).unwrap(),
                expected.as_bytes(),
                "{at}"
            );
        }
    }
}

#[test]
fn named_instance_overwrites_stale_json_before_assume() {
    for (expected, initial, exit) in [(1, "", 0), (2, "[2]", 10)] {
        startup_case(
            "",
            &format!(
                r#"J == INSTANCE Json
W == J!JsonSerialize("q.json", <<1>>)
ASSUME J!JsonDeserialize("q.json") = <<{expected}>>"#
            ),
            exit,
            Some(("q.json", initial, "[1]")),
        );
    }
}

#[test]
fn a_constant_default_does_not_repeat_the_csv_append() {
    let row = if cfg!(windows) { "1\r\n" } else { "1\n" };
    for (expected, exit) in [(1, 0), (2, 10)] {
        startup_case(
            ", TLCExt, CSV",
            &format!(
                r#"W == CSVWrite("%s", <<TLCGetOrDefault(0, 1)>>, "out.csv")
ASSUME W /\ W /\ CSVRecords("out.csv") = {expected}"#
            ),
            exit,
            Some(("out.csv", "", row)),
        );
    }
}

#[test]
fn a_startup_default_precedes_assume_writes() {
    for (expected, exit) in [(0, 0), (1, 10)] {
        startup_case(
            ", TLCExt",
            &format!(
                r"A == TLCGetOrDefault(1, 0)
ASSUME TLCSet(1, 1)
ASSUME A = {expected}"
            ),
            exit,
            None,
        );
    }
    startup_case(
        ", TLCExt",
        r#"A == TLCGetOrDefault("s:k", 0)
ASSUME TLCSet("s:k", 1)
ASSUME A = 0 /\ TLCGetOrDefault("s:k", 0) = 1"#,
        0,
        None,
    );
}

#[test]
fn unused_model_value_registration_precedes_decoding() {
    for (register, exit) in [(r#"Unused == TLCModelValue("z")"#, 0), ("", 10)] {
        startup_case(
            ", TLCExt, CBOR",
            &format!(
                r"{register}
Decoded == FromCBOR(<<216,39,97,122>>)
ASSUME Decoded = Decoded"
            ),
            exit,
            None,
        );
    }
}

#[test]
fn pure_deferred_errors_do_not_call_an_unrelated_writer() {
    startup_case(
        ", Sequences",
        r#"CSVWrite(v) == Head(v)
Unused == CSVWrite(<<>>)
AlsoUnused == LET C == INSTANCE CSV IN Head(<<>>)"#,
        0,
        None,
    );
}

/// A module `PJ` folding with its operator constant `F`
const FOLDS_WITH_F: &str = "---- MODULE PJ ----
EXTENDS SequencesExt
CONSTANT F(_, _)
R == FoldLeft(F, 0, <<>>)
====
";

/// Module `M` with two states, the definitions `defs` and the invariant `inv`
fn two_states(defs: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----
EXTENDS Integers, SequencesExt
VARIABLE x
{defs}
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == {inv}
====
"
    )
}

const TWO_STATES_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// A literal passed as an operator fails on the first state that reads it
fn assert_literal_operator(what: &str, tla: &str, others: &[(&str, &str)]) {
    assert_verdict(what, tla, TWO_STATES_CFG, others, Verdict::Error(75));
}

/// `Tool.lookup` gives a Java method the literal attached to a definition whose body is a
/// numeral or a string, however an INSTANCE passes that definition on, and no method takes it
/// for an operator, even where it would never call it. The expansion's helper for
/// `WITH F <- G` once hid the literal, so each of these passed with 2 distinct, 2 generated
/// states. Confirmed with TLC faafd17: exit 75 on the first state
#[test]
fn instance_passes_a_literal_operator_to_java_as_tlc_does() {
    let instance = "I == INSTANCE PJ WITH F <- G";
    let shapes = [
        (
            "WITH F <- G",
            format!("G(a, b) == 0\n{instance}"),
            "I!R = 0",
        ),
        (
            "a string",
            format!("G(a, b) == \"s\"\n{instance}"),
            "I!R = 0",
        ),
        (
            "WITH F <- F",
            "F(a, b) == 0\nI == INSTANCE PJ WITH F <- F".into(),
            "I!R = 0",
        ),
        (
            "an unnamed INSTANCE",
            "G(a, b) == 0\nINSTANCE PJ WITH F <- G".into(),
            "R = 0",
        ),
        (
            "LET INSTANCE",
            "G(a, b) == 0".into(),
            "LET I == INSTANCE PJ WITH F <- G IN I!R = 0",
        ),
        (
            "a LET operator",
            String::new(),
            "LET G(a, b) == 0 I == INSTANCE PJ WITH F <- G IN I!R = 0",
        ),
        (
            "an operator parameter",
            "G(a, b) == 0\nT(Op(_, _)) == LET I == INSTANCE PJ WITH F <- Op IN I!R".into(),
            "T(G) = 0",
        ),
    ];
    for (what, defs, inv) in &shapes {
        let tla = two_states(defs, inv);
        assert_literal_operator(what, &tla, &[("PJ", FOLDS_WITH_F)]);
    }
}

/// The operators TLC accepts beside
/// [`instance_passes_a_literal_operator_to_java_as_tlc_does`]: one that computes a value, a
/// LAMBDA or a definition that calls the literal one, `TRUE`, which is no literal node, and a
/// definition the cfg puts in the literal one's place. Confirmed with TLC faafd17: 2 distinct,
/// 2 generated states
#[test]
fn instance_passes_a_callable_operator_to_java() {
    let tla = two_states(
        "Zero(a, b) == 0
Computed(a, b) == a
True(a, b) == TRUE
Wrapped(a, b) == Zero(a, b)
Q(a, b) == b
Replaced(a, b) == 0
I1 == INSTANCE PJ WITH F <- Computed
I2 == INSTANCE PJ WITH F <- True
I3 == INSTANCE PJ WITH F <- LAMBDA a, b : Zero(a, b)
I4 == INSTANCE PJ WITH F <- Wrapped
I5 == INSTANCE PJ WITH F <- Replaced",
        "I1!R = 0 /\\ I2!R = 0 /\\ I3!R = 0 /\\ I4!R = 0 /\\ I5!R = 0",
    );
    assert_verdict(
        "callable operators through WITH",
        &tla,
        &format!("{TWO_STATES_CFG}CONSTANT Replaced <- Q\n"),
        &[("PJ", FOLDS_WITH_F)],
        Verdict::Ok(2, 2),
    );
}

/// TLC passes a Java method as it passes a definition, and applies it to the arguments'
/// values. Each method was refused as an argument, though the JIT of 0.4.0 answered `BagIn`.
/// Confirmed with TLC: 2 distinct, 2 generated states where nothing fails, exit 12 where the
/// second state violates the invariant and 75 where the method rejects its argument
#[test]
fn a_java_method_is_passed_as_an_operator() {
    let spec = |inv: &str| {
        format!(
            "---- MODULE M ----
EXTENDS Integers, FiniteSets, Bags, SequencesExt, Functions, TLC, TLCExt
CONSTANT Rep(_, _)
VARIABLE x
Two(F(_, _), a, b) == F(a, b)
One(F(_), a) == F(a)
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == {inv}
====
"
        )
    };
    let cfg = format!("{TWO_STATES_CFG}CONSTANT Rep <- BagIn\n");
    let violated = Verdict::Violated(12, "Inv");
    let cases = [
        ("Two(BagIn, x, SetToBag({0}))", violated),
        ("Two(Rep, x, SetToBag({0}))", violated),
        (
            "LET B == INSTANCE Bags IN Two(B!BagIn, x, SetToBag({0}))",
            violated,
        ),
        ("~Two(BagIn, x, SetToBag({2}))", Verdict::Ok(2, 2)),
        ("Two(CopiesIn, x, SetToBag({0, 1})) = 1", Verdict::Ok(2, 2)),
        ("Two(IsPrefix, <<x>>, <<x, 2>>)", Verdict::Ok(2, 2)),
        ("One(IsInjective, [i \\in {x} |-> i])", Verdict::Ok(2, 2)),
        (
            "FoldLeft(CopiesIn, x, <<SetToBag({0, 1})>>) = 1",
            Verdict::Ok(2, 2),
        ),
        ("One(BagCardinality, x) = 2", Verdict::Error(75)),
    ];
    for (inv, want) in cases {
        assert_verdict(inv, &spec(inv), &cfg, &[], want);
    }
    // no compiler applies it, passed or not
    let contains = "Two(Contains, <<x>>, x)";
    assert_verdict_past(
        contains,
        &spec(contains),
        &cfg,
        &[],
        Verdict::Refused,
        Verdict::Ok(2, 2),
    );
    // it reads a register where it is applied, which no definition in its place states
    let register = "Two(TLCGetOrDefault, 7, x) = x";
    assert_verdict(register, &spec(register), &cfg, &[], Verdict::Unsupported);
}

/// The rule is the argument's, so it holds for every method taking an operator and through
/// every INSTANCE around it: `SelectSeq` returns before it reads the operator of an empty
/// sequence, and `MapThenFoldSet` has no Java method. Confirmed with TLC faafd17: exit 75
/// where a method reads the literal, else 2 distinct, 2 generated states
#[test]
fn literal_operators_follow_each_java_method_through_nested_instances() {
    let outer = "---- MODULE PK ----
CONSTANT H(_, _)
K == INSTANCE PJ WITH F <- H
R == K!R
====
";
    let tla = two_states(
        "G(a, b) == 0\nI == INSTANCE PK WITH H <- G",
        "x = 1 => I!R = I!R",
    );
    use crate::evaluation_order::{
        Answer, Decline, assert_answer, assert_declined, forces_compiled,
    };
    use crate::support::{BACKENDS, check_modes};

    let trace = ["0", "1"].map(|x| serde_json::json!({"x":x}));
    let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
    for (fold, decline) in [
        ("FoldFunction(F, 0, <<>>)", None),
        ("FoldSet(F, 0, {})", None),
        (
            "SortSeq(<<1>>, F)",
            Some(Decline::Runner(
                warpspec_abi::TrapReason::UnsupportedBuiltin.description(),
            )),
        ),
    ] {
        let pj = format!(
            "---- MODULE PJ ----
EXTENDS TLC, Functions, FiniteSetsExt
CONSTANT F(_, _)
R == {fold}
====
"
        );
        // the first state that reads the operator fails, so the check reaches both states
        let others = [("PJ", pj.as_str()), ("PK", outer)];
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (label, (code, v)) in check_modes(&tla, TWO_STATES_CFG, &others, backend) {
                let at = format!("{fold} on {label}");
                if let Some(why) = decline
                    && forces_compiled(backend)
                {
                    assert_declined(&at, code, &v, why);
                } else {
                    assert_answer(&at, code, &v, &want);
                }
            }
        }
    }
    let unread = "---- MODULE PJ ----
EXTENDS Sequences, FiniteSetsExt
CONSTANT F(_, _)
R == /\\ MapThenFoldSet(F, 0, LAMBDA a : a, LAMBDA S : CHOOSE a \\in S : TRUE, {1}) = 0
     /\\ LET P == INSTANCE PS IN P!R
====
";
    let select = "---- MODULE PS ----
EXTENDS Sequences
Z(a) == 0
R == SelectSeq(<<>>, Z) = <<>>
====
";
    assert_verdict(
        "literal operators no method reads (VARIABLE x)",
        &two_states("G(a, b) == 0\nI == INSTANCE PK WITH H <- G", "I!R"),
        TWO_STATES_CFG,
        &[("PJ", unread), ("PK", outer), ("PS", select)],
        Verdict::Ok(2, 2),
    );
    let unread_folded = two_states("G(a, b) == 0\nI == INSTANCE PK WITH H <- G", "I!R")
        .replace("VARIABLE x", "VARIABLE state")
        .replace("x = 0", "state = 0")
        .replace("x' = 1", "state' = 1");
    assert_verdict(
        "literal operators no method reads (VARIABLE state)",
        &unread_folded,
        TWO_STATES_CFG,
        &[("PJ", unread), ("PK", outer), ("PS", select)],
        Verdict::Ok(2, 2),
    );
}

/// A parameterized LET INSTANCE once passed its parameter to a library definition as one more
/// argument, so the interpreter evaluated the TLA+ body in the place of TLC's Java method:
/// `FoldBag` stopped with exit 151 and a literal operator passed. Confirmed with TLC faafd17:
/// 2 distinct, 2 generated states, and exit 75 for the literal
#[test]
fn a_parameterized_let_instance_calls_the_java_method() {
    let bag = "---- MODULE PJ ----
EXTENDS Naturals, TLC, BagsExt
CONSTANT zero
R == FoldBag(LAMBDA a, k : a + k, zero, (1 :> 2) @@ (2 :> 1))
====
";
    assert_verdict(
        "FoldBag from LET I(zero) == INSTANCE PJ",
        &two_states("", "LET I(zero) == INSTANCE PJ IN I(10)!R = 14"),
        TWO_STATES_CFG,
        &[("PJ", bag)],
        Verdict::Ok(2, 2),
    );
    let own = "---- MODULE PJ ----
EXTENDS SequencesExt
CONSTANT zero
G(a, b) == 0
R == FoldLeft(G, zero, <<>>)
====
";
    assert_literal_operator(
        "a literal operator of the parameterized module",
        &two_states("", "LET I(zero) == INSTANCE PJ IN I(0)!R = 0"),
        &[("PJ", own)],
    );
    assert_literal_operator(
        "a literal operator passed to a parameterized instance",
        &two_states(
            "G(a, b) == 0",
            "LET I(Op(_, _)) == INSTANCE PJ WITH F <- Op IN I(G)!R = 0",
        ),
        &[("PJ", FOLDS_WITH_F)],
    );
}

/// Each passes its operator parameter `Op` on to an instance of a module that binds an `Op`
const PASSES_OP: &str = "Pure(Op(_, _)) == LET I == INSTANCE Pure WITH F <- Op IN I!R
Java(Op(_, _)) == LET I == INSTANCE Java WITH F <- Op IN I!R
Nested(Op(_, _)) == LET I == INSTANCE Outer WITH F <- Op IN I!R
First(a, b) == a
Second(a, b) == b
Literal(a, b) == 0";

/// `Pure` passes `F` to a TLA+ operator, and `Java` to a Java method inside each kind of
/// binding. `Outer` binds an `Op` around the use of its own `F` and passes it to `Inner`, which
/// binds one too
const BIND_OP: [(&str, &str); 4] = [
    (
        "Pure",
        "---- MODULE Pure ----
EXTENDS Naturals
CONSTANT F(_, _)
Use(O(_, _)) == O(1, 2)
S(Op(_, _)) == Use(F) + Op(1, 2)
R == S(LAMBDA a, b : 5)
====
",
    ),
    (
        "Java",
        "---- MODULE Java ----
EXTENDS Integers, SequencesExt, FiniteSetsExt
CONSTANT F(_, _)
Operator(Op(_, _)) == FoldLeft(F, 3, <<4>>) + Op(1, 2)
Value(Op) == FoldLeft(F, 3, <<4>>) + Op
Call(O(_)) == O(5)
R == <<
  Operator(LAMBDA a, b : 5),
  Value(5),
  LET Op(a, b) == 5 IN FoldLeft(F, 3, <<4>>) + Op(1, 2),
  LET Q(Op(_, _)) == FoldLeft(F, 3, <<4>>) + Op(1, 2) IN Q(LAMBDA a, b : 5),
  Call(LAMBDA Op : FoldLeft(F, 3, <<4>>) + Op),
  IF \\E Op \\in {FoldLeft(F, 3, <<4>>)} : FoldLeft(F, 5, <<4>>) + Op = 8 THEN 8 ELSE 0,
  CHOOSE Op \\in 1..9 : Op = FoldLeft(F, 3, <<4>>) + 5,
  Max({Op \\in 1..9 : Op < FoldLeft(F, 3, <<4>>) + 6}),
  Max({FoldLeft(F, 3, <<4>>) + Op : Op \\in 1..5}),
  [Op \\in 1..5 |-> FoldLeft(F, 3, <<4>>) + Op][5]
>>
====
",
    ),
    (
        "Outer",
        "---- MODULE Outer ----
EXTENDS SequencesExt
CONSTANT F(_, _)
S(Op(_, _)) == LET K == INSTANCE Inner WITH F <- Op IN K!R + FoldLeft(F, 5, <<6>>)
R == S(LAMBDA a, b : a)
====
",
    ),
    (
        "Inner",
        "---- MODULE Inner ----
EXTENDS SequencesExt
CONSTANT F(_, _)
S(Op(_, _)) == FoldLeft(F, 3, <<4>>) + Op(1, 2)
R == S(LAMBDA a, b : 5)
====
",
    ),
];

/// An operator parameter and a name the instantiated module binds are two operators, however
/// alike they are spelled, and a definition nothing uses decides nothing. Reading the first as
/// the second would be wrong, and each of these was once refused for it. Confirmed with TLC
/// faafd17: 2 distinct, 2 generated states at depth 2
#[test]
fn an_instance_may_bind_the_name_of_the_operator_it_is_given() {
    let used = "/\\ Pure(First) = 6
       /\\ Pure(Literal) = 5
       /\\ Java(First) = <<8, 8, 8, 8, 8, 8, 8, 8, 8, 8>>
       /\\ Nested(Second) = 14";
    let unused = format!("{PASSES_OP}\nUnused == Java(Literal)");
    assert_verdict(
        "definitions nothing uses",
        &two_states(&unused, "x < 2"),
        TWO_STATES_CFG,
        &BIND_OP,
        Verdict::Ok(2, 2),
    );
    assert_verdict(
        "definitions the invariant uses",
        &two_states(PASSES_OP, used),
        TWO_STATES_CFG,
        &BIND_OP,
        Verdict::Ok(2, 2),
    );
}

/// The literal reaches the Java method past the other `Op` as well. Confirmed with TLC faafd17:
/// exit 75 on the first state
#[test]
fn a_literal_operator_reaches_java_where_its_name_is_bound() {
    for inv in ["Java(Literal) # 0", "Nested(Literal) # 0"] {
        assert_literal_operator(inv, &two_states(PASSES_OP, inv), &BIND_OP);
    }
}

/// TLC's `SymbolNodeValueLookupProvider.getLevelBound` walks every non-local `OpDefNode` of a
/// `LET INSTANCE` and checks `opName.getVarLoc() >= 0` before lookup on every non-builtin
/// `OpApplNode`. When any walked parameter, bound variable, or substituted name shares a root
/// `VARIABLE`'s spelling, the definition is above constant level and its `PrintT` does not run
/// at startup; when no spelling collides (or inside a `LAMBDA` `OpArgNode`, record field,
/// unused `LOCAL` helper, or direct top-level Java override), startup evaluates and prints it
/// once. Confirmed against TLC (`-workers 1`)
#[test]
fn let_instance_level_bound_skips_startup_print_on_var_name_collision() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};

    let helper = "---- MODULE Helper ----
EXTENDS Naturals
LOCAL UnusedLocal(x) == x + 1
LOCAL UsedLocal(x) == x + 1
CallsLocal == UsedLocal(1)
ParamX(x) == x + 1
QuantX(y) == \\E x \\in {y} : x = y
PlainY(y) == y + 1
Apply(Op(_)) == Op(1)
LambdaX == Apply(LAMBDA x : x + 1)
====
";
    let pj_var = "---- MODULE PJVar ----
EXTENDS Naturals
VARIABLE v
Unused(x) == x + 1
R == v + 1
====
";
    let pj_local_unused = "---- MODULE PJLocUnused ----
EXTENDS Naturals
LOCAL Foo(x) == x + 1
R == 1
====
";
    let pj_local_used = "---- MODULE PJLocUsed ----
EXTENDS Naturals
LOCAL Foo(x) == x + 1
R == Foo(1)
====
";
    let pj_const_x = "---- MODULE PJConstX ----
EXTENDS Naturals
CONSTANT x
R == x + 1
====
";

    let cases: [(&str, &str, &str, bool); 11] = [
        (
            "LET INSTANCE PJ (SequencesExt) with VARIABLE x",
            "x",
            "G(a, b) == a + b\nC == LET I == INSTANCE PJ WITH F <- G IN PrintT(\"hi\") /\\ I!R = 0",
            false,
        ),
        (
            "LET INSTANCE PJ (SequencesExt) with VARIABLE state",
            "state",
            "G(a, b) == a + b\nC == LET I == INSTANCE PJ WITH F <- G IN PrintT(\"hi\") /\\ I!R = 0",
            true,
        ),
        (
            "LET INSTANCE PJVar (VARIABLE v, unused x) with VARIABLE x",
            "x",
            "C == LET I == INSTANCE PJVar WITH v <- 1 IN PrintT(\"hi\") /\\ I!R = 2",
            false,
        ),
        (
            "LET INSTANCE PJVar (VARIABLE v, unused x) with VARIABLE state",
            "state",
            "C == LET I == INSTANCE PJVar WITH v <- 1 IN PrintT(\"hi\") /\\ I!R = 2",
            true,
        ),
        (
            "LET INSTANCE unused LOCAL Foo(x) prints",
            "x",
            "C == LET I == INSTANCE PJLocUnused IN PrintT(\"hi\") /\\ I!R = 1",
            true,
        ),
        (
            "LET INSTANCE called LOCAL Foo(x) skips startup print",
            "x",
            "C == LET I == INSTANCE PJLocUsed IN PrintT(\"hi\") /\\ I!R = 2",
            false,
        ),
        (
            "LET INSTANCE CONSTANT x WITH x <- 1 skips startup print",
            "x",
            "C == LET I == INSTANCE PJConstX WITH x <- 1 IN PrintT(\"hi\") /\\ I!R = 2",
            false,
        ),
        (
            "EXTENDS Helper ParamX(x) and QuantX(y) skip startup print",
            "x",
            "C == PrintT(\"hi\") /\\ ParamX(1) = 2\nC2 == PrintT(\"hi2\") /\\ QuantX(1)",
            false,
        ),
        (
            "EXTENDS Helper PlainY(y) and record field .x print",
            "x",
            "C == PrintT(\"hi\") /\\ PlainY(1) = 2 /\\ [x |-> 1].x = 1",
            true,
        ),
        (
            "LAMBDA x OpArgNode still prints at startup",
            "x",
            "C == PrintT(\"hi\") /\\ LambdaX = 2",
            true,
        ),
        (
            "top-level I == INSTANCE PJ with Java FoldLeft still prints",
            "x",
            "G(a, b) == a + b\nI == INSTANCE PJ WITH F <- G\nC == PrintT(\"hi\") /\\ I!R = 0",
            true,
        ),
    ];

    for (what, var, defs, prints) in cases {
        let tla = format!(
            "---- MODULE M ----
EXTENDS Integers, TLC, SequencesExt, Helper
VARIABLE {var}
{defs}
Init == {var} = 0
Next == UNCHANGED {var}
====
"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            for (name, body) in [
                ("PJ", FOLDS_WITH_F),
                ("Helper", helper),
                ("PJVar", pj_var),
                ("PJLocUnused", pj_local_unused),
                ("PJLocUsed", pj_local_used),
                ("PJConstX", pj_const_x),
            ] {
                std::fs::write(d.join(format!("{name}.tla")), body).unwrap();
            }
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(0), "{at}");
            assert_eq!(counts(&v), (1, 2, 1), "{at}");
            let expected = if prints {
                serde_json::json!(["\"hi\""])
            } else {
                serde_json::json!([])
            };
            assert_eq!(v["prints"], expected, "{at}");
        }
    }
}

/// A FALSE invariant whose value comes through a `LET INSTANCE` with a variable-name collision
/// (`T == LET I == INSTANCE PJ WITH F <- G IN I!R`, `Inv == T = 77` with `VARIABLE x`) is not
/// constant-folded by TLC: TLC reports an initial-state invariant violation (exit 12, 1
/// distinct, 1 generated, trace of 1 state), not a constant FALSE invariant (exit 151).
/// Without a variable-name collision (`VARIABLE state`), TLC folds `Inv` to FALSE at startup
/// (exit 151), while a TRUE constant invariant passes (exit 0) and a state-reading FALSE
/// invariant violates on the initial state (exit 12). Confirmed against TLC (`-workers 1`)
#[test]
fn let_instance_false_invariant_exits_12_on_var_name_collision_and_151_otherwise() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};

    let spec = |var: &str, inv: &str| {
        format!(
            "---- MODULE M ----
EXTENDS Integers, SequencesExt
VARIABLE {var}
G(a, b) == a + b
T == LET I == INSTANCE PJ WITH F <- G IN I!R
Init == {var} = 0
Next == {var} = 0 /\\ {var}' = 1
Inv == {inv}
====
"
        )
    };

    // 1. VARIABLE x collides with SequencesExt's x -> exit 12 on initial state (never 151)
    let collide_false = spec("x", "T = 77");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("PJ.tla"), FOLDS_WITH_F).unwrap();
        write_spec(d, "M", &collide_false, TWO_STATES_CFG);
        let out = tier0(&[
            "check",
            "M.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .current_dir(d)
        .output()
        .unwrap();
        let v = json(&out);
        let at = format!("collide FALSE on {backend}: {v}");
        assert_eq!(out.status.code(), Some(12), "{at}");
        assert_eq!(v["result"], "violation", "{at}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}");
        let trace = v["trace"].as_array().expect("initial-state trace");
        assert_eq!(trace.len(), 1, "{at}");
        assert_eq!(trace[0]["vars"], serde_json::json!({"x": 0}), "{at}");
        if !v["stats"].is_null() {
            assert_eq!(counts(&v), (1, 1, 1), "{at}");
        }
    }

    // 2. VARIABLE state does not collide with SequencesExt -> constant FALSE invariant (exit 151)
    assert_verdict(
        "non-colliding LET INSTANCE FALSE invariant exits 151",
        &spec("state", "T = 77"),
        TWO_STATES_CFG,
        &[("PJ", FOLDS_WITH_F)],
        Verdict::Error(151),
    );

    // 3. Adjacent TRUE invariants: colliding checks on states, non-colliding folds at startup
    assert_verdict(
        "colliding LET INSTANCE TRUE invariant",
        &spec("x", "T = 0"),
        TWO_STATES_CFG,
        &[("PJ", FOLDS_WITH_F)],
        Verdict::Ok(2, 2),
    );
    assert_verdict(
        "non-colliding LET INSTANCE TRUE invariant",
        &spec("state", "T = 0"),
        TWO_STATES_CFG,
        &[("PJ", FOLDS_WITH_F)],
        Verdict::Ok(2, 2),
    );

    // 4. Adjacent state-reading FALSE invariant with non-colliding variable -> exit 12
    assert_verdict(
        "state-reading FALSE invariant with LET INSTANCE exits 12",
        &spec("state", "state = 0 /\\ T = 77"),
        TWO_STATES_CFG,
        &[("PJ", FOLDS_WITH_F)],
        Verdict::Violated(12, "Inv"),
    );
}

/// Passing an operator parameter or operator definition as an argument (`OpArgNode`, such as
/// `Q(x(_)) == Ignore(x)`, `LOCAL x(a) == a + 1; Q == Ignore(x)`, or `LET x(a) == a + 1 IN
/// Ignore(x)`) has `getLevelBound == 0` in TLC even when `x` is also a root `VARIABLE`:
/// startup `PrintT` runs once and a constant FALSE invariant exits 151 without a search
/// answer. Applying `x(1)` is an `OpApplNode` whose `getVarLoc() >= 0` raises `Q` to state
/// level (skipping the startup print and exiting 12 on the initial state). Confirmed against
/// TLC (`-workers 1`)
#[test]
fn op_arg_node_named_like_variable_stays_constant() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};

    let helper_param = "\
---- MODULE Helper ----
Ignore(Op(_)) == 1
Q(x(_)) == Ignore(x)
====
";
    let helper_local = "\
---- MODULE Helper ----
EXTENDS Naturals
Ignore(Op(_)) == 1
LOCAL x(a) == a + 1
Q == Ignore(x)
====
";
    let helper_let = "\
---- MODULE Helper ----
EXTENDS Naturals
Ignore(Op(_)) == 1
Q == LET x(a) == a + 1 IN Ignore(x)
====
";
    let helper_apply = "\
---- MODULE Helper ----
Q(x(_)) == x(1)
====
";

    let constant_cases = [
        (
            "direct EXTENDS Q(x(_)) == Ignore(x)",
            helper_param,
            "EXTENDS Naturals, TLC, Helper",
            "C == PrintT(\"hi\") /\\ Q(LAMBDA n : n + 1) = 1\nInv == Q(LAMBDA n : n + 1) = 0",
        ),
        (
            "LET INSTANCE Q(x(_)) == Ignore(x)",
            helper_param,
            "EXTENDS Naturals, TLC",
            "C == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!Q(LAMBDA n : n + 1)) = 1\nInv == (LET I == INSTANCE Helper IN I!Q(LAMBDA n : n + 1)) = 0",
        ),
        (
            "direct EXTENDS LOCAL x(a) passed as OpArgNode",
            helper_local,
            "EXTENDS Naturals, TLC, Helper",
            "C == PrintT(\"hi\") /\\ Q = 1\nInv == Q = 0",
        ),
        (
            "LET INSTANCE LOCAL x(a) passed as OpArgNode",
            helper_local,
            "EXTENDS Naturals, TLC",
            "C == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!Q) = 1\nInv == (LET I == INSTANCE Helper IN I!Q) = 0",
        ),
        (
            "direct EXTENDS LET x(a) passed as OpArgNode",
            helper_let,
            "EXTENDS Naturals, TLC, Helper",
            "C == PrintT(\"hi\") /\\ Q = 1\nInv == Q = 0",
        ),
        (
            "LET INSTANCE LET x(a) passed as OpArgNode",
            helper_let,
            "EXTENDS Naturals, TLC",
            "C == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!Q) = 1\nInv == (LET I == INSTANCE Helper IN I!Q) = 0",
        ),
    ];

    for (what, helper_src, extends, defs) in constant_cases {
        let tla = format!(
            "---- MODULE M ----\n{extends}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{defs}\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(d.join("Helper.tla"), helper_src).unwrap();
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(151), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["kind"], "config", "{at}");
            assert_eq!(
                v["error"]["message"], "The invariant of Inv is equal to FALSE",
                "{at}"
            );
            assert!(v["stats"].is_null(), "{at}");
            assert!(v["trace"].is_null(), "{at}");
            assert_eq!(v["prints"], serde_json::json!(["\"hi\""]), "{at}");
        }
    }

    // Applying the operator parameter `x(1)` is an `OpApplNode` -> state level (exit 12,
    // skips startup print) for both direct EXTENDS and LET INSTANCE
    let applied_cases = [
        (
            "direct EXTENDS Q(x(_)) == x(1)",
            "EXTENDS Naturals, TLC, Helper",
            "C == PrintT(\"hi\") /\\ Q(LAMBDA n : n + 1) = 2\nInv == Q(LAMBDA n : n + 1) = 0",
        ),
        (
            "LET INSTANCE Q(x(_)) == x(1)",
            "EXTENDS Naturals, TLC",
            "C == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!Q(LAMBDA n : n + 1)) = 2\nInv == (LET I == INSTANCE Helper IN I!Q(LAMBDA n : n + 1)) = 0",
        ),
    ];
    for (what, extends, defs) in applied_cases {
        let tla = format!(
            "---- MODULE M ----\n{extends}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{defs}\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(d.join("Helper.tla"), helper_apply).unwrap();
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            if out.status.code() == Some(1) {
                assert_ne!(backend, "interp", "interpreter must answer: {at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "generation", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null(), "{at}");
                assert!(v["trace"].is_null(), "{at}");
            } else {
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                let trace = v["trace"].as_array().expect("initial-state trace");
                assert_eq!(trace.len(), 1, "{at}");
                assert_eq!(trace[0]["vars"], serde_json::json!({"x": 0}), "{at}");
                if !v["stats"].is_null() {
                    assert_eq!(counts(&v), (1, 1, 1), "{at}");
                }
            }
        }
    }
}

/// A definition whose own name matches a root `VARIABLE` (`LOCAL x == PrintT("local")`) still
/// evaluates its own constant body at startup because `SpecProcessor.processConstantDefns`
/// checks `getLevelBound(opDef.getBody())`; only callers referencing `x` (`C == PrintT("outer")
/// /\ x`) see `opName.getVarLoc() >= 0` and are raised to state level. With `VARIABLE state`,
/// both run at startup and print `"local"` then `"outer"` in order. Confirmed against TLC
/// (`-workers 1`)
#[test]
fn local_def_named_like_variable_still_runs_its_own_startup_body() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};

    let helper = "\
---- MODULE H ----
EXTENDS TLC
LOCAL x == PrintT(\"local\")
C == PrintT(\"outer\") /\\ x
====
";
    let cases = [
        (
            "colliding VARIABLE x prints only local",
            "x",
            serde_json::json!(["\"local\""]),
        ),
        (
            "non-colliding VARIABLE state prints local then outer",
            "state",
            serde_json::json!(["\"local\"", "\"outer\""]),
        ),
    ];

    for (what, var, expected_prints) in cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, H\nVARIABLE {var}\nInit == {var} = 0\nNext == UNCHANGED {var}\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(d.join("H.tla"), helper).unwrap();
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(0), "{at}");
            assert_eq!(counts(&v), (1, 2, 1), "{at}");
            assert_eq!(v["prints"], expected_prints, "{at}");
        }
    }
}

/// When a `LET INSTANCE Helper` calls into a `LOCAL [J ==] INSTANCE Inner`, `Inner`'s bodies
/// must be walked in `Inner`'s own scope (its own operator names, `LOCAL` helpers, and `WITH`
/// substitutions) rather than `Helper`'s scope, and qualified arity >= 1 `OpArgNode`
/// references (`Ignore(J!x)`) must not unfold `Inner!x`'s body. Confirmed against TLC
/// (`-workers 1`)
#[test]
fn let_instance_nested_local_instance_uses_defining_module_scope() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};

    let input_a_inner = "\
---- MODULE Inner ----
LOCAL x == 1
Q == x
====
";
    let input_a_helper = "\
---- MODULE Helper ----
LOCAL x(a) == a
LOCAL J == INSTANCE Inner
R == J!Q
====
";
    let input_b_inner_local = "\
---- MODULE Inner ----
EXTENDS Naturals
LOCAL x(a) == a + 1
Ignore(Op(_)) == 1
Q == Ignore(x)
====
";
    let input_b_inner_exported = "\
---- MODULE Inner ----
EXTENDS Naturals
x(a) == a + 1
Ignore(Op(_)) == 1
Q == Ignore(x)
====
";
    let input_b_helper = "\
---- MODULE Helper ----
LOCAL J == INSTANCE Inner
R == J!Q
====
";
    let private_helper_inner = "\
---- MODULE Inner ----
LOCAL x == 1
LOCAL helper == x
Q == helper
====
";
    let private_helper_helper = "\
---- MODULE Helper ----
EXTENDS Naturals
LOCAL helper == 0
LOCAL J == INSTANCE Inner
R == helper + J!Q
====
";
    let qualified_op_arg_inner = "\
---- MODULE Inner ----
EXTENDS Naturals
LOCAL y == 1
x(a) == a + y
====
";
    let qualified_op_arg_helper = "\
---- MODULE Helper ----
Ignore(Op(_)) == 1
LOCAL J == INSTANCE Inner
R == Ignore(J!x)
====
";
    let with_subst_inner = "\
---- MODULE Inner ----
CONSTANT P
Q == P
U == 1
====
";
    let with_subst_used_helper = "\
---- MODULE Helper ----
LOCAL x == 1
LOCAL J == INSTANCE Inner WITH P <- x
R == J!Q
====
";
    let with_subst_unused_helper = "\
---- MODULE Helper ----
LOCAL x == 1
LOCAL J == INSTANCE Inner WITH P <- x
R == J!U
====
";

    let state_level_cases = [
        (
            "Inner 0-arity LOCAL x not shadowed by Helper LOCAL x(a)",
            input_a_inner,
            input_a_helper,
            "x",
        ),
        (
            "Inner private LOCAL helper referencing x not shadowed by Helper LOCAL helper",
            private_helper_inner,
            private_helper_helper,
            "x",
        ),
        (
            "LOCAL INSTANCE WITH P <- x referenced through J!Q",
            with_subst_inner,
            with_subst_used_helper,
            "x",
        ),
    ];

    for (what, inner, helper, var) in state_level_cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE {var}\nInit == {var} = 0\nNext == UNCHANGED {var}\nC == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!R) = 1\nInv == (LET I == INSTANCE Helper IN I!R) = 0\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(d.join("Inner.tla"), inner).unwrap();
            std::fs::write(d.join("Helper.tla"), helper).unwrap();
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            if out.status.code() == Some(1) {
                assert_ne!(backend, "interp", "interpreter must answer: {at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "generation", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null(), "{at}");
                assert!(v["trace"].is_null(), "{at}");
            } else {
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                let trace = v["trace"].as_array().expect("initial-state trace");
                assert_eq!(trace.len(), 1, "{at}");
                assert_eq!(trace[0]["vars"], serde_json::json!({var: 0}), "{at}");
                if !v["stats"].is_null() {
                    assert_eq!(counts(&v), (1, 1, 1), "{at}");
                }
            }
        }
    }

    let constant_cases = [
        (
            "Input A control with VARIABLE state",
            input_a_inner,
            input_a_helper,
            "state",
        ),
        (
            "Inner LOCAL x(a) OpArgNode with VARIABLE x",
            input_b_inner_local,
            input_b_helper,
            "x",
        ),
        (
            "Inner LOCAL x(a) OpArgNode control with VARIABLE state",
            input_b_inner_local,
            input_b_helper,
            "state",
        ),
        (
            "Inner exported x(a) OpArgNode with VARIABLE x",
            input_b_inner_exported,
            input_b_helper,
            "x",
        ),
        (
            "Inner private LOCAL helper control with VARIABLE state",
            private_helper_inner,
            private_helper_helper,
            "state",
        ),
        (
            "Qualified Ignore(J!x) OpArgNode does not unfold Inner!x body",
            qualified_op_arg_inner,
            qualified_op_arg_helper,
            "y",
        ),
        (
            "LOCAL INSTANCE WITH P <- x unused by J!U stays constant",
            with_subst_inner,
            with_subst_unused_helper,
            "x",
        ),
    ];

    for (what, inner, helper, var) in constant_cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE {var}\nInit == {var} = 0\nNext == UNCHANGED {var}\nC == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!R) = 1\nInv == (LET I == INSTANCE Helper IN I!R) = 0\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(d.join("Inner.tla"), inner).unwrap();
            std::fs::write(d.join("Helper.tla"), helper).unwrap();
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(151), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["kind"], "config", "{at}");
            assert_eq!(
                v["error"]["message"], "The invariant of Inv is equal to FALSE",
                "{at}"
            );
            assert!(v["stats"].is_null(), "{at}");
            assert!(v["trace"].is_null(), "{at}");
            assert_eq!(v["prints"], serde_json::json!(["\"hi\""]), "{at}");
        }
    }
}

/// Nested `WITH` substitutions retain the enclosing substitution chain (`Context`) when
/// unfolding through `LOCAL INSTANCE` and transitive non-local `INSTANCE`s, and repeated
/// sibling imports of the same module (`A == INSTANCE Inner; B == INSTANCE Inner`) each keep
/// their own qualified names and substitutions. Confirmed against TLC (`-workers 1`)
#[test]
fn let_instance_nested_with_chains_and_repeated_imports() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};

    let inner_param = "\
---- MODULE Inner ----
CONSTANT P
Q == P
====
";
    let middle_nested_local = "\
---- MODULE Middle ----
CONSTANT K
LOCAL J == INSTANCE Inner WITH P <- K
R == J!Q
====
";
    let helper_nested_local = "\
---- MODULE Helper ----
LOCAL x == 1
LOCAL J == INSTANCE Middle WITH K <- x
R == J!R
====
";
    let middle_transitive = "\
---- MODULE Middle ----
CONSTANT K
A == INSTANCE Inner WITH P <- K
====
";
    let helper_transitive = "\
---- MODULE Helper ----
LOCAL x == 1
LOCAL J == INSTANCE Middle WITH K <- x
R == J!A!Q
====
";
    let inner_local_x = "\
---- MODULE Inner ----
LOCAL x == 1
Q == x
====
";
    let middle_ab = "\
---- MODULE Middle ----
A == INSTANCE Inner
B == INSTANCE Inner
====
";
    let middle_ba = "\
---- MODULE Middle ----
B == INSTANCE Inner
A == INSTANCE Inner
====
";
    let helper_jbq = "\
---- MODULE Helper ----
LOCAL J == INSTANCE Middle
R == J!B!Q
====
";
    let helper_jaq = "\
---- MODULE Helper ----
LOCAL J == INSTANCE Middle
R == J!A!Q
====
";
    let middle_diff_with = "\
---- MODULE Middle ----
CONSTANT K
A == INSTANCE Inner WITH P <- 1
B == INSTANCE Inner WITH P <- K
====
";
    let helper_diff_with_a = "\
---- MODULE Helper ----
LOCAL x == 1
LOCAL J == INSTANCE Middle WITH K <- x
R == J!A!Q
====
";
    let helper_diff_with_b = "\
---- MODULE Helper ----
LOCAL x == 1
LOCAL J == INSTANCE Middle WITH K <- x
R == J!B!Q
====
";

    let state_level_cases = [
        (
            "nested LOCAL INSTANCE WITH chain (K <- x, P <- K)",
            inner_param,
            middle_nested_local,
            helper_nested_local,
            "x",
        ),
        (
            "transitive non-local INSTANCE WITH under LOCAL INSTANCE (K <- x, P <- K)",
            inner_param,
            middle_transitive,
            helper_transitive,
            "x",
        ),
        (
            "repeated sibling INSTANCE imports: second import J!B!Q",
            inner_local_x,
            middle_ab,
            helper_jbq,
            "x",
        ),
        (
            "repeated sibling INSTANCE imports: first import J!A!Q",
            inner_local_x,
            middle_ab,
            helper_jaq,
            "x",
        ),
        (
            "repeated sibling INSTANCE imports reversed (B then A): J!A!Q",
            inner_local_x,
            middle_ba,
            helper_jaq,
            "x",
        ),
        (
            "repeated sibling INSTANCE with distinct WITH: J!B!Q resolves P <- K <- x",
            inner_param,
            middle_diff_with,
            helper_diff_with_b,
            "x",
        ),
    ];

    for (what, inner, middle, helper, var) in state_level_cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE {var}\nInit == {var} = 0\nNext == UNCHANGED {var}\nC == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!R) = 1\nInv == (LET I == INSTANCE Helper IN I!R) = 0\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(d.join("Inner.tla"), inner).unwrap();
            std::fs::write(d.join("Middle.tla"), middle).unwrap();
            std::fs::write(d.join("Helper.tla"), helper).unwrap();
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            if out.status.code() == Some(1) {
                assert_ne!(backend, "interp", "interpreter must answer: {at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "generation", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null(), "{at}");
                assert!(v["trace"].is_null(), "{at}");
            } else {
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                let trace = v["trace"].as_array().expect("initial-state trace");
                assert_eq!(trace.len(), 1, "{at}");
                assert_eq!(trace[0]["vars"], serde_json::json!({var: 0}), "{at}");
                if !v["stats"].is_null() {
                    assert_eq!(counts(&v), (1, 1, 1), "{at}");
                }
            }
        }
    }

    let constant_cases = [
        (
            "nested LOCAL INSTANCE WITH chain control with VARIABLE state",
            inner_param,
            middle_nested_local,
            helper_nested_local,
            "state",
        ),
        (
            "transitive non-local INSTANCE WITH control with VARIABLE state",
            inner_param,
            middle_transitive,
            helper_transitive,
            "state",
        ),
        (
            "repeated sibling INSTANCE J!B!Q control with VARIABLE state",
            inner_local_x,
            middle_ab,
            helper_jbq,
            "state",
        ),
        (
            "repeated sibling INSTANCE with distinct WITH: J!A!Q uses P <- 1 (constant)",
            inner_param,
            middle_diff_with,
            helper_diff_with_a,
            "x",
        ),
    ];

    for (what, inner, middle, helper, var) in constant_cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE {var}\nInit == {var} = 0\nNext == UNCHANGED {var}\nC == PrintT(\"hi\") /\\ (LET I == INSTANCE Helper IN I!R) = 1\nInv == (LET I == INSTANCE Helper IN I!R) = 0\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(d.join("Inner.tla"), inner).unwrap();
            std::fs::write(d.join("Middle.tla"), middle).unwrap();
            std::fs::write(d.join("Helper.tla"), helper).unwrap();
            write_spec(d, "M", &tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(151), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["kind"], "config", "{at}");
            assert_eq!(
                v["error"]["message"], "The invariant of Inv is equal to FALSE",
                "{at}"
            );
            assert!(v["stats"].is_null(), "{at}");
            assert!(v["trace"].is_null(), "{at}");
            assert_eq!(v["prints"], serde_json::json!(["\"hi\""]), "{at}");
        }
    }
}

/// Implicit `WITH` substitutions alongside explicit ones (`WITH P <- 1` while `K` is captured
/// implicitly), deep `LOCAL INSTANCE` chains past 64 levels, and inherited `EXTENDS` definitions
/// (`Base!K == 1`) that must not be captured by an enclosing module's `CONSTANT K` all match
/// TLC's `getLevelBound` across both colliding (`VARIABLE x`) and non-colliding (`VARIABLE state`)
/// root specs. Confirmed against TLC (`-workers 1`)
#[test]
fn let_instance_implicit_with_deep_chain_and_inherited_defs() {
    use crate::harness::{counts, json, tier0};
    use crate::support::{BACKENDS, write_spec};

    let assert_state_level = |what: &str, d: &std::path::Path, var: &str| {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            if out.status.code() == Some(1) {
                assert_ne!(backend, "interp", "interpreter must answer: {at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "generation", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null(), "{at}");
                assert!(v["trace"].is_null(), "{at}");
            } else {
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                let trace = v["trace"].as_array().expect("initial-state trace");
                assert_eq!(trace.len(), 1, "{at}");
                assert_eq!(trace[0]["vars"], serde_json::json!({var: 0}), "{at}");
                if !v["stats"].is_null() {
                    assert_eq!(counts(&v), (1, 1, 1), "{at}");
                }
            }
        }
    };

    let assert_constant = |what: &str, d: &std::path::Path| {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{what} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(151), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["kind"], "config", "{at}");
            assert_eq!(
                v["error"]["message"], "The invariant of Inv is equal to FALSE",
                "{at}"
            );
            assert!(v["stats"].is_null(), "{at}");
            assert!(v["trace"].is_null(), "{at}");
            assert_eq!(v["prints"], serde_json::json!(["\"hi\""]), "{at}");
        }
    };

    let root_tla = |var: &str, target: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE {var}\nInit == {var} = 0\nNext == UNCHANGED {var}\nC == PrintT(\"hi\") /\\ (LET I == INSTANCE {target} IN I!R) = 1\nInv == (LET I == INSTANCE {target} IN I!R) = 0\n====\n"
        )
    };

    // 1. Implicit substitution K <- K preserved across explicit WITH P <- 1
    for var in ["x", "state"] {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(
            d.join("Inner.tla"),
            "---- MODULE Inner ----\nCONSTANT P, K\nQ == K\n====\n",
        )
        .unwrap();
        std::fs::write(
            d.join("Middle.tla"),
            "---- MODULE Middle ----\nCONSTANT K\nLOCAL J == INSTANCE Inner WITH P <- 1\nR == J!Q\n====\n",
        )
        .unwrap();
        std::fs::write(
            d.join("Helper.tla"),
            "---- MODULE Helper ----\nLOCAL x == 1\nLOCAL J == INSTANCE Middle WITH K <- x\nR == J!R\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            &root_tla(var, "Helper"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        if var == "x" {
            assert_state_level("implicit K <- K across WITH P <- 1 (VARIABLE x)", d, var);
        } else {
            assert_constant("implicit K <- K across WITH P <- 1 (VARIABLE state)", d);
        }
    }

    // 2. Deep LOCAL INSTANCE chains (65 levels and 64-level control)
    for depth in [65usize, 64] {
        for var in ["x", "state"] {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            std::fs::write(
                d.join(format!("D{depth}.tla")),
                format!("---- MODULE D{depth} ----\nLOCAL x == 1\nR == x\n====\n"),
            )
            .unwrap();
            for i in (1..depth).rev() {
                let next = i + 1;
                std::fs::write(
                    d.join(format!("D{i}.tla")),
                    format!("---- MODULE D{i} ----\nLOCAL J == INSTANCE D{next}\nR == J!R\n====\n"),
                )
                .unwrap();
            }
            write_spec(
                d,
                "M",
                &root_tla(var, "D1"),
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            );
            let label = format!("depth-{depth} LOCAL INSTANCE chain (VARIABLE {var})");
            if var == "x" {
                assert_state_level(&label, d, var);
            } else {
                assert_constant(&label, d);
            }
        }
    }

    // 3. Inherited EXTENDS Base K == 1 (and direct Inner K == 1 control) are not captured by
    // Middle's CONSTANT K substitution K <- x
    let inherited_cases = [
        (
            "inherited EXTENDS Base K == 1 not captured by Middle CONSTANT K",
            Some("---- MODULE Base ----\nK == 1\n====\n"),
            "---- MODULE Inner ----\nEXTENDS Base\nQ == K\n====\n",
        ),
        (
            "direct Inner K == 1 not captured by Middle CONSTANT K",
            None,
            "---- MODULE Inner ----\nK == 1\nQ == K\n====\n",
        ),
    ];
    for (what, base, inner) in inherited_cases {
        for var in ["x", "state"] {
            let dir = tempfile::tempdir().unwrap();
            let d = dir.path();
            if let Some(base_src) = base {
                std::fs::write(d.join("Base.tla"), base_src).unwrap();
            }
            std::fs::write(d.join("Inner.tla"), inner).unwrap();
            std::fs::write(
                d.join("Middle.tla"),
                "---- MODULE Middle ----\nCONSTANT K\nLOCAL J == INSTANCE Inner\nR == J!Q\n====\n",
            )
            .unwrap();
            std::fs::write(
                d.join("Helper.tla"),
                "---- MODULE Helper ----\nLOCAL x == 1\nLOCAL J == INSTANCE Middle WITH K <- x\nR == J!R\n====\n",
            )
            .unwrap();
            write_spec(
                d,
                "M",
                &root_tla(var, "Helper"),
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            );
            assert_constant(&format!("{what} (VARIABLE {var})"), d);
        }
    }

    // 4. Parameterized `LET I(x) == INSTANCE M` with unused param (`K <- 0`), used param
    // (`K <- x`), and `M` binding `x` (parameter/LOCAL) so `pinst` renames `x` to a fresh name
    let pinst_mod = "---- MODULE Mod ----\nEXTENDS Naturals\nCONSTANT K\nHelper == 1\nOut == Helper + K\n====\n";

    // 4a. Unused param `x` (`K <- 0`): synthetic threaded args must not raise level to State
    {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("Mod.tla"), pinst_mod).unwrap();
        std::fs::write(
            d.join("Mid.tla"),
            "---- MODULE Mid ----\nEXTENDS Naturals, TLC\nC == PrintT(\"hi\") /\\ (LET I(x) == INSTANCE Mod WITH K <- 0 IN I(1)!Out = 1)\nInv == LET I(x) == INSTANCE Mod WITH K <- 0 IN PrintT(\"printed1\") /\\ I(1)!Out = 1\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            "---- MODULE M ----\nEXTENDS Mid\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("parameterized LET INSTANCE K <- 0 TRUE on {backend}: {v}");
            assert_eq!(out.status.code(), Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            assert_eq!(counts(&v), (1, 2, 1), "{at}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"hi\"", "\"printed1\""]),
                "{at}"
            );
        }
    }
    {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("Mod.tla"), pinst_mod).unwrap();
        std::fs::write(
            d.join("Mid.tla"),
            "---- MODULE Mid ----\nEXTENDS Naturals, TLC\nC == PrintT(\"hi\") /\\ (LET I(x) == INSTANCE Mod WITH K <- 0 IN I(1)!Out = 1)\nInv == LET I(x) == INSTANCE Mod WITH K <- 0 IN PrintT(\"printed1\") /\\ I(1)!Out = 0\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            "---- MODULE M ----\nEXTENDS Mid\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("parameterized LET INSTANCE K <- 0 FALSE on {backend}: {v}");
            assert_eq!(out.status.code(), Some(151), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["kind"], "config", "{at}");
            assert_eq!(
                v["error"]["message"], "The invariant of Inv is equal to FALSE",
                "{at}"
            );
            assert!(v["stats"].is_null(), "{at}");
            assert!(v["trace"].is_null(), "{at}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"hi\"", "\"printed1\""]),
                "{at}"
            );
        }
    }

    // 4b. Used param `x` (`K <- x`): renamed instance param keeps written spelling `"x"`
    for var in ["x", "state"] {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("Mod.tla"), pinst_mod).unwrap();
        std::fs::write(
            d.join("Mid.tla"),
            "---- MODULE Mid ----\nEXTENDS Naturals, TLC\nC == PrintT(\"hi\") /\\ (LET I(x) == INSTANCE Mod WITH K <- x IN I(1)!Out = 2)\nInv == LET I(x) == INSTANCE Mod WITH K <- x IN PrintT(\"printed2\") /\\ I(1)!Out = 0\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            &format!(
                "---- MODULE M ----\nEXTENDS Mid\nVARIABLE {var}\nInit == {var} = 0\nNext == {var}' = {var}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at =
                format!("parameterized LET INSTANCE K <- x (VARIABLE {var}) on {backend}: {v}");
            if var == "x" {
                if out.status.code() == Some(1) {
                    assert_ne!(backend, "interp", "interpreter must answer: {at}");
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert_eq!(v["error"]["kind"], "generation", "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                    assert!(v["stats"].is_null(), "{at}");
                    assert!(v["trace"].is_null(), "{at}");
                } else {
                    assert_eq!(out.status.code(), Some(12), "{at}");
                    assert_eq!(v["result"], "violation", "{at}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}");
                    assert_eq!(v["prints"], serde_json::json!(["\"printed2\""]), "{at}");
                    let trace = v["trace"].as_array().expect("initial-state trace");
                    assert_eq!(trace.len(), 1, "{at}");
                    assert_eq!(trace[0]["vars"], serde_json::json!({var: 0}), "{at}");
                    if !v["stats"].is_null() {
                        assert_eq!(counts(&v), (1, 1, 1), "{at}");
                    }
                }
            } else {
                assert_eq!(out.status.code(), Some(151), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "config", "{at}");
                assert_eq!(
                    v["error"]["message"], "The invariant of Inv is equal to FALSE",
                    "{at}"
                );
                assert!(v["stats"].is_null(), "{at}");
                assert!(v["trace"].is_null(), "{at}");
                assert_eq!(
                    v["prints"],
                    serde_json::json!(["\"hi\"", "\"printed2\""]),
                    "{at}"
                );
            }
        }
    }

    // 4c. Parameterized `LET I(x) == INSTANCE Mod` where `Mod` binds `x` as a param or `LOCAL`
    let pinst_shadow_cases = [
        (
            "Mod binds param x with K <- x (VARIABLE x)",
            "---- MODULE Mod ----\nEXTENDS Naturals\nCONSTANT K\nHelper(x) == x + 1\nOut == Helper(0) + K\n====\n",
            "x",
            "x",
            true,
        ),
        (
            "Mod binds param x with K <- x (VARIABLE state)",
            "---- MODULE Mod ----\nEXTENDS Naturals\nCONSTANT K\nHelper(x) == x + 1\nOut == Helper(0) + K\n====\n",
            "x",
            "state",
            false,
        ),
        (
            "Mod binds LOCAL x with K <- x (VARIABLE x)",
            "---- MODULE Mod ----\nEXTENDS Naturals\nCONSTANT K\nLOCAL x == 10\nHelper == 1\nOut == Helper + K\n====\n",
            "x",
            "x",
            true,
        ),
        (
            "Mod binds LOCAL x with K <- 0 (VARIABLE x)",
            "---- MODULE Mod ----\nEXTENDS Naturals\nCONSTANT K\nLOCAL x == 10\nHelper == 1\nOut == Helper + K\n====\n",
            "0",
            "x",
            false,
        ),
    ];
    for (what, mod_src, sub, var, expect_state) in pinst_shadow_cases {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("Mod.tla"), mod_src).unwrap();
        std::fs::write(
            d.join("Mid.tla"),
            format!(
                "---- MODULE Mid ----\nEXTENDS Naturals, TLC\nC == PrintT(\"hi\") /\\ (LET I(x) == INSTANCE Mod WITH K <- {sub} IN I(1)!Out = 2)\nInv == LET I(x) == INSTANCE Mod WITH K <- {sub} IN I(1)!Out = 0\n====\n"
            ),
        )
        .unwrap();
        write_spec(
            d,
            "M",
            &format!(
                "---- MODULE M ----\nEXTENDS Mid\nVARIABLE {var}\nInit == {var} = 0\nNext == {var}' = {var}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        if expect_state {
            assert_state_level(what, d, var);
        } else {
            assert_constant(what, d);
        }
    }

    // 4d. Operator `OpArgNode` eta-expansion (`WITH F <- x` and parameterized `Ignore(x)`)
    // where `x(a)` is an operator colliding with root `VARIABLE x`: TLC evaluates both at
    // constant level (exit 151 with `"hi"` printed at startup).
    {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(
            d.join("Mod.tla"),
            "---- MODULE Mod ----\nEXTENDS Naturals\nCONSTANT F(_)\nOut == F(1)\n====\n",
        )
        .unwrap();
        std::fs::write(
            d.join("Mid.tla"),
            "---- MODULE Mid ----\nEXTENDS Naturals, TLC\nLOCAL x(a) == a + 1\nC == PrintT(\"hi\") /\\ (LET I == INSTANCE Mod WITH F <- x IN I!Out = 2)\nInv == LET I == INSTANCE Mod WITH F <- x IN I!Out = 0\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            "---- MODULE M ----\nEXTENDS Mid\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        assert_constant("WITH F <- x operator substitution (VARIABLE x)", d);
    }
    {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(
            d.join("Mod.tla"),
            "---- MODULE Mod ----\nEXTENDS Naturals\nCONSTANT K\nLOCAL x(a) == a + 1\nIgnore(Op(_)) == 1\nOut == Ignore(x) + K\n====\n",
        )
        .unwrap();
        std::fs::write(
            d.join("Mid.tla"),
            "---- MODULE Mid ----\nEXTENDS Naturals, TLC\nC == PrintT(\"hi\") /\\ (LET I(p) == INSTANCE Mod WITH K <- 0 IN I(1)!Out = 1)\nInv == LET I(p) == INSTANCE Mod WITH K <- 0 IN I(1)!Out = 0\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            "---- MODULE M ----\nEXTENDS Mid\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        assert_constant("parameterized Ignore(x) OpArgNode (VARIABLE x)", d);
    }

    // 5. Function definition lowering (`F[n \in {1}] == ...`) and exported standard-module
    // definitions in `LET INSTANCE`:
    // - Synthetic `F!app` / bound-argument plumbing must not trigger `named_as_variable`
    // - Real references to `n` or recursive `f[...]` / `f` inside the body must preserve
    //   their written spelling and raise to state level when colliding with a root VARIABLE
    // - `LET I == INSTANCE H` where `H` has `EXTENDS Naturals` walks `Naturals`'s exported
    //   `a - b == CHOOSE n : b + n = a` in `LetInNode.getLets()` (exit 12 for `VARIABLE n`,
    //   exit 151 for `VARIABLE state`); without `EXTENDS Naturals` (or with `LOCAL INSTANCE
    //   Naturals`), `F[n \in {1}] == 0` stays constant (exit 151) even for `VARIABLE n`.
    let fcn_extends_cases = [
        (
            "EXTENDS H: F[n \\in {1}] == 0 with VARIABLE n",
            "---- MODULE H ----\nEXTENDS Naturals\nR == LET F[n \\in {1}] == 0 IN 1\n====\n",
            "n",
            false,
        ),
        (
            "EXTENDS H: F[n \\in {1}] == 0 with VARIABLE state",
            "---- MODULE H ----\nEXTENDS Naturals\nR == LET F[n \\in {1}] == 0 IN 1\n====\n",
            "state",
            false,
        ),
        (
            "EXTENDS H: F[n \\in {1}] == n with VARIABLE n",
            "---- MODULE H ----\nEXTENDS Naturals\nR == LET F[n \\in {1}] == n IN 1\n====\n",
            "n",
            true,
        ),
        (
            "EXTENDS H: recursive f[n \\in {0}] == IF n = 0 THEN 1 ELSE f[n - 1] with VARIABLE f",
            "---- MODULE H ----\nEXTENDS Naturals\nR == LET f[n \\in {0}] == IF n = 0 THEN 1 ELSE f[n - 1] IN 1\n====\n",
            "f",
            true,
        ),
        (
            "EXTENDS H: recursive f[n \\in {0}] with VARIABLE state",
            "---- MODULE H ----\nEXTENDS Naturals\nR == LET f[n \\in {0}] == IF n = 0 THEN 1 ELSE f[n - 1] IN 1\n====\n",
            "state",
            false,
        ),
    ];
    for (what, h_src, var, expect_state) in fcn_extends_cases {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("H.tla"), h_src).unwrap();
        write_spec(
            d,
            "M",
            &format!(
                "---- MODULE M ----\nEXTENDS Naturals, TLC, H\nVARIABLE {var}\nInit == {var} = 0\nNext == {var}' = {var}\nC == PrintT(\"hi\") /\\ R = 1\nInv == R = 0\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        if expect_state {
            assert_state_level(what, d, var);
        } else {
            assert_constant(what, d);
        }
    }

    let fcn_let_instance_cases = [
        (
            "LET INSTANCE H (EXTENDS Naturals): F[n \\in {1}] == 0 with VARIABLE n",
            "---- MODULE H ----\nEXTENDS Naturals\nR == LET F[n \\in {1}] == 0 IN 1\n====\n",
            "n",
            true,
        ),
        (
            "LET INSTANCE H (EXTENDS Naturals): F[n \\in {1}] == 0 with VARIABLE state",
            "---- MODULE H ----\nEXTENDS Naturals\nR == LET F[n \\in {1}] == 0 IN 1\n====\n",
            "state",
            false,
        ),
        (
            "LET INSTANCE H (no Naturals): F[n \\in {1}] == 0 with VARIABLE n",
            "---- MODULE H ----\nR == LET F[n \\in {1}] == 0 IN 1\n====\n",
            "n",
            false,
        ),
        (
            "LET INSTANCE H (LOCAL INSTANCE Naturals): F[n \\in {1}] == 0 with VARIABLE n",
            "---- MODULE H ----\nLOCAL INSTANCE Naturals\nR == LET F[n \\in {1}] == 0 IN 1\n====\n",
            "n",
            false,
        ),
    ];
    for (what, h_src, var, expect_state) in fcn_let_instance_cases {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("H.tla"), h_src).unwrap();
        write_spec(
            d,
            "M",
            &format!(
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE {var}\nInit == {var} = 0\nNext == {var}' = {var}\nC == PrintT(\"hi\") /\\ (LET I == INSTANCE H IN I!R) = 1\nInv == (LET I == INSTANCE H IN I!R) = 0\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        if expect_state {
            assert_state_level(what, d, var);
        } else {
            assert_constant(what, d);
        }
    }

    // 6. Erased operands under `CONSTANT F = 1`: `IrLevels` walks erased operands for
    // `TlcBound` without evaluating them at runtime.
    {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(
            d.join("H.tla"),
            "---- MODULE H ----\nEXTENDS TLC\nF(a) == a\nG(x) == x\nC == PrintT(\"hi\") /\\ F(G(1)) = 1\nInv == F(G(1)) = 0\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            "---- MODULE M ----\nEXTENDS Naturals, TLC, H\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F = 1\n",
        );
        assert_state_level("CONSTANT F = 1 erased operand G(x) with VARIABLE x", d, "x");
    }
    {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(
            d.join("H.tla"),
            "---- MODULE H ----\nEXTENDS TLC\nF(a) == a\nG(y) == y\nC == PrintT(\"hi\") /\\ F(G(1)) = 1\nInv == F(G(1)) = 0\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            "---- MODULE M ----\nEXTENDS Naturals, TLC, H\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F = 1\n",
        );
        assert_constant("CONSTANT F = 1 erased operand G(y) with VARIABLE x", d);
    }
    {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(
            d.join("H.tla"),
            "---- MODULE H ----\nEXTENDS TLC\nF(a) == a\nC == PrintT(\"hi\") /\\ F(PrintT(\"dead\")) = 1\nInv == F(PrintT(\"dead\")) = 1\n====\n",
        )
        .unwrap();
        write_spec(
            d,
            "M",
            "---- MODULE M ----\nEXTENDS Naturals, TLC, H\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F = 1\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let out = tier0(&[
                "check",
                "M.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .current_dir(d)
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("CONSTANT F = 1 erased PrintT(\"dead\") on {backend}: {v}");
            if out.status.code() == Some(1) {
                assert_ne!(backend, "interp", "interpreter must answer: {at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "generation", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null(), "{at}");
                assert!(v["trace"].is_null(), "{at}");
            } else {
                assert_eq!(out.status.code(), Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(v["prints"], serde_json::json!(["\"hi\""]), "{at}");
                assert_eq!(counts(&v), (1, 2, 1), "{at}");
            }
        }
    }

    // 7. `OpArgNode` passed to an operator replaced by `CONSTANT F = 1`, even when the passed
    // `LOCAL G(a)` also has a scoped cfg value `CONSTANT G = [H] 2` and collides with root
    // `VARIABLE G`: TLC treats `G` in `F(G)` as an `OpArgNode` (level 0 -> prints `"hi"`,
    // exit 151), while applying `G(1)` directly is an `OpApplNode` (state level -> skips
    // `"hi"`, exit 12, trace `G = 0`).
    let op_arg_cfg_value_cases = [
        (
            "CONSTANT F = 1, CONSTANT G = [H] 2, F(G) OpArgNode with VARIABLE G",
            "---- MODULE H ----\nEXTENDS TLC\nLOCAL G(a) == a\nF(Op(_)) == Op(1)\nC == PrintT(\"hi\") /\\ F(G) = 1\nInv == F(G) = 0\n====\n",
            "G",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F = 1\nCONSTANT G = [H] 2\n",
            false,
        ),
        (
            "CONSTANT F = 1, CONSTANT G = [H] 2, F(G) OpArgNode with VARIABLE state",
            "---- MODULE H ----\nEXTENDS TLC\nLOCAL G(a) == a\nF(Op(_)) == Op(1)\nC == PrintT(\"hi\") /\\ F(G) = 1\nInv == F(G) = 0\n====\n",
            "state",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F = 1\nCONSTANT G = [H] 2\n",
            false,
        ),
        (
            "CONSTANT F = 1 without G override, F(G) OpArgNode with VARIABLE G",
            "---- MODULE H ----\nEXTENDS TLC\nLOCAL G(a) == a\nF(Op(_)) == Op(1)\nC == PrintT(\"hi\") /\\ F(G) = 1\nInv == F(G) = 0\n====\n",
            "G",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F = 1\n",
            false,
        ),
        (
            "CONSTANT G = [H] 2, direct G(1) OpApplNode with VARIABLE G",
            "---- MODULE H ----\nEXTENDS TLC\nLOCAL G(a) == a\nF(Op(_)) == Op(1)\nC == PrintT(\"hi\") /\\ G(1) = 1\nInv == G(1) = 0\n====\n",
            "G",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F = 1\nCONSTANT G = [H] 2\n",
            true,
        ),
    ];
    for (what, h_src, var, cfg_src, expect_state) in op_arg_cfg_value_cases {
        let dir = tempfile::tempdir().unwrap();
        let d = dir.path();
        std::fs::write(d.join("H.tla"), h_src).unwrap();
        write_spec(
            d,
            "M",
            &format!(
                "---- MODULE M ----\nEXTENDS Naturals, TLC, H\nVARIABLE {var}\nInit == {var} = 0\nNext == {var}' = {var}\n====\n"
            ),
            cfg_src,
        );
        if expect_state {
            assert_state_level(what, d, var);
        } else {
            assert_constant(what, d);
        }
    }
}
