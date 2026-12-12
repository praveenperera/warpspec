//! Java module overrides reached through `LET I == INSTANCE Mod` and `Graphs!AreConnectedIn`
//! argument validation (TLC 2026.12.01 with CommunityModules). Expanding a `LET`-scoped
//! `INSTANCE` into a local `LET` once dropped each expanded definition's `(origin_module,
//! origin_name)`, so the interpreter evaluated the pure TLA+ body instead of TLC's Java
//! override (failing `Graphs!AreConnectedIn` with `Seq(...) is not enumerable` exit 76 on
//! `MCEWD687a` instead of checking `TreeWithRoot` and finding the temporal violation, or
//! mis-evaluating `Bags!IsABag`, `BagsExt!FoldBag`, and `TLCExt!TLCDefer`). Unimplemented
//! Java overrides (`Graphs!SimplePath`, `Graphs!IsStronglyConnected`, `UndirectedGraphs!SimplePath`,
//! `UndirectedGraphs!AreConnectedIn`) must also be refused cleanly rather than falling back to
//! their unenumerable `Seq(G.node)` definitions, and `Graphs!AreConnectedIn` validates both
//! `node` and `edge` set fields up front as `AbstractGraphs.toGraph` does

use crate::support::{Verdict, assert_verdict, assert_verdict_past};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// `LET G == INSTANCE Graphs` dispatches `G!AreConnectedIn` (directly and inside
/// `G!IsTreeWithRoot`) to TLC's Java override in the interpreter while the compiled tiers
/// refuse qualified native operators cleanly (exit 1). Confirmed with TLC 2026.12.01:
/// 2 distinct, 3 generated states (exit 0)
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
    assert_verdict_past(
        "LET G == INSTANCE Graphs",
        tla,
        CFG,
        &[],
        Verdict::Refused,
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
    assert_verdict_past(
        "nested INSTANCE of LET G == INSTANCE Graphs",
        main,
        CFG,
        &[("Helper", helper)],
        Verdict::Refused,
        Verdict::Ok(1, 2),
    );
}

/// Value-level (`Bags!IsABag`), higher-order (`BagsExt!FoldBag`), and lazy-argument
/// (`TLCExt!TLCDefer`) Java overrides all dispatch through `LET I == INSTANCE Mod` in the
/// interpreter rather than evaluating the pure TLA+ bodies (where `IsABag(1)` fails on
/// `DOMAIN 1`, `FoldBag` gives 34 instead of 14, and `TLCDefer(1 \div 0)` divides by zero).
/// Confirmed with TLC 2026.12.01: each passes with 1 distinct, 2 generated states (exit 0)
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
    assert_verdict_past(
        "LET B == INSTANCE Bags IsABag",
        bags,
        CFG,
        &[],
        Verdict::Refused,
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
    assert_verdict_past(
        "LET B == INSTANCE BagsExt FoldBag",
        fold_bag,
        CFG,
        &[],
        Verdict::Refused,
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
    assert_verdict_past(
        "LET E == INSTANCE TLCExt TLCDefer",
        defer,
        CFG,
        &[],
        Verdict::Refused,
        Verdict::Ok(1, 2),
    );
}

/// Unimplemented Java overrides (`Graphs!SimplePath`, `UndirectedGraphs!AreConnectedIn`) are
/// refused cleanly (exit 1) both directly and via `LET I == INSTANCE Mod` on every backend,
/// never falling through to `Seq(G.node)` (exit 76)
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
        Verdict::Refused,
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
    assert_verdict_past(
        "unused LET E == INSTANCE TLCExt",
        tla,
        CFG,
        &[],
        Verdict::Refused,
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
                if backend == AUTO_COLD {
                    assert_eq!(v["tier0"]["outcome"], "declined", "{v}");
                }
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
    use crate::harness::{AUTO_COLD, counts, json, tier0};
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
            if backend == AUTO_COLD {
                assert_eq!(v["tier0"]["outcome"], "declined", "{v}");
            }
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

/// Java TLC writes 1 then TRUE. The generator cannot compute SimplePath.
/// Refuse before the search and do not replay the earlier append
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
        assert!(
            v["error"]["message"]
                .as_str()
                .unwrap()
                .contains("startup definition After"),
            "{v}"
        );
        assert!(v["stats"].is_null(), "{v}");
        let row = if cfg!(windows) { "1\r\n" } else { "1\n" };
        assert_eq!(
            std::fs::read_to_string(dir.path().join("before.csv")).unwrap(),
            row
        );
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
