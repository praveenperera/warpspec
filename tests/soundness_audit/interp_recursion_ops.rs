//! Interpreter and frontend parity for cyclic `[][Next]_vars` subscripts, lazy recursive
//! function definitions, temporal-level `NEXT` formulas, prefix built-in operators, and
//! `LET`-scoped `INSTANCE` expansion (all confirmed against TLC 2026.12.01).

use crate::harness::{AUTO_COLD, json, run};
use crate::support::{BACKENDS, Verdict, arg, assert_verdict, assert_verdict_past, write_spec};

/// TLC: a cyclic cfg override on the subscript of `[][Next]_vars` (`vars <- ReDefVars` where
/// `ReDefVars == <<vars, z>>`) overflows `SpecProcessor.SubscriptCollector` before computing
/// initial states and exits 255 with no states or trace.
#[test]
fn cyclic_subscript_override_exits_255() {
    let base = "\
---- MODULE Base ----
VARIABLE x
vars == <<x>>
Init == x = FALSE
A(n) == x' = TRUE
B == x' = FALSE
Next == \\E i \\in {1, 2} : A(i) \\/ B
Spec == Init /\\ [][Next]_vars
====
";
    let main = "\
---- MODULE M ----
EXTENDS Base
VARIABLE z
ReDefInit == x \\in BOOLEAN /\\ z = TRUE /\\ Init
ReDefA(n) == A(n) /\\ z' = ~z
ReDefB == B /\\ z' = ~z
ReDefVars == <<vars, z>>
====
";
    let cfg = "\
SPECIFICATION Spec
CONSTANT
    Init <- ReDefInit
    A <- ReDefA
    B <- ReDefB
    vars <- ReDefVars
";
    assert_verdict_past(
        "cyclic subscript override",
        main,
        cfg,
        &[("Base", base)],
        Verdict::Refused,
        Verdict::Error(255),
    );
}

/// TLC: recursive function definitions (`f[i \in S] == ...`) evaluate lazily on application
/// (`EvalControl.KeepLazy`), so self-indexing nested constructors like `f[i][1]` and `g[i][j-1]`,
/// full equality checks like `h[2, 3] = [i \in 0..3 |-> i + 5]`, `DOMAIN` on recursive functions,
/// and passing a lazy function through an operator parameter all terminate (exit 0, 1 distinct,
/// 2 generated).
#[test]
fn lazy_recursive_function_definitions_match_tlc() {
    let tla = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 2
Next == UNCHANGED x

f[i \\in 0..5] == [j \\in 0..5 |->
                    IF j = 0
                      THEN [k \\in 0..i |-> IF k = 0 THEN i ELSE f[i][1] + 1]
                      ELSE IF i = 0 THEN j ELSE f[i - 1][j] + 1]

g[i \\in 0..5] == [j \\in 0..i |->
                    IF j = 0
                      THEN IF i = 0 THEN 0 ELSE g[i - 1][i - 1]
                      ELSE g[i][j - 1] + x]

h[i \\in 0..3, j \\in 0..3] == [k \\in 0..3 |->
                                 IF k = 0
                                   THEN IF j = 0
                                          THEN IF i = 0 THEN 0 ELSE h[i - 1, j][k] + 1
                                          ELSE h[i, j - 1][k] + 1
                                   ELSE h[i, j][k - 1] + 1]

Apply3(fn) == fn[3] + fn[3]

Inv ==
    /\\ f[4][3] = 7
    /\\ f[4][0][2] = 6
    /\\ DOMAIN g[3] = 0..3
    /\\ DOMAIN f[5][0] = 0..5
    /\\ g[3][3] = 12
    /\\ g[3][1] = 8
    /\\ DOMAIN h[1, 2] = 0..3
    /\\ DOMAIN h = (0..3) \\X (0..3)
    /\\ h[2, 3] = [i \\in 0..3 |-> i + 5]
    /\\ h[1, 2][3] = 6
    /\\ Apply3(f[4]) = 14
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert_verdict_past(
        "lazy recursive functions",
        tla,
        cfg,
        &[],
        Verdict::Refused,
        Verdict::Ok(1, 2),
    );
}

/// TLC: `SpecProcessor.processConfigInitAndNext` does not reject a temporal-level `NEXT` at load
/// time. With 0 initial states TLC exits 0 (0 distinct, 0 generated); when reached on a state
/// TLC raises `EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` (exit 75 with the 1-state trace).
#[test]
fn temporal_next_matches_tlc_when_unreached_and_when_reached() {
    let unreached = "\
---- MODULE M ----
EXTENDS Bags, Sequences, FiniteSets, TLC, RealTime, Naturals, Integers, Randomization
VARIABLE x
Init == FALSE /\\ x = 0
Next == [][FALSE /\\ x' = x]_<<x>>
====
";
    let cfg = "INIT Init\nNEXT Next\n";
    assert_verdict_past(
        "temporal Next unreached",
        unreached,
        cfg,
        &[],
        Verdict::Refused,
        Verdict::Ok(0, 0),
    );

    let reached = "\
---- MODULE M ----
VARIABLE x
Init == x = 0
Next == [][FALSE /\\ x' = x]_<<x>>
====
";
    assert_verdict_past(
        "temporal Next reached",
        reached,
        cfg,
        &[],
        Verdict::Refused,
        Verdict::ErrorTrace(75, "x", &["0"]),
    );
}

/// TLC: prefix calls to built-in operators (`\in(1, {1})`, `\cup({1}, {2})`), user-defined
/// operator symbols (`+(4, 6)`), and higher-order built-in arguments (`Apply(\in, 1, {1})`)
/// all evaluate cleanly across tier 0 and compiled backends (exit 0, 0 distinct, 0 generated).
#[test]
fn prefix_and_higher_order_builtin_operators_match_tlc() {
    let tla = "\
---- MODULE M ----
z + y == <<2, z, y>>
ASSUME +(4, 6) = <<2, 4, 6>>
z \\leq y == <<64, z, y>>
ASSUME \\leq(4, 6) = <<64, 4, 6>>
ASSUME <=(4, 6) = <<64, 4, 6>>
ASSUME =<(4, 6) = <<64, 4, 6>>
-. z == <<63, z>>
ASSUME -.(4) = <<63, 4>>
ASSUME \\in(1, {1})
ASSUME \\cup({1}, {2}) = {1, 2}
Apply(Op(_, _), a, b) == Op(a, b)
ASSUME Apply(\\in, 1, {1})
ASSUME Apply(\\cup, {1}, {2}) = {1, 2}
====
";
    assert_verdict("prefix builtins", tla, "", &[], Verdict::Ok(0, 0));
}

/// TLC: an `INSTANCE` inside a `LET` expands in that `LET`'s lexical scope, capturing local
/// definitions implicitly (`LET x == y + 1  M == INSTANCE Helper`), honoring outer bindings over
/// inner shadowing, and supporting explicit `WITH` substitutions across tier 0 and compiled
/// backends (exit 0, 5 distinct, 6 generated).
#[test]
fn let_instance_captures_local_bindings_across_backends() {
    let helper = "\
---- MODULE Helper ----
EXTENDS Naturals
VARIABLE x
xplus1 == x + 1
====
";
    let tla = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == LET x == y + 1
            I == INSTANCE Helper
        IN  y' = (I!xplus1 - 1) % 5
Spec == Init /\\ [][Next]_y /\\ WF_y(Next)
Inv ==
    /\\ y \\in 0..4
    /\\ (LET x == 1
            I == INSTANCE Helper
        IN  I!xplus1) = 2
    /\\ (LET x == 10
            I == INSTANCE Helper
        IN  I!xplus1) = 11
    /\\ (LET J == INSTANCE Helper WITH x <- y + 2
        IN  J!xplus1) = y + 3
Liveness == []<>(y = 4)
====
";
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Liveness\n";
    assert_verdict(
        "LET INSTANCE lexical capture",
        tla,
        cfg,
        &[("Helper", helper)],
        Verdict::Ok(5, 6),
    );
}

/// TLC: a `LET`-scoped `INSTANCE` expands hygienically without capturing caller local bindings
/// that shadow standard or imported operators (`LET Len(s) == 100`, `\E Len \in {7}`, operator
/// parameters, or parameterized instance parameters), while still preserving implicit capture
/// for a sibling `LET INSTANCE` that declares that same name as a `CONSTANT` (exit 0, 1
/// distinct, 2 generated on every backend).
#[test]
fn let_instance_does_not_capture_shadowed_standard_operators() {
    let helper = "\
---- MODULE SeqHelper ----
EXTENDS Sequences
CONSTANT N
F == Len(<<N, N>>)
====
";
    let cap_helper = "\
---- MODULE CapHelper ----
CONSTANT Len
Val == Len
====
";
    let tla = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
OpLet(N) ==
    LET Len(s) == 100
        I == INSTANCE SeqHelper
    IN  I!F + Len(<<1>>)
OpQuant ==
    \\E Len \\in {7} :
        LET I == INSTANCE SeqHelper WITH N <- 1
            J == INSTANCE CapHelper
        IN  I!F = 2 /\\ J!Val = 7
OpParam(Len) ==
    LET I == INSTANCE SeqHelper WITH N <- Len
    IN  I!F + Len
OpPInst ==
    LET I(Len) == INSTANCE SeqHelper WITH N <- Len
    IN  I(5)!F
Init == x = OpLet(1)
Next == UNCHANGED x
Inv ==
    /\\ x = 102
    /\\ OpQuant
    /\\ OpParam(4) = 6
    /\\ OpPInst = 2
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert_verdict(
        "LET INSTANCE standard op hygiene",
        tla,
        cfg,
        &[("SeqHelper", helper), ("CapHelper", cap_helper)],
        Verdict::Ok(1, 2),
    );
}

#[test]
fn zero_argument_action_let_keeps_its_name_and_successor() {
    let dir = tempfile::tempdir().unwrap();
    let tla = r#"---- MODULE LocalAction ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == LET Step == y' = y + 2
        IN Step
Inv == y < 2
====
"#;
    let (spec, cfg) = write_spec(
        dir.path(),
        "LocalAction",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in BACKENDS {
        let (exit, report) = crate::support::check(&spec, &cfg, backend, &[]);
        assert_eq!(exit, Some(12), "{backend}: {report}");
        let totals = ["compiled_bfs", "stopped_bfs", "stats"]
            .into_iter()
            .map(|field| &report[field])
            .find(|s| s.is_object())
            .expect("search counts");
        for field in ["distinct", "generated", "depth"] {
            assert_eq!(totals[field], 2, "{backend}: {report}");
        }
        assert_eq!(report["violation"]["property"], "Inv");
        assert_eq!(report["trace"][0]["vars"]["y"], 0);
        assert_eq!(report["trace"][1]["vars"]["y"], 2);
        assert_eq!(report["trace"][1]["action"], "Step");
    }
}

/// TLC: a `LET`-scoped `INSTANCE` of a module declaring constants or variables wraps its
/// expanded definitions in a `SubstInNode`, so TLC keeps `I!N` as one action rather than
/// splitting `I!N == A \/ B` into `<I!B>` (or losing the name to `<Next>`), for both explicit
/// `WITH` and implicit variable capture; an unsubstituted module without declarations keeps
/// `<Next>`.
#[test]
fn let_instance_action_splitting_and_labels_match_tlc() {
    let helper = "\
---- MODULE H ----
EXTENDS Naturals
VARIABLE v
A == v' = v + 1
B == v' = v + 2
N == A \\/ B
====
";
    let helper_no_decl = "\
---- MODULE H2 ----
Two == 2
====
";
    let explicit_with = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == LET I == INSTANCE H WITH v <- y IN I!N
Inv == y < 2
====
";
    let implicit_var = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == LET I == INSTANCE H IN I!N
Inv == v < 2
====
";
    let unsubstituted = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == LET k == 1
            I == INSTANCE H2
            m == 0
        IN  \\/ y' = y + k + m
            \\/ y' = y + I!Two
Inv == y < 2
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let cases = [
        (
            "renamed zero-argument local",
            r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == LET Len == y' = y + 2
            I == INSTANCE SeqM WITH N <- 1
        IN Len
Inv == y < 2
====
"#,
            "SeqM",
            "---- MODULE SeqM ----\nEXTENDS Sequences\nCONSTANT N\nF == Len(<<N, N>>)\n====\n",
            "Len",
        ),
        (
            "renamed local",
            r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == LET Len(k) == y' = y + k
            I == INSTANCE SeqM WITH N <- 1
        IN Len(2)
Inv == y < 2
====
"#,
            "SeqM",
            "---- MODULE SeqM ----\nEXTENDS Sequences\nCONSTANT N\nF == Len(<<N, N>>)\n====\n",
            "Len",
        ),
        ("explicit WITH", explicit_with, "H", helper, "I!N"),
        ("implicit var", implicit_var, "H", helper, "I!N"),
        ("unsubstituted", unsubstituted, "H2", helper_no_decl, "Next"),
    ];
    for (label, tla, h_name, h_src, want_action) in cases {
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::write(dir.path().join(format!("{h_name}.tla")), h_src).expect("write helper");
        let (spec, cfg_path) = write_spec(dir.path(), "M", tla, cfg);
        for backend in BACKENDS {
            let out = run(&[
                "check",
                arg(&spec),
                arg(&cfg_path),
                "--cpu",
                "--cpu-backend",
                backend,
                "--tlc-ints",
                "--json",
                "--no-cache",
            ]);
            assert_eq!(
                out.status.code(),
                Some(12),
                "{label} ({backend}): {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let report = json(&out);
            let trace = report["trace"].as_array().expect("trace array");
            assert_eq!(trace.len(), 2, "{label} ({backend}): {trace:?}");
            assert_eq!(
                trace[1]["action"].as_str(),
                Some(want_action),
                "{label} ({backend}): wrong action label in {trace:?}"
            );
        }
    }
}

/// TLC: a constant recursive function definition evaluates its domain once at startup as a lazy
/// `FcnLambdaValue` (printing `Print` in the domain once, not per application or recursive step),
/// while deferring a domain evaluation error until the function is first applied (exit 76).
#[test]
fn constant_recursive_function_domain_runs_once_at_startup() {
    let tla_print = "\
---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
f[i \\in Print(\"dom\", 0..3)] == IF i = 0 THEN 0 ELSE f[i - 1] + 1
Init == x = 0
Next == x' = (x + 1) % 2
Inv == f[3] = 3 /\\ f[2] = 2
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg_path) = write_spec(dir.path(), "M", tla_print, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&cfg_path),
        "--cpu",
        "--cpu-backend",
        AUTO_COLD,
        "--tlc-ints",
        "--json",
        "--no-cache",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "rec_fn print: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report = json(&out);
    assert_eq!(report["stats"]["distinct"].as_u64(), Some(2));
    assert_eq!(report["stats"]["generated"].as_u64(), Some(3));
    let prints: Vec<&str> = report["prints"]
        .as_array()
        .expect("prints array")
        .iter()
        .filter_map(|v| v.as_str())
        .collect();
    assert_eq!(
        prints,
        vec!["\"dom\"  0..3"],
        "domain Print must run once at startup like TLC"
    );

    let tla_err = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
f[i \\in 0..\"a\"] == IF i = 0 THEN 0 ELSE f[i - 1] + 1
Init == x = 0
Next == x' = (x + 1) % 2
Inv == x = 0 \\/ f[1] = 1
====
";
    assert_verdict(
        "constant rec_fn domain error deferred to first use",
        tla_err,
        cfg,
        &[],
        Verdict::ErrorTrace(76, "x", &["0", "1"]),
    );

    // First use of a constant recursive function as a complete value (`Init == x = f`)
    // matches TLC across all backends (no RefCell borrow panic)
    let tla_val = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
f[i \\in 0..3] == IF i = 0 THEN 0 ELSE f[i - 1] + 1
Init == x = f
Next == UNCHANGED x
Inv == x[3] = 3
====
";
    assert_verdict(
        "constant rec_fn complete value",
        tla_val,
        cfg,
        &[],
        Verdict::Ok(1, 2),
    );
}
