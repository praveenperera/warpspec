//! Interpreter and frontend parity for cyclic `[][Next]_vars` subscripts, lazy recursive
//! function definitions, temporal-level `NEXT` formulas, prefix built-in operators, and
//! `LET`-scoped `INSTANCE` expansion (all confirmed against TLC 2026.12.01).

use crate::support::{Verdict, assert_verdict, assert_verdict_past};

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
