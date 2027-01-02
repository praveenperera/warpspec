//! `LET` bindings on the pipeline: scoping, shadowing, capture, recursion and higher-order
//! operators, and how often TLC evaluates what a binding holds
//!
//! TLC keeps a `LET` value once computed, holds a function constructor lazy until something
//! normalizes it, and evaluates an effect in a binding once. A case whose answer rests on such
//! history is declined, and the interpreter answers it with TLC's counts

#[path = "support/parity.rs"]
mod parity;

use parity::{Answer, Case, Decline, End, invariant_error, rustc_agrees};
use warpspec_gen::pipeline::TrapReason;

const TYPED: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
const CHECKED: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// A one-state check of `inv` on `v = 0`, after the lines `head`
fn holding(name: &str, extends: &str, head: &str, inv: &str) -> Case {
    Case::new(
        name,
        &format!(
            "EXTENDS {extends}\nVARIABLE v\n{head}\nInit == v = 0\nNext == UNCHANGED v\nInv == {inv}"
        ),
        CHECKED,
    )
}

#[test]
fn a_tuple_bound_by_let_reads_alike_on_every_branch() {
    let mut models = Vec::new();
    for (name, answer, step) in [
        (
            "LetTupleReport",
            Answer::Compiles(End::Pass, (2, 3, 2)),
            r"IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]",
        ),
        (
            "LetTupleSwapped",
            Answer::Compiles(End::Pass, (2, 3, 2)),
            r"IF a[1] = 0 /\ y = 0 THEN y' = 1 ELSE y' = a[1]",
        ),
        (
            "LetTupleNoCondRead",
            Answer::Compiles(End::Pass, (2, 3, 2)),
            r"IF y = 0 THEN y' = 1 ELSE y' = a[1]",
        ),
        (
            "LetTupleNoElseRead",
            Answer::Compiles(End::Pass, (2, 3, 2)),
            r"IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = 0",
        ),
        (
            "LetTupleDisjThen",
            Answer::Compiles(End::Pass, (2, 3, 2)),
            r"IF y = 1 \/ a[1] = 1 THEN y' = a[1] ELSE y' = 1",
        ),
    ] {
        models.push(
            Case::new(
                name,
                &format!("VARIABLE y\nInit == y = 0\nNext == LET a == <<0>> IN\n        {step}\nTypeOK == y \\in {{0, 1}}"),
                TYPED,
            )
            .gives(answer)
            .expect("a compiled model"),
        );
    }
    rustc_agrees(&models.iter().collect::<Vec<_>>());
}

#[test]
fn a_choice_from_a_product_bound_by_let_is_one_value() {
    Case::new(
        "LetChooseTuple",
        r"EXTENDS Integers
VARIABLE y
Init == y = 0
Next == LET bc == CHOOSE bc \in ((0..1) \X (0..1)) : bc[1] = y /\ bc[2] = 0 IN
        IF y = 0 /\ bc[1] = 0 THEN y' = 1 ELSE y' = bc[2]
TypeOK == y \in {0, 1}",
        TYPED,
    )
    .compiles(End::Pass, (2, 3, 2));
}

/// TLC sorts `{f, m, <<1>>}` whatever `f` holds, as the domains differ in size, and builds `f`
/// doing so. Only then does `f` refuse the extra argument, which the run cannot tell
#[test]
fn a_lazy_function_some_branch_normalizes_stops() {
    Case::new(
        "AmbiguousLazyLet",
        r"EXTENDS Integers, Sequences
CONSTANT m
VARIABLE v
Init == v = 0
Next == v = 0 /\ v' = 1
Inv == IF v = 0 THEN TRUE ELSE
  LET f == [i \in SUBSET {1}, j \in {1} |-> 0]
  IN (\E n \in {f, m, <<1>>} : TRUE) /\ f[<<{}, 1, 2>>] = 0",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n",
    )
    .stops(End::Refused, None, Some(TrapReason::Unsupported));
}

/// TLC evaluates only the key applied, so the key that divides by zero is never reached
#[test]
fn a_projected_function_stays_lazy() {
    holding(
        "NestedProjLazy",
        "Integers",
        "",
        r"LET f == [k \in {1} |-> <<[i \in {0, 1} |-> 1 \div (1 - i)]>>][1][1] IN f[0] = 1",
    )
    .compiles(End::Pass, (1, 2, 1));
    // a definition named as a standard operator is the module's own, not Sequences!Tail
    holding(
        "LocalTailLazy",
        "Integers",
        "",
        r"LET Tail(x) == [i \in {0, 1} |-> 1 \div (1 - i)] IN LET f == Tail(0) IN f[0] = 1",
    )
    .compiles(End::Pass, (1, 2, 1));
    // reading the key the others avoid is TLC's error, so nothing above passes by accident
    holding(
        "NestedProjReached",
        "Integers",
        "",
        r"LET f == [k \in {1} |-> <<[i \in {0, 1} |-> 1 \div (1 - i)]>>][1][1] IN f[1] = 1",
    )
    .declines(invariant_error("Inv"), (1, 1, 1), Decline::Feature);
}

/// 65 reachable keys and one past them that calls Java, which no state applies
#[test]
fn an_unapplied_key_runs_no_java() {
    for (name, answer, unread) in [
        (
            "WideKeyPureEffectFallback",
            Answer::Compiles(End::Pass, (65, 130, 1)),
            "FromCBOR(<<0>>)",
        ),
        (
            "WideKeyDeserializeFallback",
            Answer::Compiles(End::Pass, (65, 130, 1)),
            "CBORDeserialize(\"nope.cbor\")",
        ),
    ] {
        Case::new(
            name,
            &format!(
                r"EXTENDS Integers, CBOR
VARIABLE v
Init == v \in 0..64
Next == UNCHANGED v
Inv == [i \in 0..65 |-> IF i = 65 THEN {unread} ELSE i][v] = v"
            ),
            CHECKED,
        )
        .gives(answer);
    }
}

#[test]
fn nested_projections_reach_their_value() {
    parity::on_checker_stack(|| {
        Case::new(
            "CombineTupleImage",
            r"EXTENDS Integers, TLC
VARIABLE y
Init == y = 0
Next == LET a == ([i \in {1} |-> <<0>>] @@ (2 :> <<0>>))[1] IN
        IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]
TypeOK == y \in {0, 1}",
            TYPED,
        )
        .compiles(End::Pass, (2, 3, 2));
        Case::new(
            "ConstructedInTarget",
            r#"EXTENDS Integers, Sequences, TLC
VARIABLE x
Wrap(a) == <<0, a>>
Op(f) == f[1]
Init == x = 0
Next == x' = IF x = 0
             THEN [a |-> [i \in {0, 1} |-> i]].a[1] + Head(<<[i \in {0, 1} |-> i]>>)[1]
                  + <<0, [i \in {0, 1} |-> i]>>[1] + [a |-> 0, b |-> [i \in {0, 1} |-> i]]["a"]
                  + Wrap([i \in {0, 1} |-> i])[1]
                  + (LET t == <<0, [i \in {0, 1} |-> i]>> IN t[1])
                  + Op(<<x>>) + Op([i \in {1, 2} |-> i])
             ELSE x
TypeOK == x \in {0, 3}"#,
            TYPED,
        )
        .compiles(End::Pass, (2, 3, 2));
        // 32 layers, which a classification by paths would take 2^32 steps over
        let deep = (0..32).fold("t".to_string(), |e, _| format!("<<({e})[1]>>"));
        Case::new(
            "DeepProjLinear",
            &format!(
                r"VARIABLE y
Init == y = 0
Next == LET t == <<0>> IN LET a == {deep} IN
        IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]
TypeOK == y \in {{0, 1}}"
            ),
            TYPED,
        )
        .compiles(End::Pass, (2, 3, 2));
        // 24 levels of definitions that each call the last twice, past any walk of the calls
        let mut defs = String::from("D0(x) == <<x>>\n");
        for k in 1..=24 {
            let p = k - 1;
            defs.push_str(&format!("D{k}(x) == IF TRUE THEN D{p}(x) ELSE D{p}(x)\n"));
        }
        Case::new(
            "ParamDiamondBounded",
            &format!("VARIABLE y\n{defs}Init == y = 0\nNext == LET a == D24(0) IN y' = a[1]\nTypeOK == y \\in {{0}}"),
            TYPED,
        )
        .compiles(End::Pass, (1, 2, 1));
    });
}

/// A binding holding a print or a register read: TLC runs it once, however often it is read
#[test]
fn an_effect_in_a_binding_is_never_run_again() {
    let register = "ASSUME TLCSet(1, 0)";
    holding(
        "EffectfulLetDomain",
        "Integers, TLC",
        register,
        r"LET f == [k \in {1} |-> <<[i \in {IF TLCSet(1, TLCGet(1) + 1) THEN 0 ELSE 0, 1} |-> 1 \div (1 - i)]>>][1][1]
       IN f[0] = 1 /\ f[0] = 1 /\ TLCGet(1) = 1",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
    holding(
        "SiblingTuplePrintLet",
        "Integers, TLC",
        "",
        r"LET f == <<[i \in {0} |-> 1], PrintT(v)>>[1] IN f[0] = 1 /\ f[0] = 1",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
    holding(
        "VolatileSelectorLet",
        "Integers, TLC",
        register,
        r"LET f == IF TLCGet(1) = 0 THEN [i \in {0} |-> 0] ELSE [i \in {0} |-> 1] IN f[0] = 0 /\ TLCSet(1, 1) /\ f[0] = 0",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
    holding(
        "ExceptBaseVolatileAt",
        "Integers, TLC",
        register,
        r"LET f == [[i \in {0, 1} |-> TLCGet(1)] EXCEPT ![1] = @ + 1] IN f[1] = 1 /\ TLCSet(1, 1) /\ f[1] = 1",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
    holding(
        "FieldSiblingPrintLet",
        "Integers, TLC",
        "",
        r"LET f == <<[i \in {0} |-> [j \in {0} |-> 0]], [keep |-> 0, hidden |-> <<[k \in {0} |-> PrintT(k)]>>].keep>>[1][0] IN f[0] = 0 /\ f[0] = 0",
    )
    .compiles(End::Pass, (1, 2, 1));
    holding(
        "ExceptReplacementRtLet",
        "Integers, TLC",
        "",
        r"LET f == [[i \in {0, 1} |-> 0] EXCEPT ![1] = [j \in {0} |-> TLCGet(99)]] IN f[0] = 0 /\ f[0] = 0",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
    Case::new(
        "IfWrappedSiblingFn",
        r"EXTENDS Integers, TLC
VARIABLE v
Init == v \in {0, 1}
Next == UNCHANGED v
Inv == LET f == <<[i \in {0} |-> 1], IF v = 1 THEN [j \in {0} |-> TLCGet(99)] ELSE [j \in {0} |-> 0]>>[1] IN f[0] = 1",
        CHECKED,
    )
    .declines(End::Pass, (2, 4, 1), Decline::Effect);
}

/// A register read that reaches the binding through a captured argument, an operator argument
/// or a local recursive operator, where nothing in the binding itself names it
#[test]
fn a_captured_register_read_is_found() {
    let register = "ASSUME TLCSet(1, 0)";
    holding(
        "CapturedArgVolatileLet",
        "Integers, TLC",
        &format!(
            "{register}\nPick(c) == IF c = 0 THEN [i \\in {{0}} |-> 0] ELSE [i \\in {{0}} |-> 1]"
        ),
        r"LET Read(k) == TLCGet(k) IN LET f == Pick(Read(1)) IN f[0] = 0 /\ TLCSet(1, 1) /\ f[0] = 0",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
    holding(
        "HigherOrderOpVolatileLet",
        "Integers, TLC",
        &format!("{register}\nRead(i) == TLCGet(i)\nRun(Op(_)) == Op(1)"),
        r"LET f == IF Run(Read) = 0 THEN [i \in {0} |-> 0] ELSE [i \in {0} |-> 1] IN f[0] = 0 /\ TLCSet(1, 1) /\ f[0] = 0",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
    holding(
        "RecursiveClosureCapturedOp",
        "Integers, TLC",
        &format!(
            "{register}\nPure(k) == 0\nRead(k) == TLCGet(k)\nRun(Op(_), n) == LET RECURSIVE F(_) F(m) == IF m = 0 THEN Op(1) ELSE F(m - 1) IN F(n)"
        ),
        r"LET f == IF Run(Pure, 0) = 0 /\ Run(Read, 0) = 0 THEN [i \in {0} |-> 0] ELSE [i \in {0} |-> 1] IN f[0] = 0 /\ TLCSet(1, 1) /\ f[0] = 0",
    )
    .declines(End::Pass, (1, 2, 1), Decline::Effect);
}

/// The same shapes with nothing volatile in them stay supported
#[test]
fn a_pure_selector_is_no_effect() {
    holding(
        "PureRecursiveSelector",
        "Integers",
        "RECURSIVE F(_)\nF(n) == IF n = 0 THEN 0 ELSE F(n - 1)",
        r"LET f == IF F(0) = 0 THEN [i \in {0, 1} |-> 1 \div (1 - i)] ELSE [i \in {0} |-> 0] IN f[0] = 1",
    )
    .compiles(End::Pass, (1, 2, 1));
    // a module that does not extend TLC may define TLCGet itself
    holding(
        "PureLocalTlcGet",
        "Integers",
        "",
        r"LET TLCGet(k) == k IN LET f == IF TLCGet(0) = 0 THEN [i \in {0} |-> 0] ELSE [i \in {0} |-> 1] IN f[0] = 0",
    )
    .compiles(End::Pass, (1, 2, 1));
}

#[test]
fn a_constraint_prints_after_a_java_call() {
    Case::new(
        "ConstraintCborPrint",
        r"EXTENDS Integers, TLC, CBOR
VARIABLE v
Init == v = 0
Next == v = 0 /\ v' = 1
Keep == IF v = FromCBOR(<<1>>) THEN PrintT(v) ELSE v = 0",
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
    )
    .declines(End::Pass, (2, 2, 2), Decline::Feature);
}

/// 1200 pure calls beside one print, which TLC makes once though the binding is read twice
#[test]
fn a_print_bound_beside_many_calls_is_made_once() {
    Case::new(
        "ManyPureCalls",
        r#"EXTENDS Naturals, TLC
VARIABLE x
Id(k) == k + x
Init == x = 0
Next == x' = LET s == {Id(k) : k \in 1..1200}
                 r == PrintT("once")
             IN  IF (1 \in s) /\ r /\ r THEN 1 ELSE 0
TypeOK == x \in 0..1"#,
        TYPED,
    )
    .declines(End::Pass, (2, 3, 2), Decline::Effect);
}

/// Inner bindings shadow parameters and capture the binding in scope where they are written
#[test]
fn bindings_capture_their_own_scope() {
    Case::new(
        "ScopedCapture",
        r"EXTENDS Integers
VARIABLE x
Twice(Op(_), n) == Op(Op(n))
Init == x = 0
Next == x < 40 /\ x' = LET k == x + 1
                           Add(n) == n + k
                       IN  LET Mul(k_1) == Twice(Add, k_1) IN Mul(k)
Inv == LET Same(n) == LET m == n IN m IN Same(x) = x /\ x # 9",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (5, 5, 5));
}
