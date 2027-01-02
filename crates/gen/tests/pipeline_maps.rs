//! The packed form of functions whose domain changes between states, and what declines them
#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use pipeline::{CompileError, Fixture};
use warpspec_cranelift::{CompiledModel, StateBuf, bfs};
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, CompiledPackage, EffectGrant,
    lower::LowerError,
    types::{DeclineReason, DeclineRule, VarRepr},
};
use warpspec_trace::{Val, layout::DecodeError};

const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);

fn compile(
    body: &str,
    cfg: &str,
    request: CompileRequest,
) -> Result<CompiledPackage, CompileError> {
    Fixture::load(
        "Maps",
        &format!("---- MODULE Maps ----\nEXTENDS Integers, Bags, TLC\n{body}\n====\n"),
        &format!("{cfg}INIT Init\nNEXT Next\n"),
    )
    .unwrap()
    .compile(request, Default::default())
}

fn declined(body: &str, cfg: &str, request: CompileRequest) -> DeclineReason {
    match compile(body, cfg, request) {
        Err(CompileError::Compile(LowerError::Declined(reason))) => reason,
        Err(other) => panic!("{body}: {other}"),
        Ok(_) => panic!("{body}: compiled"),
    }
}

/// Each packed slot of a variable: its word, offset and width
fn slots(p: &CompiledPackage, var: usize) -> Vec<(u64, u32, u32)> {
    let placement = p.plan().schema.vars[var].placement();
    (0..)
        .map_while(|i| placement.get(i))
        .map(|pos| (pos.word(), pos.offset(), pos.width().bits()))
        .collect()
}

fn shown(keys: &[warpspec_value::canon::CanonValue]) -> Vec<String> {
    keys.iter().map(ToString::to_string).collect()
}

/// Two nodes' bags of tuples, each holding up to two copies
const NET: &str = r#"VARIABLE net
BagAdd(B, x) == IF x \in DOMAIN B THEN [B EXCEPT ![x] = @ + 1]
                ELSE [y \in DOMAIN B \union {x} |-> IF y = x THEN 1 ELSE B[y]]
Init == net = [n \in {4, 7} |-> EmptyBag]
Next == \E n \in {4, 7}, i \in 1..2 :
          LET x == <<i, "a">>
          IN  /\ (x \in DOMAIN net[n] => net[n][x] < 2)
              /\ net' = [net EXCEPT ![n] = BagAdd(@, x)]"#;

#[test]
fn a_function_of_bags_packs_presence_bits_then_values() {
    let p = compile(NET, "", CPU).unwrap();
    let VarRepr::Function { keys, range } = &p.plan().schema.vars[0].repr else {
        panic!("{:?}", p.plan().schema.vars[0].repr);
    };
    assert_eq!(shown(keys), ["4", "7"]);
    let VarRepr::Map { universe, range } = &**range else {
        panic!("{range:?}");
    };
    // TLC's order, which compares the tuples element by element
    assert_eq!(shown(universe), ["<<1, \"a\">>", "<<2, \"a\">>"]);
    let VarRepr::Int { bits, .. } = &**range else {
        panic!("{range:?}");
    };
    let w = bits.bits();
    let bag = 2 + 2 * w;
    assert_eq!(
        slots(&p, 0),
        [
            (0, 0, 2),
            (0, 2, w),
            (0, 2 + w, w),
            (0, bag, 2),
            (0, bag + 2, w),
            (0, bag + 2 + w, w),
        ]
    );
    // every bag is empty, so every slot is zero
    assert_eq!(p.lir().unwrap().meta.init, [0]);
}

/// Adding and removing a key gives back the very words of the state before, and a word that
/// keeps a removed key's value is no state
#[test]
fn a_removed_key_leaves_no_trace_in_the_words() {
    let p = compile(
        r"VARIABLE f
Init == f = [y \in {5} |-> 3]
Next == \/ 9 \notin DOMAIN f /\ f' = [y \in DOMAIN f \union {9} |-> 3]
        \/ 9 \in DOMAIN f /\ f' = [y \in DOMAIN f \ {9} |-> f[y]]
        \/ DOMAIN f = {5, 9} /\ f' = [f EXCEPT ![9] = 2]",
        "",
        CPU,
    )
    .unwrap();
    let m = p.lir().unwrap();
    let layout = p.layout();
    let jit = CompiledModel::compile(m).unwrap();
    let step = |from: &[u64]| {
        let mut out = StateBuf::new(layout.words());
        jit.successors(from, &mut out);
        out.states().map(<[u64]>::to_vec).collect::<Vec<_>>()
    };
    let init = m.meta.init.clone();
    let grown = step(&init);
    assert_eq!(grown.len(), 1);
    assert_eq!(
        layout.try_decode_var(&grown[0], 0),
        Ok(Val::Fun(vec![
            (Val::Int(5), Val::Int(3)),
            (Val::Int(9), Val::Int(3)),
        ]))
    );
    let shrunk = step(&grown[0]);
    assert_eq!(shrunk[0], init);
    assert_eq!(step(&shrunk[1])[0], init, "whatever value the key had");

    // the presence bit of key 9, the last from 5 up, with the value it stored left behind
    let slots = slots(&p, 0);
    assert_eq!(slots[0], (0, 0, 5));
    assert_eq!(slots.len(), 6);
    let stale = vec![grown[0][0] & !0b1_0000];
    assert_ne!(stale, init);
    assert_eq!(
        layout.try_decode_var(&stale, 0),
        Err(DecodeError::NonzeroTail)
    );
}

/// A function whose domain never changes keeps its layout: its values alone, in key order
#[test]
fn a_fixed_domain_stores_only_its_values() {
    let p = compile(
        r"VARIABLE f
Init == f = [k \in {3, 8, 20} |-> k % 2]
Next == f' = [f EXCEPT ![8] = 1 - @]",
        "",
        CPU,
    )
    .unwrap();
    let VarRepr::Function { keys, .. } = &p.plan().schema.vars[0].repr else {
        panic!("{:?}", p.plan().schema.vars[0].repr);
    };
    assert_eq!(shown(keys), ["3", "8", "20"]);
    assert_eq!(slots(&p, 0), [(0, 0, 1), (0, 1, 1), (0, 2, 1)]);
    assert_eq!(p.lir().unwrap().meta.init, [0b001]);
}

/// Values that are not all functions of keys that change keep the forms they had
#[test]
fn records_and_sequences_of_varying_shape_are_no_map() {
    let repr = |body: &str| {
        compile(body, "", CPU).unwrap().plan().schema.vars[0]
            .repr
            .clone()
    };
    let sequence = repr(
        r"VARIABLE q
Init == q = <<>>
Next == q' = IF q = <<>> THEN <<1>> ELSE <<>>",
    );
    assert!(
        matches!(sequence, VarRepr::Seq { max_len: 1, .. }),
        "{sequence:?}"
    );
    let record = repr(
        r#"VARIABLE r
Init == r = [a |-> 1]
Next == r' = IF r = [a |-> 1] THEN [b |-> 2, c |-> 3] ELSE [a |-> 1]"#,
    );
    assert!(!matches!(record, VarRepr::Map { .. }), "{record:?}");
}

#[test]
fn a_gpu_target_declines_a_map() {
    assert!(matches!(
        declined(NET, "", GPU),
        DeclineReason::InternedHandle { variable: Some((_, name)) } if name == "net"
    ));
    // a map no variable holds, beside an application of one that needs no function built
    let sets = |inv: &str| {
        format!(
            r"VARIABLE x
Init == x = {{}}
Next == \E n \in 1..3 : n \notin x /\ x' = x \cup {{n}}
Inv == {inv}"
        )
    };
    let built = sets(r"DOMAIN [i \in x |-> 1] = x");
    assert_eq!(
        declined(&built, "INVARIANT Inv\n", GPU),
        DeclineRule::GpuTargetRefusal.with_detail("a GPU target: a function built a key at a time")
    );
    compile(&built, "INVARIANT Inv\n", CPU).unwrap();
    let applied = sets(r"\A n \in x : [i \in x |-> i + 1][n] = n + 1");
    compile(&applied, "INVARIANT Inv\n", GPU).unwrap();
    // a fixed domain compiles there on integers and only on a CPU on tuples
    let fixed = |key: &str, other: &str| {
        format!(
            r"VARIABLE f
Init == f = [k \in {{{key}, {other}}} |-> 0]
Next == f' = [f EXCEPT ![{key}] = 1 - @]"
        )
    };
    compile(&fixed("4", "7"), "", GPU).unwrap();
    let pairs = fixed("<<1, 2>>", "<<2, 1>>");
    compile(&pairs, "", CPU).unwrap();
    assert!(matches!(
        declined(&pairs, "", GPU),
        DeclineReason::UnsupportedFeature {
            rule: DeclineRule::UnsupportedFunctionDomainSort,
            why,
        } if why.starts_with("a function on values of sort")
    ));
}

#[test]
fn a_view_of_a_map_declines() {
    let view = |v: &str| {
        format!(
            r"VARIABLES f, x
Init == f = [i \in {{5}} |-> 0] /\ x = 0
Next == /\ x' = 1 - x
        /\ \/ DOMAIN f = {{5}} /\ f' = [i \in {{5, 7}} |-> 0]
           \/ DOMAIN f = {{5, 7}} /\ f' = [i \in {{5}} |-> 0]
V == {v}"
        )
    };
    for held in ["f", "<<x, f>>", "[at |-> f]"] {
        assert_eq!(
            declined(&view(held), "VIEW V\n", CPU),
            DeclineRule::ViewOfChangingDomain
                .with_detail("a VIEW of a function whose domain changes"),
            "{held}"
        );
    }
    compile(&view("<<x, DOMAIN f>>"), "VIEW V\n", CPU).unwrap();
}

/// SYMMETRY uses handles for varying domains and packed positions for fixed tuple keys
#[test]
fn symmetry_interns_a_map_and_permutes_fixed_tuple_keys() {
    let non_model_body = r"CONSTANT P
VARIABLE f
Init == f = [i \in {5} |-> 0]
Next == \/ DOMAIN f = {5} /\ f' = [i \in {5, 7} |-> 0]
        \/ DOMAIN f = {5, 7} /\ f' = [i \in {5} |-> 0]
Sym == Permutations(P)";
    let non_model_cfg = "CONSTANT P = {p1, p2}\nSYMMETRY Sym\n";
    let non_model = compile(non_model_body, non_model_cfg, CPU).unwrap();
    assert!(
        matches!(non_model.plan().schema.vars[0].repr, VarRepr::Interned),
        "{:?}",
        non_model.plan().schema.vars[0].repr
    );
    assert!(non_model.lir().unwrap().meta.symmetry);
    assert!(non_model.lir().unwrap().intern.is_some());
    assert!(matches!(
        declined(non_model_body, non_model_cfg, GPU),
        DeclineReason::InternedHandle { variable: Some((_, name)) } if name == "f"
    ));

    let model_keys = compile(
        r"CONSTANTS p1, p2
P == {p1, p2}
VARIABLE f
Init == f = [p \in {p1} |-> 0]
Next == \/ DOMAIN f = {p1} /\ f' = [p \in {p1, p2} |-> 0]
        \/ DOMAIN f = {p1, p2} /\ f' = [p \in {p1} |-> 0]
Sym == Permutations(P)",
        "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\n",
        CPU,
    )
    .unwrap();
    assert!(
        matches!(model_keys.plan().schema.vars[0].repr, VarRepr::Interned),
        "{:?}",
        model_keys.plan().schema.vars[0].repr
    );
    assert!(model_keys.lir().unwrap().meta.symmetry);
    assert!(model_keys.lir().unwrap().intern.is_some());

    let pairs = compile(
        r"CONSTANTS p1, p2
P == {p1, p2}
VARIABLE f
Init == f = [k \in {<<p1, 1>>, <<p2, 1>>} |-> 0]
Next == \E p \in P : f' = [f EXCEPT ![<<p, 1>>] = 1 - @]
Sym == Permutations(P)",
        "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\n",
        CPU,
    )
    .unwrap();
    let jit = CompiledModel::compile(pairs.lir().unwrap()).unwrap();
    assert_eq!(
        bfs::search(&jit),
        bfs::Counts {
            generated: 7,
            distinct: 3,
            depth: 3,
            stop: None
        }
    );
}

/// The traps of a check whose steps reach an operation the compiler has no plan for
fn trapped(body: &str) -> String {
    let p = compile(body, "", CPU).unwrap_or_else(|e| panic!("{body}: {e}"));
    let labels = p.traps().iter().map(|t| t.label.as_str());
    labels.collect::<Vec<_>>().join("\n")
}

fn bag_step(e: &str) -> String {
    format!(
        "VARIABLES b, n\nId(x) == x\nInit == b = SetToBag({{1}}) /\\ n = 0\n\
         Next == n < 1 /\\ n' = 1 /\\ b' = {e}"
    )
}

#[test]
fn bag_sum_doubles_the_count_and_difference_removes_the_key() {
    for (expr, expected) in [("(b (+) b)", "<<2>>"), ("(b (-) b)", "<<>>")] {
        let body = format!("{}\nInv == n = 0 \\/ b = {expected}", bag_step(expr));
        let package = compile(&body, "INVARIANT Inv\n", CPU).unwrap();
        let model = package.lir().unwrap();
        let jit = CompiledModel::compile(model).unwrap();
        let mut out = StateBuf::new(jit.words());
        assert_eq!(jit.successors(&model.meta.init, &mut out), 1, "{expr}");
        let successor = out.states().next().unwrap();
        assert_eq!(
            package.layout().try_decode_var(successor, 1),
            Ok(Val::Int(1)),
            "{expr}"
        );
        assert_eq!(jit.invariants_hold(successor), 0, "{expr}");
    }
}

#[test]
fn a_bag_is_within_another_where_no_count_is_greater() {
    for (left, within) in [
        ("b", true),
        ("(b (+) b)", false),
        ("EmptyBag", true),
        ("SetToBag({2})", false),
    ] {
        let held = if within { "<<1>>" } else { "<<>>" };
        let step = format!(r"(IF {left} \sqsubseteq b THEN b ELSE EmptyBag)");
        let body = format!("{}\nInv == n = 0 \\/ b = {held}", bag_step(&step));
        let package = compile(&body, "INVARIANT Inv\n", CPU).unwrap();
        let model = package.lir().unwrap();
        let jit = CompiledModel::compile(model).unwrap();
        let mut out = StateBuf::new(jit.words());
        assert_eq!(jit.successors(&model.meta.init, &mut out), 1, "{left}");
        let successor = out.states().next().unwrap();
        assert_eq!(jit.invariants_hold(successor), 0, "{left}");
    }
}

/// `SubBag` recurses once per key, so a bag of few possible values bounds it
#[test]
fn sub_bags_of_a_bounded_bag_match_tlc() {
    let body = format!(
        "{}\nInv == SubBag(b) = {{<<>>, <<1>>}}",
        bag_step("(IF SubBag(b) # {} THEN b ELSE b)")
    );
    let package = compile(&body, "INVARIANT Inv\n", CPU).unwrap();
    let model = package.lir().unwrap();
    let jit = CompiledModel::compile(model).unwrap();
    assert_eq!(jit.invariants_hold(&model.meta.init), 0);
    let mut out = StateBuf::new(jit.words());
    assert_eq!(jit.successors(&model.meta.init, &mut out), 1);
    let successor = out.states().next().unwrap();
    assert_eq!(
        package.layout().try_decode_var(successor, 1),
        Ok(Val::Int(1))
    );
    assert_eq!(jit.invariants_hold(successor), 0);
}

/// Lets the step of [`bag_step`] run forever, so nothing bounds what it builds
fn open_ended(body: &str) -> String {
    body.replace("n < 1", "TRUE")
        .replace("n' = 1", "n' = n + 1")
}

/// An unplanned Bags operator or an unbounded recursion stops the step that reaches it by name,
/// and `SubBag` of a bag nothing bounds declines the model
#[test]
fn bag_operators_without_a_plan_stop_by_name() {
    for (e, op) in [
        ("BagUnion({b})", "Bags!BagUnion"),
        ("BagOfAll(Id, b)", "Bags!BagOfAll"),
    ] {
        let traps = trapped(&bag_step(e));
        assert!(traps.contains(op), "{e}: {traps}");
    }
    let counted = format!(
        "RECURSIVE Down(_)\nDown(k) == IF k = 0 THEN 0 ELSE Down(k - 1)\n{}",
        bag_step("(IF Down(n) = 0 THEN b ELSE b)")
    );
    let traps = trapped(&open_ended(&counted));
    assert!(traps.contains("unbounded recursion"), "{traps}");
    let growing = open_ended(&bag_step(
        "(IF SubBag(b) # {} THEN b (+) SetToBag({n}) ELSE b)",
    ));
    let reason = declined(&growing, "", CPU);
    assert!(
        matches!(&reason, DeclineReason::UnsupportedFeature { .. }),
        "{reason:?}"
    );
    compile(&bag_step("(IF BagToSet(b) = {1} THEN b ELSE b)"), "", CPU).unwrap();
}

#[test]
fn a_lookup_requires_comparable_domain_keys() {
    let lookup = |pairs: &str| {
        format!(
            r"VARIABLE x
Init == x = 0
Next == (CopiesIn(1, {pairs}) = 2) /\ x' = 1"
        )
    };
    for pairs in [
        r#"(1 :> 2) @@ ("a" :> "bad")"#,
        r#"("a" :> "bad") @@ (1 :> 2)"#,
    ] {
        assert!(matches!(
            declined(&lookup(pairs), "", CPU),
            DeclineReason::IdentitySensitive { .. }
        ));
    }
    compile(&lookup(r#"(1 :> 2) @@ (2 :> "bad")"#), "", CPU).unwrap();
}
