#![cfg(debug_assertions)]

#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use pipeline::Fixture;
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, CompiledPackage, EffectGrant, types::TrapReason,
};

const STACK_BYTES: usize = 1536 * 1024;
const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

fn on_compiler_stack(test: fn()) {
    std::thread::Builder::new()
        .name("recursive compiler".into())
        .stack_size(STACK_BYTES)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

fn bags(body: &str, checks: &str) -> CompiledPackage {
    Fixture::load(
        "Maps",
        &format!("---- MODULE Maps ----\nEXTENDS Integers, Bags, TLC\n{body}\n====\n"),
        &format!("{checks}INIT Init\nNEXT Next\n"),
    )
    .unwrap()
    .compile(CPU, Default::default())
    .unwrap()
}

#[test]
fn bounded_sub_bags() {
    on_compiler_stack(|| {
        let package = bags(
            r"VARIABLES b, n
Id(x) == x
Init == b = SetToBag({1}) /\ n = 0
Next == n < 1 /\ n' = 1 /\ b' = (IF SubBag(b) # {} THEN b ELSE b)
Inv == SubBag(b) = {<<>>, <<1>>}",
            "INVARIANT Inv\n",
        );
        let meta = &package.lir().unwrap().meta;
        assert_eq!(meta.init_generated, 1);
        assert_eq!(meta.invariant_names, ["Inv"]);
    });
}

#[test]
fn unbounded_countdown_reaches_a_recursion_trap() {
    on_compiler_stack(|| {
        let package = bags(
            r"RECURSIVE Down(_)
Down(k) == IF k = 0 THEN 0 ELSE Down(k - 1)
VARIABLES b, n
Id(x) == x
Init == b = SetToBag({1}) /\ n = 0
Next == TRUE /\ n' = n + 1 /\ b' = (IF Down(n) = 0 THEN b ELSE b)",
            "",
        );
        assert_eq!(package.lir().unwrap().meta.init_generated, 1);
        assert!(
            package
                .traps()
                .iter()
                .any(|t| t.reason == TrapReason::RecursionDepth)
        );
    });
}

#[test]
fn recursive_let_shared_across_twenty_assignments() {
    on_compiler_stack(|| {
        let vars: Vec<_> = (0..20).map(|i| format!("v{i}")).collect();
        let assignments = |suffix: &str| {
            vars.iter()
                .map(|v| format!("{v}{suffix}"))
                .collect::<Vec<_>>()
                .join(" /\\ ")
        };
        let tla = format!(
            r"---- MODULE LetRecTwenty ----
EXTENDS Naturals, FiniteSets
VARIABLES s, {}
Red(k) ==
    LET RECURSIVE it(_)
        it(n) == IF n = 0 THEN 0
                 ELSE it(n - 1) + Cardinality({{i \in s : i <= n}})
    IN it(k)
Init == s \in SUBSET (1..4) /\ {}
Next ==
    LET m == Red(8)
    IN /\ s' = s
       /\ {}
====
",
            vars.join(", "),
            assignments(" = 0"),
            assignments("' = m")
        );
        let package = Fixture::load(
            "LetRecTwenty",
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap()
        .compile(CPU, Default::default())
        .unwrap();
        assert_eq!(package.plan().schema.vars.len(), 21);
        assert_eq!(package.lir().unwrap().meta.init_generated, 16);
    });
}
