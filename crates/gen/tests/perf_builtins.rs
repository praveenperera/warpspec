//! Community module predicates and unions over a locally constructed function.

#[path = "support/parity.rs"]
mod parity;

use warpspec_abi::{FaultStage, TrapReason};
use warpspec_gen::pipeline::{
    SiteCause,
    passes::{analyze, specialize},
    schema::infer_schema,
};

#[test]
fn unsupported_method_retains_the_call_site_and_stage() {
    parity::on_checker_stack(|| {
        let case = parity::Case::new(
            "UnsupportedMethod",
            r#"EXTENDS SequencesExt, Naturals
VARIABLE x
Init == x = 0
Next == /\ x = 0
        /\ Contains(<<x>>, x)
        /\ x' = 1"#,
            "INIT Init\nNEXT Next\n",
        );
        case.with_input(parity::CPU, |input| {
            let facts = analyze(input, Default::default()).unwrap();
            let model = specialize(infer_schema(facts).unwrap()).unwrap();
            assert!(model.program().sites.iter().any(|site| site.expr.is_some()
                && site.cause
                    == SiteCause::Trap {
                        reason: TrapReason::UnsupportedBuiltin,
                        stage: FaultStage::Next
                    }));
        });
    })
}

#[test]
fn malformed_graph_raises_a_module_error_before_reachability() {
    parity::on_checker_stack(|| {
        for graph in [
            "0",
            "[node |-> {0}]",
            "[node |-> 2, edge |-> {}]",
            "[node |-> {x}, edge |-> 2]",
            r"[i \in {2,3} |-> {x}]",
            r"[i \in {1,2} |-> {x}]",
        ] {
            let case = parity::Case::new(
                "BadGraph",
                &format!(
                    "EXTENDS Graphs\nVARIABLE x\nInit == x = 0\nNext == AreConnectedIn(x,x,{graph}) /\\ x' = x"
                ),
                "INIT Init\nNEXT Next\n",
            );
            case.with_input(parity::CPU, |input| {
                let facts = analyze(input, Default::default()).unwrap();
                let model = specialize(infer_schema(facts).unwrap()).unwrap();
                assert!(model.program().sites.iter().any(|site| matches!(
                    site.cause, SiteCause::Fault(kind) if kind.cause() == warpspec_abi::FaultCause::ModuleError && kind.stage() == FaultStage::Next
                )));
            });
            case.compile_only()
                .unwrap()
                .checks(parity::End::NextError, (1, 1, 1));
        }
    })
}
