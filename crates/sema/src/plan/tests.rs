use super::ResolvedProgram;
use crate::hir::{ConstId, Expr, Names, OpDef, OpId, Ops, VarId};

fn op(name: &str) -> OpDef {
    OpDef {
        name: name.into(),
        literal_body: false,
        written_operands: Some(0),
        params: Vec::new(),
        body: Expr::bool(true),
        constant: true,
        startup: crate::evaluation::Startup::PerUse,
        startup_reads_state: false,
        least_level: 0,
        read_once: Vec::new(),
        uses_cfg_replace: false,
        recursive: false,
        library: false,
        java: false,
        rec_fn: false,
        rec_dom_owner: None,
    }
}

/// The program names each typed id back, and finds an operator by its name
#[test]
fn ids_name_their_owners() {
    let ops = Ops::new(vec![op("Init"), op("Next")]);
    let p = ResolvedProgram {
        vars: vec!["x".into(), "y".into()],
        fresh: Vec::new(),
        ops,
        consts: vec!["N".into()],
        names: Names::default(),
    };
    assert_eq!(p.var_name(VarId::from_index(1)), "y");
    assert_eq!(p.const_name(ConstId::from_index(0)), "N");
    assert_eq!(p.op_named("Next"), Some(OpId::from_index(1)));
    assert_eq!(p.op_named("Missing"), None);
}
