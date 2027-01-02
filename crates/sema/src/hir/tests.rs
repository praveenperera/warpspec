use super::*;
use crate::evaluation::Startup;
use crate::overrides::JavaOverride;

#[test]
fn except_indices_stay_outside_the_update_frame() {
    let base = Expr::bool(true);
    let index = Expr::bool(false);
    let update = Expr::bool(true);
    let ids = [base.id(), index.id(), update.id()];
    let path = vec![PathEl::Idx(vec![index])];
    let mut e = Expr::new(ExprKind::Except(Box::new(base), vec![(path, update)]));
    let mut scoped = Vec::new();
    e.kind
        .scoped_children(|child, scope| scoped.push((child.id(), scope)));
    assert_eq!(
        scoped,
        [
            (ids[0], ChildScope::Once(0)),
            (ids[1], ChildScope::Once(0)),
            (ids[2], ChildScope::Once(1)),
        ]
    );
    let mut visited = Vec::new();
    e.each_child_mut(&mut |child| visited.push(child.id()));
    assert_eq!(visited, ids);
}

#[test]
fn shared_lambda_bodies_are_read_but_only_unique_ones_are_mutated() {
    let lambda = Arc::new(Lambda {
        params: 1,
        literal_body: true,
        body: Expr::bool(true),
    });
    let id = lambda.body.id();
    let mut e = Expr::new(ExprKind::Lambda(Arc::clone(&lambda)));
    let mut seen = Vec::new();
    e.each_child(&mut |c| seen.push(c.id()));
    assert_eq!(seen, [id]);
    e.each_child_mut(&mut |_| panic!("shared lambda"));
    drop(lambda);
    e.each_child_mut(&mut |c| seen.push(c.id()));
    assert_eq!(seen, [id, id]);
}

#[test]
fn nodes_stated_alike_keep_distinct_ids() {
    let a = Expr::bool(true);
    let b = Expr::bool(true);
    assert_ne!(a.id(), b.id());
    let boxed = Box::new(a);
    let id = boxed.id();
    let moved = *boxed;
    assert_eq!(moved.id(), id, "moving a node keeps its identity");
}

#[test]
fn a_speculative_run_numbers_its_nodes_apart_from_the_checks() {
    let before = Expr::bool(true).id().get();
    let (speculative, nested) = IdSpace::Speculative.enter(|| {
        let id = Expr::bool(true).id().get();
        // a thread the run spawns takes its numbering
        let space = IdSpace::current();
        let nested = std::thread::spawn(move || space.enter(|| Expr::bool(true).id().get()))
            .join()
            .unwrap();
        (id, nested)
    });
    let after = Expr::bool(true).id().get();
    assert_eq!(IdSpace::current(), IdSpace::Check);
    for id in [speculative, nested] {
        assert!(id >= IdSpace::SPECULATIVE_BIT, "{id:#x}");
    }
    assert_ne!(speculative, nested);
    assert!(before < IdSpace::SPECULATIVE_BIT && after < IdSpace::SPECULATIVE_BIT);
    assert!(after > before, "{before} then {after}");
}

#[test]
fn op_table_indexes_by_id_in_push_order() {
    let mut ops = Ops::default();
    let def = |name: &str| OpDef {
        name: name.into(),
        literal_body: false,
        written_operands: Some(0),
        params: vec![],
        body: Expr::bool(false),
        constant: true,
        startup: Startup::PerUse,
        startup_reads_state: false,
        least_level: 0,
        read_once: vec![],
        uses_cfg_replace: false,
        recursive: false,
        library: false,
        java: false,
        rec_fn: false,
        rec_dom_owner: None,
    };
    let a = ops.push(def("A"));
    let b = ops.push(def("B"));
    assert_eq!((a.index(), b.index()), (0, 1));
    assert_eq!(ops[b].name, "B");
    let names: Vec<_> = ops.iter().map(|(id, op)| (id, op.name.as_str())).collect();
    assert_eq!(names, vec![(a, "A"), (b, "B")]);
}

#[test]
fn java_ops_map_to_their_catalog_entries() {
    let (op, arity) = JavaNative::of("IOUtils", "IOExec").expect("IOExec is native");
    assert_eq!(op, JavaNative::IoExec);
    assert_eq!(op.id(), JavaOverride::IoExec);
    assert_eq!(arity, op.id().operator().arity);
    assert_eq!(JavaNative::IoEnvField.id(), JavaOverride::IoEnv);
    assert_eq!(JavaNative::IoEnvField.source(), None);
    assert_eq!(JavaNative::IoExec.name(), "IOUtils!IOExec");
}

#[test]
fn builtin_names_and_infix_symbols_resolve() {
    assert_eq!(BuiltinId::named("Len"), Some((BuiltinId::Len, 1)));
    assert_eq!(BuiltinId::named("Frobnicate"), None);
    assert_eq!(BuiltinId::infix("\\o"), Some(BuiltinId::Concat));
    assert!(BuiltinId::Print.impure());
    assert!(!BuiltinId::Plus.impure());
}

#[test]
#[should_panic(expected = "Expr::with_reference")]
fn expr_new_rejects_local_reference() {
    let _ = Expr::new(ExprKind::Local(LocalSlot { depth: 0, idx: 0 }));
}

#[test]
#[should_panic(expected = "Expr::with_reference")]
fn expr_new_rejects_call_reference() {
    let _ = Expr::new(ExprKind::Call(OpId::from_index(0), Vec::new()));
}

#[test]
#[should_panic(expected = "Expr::with_reference")]
fn expr_new_rejects_call_local_reference() {
    let _ = Expr::new(ExprKind::CallLocal(
        LocalSlot { depth: 0, idx: 0 },
        Vec::new(),
    ));
}

#[test]
#[should_panic(expected = "only accepts Call, CallLocal, or Local")]
fn expr_with_reference_rejects_non_reference() {
    let _ = Expr::with_reference(ExprKind::Lit(Literal::Bool(true)), Reference::direct());
}
