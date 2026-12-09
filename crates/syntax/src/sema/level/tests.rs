//! Level checking of hand-built graphs; each module's expected verdict, levels and Leibniz
//! flags are SANY's (tla2tools.jar rev 40a7882) for the TLA+ text in the test's comment

use std::collections::BTreeMap;
use std::rc::Rc;

use super::{
    check_module, exported_level, init_decl_levels, init_def_levels, install_builtin_levels,
};
use crate::diag::{Phase, Range};
use crate::sema::Report;
use crate::sema::graph::{
    Assume, FormalParam, Graph, Instance, Loc, Module, Node, NodeId, NodeKind, Numeral, OpAppl,
    OpDecl, OpDef, OpDefKind, Subst, SubstIn, kind,
};

/// The built-ins the tests use, with their arities
const BUILTINS: &[(&str, i32)] = &[
    ("=", 2),
    ("'", 1),
    ("[]", 1),
    ("ENABLED", 1),
    ("\\land", 2),
    ("$SquareAct", 2),
    ("$IfThenElse", 3),
];

/// A graph under construction; every node gets its own source line, so errors can be told
/// apart by where they are reported
struct Builder {
    g: Graph,
    builtins: BTreeMap<&'static str, NodeId>,
    module: Rc<str>,
    line: u32,
}

impl Builder {
    fn new(module: &str) -> Self {
        let mut g = Graph::default();
        let mut builtins = BTreeMap::new();
        for &(name, arity) in BUILTINS {
            let params = (0..arity)
                .map(|i| {
                    g.add(
                        None,
                        NodeKind::FormalParam(FormalParam {
                            name: format!("Formal_{i}").into(),
                            arity: 0,
                        }),
                    )
                })
                .collect();
            let id = g.add(
                None,
                NodeKind::OpDef(op_def(OpDefKind::BuiltIn, name, params, None)),
            );
            builtins.insert(name, id);
        }
        install_builtin_levels(&mut g);
        Self {
            g,
            builtins,
            module: module.into(),
            line: 0,
        }
    }

    /// Switches to building the next module, sharing the graph and built-ins
    fn next_module(&mut self, module: &str) {
        self.module = module.into();
        self.line = 0;
    }

    fn add(&mut self, kind: NodeKind) -> NodeId {
        self.line += 1;
        let loc = Loc {
            module: self.module.clone(),
            range: Range {
                begin_line: self.line,
                begin_col: 1,
                end_line: self.line,
                end_col: 1,
            },
        };
        self.g.add(Some(loc), kind)
    }

    fn line_of(&self, id: NodeId) -> u32 {
        self.g[id]
            .loc
            .as_ref()
            .expect("a located node")
            .range
            .begin_line
    }

    fn decl(&mut self, decl_kind: i32, name: &str) -> NodeId {
        let id = self.add(NodeKind::OpDecl(OpDecl {
            kind: decl_kind,
            name: name.into(),
            arity: 0,
        }));
        init_decl_levels(&mut self.g, id);
        id
    }

    fn param(&mut self, name: &str) -> NodeId {
        self.add(NodeKind::FormalParam(FormalParam {
            name: name.into(),
            arity: 0,
        }))
    }

    /// An application of `op`, which also stands for a reference to a symbol of arity 0
    fn appl(&mut self, op: NodeId, operands: &[NodeId]) -> NodeId {
        self.add(NodeKind::OpAppl(OpAppl {
            operator: op,
            operands: operands.iter().copied().map(Some).collect(),
            unbounded: None,
            bounded: None,
            ranges: Vec::new(),
            tuple_ors: Vec::new(),
            subexpression_of: None,
        }))
    }

    fn builtin(&mut self, name: &str, operands: &[NodeId]) -> NodeId {
        let op = self.builtins[name];
        self.appl(op, operands)
    }

    fn reference(&mut self, symbol: NodeId) -> NodeId {
        self.appl(symbol, &[])
    }

    fn numeral(&mut self, value: &str) -> NodeId {
        self.add(NodeKind::Numeral(Numeral {
            value: value.into(),
        }))
    }

    fn def(&mut self, name: &str, params: Vec<NodeId>, body: NodeId) -> NodeId {
        let id = self.add(NodeKind::OpDef(op_def(
            OpDefKind::UserDefined,
            name,
            params,
            Some(body),
        )));
        init_def_levels(&mut self.g, id);
        id
    }

    fn module(&mut self, module: Module) -> NodeId {
        self.add(NodeKind::Module(Module {
            name: self.module.clone(),
            ..module
        }))
    }

    fn def_of(&self, id: NodeId) -> &OpDef {
        match &self.g[id].kind {
            NodeKind::OpDef(def) => def,
            _ => panic!("not an OpDefNode"),
        }
    }

    fn node(&self, id: NodeId) -> &Node {
        &self.g[id]
    }

    /// Level-checks `module` and returns the errors as (line, message) pairs
    fn check(&mut self, module: NodeId) -> Vec<(u32, String)> {
        let mut report = Report::default();
        check_module(&mut self.g, module, &mut report);
        assert!(report.warnings.is_empty());
        report
            .errors
            .iter()
            .map(|e| {
                assert_eq!(e.phase, Phase::Level);
                (
                    e.range.expect("a located error").begin_line,
                    e.message.clone(),
                )
            })
            .collect()
    }
}

fn op_def(kind: OpDefKind, name: &str, params: Vec<NodeId>, body: Option<NodeId>) -> OpDef {
    OpDef {
        kind,
        name: name.into(),
        arity: i32::try_from(params.len()).expect("few params"),
        params,
        body,
        local: false,
        source: None,
        originally_defined_in: None,
        step_node: None,
        let_in_level: 0,
        in_recursive: false,
        in_recursive_section: false,
        recursive_section: -1,
        is_defined: true,
        labels: None,
        compound_id: None,
        levels: Default::default(),
    }
}

/// ```tla
/// VARIABLE x
/// G(A) == [][A]_x
/// Ok == G(x' = x)
/// Bad == G([](x = 1))
/// ```
///
/// `A` may be an action but not a temporal formula, and is non-Leibniz because `[A]_x` has
/// weight 0 in its first argument
#[test]
fn parameter_used_at_action_level() {
    let mut b = Builder::new("A");
    let x = b.decl(kind::VARIABLE_DECL, "x");
    let a = b.param("A");
    let a_ref = b.reference(a);
    let x_ref = b.reference(x);
    let square = b.builtin("$SquareAct", &[a_ref, x_ref]);
    let always = b.builtin("[]", &[square]);
    let g = b.def("G", vec![a], always);

    let x1 = b.reference(x);
    let x1_primed = b.builtin("'", &[x1]);
    let x2 = b.reference(x);
    let step = b.builtin("=", &[x1_primed, x2]);
    let ok_appl = b.appl(g, &[step]);
    let ok = b.def("Ok", vec![], ok_appl);

    let x3 = b.reference(x);
    let one = b.numeral("1");
    let state = b.builtin("=", &[x3, one]);
    let temporal = b.builtin("[]", &[state]);
    let bad_appl = b.appl(g, &[temporal]);
    let bad = b.def("Bad", vec![], bad_appl);

    let module = b.module(Module {
        variable_decls: vec![x],
        op_defs: vec![g, ok, bad],
        ..Module::default()
    });
    let errors = b.check(module);

    assert_eq!(
        errors,
        vec![(
            b.line_of(bad_appl),
            "Level error in applying operator G:\nThe level of argument 1 exceeds the maximum level allowed by the operator.".to_owned()
        )]
    );
    let g_def = b.def_of(g);
    assert_eq!(b.node(g).level.level, 3);
    assert_eq!(g_def.levels.max_levels, vec![2]);
    assert_eq!(g_def.levels.weights, vec![0]);
    assert_eq!(g_def.levels.is_leibniz_arg, vec![false]);
    assert!(!g_def.levels.is_leibniz);
    assert_eq!(exported_level(&b.g, ok), Some(3));
    assert_eq!(exported_level(&b.g, a), Some(0));
    assert!(b.node(ok_appl).level.correct);
    assert!(!b.node(bad_appl).level.correct);
}

/// ```tla
/// VARIABLE x
/// F(a) == a'
/// E(b) == ENABLED b
/// H(c) == c = c
/// ```
#[test]
fn primed_and_enabled_parameters_are_non_leibniz() {
    let mut b = Builder::new("N");
    let x = b.decl(kind::VARIABLE_DECL, "x");
    let a = b.param("a");
    let a_ref = b.reference(a);
    let primed = b.builtin("'", &[a_ref]);
    let f = b.def("F", vec![a], primed);
    let p = b.param("b");
    let p_ref = b.reference(p);
    let enabled = b.builtin("ENABLED", &[p_ref]);
    let e = b.def("E", vec![p], enabled);
    let c = b.param("c");
    let c1 = b.reference(c);
    let c2 = b.reference(c);
    let eq = b.builtin("=", &[c1, c2]);
    let h = b.def("H", vec![c], eq);
    let module = b.module(Module {
        variable_decls: vec![x],
        op_defs: vec![f, e, h],
        ..Module::default()
    });

    assert_eq!(b.check(module), vec![]);

    let summary = |id| {
        let def = b.def_of(id);
        (
            b.node(id).level.level,
            def.levels.max_levels.clone(),
            def.levels.weights.clone(),
            def.levels.is_leibniz_arg.clone(),
        )
    };
    assert_eq!(summary(f), (2, vec![1], vec![0], vec![false]));
    assert_eq!(summary(e), (1, vec![2], vec![0], vec![false]));
    assert_eq!(summary(h), (0, vec![2], vec![1], vec![true]));
    assert!(b.node(f).level.non_leibniz_params.is_empty());
}

/// ```tla
/// VARIABLE x
/// Bad == [](x' = x)
/// Ok == [][x' = x]_x
/// Mixed == [](x = 1) /\ x' = x
/// ```
#[test]
fn box_of_an_action_and_mixed_conjunction_are_errors() {
    let mut b = Builder::new("B");
    let x = b.decl(kind::VARIABLE_DECL, "x");
    let step = |b: &mut Builder| {
        let x1 = b.reference(x);
        let primed = b.builtin("'", &[x1]);
        let x2 = b.reference(x);
        b.builtin("=", &[primed, x2])
    };
    let bad_step = step(&mut b);
    let bad_box = b.builtin("[]", &[bad_step]);
    let bad = b.def("Bad", vec![], bad_box);

    let ok_step = step(&mut b);
    let x_ref = b.reference(x);
    let square = b.builtin("$SquareAct", &[ok_step, x_ref]);
    let ok_box = b.builtin("[]", &[square]);
    let ok = b.def("Ok", vec![], ok_box);

    let x3 = b.reference(x);
    let one = b.numeral("1");
    let state = b.builtin("=", &[x3, one]);
    let always = b.builtin("[]", &[state]);
    let mixed_step = step(&mut b);
    let and = b.builtin("\\land", &[always, mixed_step]);
    let mixed = b.def("Mixed", vec![], and);

    let module = b.module(Module {
        variable_decls: vec![x],
        op_defs: vec![bad, ok, mixed],
        ..Module::default()
    });
    let errors = b.check(module);

    assert_eq!(
        errors,
        vec![
            (
                b.line_of(bad_box),
                "[] followed by action not of form [A]_v.".to_owned()
            ),
            (
                b.line_of(and),
                "\\land has both temporal formula and action as arguments.".to_owned()
            ),
        ]
    );
    assert_eq!(b.node(ok).level.level, 3);
    assert!(b.node(ok_box).level.correct);
    assert!(!b.node(bad_box).level.correct);
}

/// ```tla
/// VARIABLE x
/// ASSUME x = 1
/// ```
#[test]
fn assumption_with_a_variable_is_an_error() {
    let mut b = Builder::new("C");
    let x = b.decl(kind::VARIABLE_DECL, "x");
    let x_ref = b.reference(x);
    let one = b.numeral("1");
    let eq = b.builtin("=", &[x_ref, one]);
    let assume = b.add(NodeKind::Assume(Assume {
        expr: eq,
        def: None,
    }));
    let module = b.module(Module {
        variable_decls: vec![x],
        assumptions: vec![assume],
        top_level: vec![assume],
        ..Module::default()
    });

    assert_eq!(
        b.check(module),
        vec![(
            b.line_of(assume),
            "Level error: assumptions must be level 0 (Constant), \nbut this one has level 1."
                .to_owned()
        )]
    );
    // an AssumeNode's level is its expression's
    assert_eq!(exported_level(&b.g, assume), Some(1));
}

/// ```tla
/// VARIABLE x
/// F(a) == a'
/// RECURSIVE R(_)
/// R(n) == IF n = 0 THEN F(x) ELSE F(x)
/// Use == F(x) = 1
/// ```
///
/// `F` is applied three times but, being outside the recursive section, is checked only once,
/// while the recursive section is checked twice
#[test]
fn shared_definition_is_checked_once() {
    let mut b = Builder::new("R1");
    let x = b.decl(kind::VARIABLE_DECL, "x");
    let a = b.param("a");
    let a_ref = b.reference(a);
    let primed = b.builtin("'", &[a_ref]);
    let f = b.def("F", vec![a], primed);

    let n = b.param("n");
    let n_ref = b.reference(n);
    let zero = b.numeral("0");
    let test = b.builtin("=", &[n_ref, zero]);
    let x1 = b.reference(x);
    let then_appl = b.appl(f, &[x1]);
    let x2 = b.reference(x);
    let else_appl = b.appl(f, &[x2]);
    let ite = b.builtin("$IfThenElse", &[test, then_appl, else_appl]);
    let r = b.def("R", vec![n], ite);
    if let NodeKind::OpDef(def) = &mut b.g[r].kind {
        def.in_recursive = true;
        def.in_recursive_section = true;
        def.recursive_section = 0;
    }

    let x3 = b.reference(x);
    let use_appl = b.appl(f, &[x3]);
    let one = b.numeral("1");
    let eq = b.builtin("=", &[use_appl, one]);
    let use_def = b.def("Use", vec![], eq);

    let module = b.module(Module {
        variable_decls: vec![x],
        op_defs: vec![f, r, use_def],
        op_defs_in_recursive_section: vec![r],
        ..Module::default()
    });

    assert_eq!(b.check(module), vec![]);
    assert_eq!(b.node(f).level.checked, 1);
    assert_eq!(b.node(primed).level.checked, 1);
    assert_eq!(b.node(then_appl).level.checked, 2);
    assert_eq!(b.node(else_appl).level.checked, 2);
    assert_eq!(b.node(use_appl).level.checked, 1);
    for appl in [then_appl, else_appl, use_appl] {
        assert_eq!(exported_level(&b.g, appl), Some(2));
    }
    assert_eq!(b.node(r).level.level, 2);
    assert_eq!(b.node(r).level.checked, 2);
    assert_eq!(b.def_of(r).levels.is_leibniz_arg, vec![true]);
    assert_eq!(b.def_of(f).levels.is_leibniz_arg, vec![false]);
    assert_eq!(exported_level(&b.g, use_def), Some(2));
}

/// ```tla
/// VARIABLE x
/// RECURSIVE R(_)
/// R(a) == a'
/// ```
#[test]
fn recursive_operator_with_a_primed_argument_is_an_error() {
    let mut b = Builder::new("D");
    let x = b.decl(kind::VARIABLE_DECL, "x");
    let a = b.param("a");
    let a_ref = b.reference(a);
    let primed = b.builtin("'", &[a_ref]);
    let r = b.def("R", vec![a], primed);
    if let NodeKind::OpDef(def) = &mut b.g[r].kind {
        def.in_recursive = true;
        def.in_recursive_section = true;
        def.recursive_section = 0;
    }
    let module = b.module(Module {
        variable_decls: vec![x],
        op_defs: vec![r],
        op_defs_in_recursive_section: vec![r],
        ..Module::default()
    });

    assert_eq!(
        b.check(module),
        vec![(
            b.line_of(r),
            "Argument 1 of recursive operator R is primed".to_owned()
        )]
    );
    assert_eq!(b.def_of(r).levels.max_levels, vec![1]);
}

/// ```tla
/// F(a, b) == a
/// ```
///
/// A parameter the body never uses is never level-checked, so SANY exports no level for it
#[test]
fn unused_parameter_stays_unchecked() {
    let mut b = Builder::new("U");
    let a = b.param("a");
    let unused = b.param("b");
    let a_ref = b.reference(a);
    let f = b.def("F", vec![a, unused], a_ref);
    let module = b.module(Module {
        op_defs: vec![f],
        ..Module::default()
    });

    assert_eq!(b.check(module), vec![]);
    assert_eq!(exported_level(&b.g, a), Some(0));
    assert_eq!(b.node(unused).level.checked, 0);
    assert_eq!(exported_level(&b.g, unused), None);
    assert_eq!(b.def_of(f).levels.is_leibniz_arg, vec![true, true]);
    assert_eq!(exported_level(&b.g, f), Some(0));
}

/// ```tla
/// ---- MODULE M2 ----
/// CONSTANT c
/// VARIABLE y
/// Op == c
/// ====
/// ---- MODULE E ----
/// VARIABLE x
/// I == INSTANCE M2 WITH c <- x, y <- x
/// ====
/// ```
///
/// M2 is not a constant module, so its CONSTANT takes only constant expressions; `I!Op`
/// takes the level of what replaces `c`
#[test]
fn instance_of_a_non_constant_module_checks_substitutions() {
    let mut b = Builder::new("M2");
    let c = b.decl(kind::CONSTANT_DECL, "c");
    let y = b.decl(kind::VARIABLE_DECL, "y");
    let c_ref = b.reference(c);
    let op = b.def("Op", vec![], c_ref);
    let m2 = b.module(Module {
        constant_decls: vec![c],
        variable_decls: vec![y],
        op_defs: vec![op],
        ..Module::default()
    });
    assert_eq!(b.check(m2), vec![]);
    // a non-constant module constrains its constants to constant level
    assert_eq!(b.node(m2).level.level_constraints, BTreeMap::from([(c, 0)]));

    b.next_module("E");
    let x = b.decl(kind::VARIABLE_DECL, "x");
    let x1 = b.reference(x);
    let x2 = b.reference(x);
    let substs = vec![
        Subst {
            op: c,
            expr: x1,
            implicit: false,
        },
        Subst {
            op: y,
            expr: x2,
            implicit: false,
        },
    ];
    let instance = b.add(NodeKind::Instance(Instance {
        name: Some("I".into()),
        params: Vec::new(),
        module: m2,
        substs: substs.clone(),
        local: false,
        step_name: None,
    }));
    let e = b.module(Module::default());
    let subst_in = b.add(NodeKind::SubstIn(SubstIn {
        ap: false,
        substs,
        // the body of M2's `Op`, which `I!Op` shares
        body: c_ref,
        instantiating: e,
        instantiated: m2,
    }));
    let inst_op = b.def("I!Op", vec![], subst_in);
    if let NodeKind::Module(module) = &mut b.g[e].kind {
        module.variable_decls = vec![x];
        module.op_defs = vec![inst_op];
        module.instantiations = vec![instance];
        module.top_level = vec![instance];
    }

    assert_eq!(
        b.check(e),
        vec![(
            b.line_of(instance),
            "Level error in instantiating module 'M2':\nThe level of the expression or operator substituted for 'c' \nmust be at most 0.".to_owned()
        )]
    );
    assert_eq!(b.node(inst_op).level.level, 1);
    // a reference to a declared symbol has that symbol among its level params
    assert_eq!(b.node(subst_in).level.level_params, [x].into());
    assert_eq!(b.node(subst_in).level.all_params, [x].into());
    assert_eq!(exported_level(&b.g, instance), Some(0));
}
