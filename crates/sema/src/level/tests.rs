use super::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use warpspec_syntax::lower::{Ast, CopyOrigin, Def, Name};

use LevelSemantics::{SanyLexical, TlcBound};

/// The parameters of `name` in the standard module `module`, and whether its definition
/// names each, none where the module defines no such operator
fn parameters_named(module: &str, name: &str) -> Option<Vec<bool>> {
    let text = warpspec_syntax::standard_source(module)?;
    let mut plain = String::new();
    let mut depth = 0;
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let step = if rest.starts_with("(*") {
            depth += 1;
            2
        } else if rest.starts_with("*)") {
            depth -= 1;
            2
        } else if depth == 0 && rest.starts_with("\\*") {
            rest.find('\n').unwrap_or(rest.len())
        } else {
            if depth == 0 {
                plain.push(c);
            }
            c.len_utf8()
        };
        rest = &rest[step..];
    }
    let words = |s: &str| -> Vec<String> {
        s.split(|c: char| !c.is_alphanumeric() && c != '_')
            .filter(|w| !w.is_empty())
            .map(str::to_owned)
            .collect()
    };
    let mut lines = plain.lines();
    let (head, first) = lines.find_map(|l| {
        let (head, body) = l.split_once("==")?;
        let head = head.trim().trim_start_matches("LOCAL ").trim();
        let same = match head.split_once('(') {
            Some((n, _)) => n.trim() == name,
            None => {
                head.replace(' ', "") == format!("a{name}b")
                    || name == "\\div" && head.split_whitespace().nth(1) == Some(name)
            }
        };
        same.then_some((head.to_owned(), body.to_owned()))
    })?;
    // a definition ends where the next line at the left margin begins
    let rest: Vec<&str> = lines
        .take_while(|l| l.is_empty() || l.starts_with(char::is_whitespace))
        .collect();
    let body = words(&format!("{first} {}", rest.join(" ")));
    let params = match head.split_once('(') {
        Some((_, ps)) => words(ps).into_iter().filter(|w| w != "_").collect(),
        None => vec!["a".to_owned(), "b".to_owned()],
    };
    Some(params.iter().map(|p| body.contains(p)).collect())
}

#[test]
fn sany_ignores_the_arguments_the_module_text_never_names() {
    // a parameter the text passes on to another operator that ignores it
    let passed_on = ["TLCGetAndSet", "TestRandomSetOfSubsets"];
    let mut read = 0;
    for id in crate::overrides::JavaOverride::ALL {
        let op = id.operator();
        let Some(named) = parameters_named(op.module, op.name) else {
            continue;
        };
        assert_eq!(named.len(), op.arity, "{}!{}", op.module, op.name);
        for (arg, named) in named.into_iter().enumerate() {
            let ignored = sany_ignores_in(op.module, op.name, arg);
            assert!(
                ignored != named || passed_on.contains(&op.name),
                "{}!{} argument {arg}",
                op.module,
                op.name
            );
            read += 1;
        }
    }
    assert!(read > 80, "read {read} parameters");
    assert_eq!(parameters_named("Naturals", "*"), Some(vec![false, false]));
    assert_eq!(parameters_named("Naturals", "+"), Some(vec![true, true]));
    assert_eq!(parameters_named("TLC", "Print"), Some(vec![false, true]));
}

/// A module's names: its variables and definitions, any other name a constant
struct Module {
    vars: HashSet<&'static str>,
    defs: HashMap<String, Arc<Def>>,
}

fn leak<T>(x: T) -> &'static T {
    Box::leak(Box::new(x))
}

impl ModuleNames<'static> for &Module {
    fn global(&self, n: &Name) -> Global<'static> {
        if self.vars.contains(n.as_str()) {
            return Global::Variable;
        }
        if let Some(op) = ["TLC", "TLCExt", "IOUtils"]
            .into_iter()
            .find_map(|m| JavaOp::in_module(m, n))
        {
            return Global::Java(op);
        }
        match self.defs.get(n.as_str()) {
            Some(d) => {
                let d: &'static Arc<Def> = leak(Arc::clone(d));
                Global::Def(d)
            }
            None => Global::Constant,
        }
    }
}

fn id(n: &str) -> Ast {
    Ast::Ident(n.into())
}

fn app(n: &str, args: Vec<Ast>) -> Ast {
    Ast::Apply(n.into(), args)
}

fn eq(a: Ast, b: Ast) -> Ast {
    Ast::Bin("=", Box::new(a), Box::new(b))
}

fn def(name: &str, params: &[&str], body: Ast) -> Arc<Def> {
    Arc::new(Def {
        name: name.into(),
        params: params.iter().map(|p| p.to_string()).collect(),
        op_arity: vec![0; params.len()],
        body,
        in_recursive: false,
        origin: None,
        instance: Default::default(),
    })
}

/// `VARIABLE x, y` with `Ignore(a) == TRUE`, `Same(a) == a`, `Rec(n) == Rec(n) \/ x' = 0`,
/// `Loop == Loop`, `First(a, b) == a` and `Call(F(_), a) == F(a)`
fn module() -> Module {
    let prime_x = Ast::Prime(Box::new(id("x")));
    let defs = [
        def("Ignore", &["a"], Ast::Bool(true)),
        def("Same", &["a"], id("a")),
        def(
            "Rec",
            &["n"],
            Ast::Or(vec![app("Rec", vec![id("n")]), eq(prime_x, Ast::Num(0))]),
        ),
        def("Loop", &[], id("Loop")),
        def("First", &["a", "b"], id("a")),
        Arc::new(Def {
            name: "Call".into(),
            params: vec!["F".into(), "a".into()],
            op_arity: vec![1, 0],
            body: app("F", vec![id("a")]),
            in_recursive: false,
            origin: None,
            instance: Default::default(),
        }),
    ];
    Module {
        vars: ["x", "y"].into_iter().collect(),
        defs: defs.into_iter().map(|d| (d.name.clone(), d)).collect(),
    }
}

/// The level of `a` read at the module's top under SANY's rules and TLC's bound
fn both(m: &Module, a: Ast) -> (Level, Level) {
    let a: &'static Ast = leak(a);
    (
        module_level(m, a, SanyLexical),
        module_level(m, a, TlcBound),
    )
}

#[test]
fn sany_and_tlc_levels_tell_apart_what_tlc_tells_apart() {
    use Level::{Action, Constant, State, Temporal};
    let m = module();
    let x = || id("x");
    let px = || Ast::Prime(Box::new(x()));
    let enabled = |e: Ast| Ast::Temporal("ENABLED", vec![e], warpspec_syntax::lower::Site::fresh());
    let always = |e: Ast| Ast::Temporal("[]", vec![e], warpspec_syntax::lower::Site::fresh());
    let let_in = |defs: Vec<Arc<Def>>, body: Ast| Ast::Let(defs, Box::new(body));
    let cases: Vec<(&str, Ast, Level, Level)> = vec![
        ("a numeral", Ast::Num(1), Constant, Constant),
        ("a variable", x(), State, State),
        (
            "an unknown name, a declared constant",
            id("N"),
            Constant,
            Constant,
        ),
        ("a prime", px(), Action, Action),
        ("UNCHANGED", Ast::Unchanged(Box::new(x())), Action, Action),
        (
            "[A]_v",
            Ast::BoxAction(Box::new(eq(px(), Ast::Num(1))), Box::new(x())),
            Action,
            Action,
        ),
        (
            "<<A>>_v",
            Ast::Temporal(
                "<<>>_",
                vec![eq(px(), Ast::Num(1)), x()],
                warpspec_syntax::lower::Site::fresh(),
            ),
            Action,
            Action,
        ),
        (
            "\\cdot",
            Ast::Bin("\\cdot", Box::new(px()), Box::new(px())),
            Action,
            Action,
        ),
        (
            "ENABLED of an action",
            enabled(eq(px(), Ast::Num(1))),
            State,
            State,
        ),
        // SANY takes ENABLED as high as a temporal operand; TLC's bound is a state level
        (
            "ENABLED of a temporal formula",
            enabled(always(x())),
            Temporal,
            State,
        ),
        // the action forms reach their operands' temporal level in SANY only
        (
            "a prime of a temporal formula",
            Ast::Prime(Box::new(always(x()))),
            Temporal,
            Action,
        ),
        ("[]", always(Ast::Bool(true)), Temporal, Temporal),
        (
            "<>",
            Ast::Temporal("<>", vec![x()], warpspec_syntax::lower::Site::fresh()),
            Temporal,
            Temporal,
        ),
        (
            "~>",
            Ast::Temporal("~>", vec![x(), x()], warpspec_syntax::lower::Site::fresh()),
            Temporal,
            Temporal,
        ),
        (
            "WF",
            Ast::Temporal(
                "WF",
                vec![x(), eq(px(), Ast::Num(1))],
                warpspec_syntax::lower::Site::fresh(),
            ),
            Temporal,
            Temporal,
        ),
        (
            "SF",
            Ast::Temporal(
                "SF",
                vec![x(), eq(px(), Ast::Num(1))],
                warpspec_syntax::lower::Site::fresh(),
            ),
            Temporal,
            Temporal,
        ),
        // an argument the operator never reads adds nothing to SANY's level, and counts
        // in TLC's bound
        (
            "an unused argument",
            app("Ignore", vec![px()]),
            Constant,
            Action,
        ),
        ("a used argument", app("Same", vec![x()]), State, State),
        // a LET is its body to SANY, and TLC's bound counts every definition
        (
            "an unused LET definition",
            let_in(vec![def("u", &[], x())], Ast::Num(0)),
            Constant,
            State,
        ),
        (
            "a used LET definition",
            let_in(vec![def("u", &[], px())], id("u")),
            Action,
            Action,
        ),
        (
            "a LET operator applied to a variable",
            let_in(
                vec![def(
                    "f",
                    &["p"],
                    Ast::Bin("+", Box::new(id("p")), Box::new(Ast::Num(1))),
                )],
                app("f", vec![x()]),
            ),
            State,
            State,
        ),
        (
            "a LAMBDA's parameter",
            Ast::Lambda(vec!["p".into()], Box::new(id("p"))),
            Constant,
            Constant,
        ),
        (
            "a quantifier over a constant set reading its bound name",
            Ast::Quant(
                true,
                vec![warpspec_syntax::lower::Bound {
                    names: vec!["i".into()],
                    tuple: false,
                    set: id("S"),
                    shares_set: false,
                }],
                Box::new(eq(id("i"), Ast::Num(1))),
            ),
            Constant,
            Constant,
        ),
        (
            "CHOOSE over a variable",
            Ast::Choose(
                Box::new(warpspec_syntax::lower::Bound {
                    names: vec!["i".into()],
                    tuple: false,
                    set: x(),
                    shares_set: false,
                }),
                Box::new(Ast::Bool(true)),
            ),
            State,
            State,
        ),
        // SANY reads a Java operator's TLA+ definition, TLC's bound its `minLevel`
        (
            "TLCGet, a Java operator above constant",
            app("TLCGet", vec![Ast::Num(0)]),
            Constant,
            State,
        ),
        (
            "IOExec of a state, whose definition reads no parameter",
            app("IOExec", vec![id("x")]),
            Constant,
            State,
        ),
        (
            "PickSuccessor",
            app("PickSuccessor", vec![Ast::Bool(true)]),
            Constant,
            Action,
        ),
        (
            "PickSuccessor of a state, whose definition reads its parameter",
            app("PickSuccessor", vec![id("x")]),
            State,
            Action,
        ),
        // a recursive operator is what it reads besides itself
        (
            "a recursive operator",
            app("Rec", vec![Ast::Num(1)]),
            Action,
            Action,
        ),
        (
            "a definition that is only itself",
            id("Loop"),
            Constant,
            Constant,
        ),
        // a call in another call's argument is no recursion of the outer one
        (
            "a call nested in an argument of the same operator",
            app(
                "First",
                vec![app("First", vec![id("N"), px()]), Ast::Bool(true)],
            ),
            Constant,
            Action,
        ),
        (
            "a call nested in an argument of the same operator, reading its action",
            app(
                "First",
                vec![app("First", vec![px(), id("N")]), Ast::Bool(true)],
            ),
            Action,
            Action,
        ),
        (
            "-+->",
            Ast::Bin("-+->", Box::new(Ast::Bool(true)), Box::new(Ast::Bool(true))),
            Temporal,
            Temporal,
        ),
        (
            "a named operator an operator applies to an action",
            app("Call", vec![id("Same"), px()]),
            Action,
            Action,
        ),
        (
            "a LAMBDA an operator applies to an action",
            app(
                "Call",
                vec![Ast::Lambda(vec!["y".into()], Box::new(id("y"))), px()],
            ),
            Action,
            Action,
        ),
    ];
    for (what, a, sany, tlc) in cases {
        assert_eq!(both(&m, a), (sany, tlc), "{what}");
    }
}

#[test]
fn a_level_kept_from_a_cut_walk_never_hides_what_the_definition_reads() {
    // A == B \/ x', B == A /\ C, C == 0: walking A meets A again inside B, so B's level
    // found there is short of B's own and must not be kept for a later question about B
    let prime_x = Ast::Prime(Box::new(id("x")));
    let defs = [
        def("A", &[], Ast::Or(vec![id("B"), prime_x])),
        def("B", &[], Ast::And(vec![id("A"), id("C")])),
        def("C", &[], Ast::Num(0)),
    ];
    let m = Module {
        vars: ["x"].into_iter().collect(),
        defs: defs.into_iter().map(|d| (d.name.clone(), d)).collect(),
    };
    for sem in [SanyLexical, TlcBound] {
        let mut w = LevelWalk::new(AstHost::new(ModuleLevels(&m)), sem);
        let a: &'static Ast = leak(id("A"));
        let b: &'static Ast = leak(id("B"));
        assert_eq!(w.level(&AstNode::new(a, LexScope::new(()))), Level::Action);
        assert_eq!(w.level(&AstNode::new(b, LexScope::new(()))), Level::Action);
    }
}

#[test]
fn a_walk_nested_past_the_limit_is_temporal() {
    // D0 == D1, D1 == D2, ..., each a distinct definition, deeper than the limit
    let n = MAX_UNFOLD_DEPTH as usize + 2;
    let defs = (0..n).map(|i| {
        let body = if i + 1 == n {
            Ast::Num(0)
        } else {
            id(&format!("D{}", i + 1))
        };
        def(&format!("D{i}"), &[], body)
    });
    let m = Module {
        vars: HashSet::new(),
        defs: defs.map(|d| (d.name.clone(), d)).collect(),
    };
    assert_eq!(both(&m, id("D0")), (Level::Temporal, Level::Temporal));
    assert_eq!(both(&m, id("D5")), (Level::Constant, Level::Constant));
}

#[test]
fn a_definition_calling_another_twice_is_walked_once_per_argument_level() {
    // D0(a) == a, D1(a) == D0(a) /\ D0(a), ...: walking each call's body again would take
    // 2^n steps
    let n = 64;
    let defs = (0..=n).map(|i| {
        let body = if i == 0 {
            id("a")
        } else {
            let call = || app(&format!("D{}", i - 1), vec![id("a")]);
            Ast::And(vec![call(), call()])
        };
        def(&format!("D{i}"), &["a"], body)
    });
    let m = Module {
        vars: ["x"].into_iter().collect(),
        defs: defs.map(|d| (d.name.clone(), d)).collect(),
    };
    let top = format!("D{n}");
    assert_eq!(
        both(&m, app(&top, vec![id("x")])),
        (Level::State, Level::State)
    );
    assert_eq!(
        both(&m, app(&top, vec![id("N")])),
        (Level::Constant, Level::Constant)
    );
}

#[test]
fn chained_zero_arg_let_defs_are_memoized_per_frame() {
    // D0 == base, D1 == D0 + D0, ..., D30 == D29 + D29: without per-frame memoization
    // SanyLexical visits 2^31 nodes
    let chain = |base: Ast| {
        let mut defs = Vec::with_capacity(31);
        defs.push(def("D0", &[], base));
        for i in 1..=30 {
            let prev = format!("D{}", i - 1);
            defs.push(def(
                &format!("D{i}"),
                &[],
                Ast::Bin("+", Box::new(id(&prev)), Box::new(id(&prev))),
            ));
        }
        Ast::Let(defs, Box::new(id("D30")))
    };
    let m = module();
    assert_eq!(
        both(&m, chain(Ast::Num(0))),
        (Level::Constant, Level::Constant)
    );
    assert_eq!(both(&m, chain(id("x"))), (Level::State, Level::State));
}

#[test]
fn parameterized_operator_let_defs_keep_distinct_levels_per_call() {
    // F(p) == LET D == p IN D + D: F(0) and F(x) bind distinct LexFrame ids for D and p
    // and must never collide in LevelWalk::done
    let f_body = Ast::Let(
        vec![def("D", &[], id("p"))],
        Box::new(Ast::Bin("+", Box::new(id("D")), Box::new(id("D")))),
    );
    let m = Module {
        vars: ["x"].into_iter().collect(),
        defs: [(String::from("F"), def("F", &["p"], f_body))]
            .into_iter()
            .collect(),
    };
    let mut w = LevelWalk::new(AstHost::new(ModuleLevels(&m)), SanyLexical);
    let f0: &'static Ast = leak(app("F", vec![Ast::Num(0)]));
    let fx: &'static Ast = leak(app("F", vec![id("x")]));
    let both_sum: &'static Ast = leak(Ast::Bin(
        "+",
        Box::new(app("F", vec![Ast::Num(0)])),
        Box::new(app("F", vec![id("x")])),
    ));
    assert_eq!(
        w.level(&AstNode::new(f0, LexScope::new(()))),
        Level::Constant
    );
    assert_eq!(w.level(&AstNode::new(fx, LexScope::new(()))), Level::State);
    assert_eq!(
        w.level(&AstNode::new(both_sum, LexScope::new(()))),
        Level::State
    );
}

#[test]
fn bound_names_survive_operator_and_let_unfolding() {
    let bound = |name: &str, set: Ast| warpspec_syntax::lower::Bound {
        names: vec![name.into()],
        tuple: false,
        set,
        shares_set: false,
    };
    let m = Module {
        vars: ["v", "s", "x"].into_iter().collect(),
        defs: [(String::from("Id"), def("Id", &["a"], id("a")))]
            .into_iter()
            .collect(),
    };
    // \E v \in S : Id(v) = v with state variable v: unfolding Id(v) must keep v constant
    let quant = Ast::Quant(
        false,
        vec![bound("v", id("S"))],
        Box::new(Ast::Bin(
            "=",
            Box::new(app("Id", vec![id("v")])),
            Box::new(id("v")),
        )),
    );
    assert_eq!(both(&m, quant), (Level::Constant, Level::Constant));

    // [s \in S |-> LET y == s IN y] with state variable s: unfolding y must keep s constant
    let func_let = Ast::FuncCons(
        vec![bound("s", id("S"))],
        Box::new(Ast::Let(vec![def("y", &[], id("s"))], Box::new(id("y")))),
    );
    assert_eq!(both(&m, func_let), (Level::Constant, Level::Constant));

    // inner LET shadowing an outer quantifier variable resolves to the LET's body
    let shadow = Ast::Quant(
        false,
        vec![bound("v", id("S"))],
        Box::new(Ast::Let(vec![def("v", &[], id("x"))], Box::new(id("v")))),
    );
    assert_eq!(both(&m, shadow), (Level::State, Level::State));
}

#[test]
fn chained_parameterized_let_ops_are_memoized_per_frame() {
    // D0(a) == a, D1(a) == D0(a) + D0(a), ..., D30(a) == D29(a) + D29(a): without
    // per-frame memoization on LexBinding::Op, SanyLexical visits 2^31 nodes
    let chain = |arg: Ast| {
        let mut defs = Vec::with_capacity(31);
        defs.push(def("D0", &["a"], id("a")));
        for i in 1..=30 {
            let prev = format!("D{}", i - 1);
            defs.push(def(
                &format!("D{i}"),
                &["a"],
                Ast::Bin(
                    "+",
                    Box::new(app(&prev, vec![id("a")])),
                    Box::new(app(&prev, vec![id("a")])),
                ),
            ));
        }
        Ast::Let(defs, Box::new(app("D30", vec![arg])))
    };
    let m = module();
    assert_eq!(
        both(&m, chain(Ast::Num(0))),
        (Level::Constant, Level::Constant)
    );
    assert_eq!(both(&m, chain(id("x"))), (Level::State, Level::State));

    // F(p) == LET D(a) == p + a IN D(0) + D(1): F(0) and F(x) get distinct LexFrame ids
    // for D so F(0)'s constant memo never collides with F(x)'s state level
    let f_body = Ast::Let(
        vec![def(
            "D",
            &["a"],
            Ast::Bin("+", Box::new(id("p")), Box::new(id("a"))),
        )],
        Box::new(Ast::Bin(
            "+",
            Box::new(app("D", vec![Ast::Num(0)])),
            Box::new(app("D", vec![Ast::Num(1)])),
        )),
    );
    let m2 = Module {
        vars: ["x"].into_iter().collect(),
        defs: [(String::from("F"), def("F", &["p"], f_body))]
            .into_iter()
            .collect(),
    };
    let mut w = LevelWalk::new(AstHost::new(ModuleLevels(&m2)), SanyLexical);
    let f0: &'static Ast = leak(app("F", vec![Ast::Num(0)]));
    let fx: &'static Ast = leak(app("F", vec![id("x")]));
    let both_sum: &'static Ast = leak(Ast::Bin(
        "+",
        Box::new(app("F", vec![Ast::Num(0)])),
        Box::new(app("F", vec![id("x")])),
    ));
    assert_eq!(
        w.level(&AstNode::new(f0, LexScope::new(()))),
        Level::Constant
    );
    assert_eq!(w.level(&AstNode::new(fx, LexScope::new(()))), Level::State);
    assert_eq!(
        w.level(&AstNode::new(both_sum, LexScope::new(()))),
        Level::State
    );
}

#[test]
fn let_frame_visibility_handles_recursion_function_app_and_shadowing() {
    let rec_def = |name: &str, params: &[&str], body: Ast| {
        Arc::new(Def {
            name: name.into(),
            params: params.iter().map(|s| (*s).into()).collect(),
            op_arity: vec![0; params.len()],
            body,
            in_recursive: true,
            origin: None,
            instance: Default::default(),
        })
    };

    // recursive LET RECURSIVE s(_) with root VARIABLE s: s(2) is Constant, s(v) is State
    let s_def = rec_def(
        "s",
        &["n"],
        Ast::If(
            Box::new(Ast::Bin("=", Box::new(id("n")), Box::new(Ast::Num(0)))),
            Box::new(Ast::Num(0)),
            Box::new(app(
                "s",
                vec![Ast::Bin("-", Box::new(id("n")), Box::new(Ast::Num(1)))],
            )),
        ),
    );
    let m_rec = Module {
        vars: ["v", "s"].into_iter().collect(),
        defs: HashMap::new(),
    };
    assert_eq!(
        both(
            &m_rec,
            Ast::Let(vec![s_def.clone()], Box::new(app("s", vec![Ast::Num(2)])))
        ),
        (Level::Constant, Level::Constant)
    );
    assert_eq!(
        both(
            &m_rec,
            Ast::Let(vec![s_def], Box::new(app("s", vec![id("v")])))
        ),
        (Level::State, Level::State)
    );

    // mutually recursive LET RECURSIVE f(_), g(_) with root VARIABLE f, g -> Constant
    let f_def = rec_def("f", &["n"], app("g", vec![id("n")]));
    let g_def = rec_def("g", &["n"], app("f", vec![id("n")]));
    let m_mutual = Module {
        vars: ["f", "g"].into_iter().collect(),
        defs: HashMap::new(),
    };
    assert_eq!(
        both(
            &m_mutual,
            Ast::Let(vec![f_def, g_def], Box::new(app("f", vec![Ast::Num(0)])))
        ),
        (Level::Constant, Level::Constant)
    );

    // recursive LET function (iter!app + iter) with root iter!app referencing VARIABLE v
    let iter_app = format!("iter{}", warpspec_syntax::lower::FUNCTION_APP);
    let let_iter_app = def(
        &iter_app,
        &["n"],
        Ast::If(
            Box::new(Ast::Bin("=", Box::new(id("n")), Box::new(Ast::Num(0)))),
            Box::new(Ast::Num(0)),
            Box::new(app(
                &iter_app,
                vec![Ast::Bin("-", Box::new(id("n")), Box::new(Ast::Num(1)))],
            )),
        ),
    );
    let let_iter = def("iter", &[], app(&iter_app, vec![Ast::Num(2)]));
    let root_iter_app = def(
        &iter_app,
        &["n"],
        Ast::Bin("+", Box::new(id("v")), Box::new(id("n"))),
    );
    let m_fn = Module {
        vars: ["v"].into_iter().collect(),
        defs: [(iter_app, root_iter_app)].into_iter().collect(),
    };
    assert_eq!(
        both(
            &m_fn,
            Ast::Let(vec![let_iter_app, let_iter], Box::new(id("iter")))
        ),
        (Level::Constant, Level::Constant)
    );

    // non-recursive LET x == x + 1 IN x with root VARIABLE x does not self-bind under
    // SanyLexical -> State (TlcBound binds all LET names as constants when walking defs)
    let m_x = module();
    assert_eq!(
        both(
            &m_x,
            Ast::Let(
                vec![def(
                    "x",
                    &[],
                    Ast::Bin("+", Box::new(id("x")), Box::new(Ast::Num(1)))
                )],
                Box::new(id("x")),
            )
        ),
        (Level::State, Level::Constant)
    );

    // non-recursive LET A == B, B == x IN A with outer constant B and VARIABLE x -> Constant
    // under SanyLexical (TlcBound counts every LET definition, so B == x makes it State)
    let m_ab = Module {
        vars: ["x"].into_iter().collect(),
        defs: [(String::from("B"), def("B", &[], Ast::Num(0)))]
            .into_iter()
            .collect(),
    };
    assert_eq!(
        both(
            &m_ab,
            Ast::Let(
                vec![def("A", &[], id("B")), def("B", &[], id("x"))],
                Box::new(id("A")),
            )
        ),
        (Level::Constant, Level::State)
    );
    // expanded nested LET INSTANCE copies (with origin or non-Plain InstanceRole) are
    // appended after the enclosing module's definitions, so earlier defs must see them
    let inst_arg = Arc::new(Def {
        name: "I!Arg".into(),
        params: vec![],
        op_arity: vec![],
        body: Ast::If(
            Box::new(Ast::Bool(true)),
            Box::new(Ast::Num(0)),
            Box::new(id("I!J!Val")),
        ),
        in_recursive: false,
        origin: Some(Arc::new(CopyOrigin::of("Mid", "Arg"))),
        instance: warpspec_syntax::lower::InstanceRole::Plain,
    });
    let nested_val_origin = Arc::new(Def {
        name: "I!J!Val".into(),
        params: vec![],
        op_arity: vec![],
        body: id("x"),
        in_recursive: false,
        origin: Some(Arc::new(CopyOrigin::of("Leaf", "Val"))),
        instance: warpspec_syntax::lower::InstanceRole::Plain,
    });
    let nested_val_sub = Arc::new(Def {
        name: "I!J!Val".into(),
        params: vec![],
        op_arity: vec![],
        body: id("x"),
        in_recursive: false,
        origin: None,
        instance: warpspec_syntax::lower::InstanceRole::SubstitutedCopy,
    });
    assert_eq!(
        both(
            &m_x,
            Ast::Let(
                vec![inst_arg.clone(), nested_val_origin],
                Box::new(id("I!Arg"))
            )
        ),
        (Level::State, Level::State)
    );
    assert_eq!(
        both(
            &m_x,
            Ast::Let(vec![inst_arg, nested_val_sub], Box::new(id("I!Arg")))
        ),
        (Level::State, Level::State)
    );
}

#[test]
fn ranks_round_trip() {
    for l in [
        Level::Constant,
        Level::State,
        Level::Action,
        Level::Temporal,
    ] {
        assert_eq!(from_rank(rank(l)), l);
    }
    assert_eq!(from_rank(9), Level::Temporal);
}
