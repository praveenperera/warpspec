//! Lowering to the generator's expression tree: each rule on a small module, the instance
//! expansion, the tree walkers, and every module of every spec SANY accepts in the repo

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use warpspec_syntax::lower::{
    self, Ast, Bound, DECIMAL, Decl, Def, Instance, Module, PathEl, UNBOUNDED, children,
    map_children, parse_module, spelling,
};
use warpspec_syntax::{Library, Phase, check_file};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("the crate is in the repository")
        .to_path_buf()
}

fn lower_src(src: &str) -> Module {
    parse_module("Test", src).unwrap_or_else(|err| panic!("{err}"))
}

fn def<'a>(m: &'a Module, name: &str) -> &'a Def {
    m.defs
        .iter()
        .find(|d| d.name == name)
        .unwrap_or_else(|| panic!("no definition {name} in {:?}", names(m)))
}

fn body<'a>(m: &'a Module, name: &str) -> &'a Ast {
    &def(m, name).body
}

fn names(m: &Module) -> Vec<&str> {
    m.defs.iter().map(|d| d.name.as_str()).collect()
}

fn id(n: &str) -> Ast {
    Ast::Ident(n.into())
}

fn num(n: i64) -> Ast {
    Ast::Num(n)
}

fn apply(n: &str, args: Vec<Ast>) -> Ast {
    Ast::Apply(n.into(), args)
}

fn bin(op: &'static str, l: Ast, r: Ast) -> Ast {
    Ast::Bin(op, Box::new(l), Box::new(r))
}

fn names_of(x: &lower::Expanded) -> Vec<&str> {
    x.defs.iter().map(|d| d.name.as_str()).collect()
}

/// An infix `/\` chain as SANY nests it, to the left with two items per node
fn and_chain(xs: Vec<Ast>) -> Ast {
    xs.into_iter()
        .reduce(|l, r| Ast::And(vec![l, r]))
        .expect("one conjunct or more")
}

/// The items of an infix `/\` chain, read off its left spine
fn and_items(a: &Ast) -> Vec<&Ast> {
    let mut items = vec![];
    let mut at = a;
    while let Ast::And(xs) = at {
        let [l, r] = xs.as_slice() else {
            panic!("{xs:?}")
        };
        items.push(r);
        at = l;
    }
    items.push(at);
    items.reverse();
    items
}

fn bound(n: &str, set: Ast) -> Bound {
    Bound {
        names: vec![n.to_owned()],
        tuple: false,
        set,
        shares_set: false,
    }
}

/// A name written after another over the same set, as `y` in `x, y \in S`
fn shared(n: &str, set: Ast) -> Bound {
    Bound {
        shares_set: true,
        ..bound(n, set)
    }
}

fn plain(name: &str, body: Ast) -> Arc<Def> {
    Arc::new(Def {
        name: name.to_owned(),
        params: vec![],
        op_arity: vec![],
        body,
        in_recursive: false,
        origin: None,
        instance: Default::default(),
    })
}

#[test]
fn operators_take_one_spelling() {
    let m = lower_src(
        r#"---- MODULE Test ----
Ne == 1 /= 2 /\ 1 # 2 /\ 1 ≠ 2
Le == 1 =< 2 /\ 1 <= 2 /\ 1 \leq 2 /\ 1 >= 2 /\ 1 \geq 2
Eq == (TRUE <=> FALSE) /\ (TRUE \equiv FALSE)
Sets == ({1} \cup {2}) \union {3} = (({1} \cap {2}) \intersect {}) \ {3}
Neg == ~TRUE /\ \lnot TRUE /\ \neg FALSE /\ -1 = 0
Misc == (1 :> 2) @@ (3 :> 4) /\ <<1>> \o <<2>> /\ 7 \div 2 /\ 7 % 2 /\ 2 ^ 3
Bits == 5 | 3
Cdot == A \cdot B
===="#,
    );
    let ne = bin("#", num(1), num(2));
    assert_eq!(*body(&m, "Ne"), and_chain(vec![ne.clone(), ne.clone(), ne]));
    assert_eq!(
        *body(&m, "Le"),
        and_chain(vec![
            bin("<=", num(1), num(2)),
            bin("<=", num(1), num(2)),
            bin("<=", num(1), num(2)),
            bin(">=", num(1), num(2)),
            bin(">=", num(1), num(2)),
        ])
    );
    let iff = bin("<=>", Ast::Bool(true), Ast::Bool(false));
    assert_eq!(*body(&m, "Eq"), and_chain(vec![iff.clone(), iff]));
    let set = |n| Ast::SetEnum(vec![num(n)]);
    assert_eq!(
        *body(&m, "Sets"),
        bin(
            "=",
            bin("\\cup", bin("\\cup", set(1), set(2)), set(3)),
            bin(
                "\\",
                bin("\\cap", bin("\\cap", set(1), set(2)), Ast::SetEnum(vec![])),
                set(3)
            )
        )
    );
    let t = || Ast::Bool(true);
    assert_eq!(
        *body(&m, "Neg"),
        and_chain(vec![
            Ast::Not(Box::new(t())),
            Ast::Not(Box::new(t())),
            Ast::Not(Box::new(Ast::Bool(false))),
            bin("=", Ast::Neg(Box::new(num(1))), num(0)),
        ])
    );
    let misc = and_items(body(&m, "Misc"));
    let ops: Vec<&str> = misc
        .iter()
        .map(|x| match x {
            Ast::Bin(op, ..) => *op,
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(ops, ["@@", "\\o", "\\div", "%", "^"]);
    // operators tla-mc could not lex keep SANY's canonical spelling
    assert_eq!(*body(&m, "Bits"), bin("|", num(5), num(3)));
    assert_eq!(*body(&m, "Cdot"), bin("\\cdot", id("A"), id("B")));
    assert_eq!(spelling("\\union"), Some("\\cup"));
    assert_eq!(spelling("∪"), Some("\\cup"));
    assert_eq!(spelling("\\times"), Some("\\X"));
    assert_eq!(spelling("(+)"), Some("\\oplus"));
    assert_eq!(spelling("Foo"), None);
}

#[test]
fn junctions_bounds_and_binders() {
    let m = lower_src(
        r#"---- MODULE Test ----
VARIABLES x, y
Bullets == /\ x = 1
           /\ \/ y = 2
              \/ y = 3
Infix == x = 1 /\ y = 2 /\ x = y
Grouped == (x = 1 /\ y = 2) /\ x = y
Q == \A a, b \in {1, 2}, <<c, d>> \in {<<1, 2>>} : a = c
U == \E z : z = x
Ch == CHOOSE v : v = 1
ChIn == CHOOSE <<v, w>> \in {<<1, 2>>} : v = w
Filter == {<<a, b>> \in {<<1, 2>>} : a < b}
Map == {a + b : a, b \in {1}}
Fn == [a, b \in {1} |-> a + b]
Prod == {1} \X {2} \X {3}
Nested == ({1} \X {2}) \X {3}
TQ == \EE t : t = x
===="#,
    );
    let x1 = bin("=", id("x"), num(1));
    let y2 = bin("=", id("y"), num(2));
    assert_eq!(
        *body(&m, "Bullets"),
        Ast::And(vec![
            x1.clone(),
            Ast::Or(vec![y2.clone(), bin("=", id("y"), num(3))])
        ])
    );
    let xy = bin("=", id("x"), id("y"));
    let nested = and_chain(vec![x1.clone(), y2.clone(), xy.clone()]);
    assert_eq!(*body(&m, "Infix"), nested);
    // an infix conjunction nests to the left as SANY's tree does, parenthesized or not
    assert_eq!(*body(&m, "Grouped"), nested);
    let pair = Ast::SetEnum(vec![num(1), num(2)]);
    assert_eq!(
        *body(&m, "Q"),
        Ast::Quant(
            true,
            vec![
                bound("a", pair.clone()),
                shared("b", pair),
                Bound {
                    names: vec!["c".into(), "d".into()],
                    tuple: true,
                    set: Ast::SetEnum(vec![Ast::Tuple(vec![num(1), num(2)])]),
                    shares_set: false,
                },
            ],
            Box::new(bin("=", id("a"), id("c"))),
        )
    );
    assert_eq!(
        *body(&m, "U"),
        Ast::Quant(
            false,
            vec![bound("z", id(UNBOUNDED))],
            Box::new(bin("=", id("z"), id("x")))
        )
    );
    assert_eq!(
        *body(&m, "Ch"),
        Ast::Choose(
            Box::new(bound("v", id(UNBOUNDED))),
            Box::new(bin("=", id("v"), num(1)))
        )
    );
    let pairs = Ast::SetEnum(vec![Ast::Tuple(vec![num(1), num(2)])]);
    let vw = Bound {
        names: vec!["v".into(), "w".into()],
        tuple: true,
        set: pairs.clone(),
        shares_set: false,
    };
    assert_eq!(
        *body(&m, "ChIn"),
        Ast::Choose(Box::new(vw), Box::new(bin("=", id("v"), id("w"))))
    );
    let ab = Bound {
        names: vec!["a".into(), "b".into()],
        tuple: true,
        set: pairs,
        shares_set: false,
    };
    assert_eq!(
        *body(&m, "Filter"),
        Ast::SetFilter(Box::new(ab), Box::new(bin("<", id("a"), id("b"))))
    );
    let one = Ast::SetEnum(vec![num(1)]);
    let sum = bin("+", id("a"), id("b"));
    assert_eq!(
        *body(&m, "Map"),
        Ast::SetMap(
            Box::new(sum.clone()),
            vec![bound("a", one.clone()), shared("b", one.clone())]
        )
    );
    assert_eq!(
        *body(&m, "Fn"),
        Ast::FuncCons(
            vec![bound("a", one.clone()), shared("b", one)],
            Box::new(sum)
        )
    );
    let s = |n| Ast::SetEnum(vec![num(n)]);
    assert_eq!(*body(&m, "Prod"), Ast::Product(vec![s(1), s(2), s(3)]));
    // unlike tla-mc, a parenthesized product stays a pair, as TLA+ means it
    assert_eq!(
        *body(&m, "Nested"),
        Ast::Product(vec![Ast::Product(vec![s(1), s(2)]), s(3)])
    );
    assert_eq!(
        *body(&m, "TQ"),
        Ast::Temporal(
            "\\EE",
            vec![Ast::Lambda(
                vec!["t".into()],
                Box::new(bin("=", id("t"), id("x")))
            )],
            warpspec_syntax::lower::Site::fresh()
        )
    );
}

#[test]
fn actions_temporal_forms_and_records() {
    let m = lower_src(
        r#"---- MODULE Test ----
VARIABLES x, r
vars == <<x, r>>
A == x' = x + 1 /\ UNCHANGED r
Sq == [A]_vars
Ang == <<A>>_x
Fair == WF_vars(A) /\ SF_<<x>>(A)
Live == []<>(x = 1) /\ (x = 0 ~> x = 1) /\ ENABLED A
Rec == [r EXCEPT !.f[1] = @ + 1, ![2].g = 0]
Lit == [f |-> 1, g |-> "é"] /\ r \in [f : {1}] /\ r \in [{1} -> {2}] /\ r.f = 1
Set == SUBSET {1} /\ UNION {{1}} /\ DOMAIN r
If == IF x = 0 THEN 1 ELSE CASE x = 1 -> 2 [] OTHER -> 3
Nums == \b101 + \o17 + \h1F + 1.5
Lab == lab :: x = 1
===="#,
    );
    assert_eq!(
        *body(&m, "A"),
        and_chain(vec![
            bin(
                "=",
                Ast::Prime(Box::new(id("x"))),
                bin("+", id("x"), num(1))
            ),
            Ast::Unchanged(Box::new(id("r"))),
        ])
    );
    assert_eq!(
        *body(&m, "Sq"),
        Ast::BoxAction(Box::new(id("A")), Box::new(id("vars")))
    );
    assert_eq!(
        *body(&m, "Ang"),
        Ast::Temporal(
            "<<>>_",
            vec![id("A"), id("x")],
            warpspec_syntax::lower::Site::fresh()
        )
    );
    assert_eq!(
        *body(&m, "Fair"),
        and_chain(vec![
            Ast::Temporal(
                "WF",
                vec![id("vars"), id("A")],
                warpspec_syntax::lower::Site::fresh()
            ),
            Ast::Temporal(
                "SF",
                vec![Ast::Tuple(vec![id("x")]), id("A")],
                warpspec_syntax::lower::Site::fresh()
            ),
        ])
    );
    let x_is = |n| bin("=", id("x"), num(n));
    assert_eq!(
        *body(&m, "Live"),
        and_chain(vec![
            Ast::Temporal(
                "[]",
                vec![Ast::Temporal(
                    "<>",
                    vec![x_is(1)],
                    warpspec_syntax::lower::Site::fresh()
                )],
                warpspec_syntax::lower::Site::fresh()
            ),
            Ast::Temporal(
                "~>",
                vec![x_is(0), x_is(1)],
                warpspec_syntax::lower::Site::fresh()
            ),
            Ast::Temporal(
                "ENABLED",
                vec![id("A")],
                warpspec_syntax::lower::Site::fresh()
            ),
        ])
    );
    assert_eq!(
        *body(&m, "Rec"),
        Ast::Except(
            Box::new(id("r")),
            vec![
                (
                    vec![PathEl::Field("f".into()), PathEl::Idx(vec![num(1)])],
                    bin("+", Ast::At, num(1))
                ),
                (
                    vec![PathEl::Idx(vec![num(2)]), PathEl::Field("g".into())],
                    num(0)
                ),
            ]
        )
    );
    let lit = and_items(body(&m, "Lit"));
    // a string keeps its Unicode characters
    assert_eq!(
        *lit[0],
        Ast::Record(vec![
            ("f".into(), num(1)),
            ("g".into(), Ast::Str("é".into()))
        ])
    );
    assert_eq!(
        *lit[1],
        bin(
            "\\in",
            id("r"),
            Ast::RecordSet(vec![("f".into(), Ast::SetEnum(vec![num(1)]))])
        )
    );
    assert!(matches!(&lit[2], Ast::Bin("\\in", _, f) if matches!(**f, Ast::FuncSet(..))));
    assert_eq!(
        *lit[3],
        bin("=", Ast::Field(Box::new(id("r")), "f".into()), num(1))
    );
    let set = and_items(body(&m, "Set"));
    let kinds: Vec<&str> = set
        .iter()
        .map(|x| match x {
            Ast::Prefix(k, _) => *k,
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(kinds, ["SUBSET", "UNION", "DOMAIN"]);
    assert_eq!(
        *body(&m, "If"),
        Ast::If(
            Box::new(x_is(0)),
            Box::new(num(1)),
            Box::new(Ast::Case(vec![(x_is(1), num(2))], Some(Box::new(num(3)))))
        )
    );
    let decimal = apply(DECIMAL, vec![Ast::Str("1.5".into())]);
    // SANY's `+` is left-associative
    assert_eq!(
        *body(&m, "Nums"),
        bin("+", bin("+", bin("+", num(5), num(15)), num(31)), decimal)
    );
    assert_eq!(*body(&m, "Lab"), Ast::Label(Box::new(x_is(1))));
}

#[test]
fn names_arguments_and_operator_arguments() {
    let m = lower_src(
        r#"---- MODULE Test ----
F(op(_, _), a) == op(a, a)
G(f) == f[1, 2]
Apply == F(+, 1) /\ F(LAMBDA p, q : p * q, 2) /\ F(\cup, {1})
Qualified == I!Op /\ I!J!Op(1) /\ P(1)!Op(2) /\ D!2 /\ T!:
===="#,
    );
    let f = def(&m, "F");
    assert_eq!(f.params, ["op", "a"]);
    assert_eq!(f.op_arity, [2, 0]);
    assert_eq!(f.body, apply("op", vec![id("a"), id("a")]));
    assert_eq!(
        *body(&m, "G"),
        Ast::App(Box::new(id("f")), vec![num(1), num(2)])
    );
    let lam = |op: &'static str| {
        Ast::Lambda(
            vec!["$l".into(), "$r".into()],
            Box::new(bin(op, id("$l"), id("$r"))),
        )
    };
    assert_eq!(
        *body(&m, "Apply"),
        and_chain(vec![
            apply("F", vec![lam("+"), num(1)]),
            apply(
                "F",
                vec![
                    Ast::Lambda(
                        vec!["p".into(), "q".into()],
                        Box::new(bin("*", id("p"), id("q")))
                    ),
                    num(2)
                ]
            ),
            apply("F", vec![lam("\\cup"), Ast::SetEnum(vec![num(1)])]),
        ])
    );
    assert_eq!(
        *body(&m, "Qualified"),
        and_chain(vec![
            id("I!Op"),
            apply("I!J!Op", vec![num(1)]),
            apply("P!Op", vec![num(1), num(2)]),
            id("D!2"),
            id("T!:"),
        ])
    );
}

/// A selector is an application of the selection's definition, defined after the
/// definition it selects from: its parameters are the definition's, then the bound names
/// `!@` or `!(args)` instantiates and each label's, and its body is the selected
/// subexpression, through parentheses and labels
#[test]
fn selectors_define_their_selections() {
    let m = lower_src(
        r#"---- MODULE Sel ----
VARIABLE x
Q == \A k \in 0..4 : k + x >= 2
Lbl == /\ x >= 0
       /\ \A y \in 0..2 : mid(y) :: y + x >= y
Ar == (x + 3) * 2
Step(d) == x' = x + d
Use(F(_), v) == F(v)
A == Q!(2)
B == Use(Q!@, 3)
C == Lbl!mid(7)
D == Ar!<<!>> + Ar!:
E == Step(1)!>>!<<
===="#,
    );
    assert_eq!(
        names(&m),
        [
            "Q",
            "Q!@",
            "Lbl",
            "Lbl!mid",
            "Ar",
            "Ar!<<!>>",
            "Ar!:",
            "Step",
            "Step!>>!<<",
            "Use",
            "A",
            "B",
            "C",
            "D",
            "E"
        ]
    );
    let sel = |n: &str, params: &[&str], body: Ast| {
        let d = def(&m, n);
        assert_eq!(d.params, params, "{n}");
        assert_eq!(d.op_arity, vec![0; params.len()], "{n}");
        assert_eq!(d.body, body, "{n}");
    };
    sel("Q!@", &["k"], bin(">=", bin("+", id("k"), id("x")), num(2)));
    sel(
        "Lbl!mid",
        &["y"],
        bin(">=", bin("+", id("y"), id("x")), id("y")),
    );
    sel("Ar!<<!>>", &[], num(3));
    sel("Ar!:", &[], bin("*", bin("+", id("x"), num(3)), num(2)));
    sel("Step!>>!<<", &["d"], id("x"));
    assert_eq!(*body(&m, "A"), apply("Q!@", vec![num(2)]));
    // as an operator argument the selection is passed by name, as a LAMBDA would be
    assert_eq!(*body(&m, "B"), apply("Use", vec![id("Q!@"), num(3)]));
    assert_eq!(*body(&m, "C"), apply("Lbl!mid", vec![num(7)]));
    assert_eq!(*body(&m, "D"), bin("+", id("Ar!<<!>>"), id("Ar!:")));
    assert_eq!(*body(&m, "E"), apply("Step!>>!<<", vec![num(1)]));
}

/// A selection inside a LET keeps the LET's definitions around it, a selection ending at a
/// LET definition applies it to its parameters, and a LET definition's own selections are
/// LET definitions after it
#[test]
fn selections_in_and_of_let_definitions() {
    let m = lower_src(
        r#"---- MODULE SelLet ----
VARIABLE x
L == LET t == x * 2
         G(b) == b + t
     IN  lab :: t + G(1)
C == CASE x = 0 -> 10 [] OTHER -> 30
Use == L!:!G(5) + L!lab + C!2!2
Inner == LET H == /\ x > 0
                  /\ x < 9
         IN  H!2
===="#,
    );
    let lets = || {
        vec![
            plain("t", bin("*", id("x"), num(2))),
            Arc::new(Def {
                name: "G".to_owned(),
                params: vec!["b".to_owned()],
                op_arity: vec![0],
                body: bin("+", id("b"), id("t")),
                in_recursive: false,
                origin: None,
                instance: Default::default(),
            }),
        ]
    };
    let g = def(&m, "L!:!G");
    assert_eq!(g.params, ["b"]);
    assert_eq!(
        g.body,
        Ast::Let(lets(), Box::new(apply("G", vec![id("b")])))
    );
    let lab = def(&m, "L!lab");
    assert!(lab.params.is_empty());
    assert_eq!(
        lab.body,
        Ast::Let(
            lets(),
            Box::new(bin("+", id("t"), apply("G", vec![num(1)])))
        )
    );
    assert_eq!(*body(&m, "C!2!2"), num(30));
    assert_eq!(
        *body(&m, "Use"),
        bin(
            "+",
            bin("+", apply("L!:!G", vec![num(5)]), id("L!lab")),
            id("C!2!2")
        )
    );
    assert_eq!(
        *body(&m, "Inner"),
        Ast::Let(
            vec![
                plain(
                    "H",
                    Ast::And(vec![bin(">", id("x"), num(0)), bin("<", id("x"), num(9))])
                ),
                plain("H!2", bin("<", id("x"), num(9))),
            ],
            Box::new(id("H!2"))
        )
    );
}

/// `I!P(3)!lab` reads the selection the instantiated module defines, for the selectors of
/// the modules lowered together, which the INSTANCE renames and substitutes as any other
#[test]
fn selections_through_an_instance_are_substituted() {
    let outer = warpspec_syntax::parse(
        "Outer",
        r#"---- MODULE Outer ----
VARIABLE c
I == INSTANCE Inner WITH y <- c + 1
Use == I!P(3)!lab
===="#,
    )
    .unwrap();
    let inner = warpspec_syntax::parse(
        "Inner",
        r#"---- MODULE Inner ----
VARIABLE y
P(a) == /\ a > 0
        /\ lab :: y + a > 2
===="#,
    )
    .unwrap();
    let selections = lower::Selections::of(&outer).unwrap();
    let lowered_outer = lower::lower_selecting(&outer, &selections).unwrap();
    assert_eq!(*body(&lowered_outer, "Use"), apply("I!P!lab", vec![num(3)]));
    // lowered alone, the instantiated module defines no selection
    assert_eq!(names(&lower::lower(&inner).unwrap()), ["P"]);
    let lowered_inner = lower::lower_selecting(&inner, &selections).unwrap();
    assert_eq!(names(&lowered_inner), ["P", "P!lab"]);
    let x = lower::expand(
        &lowered_outer.instances[0],
        std::slice::from_ref(&lowered_inner),
    )
    .unwrap();
    assert_eq!(names_of(&x), ["I!__sub_y", "I!P", "I!P!lab"]);
    assert_eq!(x.defs[2].params, ["a"]);
    assert_eq!(
        x.defs[2].body,
        bin(">", bin("+", id("I!__sub_y"), id("a")), num(2))
    );
}

/// `a + b` and `-a` are TLA+'s and the standard modules' operators; applying a symbol the
/// module binds (a definition or constant, here or in an enclosing module, an operator
/// parameter or a LET definition) calls it
#[test]
fn bound_operator_symbols_are_calls() {
    let m = lower_src(
        r#"---- MODULE Binds ----
CONSTANT _ ** _
a (+) b == a ** b
Std == 1 + -2
Own == 1 (+) 2
Param(-. _, _ \leq _) == -(1 \leq 2)
Let == LET a \prec b == a < b IN 1 \prec 2 /\ 1 < 2
Arg == Param(LAMBDA a : a, **)
---- MODULE Inner ----
In == 1 (+) -1
====
===="#,
    );
    let neg = |x: Ast| Ast::Neg(Box::new(x));
    assert_eq!(*body(&m, "Std"), bin("+", num(1), neg(num(2))));
    assert_eq!(*body(&m, "Own"), apply("\\oplus", vec![num(1), num(2)]));
    assert_eq!(*body(&m, "\\oplus"), apply("**", vec![id("a"), id("b")]));
    // a parameter takes the symbol's one spelling, as its applications do
    let p = def(&m, "Param");
    assert_eq!(p.params, ["-.", "<="]);
    assert_eq!(p.body, apply("-.", vec![apply("<=", vec![num(1), num(2)])]));
    let Ast::Let(defs, inner) = body(&m, "Let") else {
        panic!("a LET");
    };
    assert_eq!(defs[0].body, bin("<", id("a"), id("b")));
    assert_eq!(
        **inner,
        Ast::And(vec![
            apply("\\prec", vec![num(1), num(2)]),
            bin("<", num(1), num(2))
        ])
    );
    // a symbol passed as an argument is a LAMBDA, which calls it too
    assert_eq!(
        *body(&m, "Arg"),
        apply(
            "Param",
            vec![
                Ast::Lambda(vec!["a".into()], Box::new(id("a"))),
                Ast::Lambda(
                    vec!["$l".into(), "$r".into()],
                    Box::new(apply("**", vec![id("$l"), id("$r")]))
                ),
            ]
        )
    );
    assert_eq!(
        *body(&m.inner[0], "In"),
        apply("\\oplus", vec![num(1), neg(num(1))])
    );
}

#[test]
fn function_definitions_become_app_operators() {
    let m = lower_src(
        r#"---- MODULE Test ----
EXTENDS Naturals
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
sq[n \in Nat] == n * n
pair[a, b \in Nat] == a + b
===="#,
    );
    assert_eq!(
        names(&m),
        ["fact!app", "fact", "sq!app", "sq", "pair!app", "pair"]
    );
    let nat = id("Nat");
    let arg = id("$arg");
    // the recursive call goes through `fact!app`, and the function is built from it
    assert_eq!(
        *body(&m, "fact"),
        Ast::FuncCons(
            vec![bound("n", nat.clone())],
            Box::new(apply("fact!app", vec![id("n")]))
        )
    );
    let app = def(&m, "fact!app");
    assert_eq!(app.params, ["$arg"]);
    assert_eq!(app.op_arity, [0]);
    assert_eq!(
        app.body,
        Ast::Case(
            vec![(
                Ast::And(vec![bin("\\in", arg.clone(), nat.clone())]),
                Ast::Let(
                    vec![plain("n", arg.clone())],
                    Box::new(Ast::If(
                        Box::new(bin("=", id("n"), num(0))),
                        Box::new(num(1)),
                        Box::new(bin(
                            "*",
                            id("n"),
                            apply("fact!app", vec![bin("-", id("n"), num(1))])
                        )),
                    ))
                )
            )],
            None
        )
    );
    // a function that does not mention itself still gets the operator, with its body as is
    let Ast::Case(arms, None) = body(&m, "sq!app") else {
        panic!()
    };
    assert_eq!(
        arms[0].1,
        Ast::Let(
            vec![plain("n", arg.clone())],
            Box::new(bin("*", id("n"), id("n")))
        )
    );
    // two bounds check exact Cartesian product membership and take the argument apart as a pair
    assert_eq!(
        *body(&m, "pair"),
        Ast::FuncCons(
            vec![bound("a", nat.clone()), shared("b", nat.clone())],
            Box::new(apply("pair!app", vec![Ast::Tuple(vec![id("a"), id("b")])]))
        )
    );
    let Ast::Case(arms, None) = body(&m, "pair!app") else {
        panic!()
    };
    assert_eq!(
        arms[0].0,
        bin("\\in", arg, Ast::Product(vec![nat.clone(), nat]))
    );
}

#[test]
fn module_structure() {
    let m = lower_src(
        r#"---- MODULE Test ----
EXTENDS Naturals, Sequences
CONSTANTS N, F(_, _), _ ** _
VARIABLE x
RECURSIVE R(_)
R(n) == IF n = 0 THEN 0 ELSE R(n - 1)
LOCAL Hidden == 1
a \prec b == a < b
ASSUME N > 0
ASSUME Pos == N >= 1
I == INSTANCE Inner WITH v <- x
LOCAL INSTANCE Other
P(k) == INSTANCE Inner WITH v <- k
THEOREM Thm == N > 0
PROOF OBVIOUS
THEOREM ASSUME NEW c PROVE c = c
Uses == LET J == INSTANCE Inner IN J!Op
---- MODULE Nested ----
Z == 0
====
===="#,
    );
    assert_eq!(m.name, "Test");
    assert_eq!(m.extends, ["Naturals", "Sequences"]);
    assert_eq!(m.constants, ["N", "F", "**"]);
    assert_eq!(m.variables, ["x"]);
    assert_eq!(names(&m), ["R", "Hidden", "\\prec", "Pos", "Thm!:", "Uses"]);
    assert_eq!(def(&m, "\\prec").params, ["a", "b"]);
    assert_eq!(def(&m, "\\prec").op_arity, [0, 0]);
    assert_eq!(*body(&m, "Thm!:"), bin(">", id("N"), num(0)));
    let pos = bin(">=", id("N"), num(1));
    assert_eq!(*body(&m, "Pos"), pos);
    let assumed: Vec<&Ast> = m.assumes.iter().map(|a| &a.expr).collect();
    assert_eq!(assumed, [&bin(">", id("N"), num(0)), &pos]);
    let inst =
        |name: &str, params: &[&str], module: &str, subs: Vec<(&str, Ast)>, local| Instance {
            name: name.to_owned(),
            params: params.iter().map(|p| ((*p).to_owned(), 0)).collect(),
            module: module.to_owned(),
            subs: subs.into_iter().map(|(x, e)| (x.to_owned(), e)).collect(),
            local,
        };
    assert_eq!(
        *body(&m, "Uses"),
        Ast::LetInstance(
            Box::new(inst("J", &[], "Inner", vec![], false)),
            Box::new(id("J!Op"))
        )
    );
    // only module-level instances live in `m.instances`; LET instances stay in scope as Ast::LetInstance
    assert_eq!(m.instance_offsets, [4, 4, 4]);
    assert_eq!(
        m.instances,
        [
            inst("I", &[], "Inner", vec![("v", id("x"))], false),
            inst("", &[], "Other", vec![], true),
            inst("P", &["k"], "Inner", vec![("v", id("k"))], false),
        ]
    );
    let sym = |name: &str, local, var| Decl::Sym {
        name: name.to_owned(),
        local,
        var,
    };
    let instance = |name: &str, module: &str, local| Decl::Instance {
        name: name.to_owned(),
        module: module.to_owned(),
        local,
    };
    assert_eq!(
        m.decls,
        [
            sym("N", false, false),
            sym("F", false, false),
            sym("**", false, false),
            sym("x", false, true),
            sym("R", false, false),
            sym("R", false, false),
            sym("Hidden", true, false),
            sym("\\prec", false, false),
            sym("Pos", false, false),
            instance("I", "Inner", false),
            instance("", "Other", true),
            instance("P", "Inner", false),
            sym("Uses", false, false),
        ]
    );
    assert_eq!(m.inner.len(), 1);
    assert_eq!(m.inner[0].name, "Nested");
    assert_eq!(names(&m.inner[0]), ["Z"]);
}

#[test]
fn lowering_errors() {
    let err = parse_module(
        "Test",
        "---- MODULE Test ----\nBig == 99999999999999999999\n====",
    )
    .unwrap_err();
    assert_eq!(err.phase, Phase::Lower);
    assert_eq!(err.module, "Test");
    assert_eq!(
        err.message,
        "the number 99999999999999999999 does not fit in 64 bits"
    );
    assert_eq!(err.range.map(|r| (r.begin_line, r.begin_col)), Some((2, 8)));
    // LET instances with WITH, or two LET instances with the same name for different modules,
    // stay in their own LET scopes as Ast::LetInstance
    let m = lower_src(
        "---- MODULE Test ----\nVARIABLE x\nU == LET J == INSTANCE M WITH v <- x IN J!Op\n====",
    );
    assert!(
        matches!(body(&m, "U"), Ast::LetInstance(inst, _) if inst.name == "J" && inst.subs.len() == 1)
    );
    let m = lower_src(
        "---- MODULE Test ----\nA1 == LET I == INSTANCE A IN I!F\nB1 == LET I == INSTANCE B IN I!F\n====",
    );
    assert!(matches!(body(&m, "A1"), Ast::LetInstance(inst, _) if inst.module == "A"));
    assert!(matches!(body(&m, "B1"), Ast::LetInstance(inst, _) if inst.module == "B"));
    assert_eq!(m.instantiated_modules(), ["A", "B"]);
    // a syntax error is the parser's
    let err = parse_module("Test", "---- MODULE Test ----\nX == \n====").unwrap_err();
    assert_eq!(err.phase, Phase::Parse);
}

#[test]
fn walkers_visit_children_in_order() {
    let m = lower_src(
        r#"---- MODULE Test ----
E == {a + b : a \in S, b \in T}
L == LET f(y) == y + 1 IN f(2)
X == [r EXCEPT ![k] = @ + v]
===="#,
    );
    let leaves = |a: &Ast| -> Vec<String> {
        fn walk(a: &Ast, out: &mut Vec<String>) {
            match a {
                Ast::Ident(n) => out.push(n.to_string()),
                Ast::Num(n) => out.push(n.to_string()),
                Ast::At => out.push("@".into()),
                _ => children(a).into_iter().for_each(|c| walk(c, out)),
            }
        }
        let mut out = Vec::new();
        walk(a, &mut out);
        out
    };
    // a binder's sets come before its body
    assert_eq!(leaves(body(&m, "E")), ["S", "T", "a", "b"]);
    assert_eq!(leaves(body(&m, "L")), ["y", "1", "2"]);
    assert_eq!(leaves(body(&m, "X")), ["r", "k", "@", "v"]);
    // map_children rebuilds the node around the mapped children, keeping bound names
    let renamed = map_children(body(&m, "E"), &mut |c| match c {
        Ast::Ident(n) if n == "S" => id("S2"),
        other => other.clone(),
    });
    let Ast::SetMap(e, bounds) = &renamed else {
        panic!()
    };
    assert_eq!(**e, bin("+", id("a"), id("b")));
    assert_eq!(bounds[0], bound("a", id("S2")));
    assert_eq!(bounds[1], bound("b", id("T")));
    // the order map_children visits children in, as tla-mc's does: a set map's body first
    let mut seen = Vec::new();
    map_children(body(&m, "E"), &mut |c| {
        seen.push(format!("{c:?}"));
        c.clone()
    });
    assert_eq!(
        seen,
        [
            format!("{:?}", bin("+", id("a"), id("b"))),
            format!("{:?}", id("S")),
            format!("{:?}", id("T")),
        ]
    );
}

#[test]
fn instance_expansion_renames_into_the_instance() {
    let inner = lower_src(
        r#"---- MODULE Inner ----
CONSTANT Max
VARIABLE ctr
Init == ctr = 0
Next == ctr < Max /\ ctr' = ctr + 1 /\ \E ctr2 \in {1} : Help(ctr2)
Help(Max2) == Max2 = Max
ASSUME Max > 0
===="#,
    );
    let outer = lower_src(
        r#"---- MODULE Outer ----
VARIABLE c
C == INSTANCE Inner WITH ctr <- c, Max <- 2
===="#,
    );
    let inst = &outer.instances[0];
    let x = lower::expand(inst, std::slice::from_ref(&inner)).unwrap();
    let got: Vec<&str> = x.defs.iter().map(|d| d.name.as_str()).collect();
    assert_eq!(
        got,
        ["C!__sub_ctr", "C!__sub_Max", "C!Init", "C!Next", "C!Help"]
    );
    assert_eq!(x.defs[0].body, id("c"));
    assert_eq!(x.defs[1].body, num(2));
    assert_eq!(x.defs[2].body, bin("=", id("C!__sub_ctr"), num(0)));
    assert_eq!(
        x.defs[3].body,
        and_chain(vec![
            bin("<", id("C!__sub_ctr"), id("C!__sub_Max")),
            bin(
                "=",
                Ast::Prime(Box::new(id("C!__sub_ctr"))),
                bin("+", id("C!__sub_ctr"), num(1))
            ),
            Ast::Quant(
                false,
                vec![bound("ctr2", Ast::SetEnum(vec![num(1)]))],
                Box::new(apply("C!Help", vec![id("ctr2")]))
            ),
        ])
    );
    // a parameter shadows what the instance renames
    assert_eq!(x.defs[4].body, bin("=", id("Max2"), id("C!__sub_Max")));
    assert_eq!(x.assumes, [bin(">", id("C!__sub_Max"), num(0))]);
    let origins = x.defs.iter().filter_map(|d| {
        let from = d.origin.as_ref()?;
        Some((d.name.as_str(), from.module.as_str(), from.name.as_str()))
    });
    assert_eq!(
        origins.take(1).collect::<Vec<_>>(),
        [("C!Init", "Inner", "Init")]
    );
    // a bare INSTANCE adds no prefix and names its substitutions after the module
    let bare = Instance {
        name: String::new(),
        params: vec![],
        module: "Inner".into(),
        subs: vec![("ctr".into(), id("c"))],
        local: false,
    };
    let x = lower::expand(&bare, std::slice::from_ref(&inner)).unwrap();
    assert_eq!(x.defs[0].name, "Inner!__sub_ctr");
    assert_eq!(x.defs[1].name, "Init");
    assert_eq!(x.defs[1].body, bin("=", id("Inner!__sub_ctr"), num(0)));
    // substituting a name the module does not declare is an error
    let wrong = Instance {
        subs: vec![("nope".into(), num(1))],
        ..bare
    };
    assert_eq!(
        lower::expand(&wrong, std::slice::from_ref(&inner)).unwrap_err(),
        "INSTANCE Inner: nope is not a constant or variable of Inner"
    );
    // an operator constant substituted by an operator's name or a LAMBDA becomes the operator
    // `I!__sub_F`, which M's applications call
    let ops = lower_src(
        r#"---- MODULE Ops ----
CONSTANT F(_)
Read == F(1)
Shadow(F) == F
===="#,
    );
    let with = |e: Ast| Instance {
        name: "I".into(),
        params: vec![],
        module: "Ops".into(),
        subs: vec![("F".into(), e)],
        local: false,
    };
    let x = lower::expand(&with(id("G")), std::slice::from_ref(&ops)).unwrap();
    assert_eq!(x.defs[0].name, "I!__sub_F");
    assert_eq!(x.defs[0].params, ["F!1"]);
    assert_eq!(x.defs[0].body, apply("G", vec![id("F!1")]));
    assert_eq!(x.defs[1].body, apply("I!__sub_F", vec![num(1)]));
    // a parameter named F shadows the constant
    assert_eq!(x.defs[2].body, id("F"));
    let lambda = Ast::Lambda(vec!["v".into()], Box::new(bin("+", id("v"), num(1))));
    let x = lower::expand(&with(lambda), std::slice::from_ref(&ops)).unwrap();
    assert_eq!(x.defs[0].params, ["v"]);
    assert_eq!(x.defs[0].body, bin("+", id("v"), num(1)));
    assert_eq!(x.defs[1].body, apply("I!__sub_F", vec![num(1)]));
    // any other expression has no arguments to take
    assert_eq!(
        lower::expand(&with(num(3)), std::slice::from_ref(&ops)).unwrap_err(),
        "INSTANCE Ops: WITH substitutes F, which Read uses as an operator"
    );
    assert_eq!(ops.constant_arity.get("F"), Some(&1));
    // F <- F keeps naming the instantiating module's F without emitting a 0-ary helper
    let x = lower::expand(&with(id("F")), std::slice::from_ref(&ops)).unwrap();
    assert_eq!(x.defs[0].name, "I!Read");
    assert_eq!(x.defs[0].body, apply("F", vec![num(1)]));
    // an infix, prefix or postfix operator constant substituted by an operator becomes
    // `I!__sub_op` too, which the applications of its symbol call
    let symbols = lower_src(
        r#"---- MODULE Symbols ----
CONSTANT _ ++ _, -. _, _ ^#
Read == 1 ++ 2
Minus == -3
Post == 4^#
===="#,
    );
    assert_eq!(symbols.constant_arity.get("++"), Some(&2));
    assert_eq!(symbols.constant_arity.get("-."), Some(&1));
    assert_eq!(symbols.constant_arity.get("^#"), Some(&1));
    let sub = |module: &str, x: &str| Instance {
        name: "I".into(),
        params: vec![],
        module: module.into(),
        subs: vec![(x.into(), id("G"))],
        local: false,
    };
    let x = lower::expand(&sub("Symbols", "++"), std::slice::from_ref(&symbols)).unwrap();
    assert_eq!(x.defs[0].name, "I!__sub_++");
    assert_eq!(x.defs[0].params, ["++!1", "++!2"]);
    assert_eq!(x.defs[0].body, apply("G", vec![id("++!1"), id("++!2")]));
    assert_eq!(x.defs[1].body, apply("I!__sub_++", vec![num(1), num(2)]));
    // `WITH -. <- LAMBDA` and `WITH ^# <- *`, whose symbol lowers to a LAMBDA
    let symbol_subs = Instance {
        subs: vec![
            (
                "-.".into(),
                Ast::Lambda(vec!["a".into()], Box::new(bin("-", num(50), id("a")))),
            ),
            (
                "^#".into(),
                Ast::Lambda(
                    vec!["$l".into(), "$r".into()],
                    Box::new(bin("*", id("$l"), id("$r"))),
                ),
            ),
        ],
        ..sub("Symbols", "++")
    };
    // `^#` takes one argument, so a two-argument LAMBDA is no substitute for it
    assert_eq!(
        lower::expand(&symbol_subs, std::slice::from_ref(&symbols)).unwrap_err(),
        "INSTANCE Symbols: WITH substitutes ^#, which Post uses as an operator"
    );
    let symbol_subs = Instance {
        subs: symbol_subs.subs[..1].to_vec(),
        ..symbol_subs
    };
    let x = lower::expand(&symbol_subs, std::slice::from_ref(&symbols)).unwrap();
    assert_eq!(x.defs[0].name, "I!__sub_-.");
    assert_eq!(x.defs[0].params, ["a"]);
    assert_eq!(x.defs[2].name, "I!Minus");
    assert_eq!(x.defs[2].body, apply("I!__sub_-.", vec![num(3)]));
    // a substitute that is no operator cannot be applied
    let by_number = Instance {
        subs: vec![("++".into(), num(3))],
        ..sub("Symbols", "++")
    };
    assert_eq!(
        lower::expand(&by_number, std::slice::from_ref(&symbols)).unwrap_err(),
        "INSTANCE Symbols: WITH substitutes ++, which Read uses as an operator"
    );
    let passed = lower_src(
        r#"---- MODULE Passed ----
CONSTANT F(_)
Run(Op(_)) == Op(1)
Read == Run(F)
===="#,
    );
    // one passed to another operator passes `I!__sub_F`
    let x = lower::expand(&sub("Passed", "F"), std::slice::from_ref(&passed)).unwrap();
    assert_eq!(x.defs[2].name, "I!Read");
    assert_eq!(x.defs[2].body, apply("I!Run", vec![id("I!__sub_F")]));
    // a named instance's infix operator is called by its `I!` name, which no symbol names
    let defines = lower_src(
        r#"---- MODULE Defines ----
a (+) b == a + b + 1
Read == 1 (+) 2
===="#,
    );
    let named = Instance {
        name: "I".into(),
        params: vec![],
        module: "Defines".into(),
        subs: vec![],
        local: false,
    };
    let x = lower::expand(&named, std::slice::from_ref(&defines)).unwrap();
    assert_eq!(x.defs[0].name, "I!\\oplus");
    assert_eq!(x.defs[1].body, apply("I!\\oplus", vec![num(1), num(2)]));
    // a bare one keeps the symbol's name, which names the same definition
    let bare = Instance {
        name: String::new(),
        ..named.clone()
    };
    let x = lower::expand(&bare, std::slice::from_ref(&defines)).unwrap();
    assert_eq!(x.defs[1].body, apply("\\oplus", vec![num(1), num(2)]));
    // so do a prefix `-.` and a postfix operator M defines: `-a` and `a^+` call `I!-.` and
    // `I!^+`, and only where M defines them
    let prefix = lower_src(
        r#"---- MODULE Prefix ----
-. a == 10 - a
a ^+ == a * 2
Read == -1 + 2^+
===="#,
    );
    let no_prefix = lower_src("---- MODULE NoPrefix ----\nRead == -1\n====");
    let x = lower::expand(
        &Instance {
            module: "Prefix".into(),
            ..named.clone()
        },
        std::slice::from_ref(&prefix),
    )
    .unwrap();
    assert_eq!(names_of(&x), ["I!-.", "I!^+", "I!Read"]);
    assert_eq!(
        x.defs[2].body,
        bin(
            "+",
            apply("I!-.", vec![num(1)]),
            apply("I!^+", vec![num(2)])
        )
    );
    let x = lower::expand(
        &Instance {
            module: "NoPrefix".into(),
            ..named.clone()
        },
        std::slice::from_ref(&no_prefix),
    )
    .unwrap();
    assert_eq!(x.defs[0].body, Ast::Neg(Box::new(num(1))));
    let x = lower::expand(
        &Instance {
            module: "Prefix".into(),
            ..bare
        },
        std::slice::from_ref(&prefix),
    )
    .unwrap();
    assert_eq!(
        x.defs[2].body,
        bin("+", apply("-.", vec![num(1)]), apply("^+", vec![num(2)]))
    );
    // a LET instance expands inside its LET scope so implicit substitutions capture names bound
    // around the LET, while alpha_rename_let_instance_shadows prevents caller locals from
    // shadowing external operators used by the instantiated module
    let consts = lower_src("---- MODULE M ----\nCONSTANT C\nD == C\n====");
    let outer = lower_src(
        "---- MODULE Test ----\nA == LET C == 1 I == INSTANCE M IN I!D\nB == LET J == INSTANCE M IN J!D\n====",
    );
    let Ast::Let(_, inner) = body(&outer, "A") else {
        panic!("expected Ast::Let");
    };
    let Ast::LetInstance(inst_a, _) = &**inner else {
        panic!("expected Ast::LetInstance");
    };
    let x = lower::expand(inst_a, std::slice::from_ref(&consts)).unwrap();
    assert_eq!(x.defs[0].body, id("C"));
    let Ast::LetInstance(inst_b, _) = body(&outer, "B") else {
        panic!("expected Ast::LetInstance");
    };
    let x = lower::expand(inst_b, std::slice::from_ref(&consts)).unwrap();
    assert_eq!(x.defs[0].body, id("C"));
}

#[test]
fn raw_synonym_operator_params_do_not_shadow_canonical_ops() {
    // SANY binds raw token spellings (not canonical names) for prefix/postfix parameters of
    // operator definitions and for all parameters of parameterized INSTANCE definitions, so
    // a synonym parameter like `_ ⁺` or `_ # _` cannot shadow `^+` or `/=` in the body
    let m = lower_src(
        "---- MODULE Test ----\n\
         a ^+ == 1\n\
         RawPost(_ ⁺) == 0 ^+\n\
         CanonPost(_ ^+) == 0 ^+\n\
         InfixSyn(_ (+) _) == 1 (+) 2\n\
         M(_ # _) == INSTANCE Target WITH P <- #\n\
         L == LET N(_ # _) == INSTANCE Target WITH P <- # IN N(1)!X\n\
         ====\n",
    );
    let raw_post = m.defs.iter().find(|d| d.name == "RawPost").unwrap();
    assert_eq!(raw_post.params, ["$syn:⁺"]);
    assert_eq!(raw_post.op_arity, [1]);
    assert_eq!(raw_post.body, Ast::Apply("^+".into(), vec![num(0)]));

    let canon_post = m.defs.iter().find(|d| d.name == "CanonPost").unwrap();
    assert_eq!(canon_post.params, ["^+"]);
    assert_eq!(canon_post.op_arity, [1]);

    let infix_syn = m.defs.iter().find(|d| d.name == "InfixSyn").unwrap();
    assert_eq!(infix_syn.params, ["\\oplus"]);
    assert_eq!(infix_syn.op_arity, [2]);

    let inst = m.instances.iter().find(|i| i.name == "M").unwrap();
    assert_eq!(inst.params, [("$syn:#".into(), 2)]);

    let Ast::LetInstance(let_inst, _) = body(&m, "L") else {
        panic!("expected Ast::LetInstance");
    };
    assert_eq!(let_inst.params, [("$syn:#".into(), 2)]);
}

/// The modules SANY accepts in `results/syntax/sany-parity.tsv`, the parity harness's last run
fn sany_accepted(root: &Path) -> Vec<PathBuf> {
    let tsv = root.join("results/syntax/sany-parity.tsv");
    let text = fs::read_to_string(&tsv)
        .unwrap_or_else(|err| panic!("cannot read {}: {err}", tsv.display()));
    text.lines()
        .skip(1)
        .filter_map(|line| {
            let mut cols = line.split('\t');
            let file = cols.next()?;
            (cols.next()? == "accept").then(|| root.join(file))
        })
        .collect()
}

/// Every module SANY accepts is accepted, and it and every module it loads lower, keeping
/// each top-level declaration, definition and inner module
#[test]
fn every_accepted_spec_lowers() {
    let root = repo();
    let library = Library::new(vec![
        root.join("third_party/CommunityModules/modules"),
        root.join("tools/tlapm-lib"),
    ]);
    let files = sany_accepted(&root);
    assert!(
        files.len() >= 700,
        "expected SANY's verdicts, found {} accepted modules",
        files.len()
    );
    let (mut sources, mut failures) = (0, Vec::new());
    for file in &files {
        let checked = check_file(file, &library);
        if !checked.accepted() {
            failures.push(format!(
                "{}: rejected: {:?}",
                file.display(),
                checked.errors()
            ));
            continue;
        }
        for source in checked.sources() {
            sources += 1;
            match lower::lower(&source.module) {
                Ok(m) => {
                    if let Err(missing) = keeps_units(&source.module, &m) {
                        failures.push(format!("{}: {} lost {missing}", file.display(), m.name));
                    }
                }
                Err(err) => failures.push(format!("{}: {err}", file.display())),
            }
        }
    }
    assert_eq!(failures, Vec::<String>::new());
    assert!(
        sources >= 3500,
        "expected the corpus, found {sources} files (is corpus/examples checked out?)"
    );
}

/// Whether `lowered` keeps every constant, variable, definition, named instance and inner
/// module of `parsed`, or the first one it lost
fn keeps_units(parsed: &warpspec_syntax::ast::Module, lowered: &Module) -> Result<(), String> {
    use warpspec_syntax::ast::Unit;
    let spelled = |n: &str| spelling(n).unwrap_or(n).to_owned();
    let (mut constants, mut variables, mut defs, mut inner) = (vec![], vec![], vec![], vec![]);
    for unit in &parsed.units {
        match unit {
            Unit::Constants { decls, .. } => {
                constants.extend(decls.iter().map(|d| spelled(&d.name.name)))
            }
            Unit::Variables { names, .. } => {
                variables.extend(names.iter().map(|n| n.name.to_string()))
            }
            Unit::Def(d) => defs.push(spelled(&d.name.name)),
            Unit::Module(m) => inner.push(&**m),
            _ => {}
        }
    }
    if lowered.constants != constants {
        return Err(format!(
            "constants {constants:?}, kept {:?}",
            lowered.constants
        ));
    }
    if lowered.variables != variables {
        return Err(format!(
            "variables {variables:?}, kept {:?}",
            lowered.variables
        ));
    }
    if let Some(d) = defs.iter().find(|d| {
        !lowered.defs.iter().any(|x| x.name == **d)
            && !lowered.instances.iter().any(|i| i.name == **d)
    }) {
        return Err(format!("the definition {d}"));
    }
    if lowered.inner.len() != inner.len() {
        return Err(format!(
            "{} inner modules, kept {}",
            inner.len(),
            lowered.inner.len()
        ));
    }
    for (parsed, lowered) in inner.into_iter().zip(&lowered.inner) {
        keeps_units(parsed, lowered).map_err(|e| format!("{} {e}", lowered.name))?;
    }
    Ok(())
}

#[test]
fn rename_renames_free_uses_and_refuses_a_capturing_binder() {
    let m = lower_src(
        r#"---- MODULE Test ----
EXTENDS Naturals
Sum(f) == f[1] + f[2]
Total(f) == Sum(f) + Sum(<<1, 2>>)
Bound == \A Sum \in {1} : Sum = 1
Taken == \E Sum2 \in {1} : Sum2 = 1
===="#,
    );
    let total = lower::rename(body(&m, "Total"), "Sum", "Sum2").expect("Total renames");
    assert_eq!(
        total,
        bin(
            "+",
            apply("Sum2", vec![id("f")]),
            apply("Sum2", vec![Ast::Tuple(vec![num(1), num(2)])])
        )
    );
    // a binder of the old name or of the new one would change what a use names
    assert!(lower::rename(body(&m, "Bound"), "Sum", "Sum2").is_err());
    assert!(lower::rename(body(&m, "Taken"), "Sum", "Sum2").is_err());
}

#[test]
fn alpha_rename_let_instance_shadows_protects_external_ops_and_preserves_implicit_capture() {
    let seq_m = lower_src(
        r#"---- MODULE SeqM ----
EXTENDS Sequences
CONSTANT N
F == Len(<<N, N>>)
===="#,
    );
    let cap_m = lower_src(
        r#"---- MODULE CapM ----
CONSTANT Len
Val == Len
===="#,
    );
    let caller = lower_src(
        r#"---- MODULE Caller ----
Op == LET Len(s) == 100
          I == INSTANCE SeqM WITH N <- 1
          J == INSTANCE CapM
      IN  I!F + Len(<<1>>) + J!Val
PInst == LET I(Len) == INSTANCE SeqM WITH N <- Len
         IN  I(2)!F
===="#,
    );
    let shadows = lower::free_external_names(&[seq_m]);
    assert!(shadows.contains("Len"));
    assert!(!shadows.contains("N"));
    let mut inst_declared = std::collections::HashMap::new();
    inst_declared.insert("CapM".to_string(), lower::declared_params(&[cap_m]));

    let renamed =
        lower::alpha_rename_let_instance_shadows(def(&caller, "Op"), &shadows, &inst_declared);
    let Ast::Let(defs, body) = &renamed.body else {
        panic!("expected outer LET: {:?}", renamed.body);
    };
    assert_eq!(defs[0].name, "Len$0");
    let Ast::LetInstance(_, inner) = body.as_ref() else {
        panic!("expected SeqM LetInstance: {body:?}");
    };
    let Ast::LetInstance(cap_inst, _) = inner.as_ref() else {
        panic!("expected CapM LetInstance: {inner:?}");
    };
    assert!(
        cap_inst
            .subs
            .iter()
            .any(|(c, e)| c == "Len" && *e == id("Len$0")),
        "implicit capture of renamed local must become explicit WITH: {:?}",
        cap_inst.subs
    );

    let renamed_pinst =
        lower::alpha_rename_let_instance_shadows(def(&caller, "PInst"), &shadows, &inst_declared);
    let Ast::LetInstance(pinst, _) = &renamed_pinst.body else {
        panic!(
            "expected parameterized LetInstance: {:?}",
            renamed_pinst.body
        );
    };
    assert_eq!(pinst.params, [("Len$0".into(), 0)]);
    assert_eq!(pinst.subs, vec![("N".to_string(), id("Len$0"))]);
}

#[test]
fn same_named_instance_copies_keep_their_own_substitution_scope() {
    use lower::InstanceRole;
    let copies = ["VARIABLE v", ""].map(|decl| {
        let module = lower_src(&format!("---- MODULE Test ----\n{decl}\nN == TRUE\n====\n"));
        let instance = Instance {
            name: "I".into(),
            params: Vec::new(),
            module: "Test".into(),
            subs: Vec::new(),
            local: true,
        };
        lower::expand(&instance, &[module]).unwrap().defs.remove(0)
    });
    assert_eq!(copies[0].name, "I!N");
    assert_eq!(copies[1].name, "I!N");
    assert_eq!(copies[0].instance, InstanceRole::SubstitutedCopy);
    assert_eq!(copies[1].instance, InstanceRole::Plain);
}

#[test]
fn nested_instance_preserves_substitution_bindings() {
    use lower::InstanceRole;
    let inner = lower_src("---- MODULE Test ----\nCONSTANT c\nA == c\n====\n");
    let mut outer = lower_src("---- MODULE Test ----\nCONSTANT x\n====\n");
    let inst = |name: &str, param: &str, value| Instance {
        name: name.into(),
        params: Vec::new(),
        module: "Test".into(),
        subs: vec![(param.into(), value)],
        local: true,
    };
    outer.defs = lower::expand(&inst("J", "c", id("x")), &[inner])
        .unwrap()
        .defs;
    let out = lower::expand(&inst("I", "x", Ast::Num(1)), &[outer]).unwrap();
    assert_eq!(out.defs[1].name, "I!J!__sub_c");
    assert_eq!(out.defs[1].instance, InstanceRole::Substitution);
    assert_eq!(out.defs[2].instance, InstanceRole::SubstitutedCopy);
}

#[test]
fn function_def_lowering_respects_shadowing_in_all_binders() {
    let m = lower_src(
        r#"---- MODULE Shadow ----
EXTENDS Naturals
f_let[x \in 1..2] == IF x = 1 THEN 42 ELSE LET f_let == [y \in 1..2 |-> 99] IN f_let[1]
g_bound[g_bound \in 1..3] == g_bound + 1
h_tuple[<<h_tuple, y>> \in (1..2) \X (1..2)] == h_tuple + y
f_seq[x \in 1..2] == IF x = 1 THEN 10 ELSE LET u == f_seq[1]  f_seq == [y \in 1..2 |-> 99]  v == f_seq[1] IN u + v
f_rec_let[x \in 1..2] == IF x = 1 THEN 10 ELSE LET RECURSIVE f_rec_let(_)  f_rec_let(z) == IF z = 0 THEN 1 ELSE f_rec_let(z - 1) IN f_rec_let(2)
f_param[x \in 1..2] == IF x = 1 THEN 10 ELSE LET p(f_param) == f_param[1] IN p([y \in 1..2 |-> 99]) + f_param[1]
f_quant[x \in 1..2] == IF x = 1 THEN {1, 2} ELSE \E f_quant \in f_quant[1] : f_quant = 2
f_choose[x \in 1..2] == IF x = 1 THEN {1, 2} ELSE CHOOSE f_choose \in f_choose[1] : f_choose = 2
f_filter[x \in 1..2] == IF x = 1 THEN {1, 2} ELSE {f_filter \in f_filter[1] : f_filter > 1}
f_map[x \in 1..2] == IF x = 1 THEN {10, 20} ELSE {f_map : f_map \in f_map[1]}
f_fc[x \in 1..2] == IF x = 1 THEN {1, 2} ELSE [f_fc \in f_fc[1] |-> f_fc + 1]
f_lam[x \in 1..2] == IF x = 1 THEN 42 ELSE Apply(LAMBDA f_lam : f_lam[1], [y \in 1..2 |-> 99])
f_linst[x \in 1..2] == IF x = 1 THEN 42 ELSE LET I(f_linst) == INSTANCE Sub WITH c <- f_linst[1] IN f_linst[1]
===="#,
    );

    let has_call =
        |name: &str, callee: &str| lower::pinst::mentions(body(&m, &format!("{name}!app")), callee);
    let app_inner = |name: &str| -> &Ast {
        let Ast::Case(arms, None) = body(&m, &format!("{name}!app")) else {
            panic!("expected CASE for {name}!app")
        };
        let Ast::Let(_, inner) = &arms[0].1 else {
            panic!("expected LET for {name}!app")
        };
        inner
    };

    // shadowed completely: must not rewrite to `!app`
    assert!(!has_call("f_let", "f_let!app"));
    assert!(!has_call("g_bound", "g_bound!app"));
    assert!(!has_call("h_tuple", "h_tuple!app"));
    assert!(!has_call("f_rec_let", "f_rec_let!app"));
    assert!(!has_call("f_lam", "f_lam!app"));

    // sequential LET: `u` rewrites to `f_seq!app(1)`, while `v` keeps `f_seq[1]`
    let Ast::If(_, _, else_branch) = app_inner("f_seq") else {
        panic!("expected IF for f_seq");
    };
    let Ast::Let(defs, _) = else_branch.as_ref() else {
        panic!("expected LET for f_seq");
    };
    assert_eq!(defs[0].body, apply("f_seq!app", vec![num(1)]));
    assert_eq!(defs[2].body, Ast::App(Box::new(id("f_seq")), vec![num(1)]));

    // LET parameter shadows only inside `p`'s body, not in the LET body
    let Ast::If(_, _, else_branch) = app_inner("f_param") else {
        panic!("expected IF for f_param");
    };
    let Ast::Let(defs, let_body) = else_branch.as_ref() else {
        panic!("expected LET for f_param");
    };
    assert_eq!(
        defs[0].body,
        Ast::App(Box::new(id("f_param")), vec![num(1)])
    );
    assert!(lower::pinst::mentions(let_body, "f_param!app"));

    // bound sets evaluate outside the binder while bodies stay shadowed
    for (name, check) in [
        (
            "f_quant",
            Box::new(|e: &Ast| {
                let Ast::Quant(false, bs, body) = e else {
                    panic!("expected Quant: {e:?}");
                };
                assert_eq!(bs[0].set, apply("f_quant!app", vec![num(1)]));
                assert_eq!(**body, bin("=", id("f_quant"), num(2)));
            }) as Box<dyn Fn(&Ast)>,
        ),
        (
            "f_choose",
            Box::new(|e: &Ast| {
                let Ast::Choose(b, body) = e else {
                    panic!("expected Choose: {e:?}");
                };
                assert_eq!(b.set, apply("f_choose!app", vec![num(1)]));
                assert_eq!(**body, bin("=", id("f_choose"), num(2)));
            }),
        ),
        (
            "f_filter",
            Box::new(|e: &Ast| {
                let Ast::SetFilter(b, body) = e else {
                    panic!("expected SetFilter: {e:?}");
                };
                assert_eq!(b.set, apply("f_filter!app", vec![num(1)]));
                assert_eq!(**body, bin(">", id("f_filter"), num(1)));
            }),
        ),
        (
            "f_map",
            Box::new(|e: &Ast| {
                let Ast::SetMap(body, bs) = e else {
                    panic!("expected SetMap: {e:?}");
                };
                assert_eq!(bs[0].set, apply("f_map!app", vec![num(1)]));
                assert_eq!(**body, id("f_map"));
            }),
        ),
        (
            "f_fc",
            Box::new(|e: &Ast| {
                let Ast::FuncCons(bs, body) = e else {
                    panic!("expected FuncCons: {e:?}");
                };
                assert_eq!(bs[0].set, apply("f_fc!app", vec![num(1)]));
                assert_eq!(**body, bin("+", id("f_fc"), num(1)));
            }),
        ),
    ] {
        let Ast::If(_, _, else_branch) = app_inner(name) else {
            panic!("expected IF for {name}");
        };
        check(else_branch);
    }

    // LetInstance param shadows inside WITH substitutions, not in the LET body
    let Ast::If(_, _, else_branch) = app_inner("f_linst") else {
        panic!("expected IF for f_linst");
    };
    let Ast::LetInstance(inst, let_body) = else_branch.as_ref() else {
        panic!("expected LetInstance: {else_branch:?}");
    };
    assert_eq!(
        inst.subs[0].1,
        Ast::App(Box::new(id("f_linst")), vec![num(1)])
    );
    assert_eq!(**let_body, apply("f_linst!app", vec![num(1)]));
}

#[test]
fn identity_operator_constant_substitution_preserves_higher_order_uses() {
    let sub = lower_src(
        r#"---- MODULE Sub ----
CONSTANT F(_), C
Apply(Op(_), v) == Op(v)
Out(v) == Apply(F, v)
Direct(v) == F(v)
Val == C
===="#,
    );
    let inst = Instance {
        name: "I".into(),
        params: vec![],
        module: "Sub".into(),
        subs: vec![("F".into(), id("F")), ("C".into(), id("C"))],
        local: false,
    };
    let x = lower::expand(&inst, std::slice::from_ref(&sub)).unwrap();
    // 0-ary `C <- C` keeps `I!__sub_C`; operator constant `F <- F` emits no 0-ary `I!__sub_F`
    assert_eq!(
        names_of(&x),
        ["I!__sub_C", "I!Apply", "I!Out", "I!Direct", "I!Val"]
    );
    assert_eq!(x.defs[2].body, apply("I!Apply", vec![id("F"), id("v")]));
    assert_eq!(x.defs[3].body, apply("F", vec![id("v")]));
    assert_eq!(x.defs[4].body, id("I!__sub_C"));
}

#[test]
fn multi_arg_and_tuple_function_domain_guards() {
    let m = lower_src(
        r#"---- MODULE MultiDom ----
EXTENDS Naturals
f2[x \in 1..2, y \in 3..4] == x + y
f3[x \in 1..2, y \in 3..4, z \in 5..6] == x + y + z
ft[<<x, y>> \in (1..2) \X (3..4)] == x + y
===="#,
    );
    let arg = id("$arg");
    let r = |a, b| bin("..", num(a), num(b));

    let Ast::Case(arms2, None) = body(&m, "f2!app") else {
        panic!("expected CASE for f2!app")
    };
    assert_eq!(
        arms2[0].0,
        bin("\\in", arg.clone(), Ast::Product(vec![r(1, 2), r(3, 4)]))
    );

    let Ast::Case(arms3, None) = body(&m, "f3!app") else {
        panic!("expected CASE for f3!app")
    };
    assert_eq!(
        arms3[0].0,
        bin(
            "\\in",
            arg.clone(),
            Ast::Product(vec![r(1, 2), r(3, 4), r(5, 6)])
        )
    );

    let Ast::Case(armst, None) = body(&m, "ft!app") else {
        panic!("expected CASE for ft!app")
    };
    assert_eq!(
        armst[0].0,
        Ast::And(vec![bin("\\in", arg, Ast::Product(vec![r(1, 2), r(3, 4)]))])
    );
}
