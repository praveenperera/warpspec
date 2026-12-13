use warpspec_sema::level::{Global, LevelSemantics, ModuleNames, module_level};
use warpspec_sema::liveness::{
    Property, Setup, SpecBox, always_name, dnf_overflow, property, setup, spec_box,
};
use warpspec_syntax::lower::{Ast, Module, expand, parse_module};

#[derive(Clone, Copy)]
struct Names<'a>(&'a Module);

impl<'a> ModuleNames<'a> for Names<'a> {
    fn global(&self, n: &str) -> Global<'a> {
        if n == "x" {
            Global::Variable
        } else {
            self.0
                .defs
                .iter()
                .find(|d| d.name == n)
                .map_or(Global::Constant, |d| Global::Def(d))
        }
    }
}

fn module(body: &str) -> Module {
    let src = format!("---- MODULE M ----\nVARIABLE x\nP == x = 0\nA == x' = x\n{body}\n====");
    parse_module("M", &src).unwrap()
}

#[test]
fn temporal_operators_and_labels_keep_the_entire_conjunct() {
    for text in [
        "[][]P",
        "L :: []P",
        "L :: (P /\\ []P)",
        "<>P",
        "[]<>P",
        "<>[]P",
        "P ~> P",
        "WF_x(A)",
        "SF_x(A)",
        "<>TRUE",
        "<>FALSE",
        "TRUE \\/ <>P",
        "IF P THEN <>FALSE ELSE FALSE",
        "[](LET Q == <>P IN Q)",
        "[]Q",
    ] {
        let m = module(&format!("Q == []P\nProp == {text}"));
        let a = &m.defs.last().unwrap().body;
        assert_eq!(
            property(a, |x| module_level(Names(&m), x, LevelSemantics::TlcBound)),
            Property::Temporal(a),
            "{text}"
        );
    }
}

#[test]
fn mixed_conjuncts_have_distinct_targets_and_a_bare_action_is_invalid() {
    let m = module("Prop ==\n  /\\ P\n  /\\ []P\n  /\\ [][A]_x\n  /\\ <>P\n  /\\ x' = x");
    let Ast::And(xs) = &m.defs.last().unwrap().body else {
        panic!("expected conjunction")
    };
    let parts: Vec<_> = xs
        .iter()
        .map(|a| property(a, |x| module_level(Names(&m), x, LevelSemantics::TlcBound)))
        .collect();
    let [
        Property::Initial(init),
        Property::Invariant(inv),
        Property::Step(step),
        Property::Temporal(live),
        Property::BareAction,
    ] = parts.as_slice()
    else {
        panic!("{parts:?}")
    };
    assert_eq!(*init, &xs[0]);
    assert_eq!(always_name("Prop", inv), "P");
    assert_eq!(step.action, &Ast::Ident("A".into()));
    assert_eq!(step.subscript, &Ast::Ident("x".into()));
    assert_eq!(*live, &xs[3]);
}

#[test]
fn a_spec_box_is_not_a_property_invariant() {
    let m = module("Prop == []P");
    let level = |p| module_level(Names(&m), p, LevelSemantics::SanyLexical);
    let a = &m.defs.last().unwrap().body;
    let Property::Invariant(p) =
        property(a, |x| module_level(Names(&m), x, LevelSemantics::TlcBound))
    else {
        panic!("expected invariant")
    };
    assert_eq!(spec_box(p, level), SpecBox::Invalid(p));
    assert_eq!(spec_box(a, level), SpecBox::Assumption);
    for text in ["L :: P", "LET Q == P IN Q"] {
        let m = module(&format!("Prop == {text}"));
        assert_eq!(
            spec_box(&m.defs.last().unwrap().body, |_| panic!(
                "not an application"
            )),
            SpecBox::Assumption
        );
    }
}

#[test]
fn instance_and_let_preserve_the_bound_of_the_box_operand() {
    let inner = parse_module(
        "Inner",
        "---- MODULE Inner ----\nVARIABLE x\nQ == [](LET V == x IN V = 0)\n====",
    )
    .unwrap();
    let mut m = module("I == INSTANCE Inner\nProp == []I!Q");
    let expanded = expand(&m.instances[0], &[inner]).unwrap();
    m.defs.extend(expanded.defs);
    let classify = |name: &str| {
        let a = &m.defs.iter().find(|d| d.name == name).unwrap().body;
        property(a, |x| module_level(Names(&m), x, LevelSemantics::TlcBound))
    };
    assert!(matches!(classify("I!Q"), Property::Invariant(Ast::Let(..))));
    assert!(matches!(
        classify("Prop"),
        Property::Temporal(Ast::Temporal("[]", _))
    ));
}

#[test]
fn fairness_precedes_properties_only_when_there_is_a_tableau() {
    let fair = ["WF", "SF"];
    assert_eq!(setup(&fair, &[] as &[u8]).next(), None);
    assert_eq!(
        setup(&fair, &[1, 2]).collect::<Vec<_>>(),
        [
            Setup::Assumption(&"WF"),
            Setup::Assumption(&"SF"),
            Setup::Property(&1),
            Setup::Property(&2),
        ]
    );
    assert_eq!(setup(&[] as &[u8], &[1]).next(), Some(Setup::Property(&1)));
    assert!(!dnf_overflow(30));
    assert!(dnf_overflow(31));
}

#[test]
fn fairness_is_not_a_next_relation_or_an_arbitrary_eventuality() {
    use warpspec_sema::liveness::{Fairness, fairness};
    for (text, expected) in [
        ("WF_x(A)", Some(Fairness::Weak)),
        ("SF_x(A)", Some(Fairness::Strong)),
        ("<>[][A]_x", Some(Fairness::EventuallyAlways)),
        ("[][A]_x", None),
        ("<>[]P", None),
    ] {
        let m = module(&format!("Spec == {text}"));
        assert_eq!(fairness(&m.defs.last().unwrap().body), expected, "{text}");
    }
}
