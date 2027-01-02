use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_syntax::lower::{Ast, Def, Name, children, parse_module};

use super::{
    AppliedParameters, DefScope, FreshScopes, Globals, Occurrence, ReferenceError, References,
    Resolver, SiteBinding, Target,
};
use crate::binding::Meaning;
use crate::hir::{
    ConstId, ExprKind, Literal, LocalSlot, NameTable, OpId, StandardOperators, VarId,
};
use crate::order::Interner;

/// Only the source of an application keeps the operand a cfg value discards
#[test]
fn written_operands_are_those_of_the_outer_operator() {
    let m = parse_module(
            "M",
            "---- MODULE M ----\nEXTENDS Integers\nP(v) == {}\nQ == {}\nA == P(1)\nB == Q\nC == {1, 2}\n\
             D == Q \\cup Q\nE == IF TRUE THEN Q ELSE Q\nF == CASE TRUE -> Q [] OTHER -> Q\n\
             G == {v \\in Q : TRUE}\nH == {v + w : v \\in Q, w \\in Q}\nI == [f |-> Q].f\n\
             J == LET z == 1 IN P(z)\nK == l :: Q\n====\n",
        )
        .expect("a module");
    let written: Vec<_> = m
        .defs
        .iter()
        .map(|d| (d.name.as_str(), super::written_operands(d)))
        .collect();
    assert_eq!(
        written,
        [
            ("P", Some(0)),
            ("Q", Some(0)),
            ("A", Some(1)),
            ("B", Some(0)),
            ("C", Some(2)),
            ("D", Some(2)),
            ("E", Some(3)),
            ("F", Some(2)),
            ("G", Some(1)),
            ("H", Some(1)),
            ("I", Some(2)),
            ("J", None),
            ("K", None),
        ]
    );
}

/// Every occurrence of `name` in `a`
fn occurrences<'a>(a: &'a Ast, name: &str, out: &mut Vec<&'a Name>) {
    if let Ast::Ident(n) | Ast::Apply(n, _) = a
        && n == name
    {
        out.push(n);
    }
    for c in children(a) {
        occurrences(c, name, out);
    }
}

/// Records every occurrence of `name` in `a` as the binding pass would
fn bind_all(a: &Ast, refs: &mut References, name: &str, b: SiteBinding) {
    let mut found = Vec::new();
    occurrences(a, name, &mut found);
    for n in found {
        refs.bind(n, b).expect("one binding per occurrence");
    }
}

/// What a cfg value on a declaration makes an occurrence read
fn valued(c: ConstId) -> SiteBinding {
    SiteBinding {
        meaning: Meaning::Absent,
        source: crate::binding::Source::Nothing,
        target: Target::Value(c),
        rebound: false,
    }
}

fn defined(module: &str, text: &str, name: &str) -> Arc<Def> {
    parse_module(module, text)
        .expect("the module parses")
        .defs
        .iter()
        .find(|d| d.name == name)
        .unwrap_or_else(|| panic!("{name} is defined"))
        .clone()
}

/// The namespace beside the references a test resolves against
#[derive(Default)]
struct Namespace {
    library: HashSet<String>,
    tables: HashMap<crate::binding::TableId, Arc<str>>,
    cfg_overrides: HashSet<(Option<String>, String)>,
    ops: HashMap<String, OpId>,
    op_params: Vec<Vec<u32>>,
    op_wrapped: Vec<bool>,
    ambiguous: HashMap<String, String>,
    natives: HashMap<OpId, crate::hir::BuiltinId>,
    standard: StandardOperators,
    skipped: HashSet<String>,
    interner: Interner,
    names: NameTable,
    fresh: FreshScopes,
    applied: AppliedParameters,
}

impl Namespace {
    fn globals<'a>(&'a self, references: &'a References) -> Globals<'a> {
        Globals {
            references,
            library: &self.library,
            table_arity_errors: &self.tables,
            cfg_overrides: &self.cfg_overrides,
            ops: &self.ops,
            op_params: &self.op_params,
            op_wrapped: &self.op_wrapped,
            ambiguous: &self.ambiguous,
            natives: &self.natives,
            standard: &self.standard,
            skipped: &self.skipped,
            interner: &self.interner,
            names: &self.names,
            fresh: &self.fresh,
            applied: &self.applied,
        }
    }
}

const SPEC: &str = "---- MODULE M ----
CONSTANT C
VARIABLE x
F(a) == a = \"s\"
G == \\E y \\in {1, 2} : F(y) /\\ x' = C /\\ Missing
====
";

/// Each name resolves once to its typed owner: the bound `y` to its frame slot, `F` to
/// its operator id, `x'` to the primed variable, the cfg's `C` to its constant and an
/// undefined name to an unsupported node that fails only when evaluated
#[test]
fn names_resolve_to_typed_owners() {
    let def = |name: &str| defined("M", SPEC, name);
    let (f_def, g_def) = (def("F"), def("G"));
    let mut refs = References::new(HashMap::from([("x".to_string(), VarId::from_index(0))]));
    bind_all(&g_def.body, &mut refs, "C", valued(ConstId::from_index(0)));
    let ns = Namespace {
        ops: HashMap::from([
            ("F".to_string(), OpId::from_index(0)),
            ("G".to_string(), OpId::from_index(1)),
        ]),
        op_params: vec![vec![0], vec![]],
        op_wrapped: vec![false, false],
        ..Namespace::default()
    };
    let g = ns.globals(&refs);

    let f = Resolver::new(&g).def(&f_def).expect("F resolves");
    let ExprKind::Eq(a, s) = &f.kind else {
        panic!("F is an equality: {f:?}");
    };
    assert!(
        matches!(a.kind, ExprKind::Local(LocalSlot { depth: 0, idx: 0 })),
        "{a:?}"
    );
    assert!(
        matches!(&s.kind, ExprKind::Lit(Literal::Str(s)) if *s == ns.names.name(&ns.interner, "s")),
        "{s:?}"
    );

    let body = Resolver::new(&g).def(&g_def).expect("G resolves");
    let ExprKind::Quant(false, binds, conj) = &body.kind else {
        panic!("G is an existential: {body:?}");
    };
    assert_eq!(binds.len(), 1);
    assert!(
        matches!(&binds[0].set.kind, ExprKind::SetEnum(xs) if xs.len() == 2),
        "{binds:?}"
    );
    let ExprKind::And(parts) = &conj.kind else {
        panic!("G's body is a conjunction: {conj:?}");
    };
    // an infix `/\` nests to its left as SANY parses it
    let [inner, missing] = parts.as_slice() else {
        panic!("two conjuncts: {parts:?}");
    };
    let ExprKind::And(inner) = &inner.kind else {
        panic!("a nested conjunction: {inner:?}");
    };
    let [call, eq] = inner.as_slice() else {
        panic!("two inner conjuncts: {inner:?}");
    };
    let ExprKind::Call(op, args) = &call.kind else {
        panic!("F applied: {call:?}");
    };
    assert_eq!(*op, OpId::from_index(0));
    assert!(
        matches!(
            args[0].kind,
            ExprKind::Local(LocalSlot { depth: 0, idx: 0 })
        ),
        "{args:?}"
    );
    let ExprKind::Eq(lhs, rhs) = &eq.kind else {
        panic!("x' = C: {eq:?}");
    };
    assert!(matches!(lhs.kind, ExprKind::Primed(v) if v == VarId::from_index(0)));
    assert!(matches!(rhs.kind, ExprKind::Const(c) if c == ConstId::from_index(0)));
    assert!(
        matches!(&missing.kind, ExprKind::Unsupported(why) if why.contains("Missing")),
        "{missing:?}"
    );
}

const USES: &str = "---- MODULE M ----
CONSTANT N
Written == 1
Other == 2
Uses == Written + N
====
";

/// A tree the binding pass never saw refuses the definition at the first name the cfg
/// changes rather than reading its written definition or value, even where the global
/// lookup reaches the bound target, while a binder of the same name inside such a tree
/// still reads its own
#[test]
fn unbound_occurrences_of_overridden_names_refuse() {
    let (uses, unseen) = (defined("M", USES, "Uses"), defined("M", USES, "Uses"));
    let mut refs = References::default();
    // the cfg's `Written <- Other` and a value of `N`
    bind_all(
        &uses.body,
        &mut refs,
        "Written",
        SiteBinding {
            meaning: Meaning::Absent,
            source: crate::binding::Source::Nothing,
            target: Target::Operator(OpId::from_index(1)),
            rebound: true,
        },
    );
    bind_all(&uses.body, &mut refs, "N", valued(ConstId::from_index(0)));
    refs.require_bound("Written");
    refs.require_bound("N");
    let ns = Namespace {
        ops: HashMap::from([
            ("Written".to_string(), OpId::from_index(0)),
            ("Other".to_string(), OpId::from_index(1)),
            ("Uses".to_string(), OpId::from_index(2)),
        ]),
        op_params: vec![vec![], vec![], vec![]],
        op_wrapped: vec![false, false, false],
        ..Namespace::default()
    };
    let g = ns.globals(&refs);

    // the bound tree reads the replacement
    let bound = Resolver::new(&g)
        .def(&uses)
        .expect("the bound tree resolves");
    let ExprKind::Builtin(_, args) = &bound.kind else {
        panic!("Uses adds: {bound:?}");
    };
    assert!(
        matches!(args[0].kind, ExprKind::Call(id, _) if id == OpId::from_index(1)),
        "{args:?}"
    );
    assert!(
        matches!(args[1].kind, ExprKind::Const(c) if c == ConstId::from_index(0)),
        "{args:?}"
    );

    // a tree parsed apart holds occurrences of its own, which the binding pass never saw
    assert_eq!(
        Resolver::new(&g).def(&unseen).map(|_| ()),
        Err(ReferenceError::UnboundOverride {
            name: "Written".to_string()
        })
    );
    // its N refuses too, though the global lookup reaches the bound value: only the
    // binding pass decides what an occurrence of a name the cfg changes reads
    let mut ns_unseen = Vec::new();
    occurrences(&unseen.body, "N", &mut ns_unseen);
    assert_eq!(
        refs.occurrence(ns_unseen[0]),
        Err(ReferenceError::UnboundOverride {
            name: "N".to_string()
        })
    );

    // a binder of the overridden name, in a tree the binding pass never saw, is lexical
    let mut lexical = References::default();
    lexical.require_bound("N");
    let shadow = defined(
        "M",
        "---- MODULE M ----\nCONSTANT N\nShadow == \\E N \\in {1} : N = 1\n====\n",
        "Shadow",
    );
    let shadowed = Resolver::new(&ns.globals(&lexical))
        .def(&shadow)
        .expect("the binder supplies N");
    assert!(
        !format!("{shadowed:?}").contains("Unsupported"),
        "{shadowed:?}"
    );
}

/// An occurrence the binding pass bound reads its binding though the root declares a
/// variable of the same name, as SANY's scope of the module that wrote it selects the
/// bound declaration, primed or not; an occurrence it left alone reads the variable
#[test]
fn a_bound_site_reads_its_binding_before_a_variable_of_its_name() {
    let def = defined(
        "M",
        "---- MODULE M ----\nCONSTANT N\nUses == <<N, N', N>>\n====\n",
        "Uses",
    );
    let Ast::Tuple(items) = &def.body else {
        panic!("Uses is a tuple: {:?}", def.body);
    };
    let Ast::Prime(primed) = &items[1] else {
        panic!("the second item is primed: {:?}", items[1]);
    };
    let (Ast::Ident(first), Ast::Ident(second), Ast::Ident(third)) =
        (&items[0], &**primed, &items[2])
    else {
        panic!("bare names: {items:?}");
    };
    let value = valued(ConstId::from_index(0));
    let var = VarId::from_index(0);
    let mut refs = References::new(HashMap::from([("N".to_string(), var)]));
    refs.bind(first, value).expect("one binding");
    refs.bind(second, value).expect("one binding");
    assert_eq!(refs.occurrence(first), Ok(Occurrence::Bound(value)));
    assert_eq!(refs.occurrence(second), Ok(Occurrence::Bound(value)));
    assert_eq!(refs.occurrence(third), Ok(Occurrence::Variable(var)));

    let ns = Namespace::default();
    let e = Resolver::new(&ns.globals(&refs))
        .def(&def)
        .expect("Uses resolves");
    let ExprKind::Tuple(items) = &e.kind else {
        panic!("Uses resolves to a tuple: {e:?}");
    };
    let c = ConstId::from_index(0);
    assert!(
        matches!(items[0].kind, ExprKind::Const(k) if k == c),
        "{items:?}"
    );
    assert!(
        matches!(&items[1].kind, ExprKind::Prime(x) if matches!(x.kind, ExprKind::Const(k) if k == c)),
        "{items:?}"
    );
    assert!(
        matches!(items[2].kind, ExprKind::Var(v) if v == var),
        "{items:?}"
    );
}

/// Whichever comes first, binding a site or requiring its name, only the bound site reads
/// its target: another occurrence of the name, or a qualified one ending in it, refuses,
/// and a name the cfg leaves alone takes the global lookup
#[test]
fn a_site_lookup_refuses_every_unbound_occurrence_of_a_required_name() {
    let value = valued(ConstId::from_index(0));
    let (bound, copy) = (Name::new("N"), Name::new("N"));
    let (qualified, other) = (Name::new("I!N"), Name::new("Other"));
    let unbound = |name: &str| {
        Err(ReferenceError::UnboundOverride {
            name: name.to_owned(),
        })
    };
    for bind_first in [true, false] {
        let mut refs = References::default();
        if bind_first {
            refs.bind(&bound, value).expect("one binding");
            refs.require_bound("N");
        } else {
            refs.require_bound("N");
            refs.bind(&bound, value).expect("one binding");
        }
        assert_eq!(refs.occurrence(&bound), Ok(Occurrence::Bound(value)));
        assert_eq!(refs.occurrence(&copy), unbound("N"));
        assert_eq!(refs.occurrence(&qualified), unbound("I!N"));
        assert_eq!(refs.occurrence(&other), Ok(Occurrence::Global));
        // a name the loader made reads as an occurrence the pass never saw
        assert_eq!(refs.made("N"), unbound("N"));
        // a symbol's instance path ends at its first `!` past an identifier
        refs.require_bound("!!");
        let (symbol, named) = (Name::new("!!"), Name::new("I!!!"));
        assert_eq!(refs.occurrence(&symbol), unbound("!!"));
        assert_eq!(refs.occurrence(&named), unbound("I!!!"));
        assert_eq!(refs.occurrence(&other), Ok(Occurrence::Global));
    }
}

/// A constant one module leaves undefined is no other module's: its own occurrence reads as
/// undefined, another module's recorded one as written, and one no pass saw refuses
#[test]
fn an_undefined_constant_belongs_to_the_occurrences_that_read_it() {
    let [own, other, unseen] = std::array::from_fn(|_| Name::new("Cardinality"));
    let mut refs = References::default();
    refs.require_seen("Cardinality");
    refs.leave_undefined(&own).expect("one record");
    refs.read_as_written(&other).expect("one record");
    assert_eq!(refs.occurrence(&own), Ok(Occurrence::Undefined));
    assert_eq!(refs.occurrence(&other), Ok(Occurrence::Global));
    assert_eq!(
        refs.occurrence(&unseen),
        Err(ReferenceError::UnseenUndefined {
            name: "Cardinality".to_owned(),
        })
    );
    assert_eq!(
        refs.read_as_written(&own),
        Err(ReferenceError::Conflicting {
            name: "Cardinality".to_owned(),
        })
    );
}

/// A clone of a lowered tree keeps its occurrences: every name in the copy reads what the
/// binding pass recorded for the original, its ENABLED keeps its placed scope, and the
/// copy resolves as the original does; a second record that differs is refused
#[test]
fn a_cloned_tree_keeps_its_occurrence_bindings_and_fresh_scopes() {
    let text = "---- MODULE M ----
CONSTANT N
VARIABLE x
Uses == N /\\ ENABLED (x' = N)
====
";
    let module = parse_module("M", text).expect("the module parses");
    let original = module
        .defs
        .iter()
        .find(|d| d.name == "Uses")
        .expect("Uses is defined")
        .clone();
    let value = valued(ConstId::from_index(0));
    let var = VarId::from_index(0);
    let mut refs = References::new(HashMap::from([("x".to_string(), var)]));
    bind_all(&original.body, &mut refs, "N", value);
    refs.require_bound("N");
    let scope = DefScope::Inside(Rc::new(BTreeSet::from(["x".to_string()])));
    let mut fresh = FreshScopes::new(HashMap::new(), Vec::new(), HashMap::new());
    let enabled = |a: &Ast| -> Ast {
        let Ast::And(xs) = a else {
            panic!("Uses is a conjunction: {a:?}");
        };
        xs[1].clone()
    };
    fresh.place(&enabled(&original.body), &DefScope::Outside);

    // a deep copy of the module and of the definition, as the loader's copies make
    let cloned_module = module.clone();
    let copy = Def {
        name: original.name.clone(),
        params: original.params.clone(),
        op_arity: original.op_arity.clone(),
        body: original.body.clone(),
        in_recursive: original.in_recursive,
        instance: original.instance,
        origin: original.origin.clone(),
    };
    let module_copy = cloned_module
        .defs
        .iter()
        .find(|d| d.name == "Uses")
        .expect("the cloned module defines Uses");
    for body in [&copy.body, &module_copy.body] {
        let (mut was, mut now) = (Vec::new(), Vec::new());
        occurrences(&original.body, "N", &mut was);
        occurrences(body, "N", &mut now);
        assert_eq!(now.len(), 2);
        for (a, b) in was.iter().zip(&now) {
            assert_eq!(a.site(), b.site());
            assert_eq!(refs.occurrence(b), Ok(Occurrence::Bound(value)));
        }
        assert_eq!(
            fresh.scope_at(&enabled(body)),
            Some(&DefScope::Outside),
            "the copy's ENABLED keeps its placed scope"
        );
    }

    let ns = Namespace {
        fresh,
        ..Namespace::default()
    };
    // both read `N` as its value and prime `x` in the ENABLED as the variable
    for d in [&copy, &*original] {
        let e = Resolver::new(&ns.globals(&refs))
            .def(d)
            .expect("the tree resolves");
        let c = ConstId::from_index(0);
        let ExprKind::And(xs) = &e.kind else {
            panic!("a conjunction: {e:?}");
        };
        let [n, ExprKind::Enabled(inner)] = [&xs[0].kind, &xs[1].kind] else {
            panic!("N and an ENABLED: {e:?}");
        };
        assert!(matches!(n, ExprKind::Const(k) if *k == c), "{e:?}");
        assert!(
            matches!(&inner.kind, ExprKind::Eq(l, r)
                    if matches!(l.kind, ExprKind::Primed(v) if v == var)
                        && matches!(r.kind, ExprKind::Const(k) if k == c)),
            "{e:?}"
        );
    }

    // the copy is the same occurrence, so a binding that differs from the original's is
    // refused rather than replacing it
    let mut copied = Vec::new();
    occurrences(&copy.body, "N", &mut copied);
    assert_eq!(
        refs.bind(copied[0], valued(ConstId::from_index(1))),
        Err(ReferenceError::Conflicting {
            name: "N".to_string()
        })
    );
    // and one ENABLED placed in two scopes primes apart nowhere
    let mut fresh = FreshScopes::new(HashMap::new(), Vec::new(), HashMap::new());
    fresh.place(&enabled(&original.body), &DefScope::Outside);
    fresh.place(&enabled(&copy.body), &scope);
    assert_eq!(
        fresh.scope_at(&enabled(&original.body)),
        Some(&DefScope::Ambiguous)
    );
}

#[test]
fn resolved_references_record_entry_and_synthetic_args() {
    use crate::hir::{Entry, Reference};
    use warpspec_syntax::lower::{InstanceRole, Origin};

    let mut refs = References::default();
    let written_wrapped = Name::synthetic("Wrapped", Origin::Written);
    let internal_wrapped = Name::synthetic("Wrapped", Origin::Internal);
    let rebound_internal = Name::synthetic("Wrapped", Origin::Internal);
    let synthetic_arg_name = Name::synthetic("WrappedArg", Origin::Written).add_synthetic_args(1);
    let written_plain = Name::synthetic("Plain", Origin::Written);
    let let_written = Name::synthetic("LWrapped", Origin::Written);
    let let_internal = Name::synthetic("LWrapped", Origin::Internal);
    let let_plain = Name::synthetic("LPlain", Origin::Written);

    refs.bind(
        &rebound_internal,
        SiteBinding {
            meaning: Meaning::Absent,
            source: crate::binding::Source::Nothing,
            target: Target::Operator(OpId::from_index(0)),
            rebound: true,
        },
    )
    .expect("bind rebound_internal");

    let let_defs = vec![
        Arc::new(Def {
            name: "LWrapped".to_string(),
            params: Vec::new(),
            op_arity: Vec::new(),
            body: Ast::Num(1),
            in_recursive: false,
            origin: None,
            instance: InstanceRole::SubstitutedCopy,
        }),
        Arc::new(Def {
            name: "LPlain".to_string(),
            params: Vec::new(),
            op_arity: Vec::new(),
            body: Ast::Num(2),
            in_recursive: false,
            origin: None,
            instance: InstanceRole::Plain,
        }),
    ];
    let body = Ast::Let(
        let_defs,
        Box::new(Ast::Tuple(vec![
            Ast::Ident(written_wrapped),
            Ast::Ident(internal_wrapped),
            Ast::Ident(rebound_internal),
            Ast::Apply(synthetic_arg_name, vec![Ast::Num(7)]),
            Ast::Ident(written_plain),
            Ast::Ident(let_written),
            Ast::Ident(let_internal),
            Ast::Ident(let_plain),
        ])),
    );
    let def = Def {
        name: "EntryCheck".to_string(),
        params: Vec::new(),
        op_arity: Vec::new(),
        body,
        in_recursive: false,
        origin: None,
        instance: InstanceRole::Plain,
    };
    let ns = Namespace {
        ops: HashMap::from([
            ("Wrapped".to_string(), OpId::from_index(0)),
            ("Plain".to_string(), OpId::from_index(1)),
            ("WrappedArg".to_string(), OpId::from_index(2)),
            ("EntryCheck".to_string(), OpId::from_index(3)),
        ]),
        op_params: vec![vec![], vec![], vec![0], vec![]],
        op_wrapped: vec![true, false, true, false],
        ..Namespace::default()
    };
    let e = Resolver::new(&ns.globals(&refs))
        .def(&def)
        .expect("EntryCheck resolves");
    let ExprKind::Let(_, inner) = &e.kind else {
        panic!("expected LET: {e:?}");
    };
    let ExprKind::Tuple(items) = &inner.kind else {
        panic!("expected tuple: {inner:?}");
    };
    assert_eq!(items.len(), 8);
    assert_eq!(
        items[0].reference(),
        Some(Reference {
            entry: Entry::Substituted,
            synthetic_args: 0,
        })
    );
    assert_eq!(
        items[1].reference(),
        Some(Reference {
            entry: Entry::Direct,
            synthetic_args: 0,
        })
    );
    assert_eq!(
        items[2].reference(),
        Some(Reference {
            entry: Entry::Substituted,
            synthetic_args: 0,
        })
    );
    assert_eq!(
        items[3].reference(),
        Some(Reference {
            entry: Entry::Substituted,
            synthetic_args: 1,
        })
    );
    assert_eq!(
        items[4].reference(),
        Some(Reference {
            entry: Entry::Direct,
            synthetic_args: 0,
        })
    );
    assert_eq!(
        items[5].reference(),
        Some(Reference {
            entry: Entry::Substituted,
            synthetic_args: 0,
        })
    );
    assert_eq!(
        items[6].reference(),
        Some(Reference {
            entry: Entry::Direct,
            synthetic_args: 0,
        })
    );
    assert_eq!(
        items[7].reference(),
        Some(Reference {
            entry: Entry::Direct,
            synthetic_args: 0,
        })
    );
}

/// A name no definition has reads a standard operator only where the spec installed it
#[test]
fn a_standard_operator_resolves_only_where_the_spec_installed_it() {
    use crate::hir::BuiltinId;
    let d = defined("M", "---- MODULE M ----\nG == Any\n====\n", "G");
    let refs = References::default();
    let without = Namespace {
        standard: StandardOperators::with_methods([]),
        ..Namespace::default()
    };
    let body = Resolver::new(&without.globals(&refs))
        .def(&d)
        .expect("G resolves");
    assert!(matches!(body.kind, ExprKind::Unsupported(_)), "{body:?}");
    let with = Namespace {
        standard: StandardOperators::with_methods([crate::overrides::JavaOverride::Any]),
        ..Namespace::default()
    };
    let body = Resolver::new(&with.globals(&refs))
        .def(&d)
        .expect("G resolves");
    assert!(
        matches!(body.kind, ExprKind::Builtin(BuiltinId::Any, _)),
        "{body:?}"
    );
}
