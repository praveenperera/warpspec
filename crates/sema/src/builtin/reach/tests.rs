use super::*;
use crate::evaluation::Startup;
use crate::hir::{Around, JavaNative, LetDef, LetGroup, LocalSlot, Reference, reachable};
use warpspec_syntax::lower::InstanceRole;

fn id(i: usize) -> OpId {
    OpId::from_index(i)
}

fn e(kind: ExprKind) -> Expr {
    if matches!(
        kind,
        ExprKind::Call(..) | ExprKind::CallLocal(..) | ExprKind::Local(_)
    ) {
        Expr::with_reference(kind, Reference::direct())
    } else {
        Expr::new(kind)
    }
}

fn builtin(b: BuiltinId) -> Expr {
    e(ExprKind::Builtin(b, Vec::new()))
}

fn call(i: usize, args: Vec<Expr>) -> Expr {
    e(ExprKind::Call(id(i), args))
}

fn var(i: usize) -> Expr {
    e(ExprKind::Var(VarId::from_index(i)))
}

fn slot(depth: u32, idx: u32) -> LocalSlot {
    LocalSlot { depth, idx }
}

fn op(params: &[u32], body: Expr) -> OpDef {
    OpDef {
        name: String::new(),
        literal_body: false,
        written_operands: None,
        params: params.to_vec(),
        body,
        constant: false,
        startup: Startup::PerUse,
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

fn let_in(defs: Vec<(&[u32], bool, Expr)>, body: Expr) -> Expr {
    let defs = defs
        .into_iter()
        .map(|(params, recursive, body)| LetDef {
            name: String::new(),
            literal_body: false,
            params: params.to_vec(),
            body,
            memo: false,
            uses_cfg_replace: false,
            recursive,
            instance: InstanceRole::Plain,
        })
        .collect();
    e(ExprKind::Let(Box::new(LetGroup { defs }), Box::new(body)))
}

/// Each question about a built-in is its own: none follows from the answer to another
#[test]
fn a_builtin_answers_each_question_by_itself() {
    let run = |changes_files, seeded, makes_strings| RepeatContext {
        changes_files,
        seeded,
        makes_strings,
    };
    let quiet = run(false, false, false);
    for (b, eager, per_use, repeats, after_change, seeded, changes) in [
        (BuiltinId::Len, false, false, false, false, false, false),
        (BuiltinId::PrintT, true, false, true, true, true, false),
        (BuiltinId::TlcGet, false, true, true, true, true, false),
        (
            BuiltinId::RandomElement,
            true,
            false,
            false,
            false,
            true,
            false,
        ),
        (
            BuiltinId::Java(JavaNative::CsvRead),
            true,
            false,
            false,
            true,
            false,
            false,
        ),
        (
            BuiltinId::Java(JavaNative::CsvWrite),
            true,
            false,
            true,
            true,
            true,
            true,
        ),
        (
            BuiltinId::Java(JavaNative::IoEnv),
            true,
            false,
            false,
            false,
            false,
            false,
        ),
    ] {
        let reach = Reach::builtin(b);
        assert_eq!(
            (
                reach.startup_eager,
                reach.per_use,
                reach.repeat.shows(quiet),
                reach.repeat.shows(run(true, false, false)),
                reach.repeat.shows(run(false, true, false)),
                reach.changes_files,
            ),
            (eager, per_use, repeats, after_change, seeded, changes),
            "{b:?}"
        );
        assert_eq!(
            reach.compiler.has(b.facts().compiler()),
            b != BuiltinId::Len
        );
    }
    let draw = Reach::builtin(BuiltinId::RandomElement);
    assert!(draw.repeat.shows(run(false, false, true)));
}

/// What an operator reaches arrives through calls, operators passed on and mutual recursion,
/// wherever its definitions lie in the table
#[test]
fn facts_arrive_through_calls_passed_operators_and_recursion() {
    let ops = [
        // 0 and 1 call each other, and 1 prints
        op(&[], e(ExprKind::And(vec![call(1, vec![]), var(0)]))),
        op(
            &[],
            e(ExprKind::Or(vec![
                builtin(BuiltinId::PrintT),
                call(0, vec![]),
                var(1),
            ])),
        ),
        // 2 passes 1 on to 3, which applies its parameter
        op(&[], call(3, vec![e(ExprKind::OpRef(id(1)))])),
        op(
            &[1],
            e(ExprKind::CallLocal(slot(0, 0), vec![Expr::bool(true)])),
        ),
    ];
    let facts = CallFacts::written(&ops);
    let vars = BTreeSet::from([VarId::from_index(0), VarId::from_index(1)]);
    for i in [0, 1, 2] {
        assert!(facts.op(id(i)).startup_eager, "{i}");
        assert_eq!(facts.op(id(i)).reads, vars, "{i}");
        assert!(facts.op(id(i)).compiler.has(CompilerEffect::Print), "{i}");
    }
    assert_eq!(facts.op(id(3)), &Reach::default());

    // the search starts below the callers of 3, so its parameter may be whatever the search
    // passes
    let root = call(2, vec![]);
    let searched = CallFacts::in_search(&ops, &[&root], |_| false);
    assert!(searched.op(id(3)).startup_eager);
    assert_eq!(
        reachable(&ops, [&call(1, vec![])], |_| true),
        [true, true, false, false]
    );
}

/// A value startup kept is read, so nothing its definition does happens in the search
#[test]
fn a_kept_value_reaches_nothing_in_the_search() {
    let ops = [
        op(&[], builtin(BuiltinId::PrintT)),
        op(&[], e(ExprKind::Not(Box::new(call(0, vec![]))))),
    ];
    let root = call(1, vec![]);
    let kept = CallFacts::in_search(&ops, &[&root], |op| op == id(0));
    assert_eq!(kept.expr(&root), Reach::default());
    let computed = CallFacts::in_search(&ops, &[&root], |_| false);
    assert!(computed.expr(&root).uses.any_of(Uses::PRINTS));
    assert!(CallFacts::written(&ops).expr(&root).startup_eager);
}

/// An unused LET definition counts as written, and never in a search, which marks the
/// occurrences that do the work
#[test]
fn let_definitions_count_where_the_host_says() {
    let print = || builtin(BuiltinId::PrintT);
    let unused = let_in(vec![(&[], false, print())], var(0));
    let used = let_in(vec![(&[], false, print())], e(ExprKind::Local(slot(0, 0))));
    // f(x) reaches the print only through g, which is defined after it
    let recursive = let_in(
        vec![
            (
                &[0],
                true,
                e(ExprKind::CallLocal(
                    slot(1, 1),
                    vec![e(ExprKind::Local(slot(0, 0)))],
                )),
            ),
            (
                &[0],
                true,
                e(ExprKind::And(vec![
                    print(),
                    e(ExprKind::CallLocal(slot(1, 0), vec![Expr::bool(true)])),
                ])),
            ),
        ],
        e(ExprKind::CallLocal(slot(0, 0), vec![var(0)])),
    );
    let written = CallFacts::written(&[]);
    for body in [&unused, &used, &recursive] {
        assert!(written.expr(body).startup_eager);
    }
    let searched = CallFacts::in_search(&[], &[&used], |_| false);
    assert!(!searched.expr(&unused).startup_eager);
    assert_eq!(searched.expr(&unused).reads.len(), 1);
    assert!(searched.expr(&used).startup_eager);
    assert!(searched.expr(&recursive).startup_eager);

    let mut marked = Vec::new();
    searched.each(&used, &mut |x, reach| {
        if reach.startup_eager {
            marked.push(x.id());
        }
    });
    let ExprKind::Let(group, body) = &used.kind else {
        unreachable!("the LET built above");
    };
    assert_eq!(marked, [group.defs[0].body.id(), body.id(), used.id()]);
}

/// A name bound by a quantifier holds a value, and a name from outside the code may be anything
#[test]
fn only_a_name_the_walk_cannot_place_is_unknown() {
    let ops = [op(&[], builtin(BuiltinId::PrintT))];
    let root = call(0, vec![]);
    let searched = CallFacts::in_search(&ops, &[&root], |_| false);
    let quantified = |depth| {
        let bind = crate::hir::Bind {
            n: 1,
            tuple: false,
            set: var(0),
            shares_set: false,
        };
        e(ExprKind::SetMap(
            Box::new(e(ExprKind::Local(slot(depth, 0)))),
            vec![bind],
        ))
    };
    assert!(!searched.expr(&quantified(0)).startup_eager);
    assert!(searched.expr(&quantified(1)).startup_eager);

    // the scopes around the code place its names
    let defined = let_in(vec![(&[], false, call(0, vec![]))], var(0));
    let ExprKind::Let(group, _) = &defined.kind else {
        unreachable!("the LET built above");
    };
    let within = |around: &[Around]| {
        let root = quantified(1);
        searched.each_within(around, &root, &mut |_, _| {})
    };
    assert!(!within(&[Around::Values]).startup_eager);
    assert!(within(&[Around::Definitions(group)]).startup_eager);
    assert!(!within(&[Around::Definitions(group), Around::Values]).startup_eager);
}
