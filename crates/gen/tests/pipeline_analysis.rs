//! What the analysis and the layout decide on real specs: that no guess of theirs gives a wrong
//! answer, and the storage they choose

#[path = "support/each.rs"]
mod each;
#[path = "support/parity.rs"]
mod parity;

use std::path::Path;

use each::each;
use parity::{Case, Decline, End, Outcome, on_checker_stack};
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::types::{BoundProof, Loss, LossKind, Reason};
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant, LayoutDecision,
    LayoutPlan, ProbePlatform, VarRepr, Width,
};
use warpspec_interp::{ConfigError, ConfigFault, Limits, Options, RunConfig, Stop, startup};
use warpspec_value::canon::CanonValue;

const PLAIN: &str = "INIT Init\nNEXT Next\n";

/// A probe for a GPU, which grants no runtime effect
const GPU: CompileRequest = CompileRequest::probe(ProbePlatform::Gpu);

/// A CPU probe, which runs with no effects as a speculative run does
const PURE: CompileRequest = CompileRequest::probe(ProbePlatform::Cpu);

/// A verdict model for a CPU backend granted the runtime's effects
const RUNTIME: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));

/// Specs with the answer TLC 2026.11.28 gives each (`-workers 1 -fp 0`), one after another as
///
/// ```text
/// @@ <name> <compiles | may_stop> <TLC's exit code> <generated> <distinct>
/// <the module's body>
/// @ cfg
/// <its cfg>
/// ```
///
/// A spec marked `compiles` has to give TLC's answer. Any other may decline or stop without one
/// too. Left out are specs whose reference here is not TLC's answer: one that ends only with TLC's
/// 32-bit integers, one whose checks read a register between Init's writes, which only a checker's
/// own search interleaves, and those the interpreter answers unlike TLC
const TLC_ANSWERS: &str = include_str!("fixtures/tlc_answers.txt");

/// The text of each spec from its name on. A body may hold the operator `@@`
fn records() -> impl Iterator<Item = &'static str> {
    TLC_ANSWERS
        .strip_prefix("@@ ")
        .expect("a first spec")
        .split("\n@@ ")
}

struct Pinned<'t> {
    name: &'t str,
    compiles: bool,
    exit: u32,
    /// Generated and distinct, none where TLC printed no totals
    counts: Option<(u64, u64)>,
    body: &'t str,
    cfg: &'t str,
}

impl<'t> Pinned<'t> {
    fn read(record: &'t str) -> Self {
        let (head, rest) = record.split_once('\n').expect("a header line");
        let (body, cfg) = rest.split_once("\n@ cfg\n").expect("a cfg");
        let fields: Vec<_> = head.split(' ').collect();
        let [name, state, exit, generated, distinct] = fields[..] else {
            panic!("a header of five fields: {head}");
        };
        Pinned {
            name,
            compiles: match state {
                "compiles" => true,
                "may_stop" => false,
                other => panic!("{name}: {other}"),
            },
            exit: exit.parse().expect("an exit code"),
            counts: generated.parse().ok().zip(distinct.parse().ok()),
            body,
            cfg,
        }
    }

    /// What is wrong with the compiled answer, if anything. A panic is wrong too, so one spec
    /// never hides the others
    fn wrong(&self) -> Option<String> {
        std::panic::catch_unwind(|| self.compared())
            .unwrap_or_else(|_| Some(format!("{}: panicked", self.name)))
    }

    fn compared(&self) -> Option<String> {
        let ran = Case::new(self.name, self.body, self.cfg).run();
        let name = self.name;
        if !answers(self.exit, &ran.reference.end) {
            let end = &ran.reference.end;
            return Some(format!(
                "{name}: the interpreter gives {end:?}, not {}",
                self.exit
            ));
        }
        match ran.outcome() {
            Outcome::Wrong(why) => Some(format!("{name}: {why}")),
            Outcome::Agrees if !self.compiles && ran.reference.end == End::Refused => None,
            Outcome::Agrees => {
                let counts = ran
                    .reference
                    .counts
                    .map(|(distinct, generated, _)| (generated, distinct));
                (self.exit == 0 && counts != self.counts)
                    .then(|| format!("{name}: {counts:?}, not {:?}", self.counts))
            }
            Outcome::Declined(_) | Outcome::Stopped if !self.compiles => None,
            other => Some(format!("{name}: {other:?}, where it used to compile")),
        }
    }
}

/// Whether `end` is what TLC's exit code `exit` says
fn answers(exit: u32, end: &End) -> bool {
    match end {
        End::Pass => exit == 0,
        End::Deadlock => exit == 11,
        End::Violated(_) => exit == 12,
        End::PropertyViolated(_) | End::LivenessViolated(_) => exit == 13,
        End::InvariantError(_)
        | End::InitError
        | End::NextError
        | End::AssumeFailed
        | End::LivenessError
        | End::InitTemporalError => ![0, 11, 12, 13].contains(&exit),
        // the interpreter knows when TLC's answer rests on what it does not track
        End::Refused => true,
    }
}

#[test]
fn a_compiled_answer_is_tlcs_or_none() {
    let specs: Vec<_> = records().map(Pinned::read).collect();
    assert!(specs.len() > 400, "{}", specs.len());
    on_checker_stack(|| {
        let wrong: Vec<_> = specs.iter().filter_map(Pinned::wrong).collect();
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    });
}

/// Every hint made wrong, the ways a few seeds pick, gives TLC's answer or none
#[test]
fn no_wrong_hint_gives_a_wrong_answer() {
    let specs = records().map(Pinned::read);
    let specs: Vec<_> = specs.filter(|s| s.compiles).collect();
    let references = each(&specs, |spec| {
        on_checker_stack(|| {
            let case = Case::new(spec.name, spec.body, spec.cfg);
            let reference = case.run().reference;
            (case, reference)
        })
    });
    let (mut agreed, mut stopped, mut wrong) = (0, 0, Vec::new());
    let mut guesses = Vec::new();
    for (spec, found) in specs.iter().zip(&references) {
        match found {
            Ok((case, reference)) => {
                guesses.extend((0..12).map(|seed| (spec.name, case, reference, seed)));
            }
            Err(panic) => wrong.push(format!("{}: {panic}", spec.name)),
        }
    }
    // one guess at a time, as one spec takes half the time of them all
    let tried = each(&guesses, |&(_, case, reference, seed)| {
        on_checker_stack(|| case.misguessed(reference, seed))
    });
    for ((name, .., seed), outcome) in guesses.iter().zip(tried) {
        match outcome {
            Ok(Outcome::Agrees) => agreed += 1,
            Ok(Outcome::Stopped) => stopped += 1,
            Ok(Outcome::Declined(_)) => {}
            Ok(Outcome::Wrong(why)) | Err(why) => wrong.push(format!("{name} {seed}: {why}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    // the seeds reach models that still answer and models that stop
    assert!(
        agreed > 300 && stopped > 300,
        "{agreed} agreed, {stopped} stopped"
    );
}

#[test]
fn every_failing_item_is_named_in_order() {
    let found = each(&[1, 2, 3, 4, 5], |n| {
        assert!(n % 2 == 1, "{n} is even");
        n * 10
    });
    let wrong = |why: &str| Err(why.to_owned());
    assert_eq!(
        found,
        [
            Ok(10),
            wrong("2 is even"),
            Ok(30),
            wrong("4 is even"),
            Ok(50)
        ]
    );
}

fn plan_of(name: &str, body: &str, cfg: &str) -> LayoutPlan {
    plan_with(Case::new(name, body, cfg))
}

fn plan_with(case: Case) -> LayoutPlan {
    let compiled = case
        .compile_only()
        .unwrap_or_else(|d| panic!("declined: {d:?}"));
    compiled.package.plan().clone()
}

fn var<'p>(plan: &'p LayoutPlan, name: &str) -> &'p LayoutDecision {
    let mut vars = plan.schema.vars.iter();
    vars.find(|v| v.name == name)
        .unwrap_or_else(|| panic!("no variable {name}"))
}

/// Values as TLC prints them
fn shown(values: &[CanonValue]) -> Vec<String> {
    values.iter().map(ToString::to_string).collect()
}

fn int(min: i64, max: i64, bits: u32) -> VarRepr {
    VarRepr::Int {
        min,
        max,
        bits: Width::new(bits),
    }
}

#[test]
fn a_guarded_or_constrained_integer_packs_into_its_range() {
    let clock = plan_of(
        "HourClock",
        "EXTENDS Naturals\nVARIABLE hr\nInit == hr \\in 1..12\n\
         Next == hr' = IF hr # 12 THEN hr + 1 ELSE 1",
        PLAIN,
    );
    assert_eq!(var(&clock, "hr").repr, int(1, 12, 4));
    let counter = plan_of(
        "Counter",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nBound == x < 10",
        "INIT Init\nNEXT Next\nCONSTRAINT Bound\n",
    );
    // a successor of a kept state reaches 10 before the constraint prunes it
    let VarRepr::Int { min: 0, max, .. } = var(&counter, "x").repr else {
        panic!("{:?}", var(&counter, "x").repr);
    };
    assert!(max >= 10, "{max}");
    assert!(counter.has_constraints && counter.has_pruned_checks);
    assert!(!counter.has_action_constraints);
}

#[test]
fn open_integers_take_room_from_the_integer_options() {
    let grow = || {
        Case::new(
            "Grow",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1",
            PLAIN,
        )
    };
    let top = i64::from(i32::MAX);
    let VarRepr::Int { min: 0, max, bits } = var(&plan_with(grow()), "x").repr else {
        panic!("an integer");
    };
    assert!(max > 0 && max < top && bits.bits() < 31, "{max} {bits:?}");
    assert_eq!(
        var(&plan_with(grow().tlc_ints()), "x").repr,
        int(0, top, 31)
    );
    let VarRepr::Int { max, bits, .. } = var(&plan_with(grow().int_bits(3)), "x").repr else {
        panic!("an integer");
    };
    assert!(max < top && bits.bits() < 31, "{max}");
}

#[test]
fn sequences_take_their_guarded_or_optioned_length() {
    let queue = plan_of(
        "Queue",
        "EXTENDS Naturals, Sequences\nVARIABLE q\nInit == q = <<>>\n\
         Next == Len(q) < 3 /\\ q' = Append(q, Len(q) + 1)",
        PLAIN,
    );
    let VarRepr::Seq { max_len, .. } = var(&queue, "q").repr else {
        panic!("{:?}", var(&queue, "q").repr);
    };
    assert_eq!(max_len, 3);
}

#[test]
fn sets_pack_as_bitsets_over_a_listed_universe_and_as_members_otherwise() {
    let bag = plan_of(
        "Bag",
        "EXTENDS Naturals\nVARIABLE s\nInit == s = {}\nNext == \\E e \\in 1..4 : s' = s \\cup {e}",
        PLAIN,
    );
    let VarRepr::BitSet { universe, bits } = &var(&bag, "s").repr else {
        panic!("{:?}", var(&bag, "s").repr);
    };
    assert_eq!(shown(universe), ["1", "2", "3", "4"]);
    assert_eq!(*bits, Width::new(4));
    // integers past a word's worth are held as members, since arithmetic makes ones no layout
    // lists
    for (n, bitset) in [(64, true), (65, false)] {
        let grow = plan_of(
            &format!("Grow{n}"),
            &format!(
                "EXTENDS Naturals\nVARIABLE s\nInit == s = {{}}\n\
                 Next == \\E e \\in 1..{n} : s' = {{e}}"
            ),
            PLAIN,
        );
        let repr = &var(&grow, "s").repr;
        assert_eq!(
            matches!(repr, VarRepr::BitSet { .. }),
            bitset,
            "{n}: {repr:?}"
        );
    }
}

#[test]
fn records_functions_and_strings_pack_and_mixed_shapes_intern() {
    let rec = plan_of(
        "Rec",
        "EXTENDS Naturals\nVARIABLE r\nInit == r = [a |-> 0, b |-> \"x\"]\n\
         Next == r' = [r EXCEPT !.a = (@ + 1) % 3]",
        PLAIN,
    );
    let r = var(&rec, "r");
    let VarRepr::Record(fields) = &r.repr else {
        panic!("{:?}", r.repr);
    };
    assert_eq!(fields[0], ("a".to_string(), int(0, 2, 2)));
    let (b, VarRepr::Enum { values, bits }) = &fields[1] else {
        panic!("{:?}", fields[1]);
    };
    assert_eq!((b.as_str(), shown(values)), ("b", vec!["\"x\"".into()]));
    assert_eq!((*bits, r.bit_width()), (Width::ZERO, Width::new(2)));
    let fun = plan_of(
        "Fun",
        "EXTENDS Naturals\nCONSTANT P\nVARIABLE f\nInit == f = [p \\in P |-> 0]\n\
         Next == \\E p \\in P : f' = [f EXCEPT ![p] = 1 - @]",
        "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\n",
    );
    let f = var(&fun, "f");
    let VarRepr::Function { keys, range } = &f.repr else {
        panic!("{:?}", f.repr);
    };
    assert_eq!(shown(keys), ["p1", "p2"]);
    assert_eq!((&**range, f.bit_width()), (&int(0, 1, 1), Width::new(2)));
    let strs = plan_of(
        "Strs",
        "VARIABLE s\nInit == s = \"a\"\nNext == s' = IF s = \"a\" THEN \"b\" ELSE \"a\"",
        PLAIN,
    );
    let VarRepr::Enum { values, bits } = &var(&strs, "s").repr else {
        panic!("{:?}", var(&strs, "s").repr);
    };
    assert_eq!(
        (shown(values), *bits),
        (vec!["\"a\"".into(), "\"b\"".into()], Width::new(1))
    );
    let mixed = |name: &str, first: &str, second: &str| {
        Case::new(
            name,
            &format!(
                "VARIABLE m\nInit == m = [t |-> \"a\"]\n\
                 Next == m' = IF m.t = \"a\" THEN [t |-> \"b\", v |-> {first}] \
                              ELSE IF m.t = \"b\" THEN [t |-> \"c\", v |-> {second}] \
                              ELSE [t |-> \"a\"]"
            ),
            PLAIN,
        )
    };
    let rows = mixed("Rows", "1", "2");
    assert_eq!(decline_for(&rows, GPU), None);
    let plan = plan_with(rows);
    let VarRepr::Enum { values, .. } = &var(&plan, "m").repr else {
        panic!("{:?}", var(&plan, "m").repr);
    };
    assert_eq!(
        shown(values),
        [
            r#"[t |-> "a"]"#,
            r#"[t |-> "b", v |-> 1]"#,
            r#"[t |-> "c", v |-> 2]"#
        ]
    );
    let nested = mixed("Nested", "[x |-> 1]", "[y |-> 1]");
    assert_eq!(
        decline_for(&nested, GPU).as_ref().map(Decline::from),
        Some(Decline::Interned)
    );
    let plan = plan_with(nested);
    assert!(matches!(var(&plan, "m").repr, VarRepr::Interned));
}

#[test]
fn layouts_keep_every_leaf_within_one_word() {
    // a 1-bit Boolean and two 32-bit integers: the second integer would span bits 33..65, so
    // it starts the next word
    let wide = Case::new(
        "Wide",
        "EXTENDS Integers\nVARIABLES b, x, y\nInit == b = FALSE /\\ x = 0 /\\ y = 0\n\
         Next == \\E d \\in {-1, 1} : b' = ~b /\\ x' = x + d /\\ y' = y - d",
        PLAIN,
    );
    let plan = plan_with(wide.tlc_ints());
    let placed: Vec<_> = (plan.schema.vars.iter())
        .map(|v| (v.name.as_str(), v.bit_offset().bits(), v.bit_width().bits()))
        .collect();
    assert_eq!(placed, [("b", 0, 1), ("x", 1, 32), ("y", 33, 63)]);
    assert_eq!(
        (plan.schema.total_bits, plan.schema.state_words),
        (Width::new(96), 2)
    );
    // a variable with one value takes no bits, and the state still has a word
    let single = plan_of(
        "Single",
        "VARIABLE x\nInit == x = \"only\"\nNext == x' = x",
        PLAIN,
    );
    assert_eq!(var(&single, "x").bit_width(), Width::ZERO);
    assert_eq!(
        (single.schema.total_bits, single.schema.state_words),
        (Width::ZERO, 1)
    );
}

/// The first bit of each variable of `plan`, and the state's words
fn places(plan: &LayoutPlan) -> (Vec<(&str, u32)>, u64) {
    let at = (plan.schema.vars.iter()).map(|v| (v.name.as_str(), v.bit_offset().bits()));
    (at.collect(), plan.schema.state_words)
}

#[test]
fn a_wide_set_goes_first_only_where_that_saves_a_word() {
    let body = |last: u32| {
        format!(
            "EXTENDS Naturals\nVARIABLES a, sent, b\n\
             All == (0..9) \\X (0..{last})\n\
             Init == a = FALSE /\\ sent = {{}} /\\ b = FALSE\n\
             Next == \\E m \\in All : sent' = sent \\cup {{m}} /\\ a' = ~a /\\ b' = ~b"
        )
    };
    // 130 members end 2 bits into their third word, which has room for the Booleans
    let moved = plan_of("WideFirst", &body(12), PLAIN);
    assert_eq!(
        places(&moved),
        (vec![("a", 130), ("sent", 0), ("b", 131)], 3)
    );
    // 150 members leave room too, and the variables keep their order in the schema
    let more = plan_of("WideMore", &body(14), PLAIN);
    assert_eq!(
        places(&more),
        (vec![("a", 150), ("sent", 0), ("b", 151)], 3)
    );
    // 70 members with both Booleans after them: as declared, `a` would need a word of its own
    let small = plan_of("WideSmall", &body(6), PLAIN);
    assert_eq!(places(&small), (vec![("a", 70), ("sent", 0), ("b", 71)], 2));
}

#[test]
fn a_layout_that_saves_no_word_keeps_the_declared_order() {
    let declared = plan_of(
        "WideLast",
        "EXTENDS Naturals\nVARIABLES sent, a\n\
         All == (0..9) \\X (0..12)\n\
         Init == a = FALSE /\\ sent = {}\n\
         Next == \\E m \\in All : sent' = sent \\cup {m} /\\ a' = ~a",
        PLAIN,
    );
    assert_eq!(places(&declared), (vec![("sent", 0), ("a", 130)], 3));
}

#[test]
fn a_decision_says_what_its_bounds_rest_on_and_what_they_lose() {
    let plan = plan_of(
        "Evidence",
        "EXTENDS Naturals, Sequences\nVARIABLES on, n, q\n\
         Init == on = FALSE /\\ n = 0 /\\ q = <<>>\n\
         Next == on' = ~on /\\ n' = n + 1 /\\ q' = Append(q, on)",
        PLAIN,
    );
    let on = var(&plan, "on");
    assert_eq!(
        (on.proof, on.reason, on.losses()),
        (BoundProof::Settled, Reason::Packed, vec![])
    );
    let n = var(&plan, "n");
    let VarRepr::Int { min, max, .. } = n.repr else {
        panic!("{n:?}")
    };
    assert_eq!((n.proof, n.reason), (BoundProof::Widened, Reason::Packed));
    let open = Loss {
        at: vec![],
        kind: LossKind::OpenInteger { min, max },
    };
    assert_eq!(n.losses(), [open]);
    let q = var(&plan, "q");
    let VarRepr::Seq { max_len: room, .. } = q.repr else {
        panic!("{q:?}")
    };
    assert_eq!(q.proof, BoundProof::Widened);
    let open = Loss {
        at: vec![],
        kind: LossKind::OpenSequence { room },
    };
    assert_eq!(q.losses(), [open]);
}

/// The decline of `case` for `request`
fn decline_for(case: &Case, request: CompileRequest) -> Option<DeclineReason> {
    case.with_input(request, |input| {
        let layout = analyze(input, CompileOptions::default())
            .and_then(|facts| infer_schema(facts).map_err(Into::into).and_then(specialize));
        match layout {
            Ok(_) => None,
            Err(warpspec_gen::pipeline::lower::LowerError::Declined(why)) => Some(why),
            Err(other) => panic!("{other}"),
        }
    })
}

#[test]
fn effects_compile_on_the_cpu_and_decline_elsewhere() {
    let effects = Case::new(
        "Effects",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 3 /\\ TLCSet(1, x) /\\ PrintT(\"tick\")",
        PLAIN,
    );
    assert_eq!(decline_for(&effects, RUNTIME), None);
    // TLC evaluates a fairness action in its liveness pass, which the search has no part in
    let fair = Case::new(
        "FairPrint",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
         Live == <>(x = 1)\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next /\\ PrintT(\"fair\"))",
        "SPECIFICATION Spec\nPROPERTY Live\n",
    );
    for (case, request) in [
        (&effects, GPU),
        (&effects, PURE),
        (&fair, RUNTIME),
        (&fair, PURE),
    ] {
        let why = decline_for(case, request);
        assert!(
            matches!(why, Some(DeclineReason::UnsupportedEffect { .. })),
            "{request:?}: {why:?}"
        );
    }
}

#[test]
fn a_verdict_is_refused_where_an_active_check_is_not_compiled() {
    let body = "EXTENDS Naturals, TLC\nCONSTANTS a, b\nVARIABLE x\nInit == x = 0\n\
                Next == x' = (x + 1) % 3\nReaches == []<>(x = 0)\nKey == x\n\
                Sym == Permutations({a, b})";
    let cfg = |reduced: &str| {
        format!("CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nPROPERTY Reaches\n{reduced}")
    };
    let plain = Case::new("Verdict", body, &cfg(""));
    assert_eq!(decline_for(&plain, RUNTIME), None);
    // a cycle of orbits seen through a view need not be a behavior
    let both = Case::new("Verdict", body, &cfg("VIEW Key\nSYMMETRY Sym\n"));
    let reaches = DeclineReason::UncompiledTemporal {
        name: "Reaches".into(),
    };
    assert_eq!(decline_for(&both, RUNTIME), Some(reaches));
    // the identity alone merges nothing, so the graph of views answers as under no SYMMETRY
    let still = Case::new(
        "Verdict",
        &body.replace("Permutations({a, b})", "Permutations({a})"),
        &cfg("VIEW Key\nSYMMETRY Sym\n"),
    );
    assert_eq!(decline_for(&still, RUNTIME), None);
}

#[test]
fn a_reachable_startup_value_without_a_canonical_form_declines() {
    // TLC keeps `Permutations`' set unnormalized, so its order is the heap's
    let sym = Case::new(
        "Sym",
        "EXTENDS TLC\nCONSTANT P\nVARIABLE y\nPerms == Permutations(P)\n\
         Init == Perms # {} /\\ y \\in P\nNext == \\E p \\in P : y' = p",
        "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nSYMMETRY Perms\n",
    );
    let why = decline_for(&sym, RUNTIME);
    assert!(
        matches!(&why, Some(DeclineReason::StartupAdmission { slot, .. }) if slot == "definition Perms"),
        "{why:?}"
    );
}

#[test]
fn a_check_of_no_variables_never_reaches_the_compiler() {
    // TLC refuses a constant initial predicate as it reads the cfg, so no compiler input has an
    // empty state
    let dir = tempfile::tempdir().expect("a spec directory");
    let spec = dir.path().join("NoVars.tla");
    let conf = dir.path().join("NoVars.cfg");
    let text = "---- MODULE NoVars ----\nInit == TRUE\nNext == TRUE\n====\n";
    std::fs::write(&spec, text).expect("write");
    std::fs::write(&conf, PLAIN).expect("write");
    let config = RunConfig::recorded(Options::default(), Limits::default());
    let err = startup(&spec, &conf, config, |_| Ok(())).expect_err("startup refuses the check");
    let why = "The initial predicate Init cannot be a constant.";
    assert_eq!(
        err,
        Stop::Config(ConfigError::new(ConfigFault::IsConstant, why))
    );
}

#[test]
fn the_pipeline_passes_never_name_the_staging_value_crate() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/pipeline");
    let mut stack = vec![root];
    let mut files = 0;
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).expect("read the pipeline sources") {
            let path = entry.expect("a directory entry").path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "rs") {
                files += 1;
                let text = std::fs::read_to_string(&path).expect("read a pipeline source");
                assert!(
                    !text.contains("warpspec_tlc_value"),
                    "{} names warpspec_tlc_value",
                    path.display()
                );
            }
        }
    }
    assert!(files >= 10, "found only {files} pipeline sources");
}
