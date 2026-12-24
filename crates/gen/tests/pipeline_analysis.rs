//! The analysis and schema passes on real specs: each spec runs startup once in the reference
//! machine, and the compiler passes read the frozen `CompilerInput` it hands over

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;

use warpspec_gen::pipeline::analysis::{Proof, analyze};
use warpspec_gen::pipeline::schema::{OPEN_LEN, infer_schema};
use warpspec_gen::pipeline::{
    Analysis, Bounds, CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
    ExprClass, LayoutPlan, OpFacts, ProbePlatform, RecursionKind, Sort, VarLayout, VarRepr, Width,
};
use warpspec_interp::{
    CompilerInput, Limits, Options, RunConfig, StartupOutcome, Stop, Verdict, startup,
};
use warpspec_sema::{IntegerPolicy, hir::OpId};
use warpspec_value::canon::CanonValue;
use warpspec_value::error::ResourceStop;

/// Runs startup on the module `tla` under `cfg` and calls `check` on the compiler input it
/// freezes for a CPU verdict model granted the runtime's effects, failing the test with
/// `check`'s panic, if any
fn with_input(tla: &str, cfg: &str, check: impl FnOnce(&CompilerInput<'_>) + Send) {
    with_input_for(RUNTIME, tla, cfg, check);
}

/// Runs startup on the module `tla` under `cfg` and calls `check` on the compiler input it
/// freezes for `request`, failing the test with `check`'s panic, if any
fn with_input_for(
    request: CompileRequest,
    tla: &str,
    cfg: &str,
    check: impl FnOnce(&CompilerInput<'_>) + Send,
) {
    with_policy(request, IntegerPolicy::Math, tla, cfg, check);
}

fn with_policy(
    request: CompileRequest,
    integers: IntegerPolicy,
    tla: &str,
    cfg: &str,
    check: impl FnOnce(&CompilerInput<'_>) + Send,
) {
    let name = tla
        .split_whitespace()
        .skip_while(|w| *w != "MODULE")
        .nth(1)
        .expect("a module header");
    let dir = tempfile::tempdir().expect("a spec directory");
    let spec = dir.path().join(format!("{name}.tla"));
    let conf = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&spec, tla).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the cfg");
    let outcome = startup(
        &spec,
        &conf,
        RunConfig::recorded(
            Options {
                integers,
                ..Options::default()
            },
            Limits::default(),
        ),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                return Ok(Err("startup settled the check".to_string()));
            };
            let snap = match ready.snapshot() {
                Ok(s) => s.clone(),
                Err(d) => return Ok(Err(format!("no snapshot: {d}"))),
            };
            let input = match snap.compiler_input(request) {
                Ok(i) => i,
                Err(d) => return Ok(Err(format!("no compiler input: {d}"))),
            };
            Ok(
                catch_unwind(AssertUnwindSafe(|| check(&input))).map_err(|p| {
                    p.downcast_ref::<String>()
                        .cloned()
                        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                        .unwrap_or_else(|| "the check panicked".into())
                }),
            )
        },
    )
    .expect("startup runs");
    if let Err(why) = outcome {
        panic!("{why}");
    }
}

/// A module named `name` with `body` between its header and footer
fn module(name: &str, body: &str) -> String {
    format!("---- MODULE {name} ----\n{body}\n====\n")
}

/// Both passes on `input`, failing the test where either declines
fn compile(input: &CompilerInput<'_>, opts: &CompileOptions) -> (Analysis, LayoutPlan) {
    let solved = analyze(input, *opts).unwrap_or_else(|d| panic!("analysis declined: {d:?}"));
    let layout = infer_schema(solved).unwrap_or_else(|d| panic!("schema declined: {d:?}"));
    (layout.solved().analysis().clone(), layout.plan().clone())
}

/// The default options, under which each pass reads its purpose and target from the input
fn probe() -> CompileOptions {
    CompileOptions::default()
}

/// A probe for a GPU, which grants no runtime effect
const GPU: CompileRequest = CompileRequest::probe(ProbePlatform::Gpu);

/// A CPU probe, which runs with no effects as a speculative run does
const PURE: CompileRequest = CompileRequest::probe(ProbePlatform::Cpu);

/// A verdict model for a CPU backend granted the runtime's effects
const RUNTIME: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));

/// The operator the spec defines as `name`
fn op(input: &CompilerInput<'_>, name: &str) -> OpId {
    input
        .program
        .ops
        .iter()
        .find(|(_, d)| d.name == name)
        .map(|(id, _)| id)
        .unwrap_or_else(|| panic!("no operator {name}"))
}

/// The class and recursion kind of the operator `name`
fn op_facts(
    input: &CompilerInput<'_>,
    a: &Analysis,
    name: &str,
) -> (Option<ExprClass>, RecursionKind) {
    let id = op(input, name).index();
    (a.op_facts[id].class(), a.op_recursion[id])
}

/// The layout of the variable `name`
fn var<'p>(plan: &'p LayoutPlan, name: &str) -> &'p VarLayout {
    plan.schema
        .vars
        .iter()
        .find(|v| v.name == name)
        .unwrap_or_else(|| panic!("no variable {name}"))
}

/// Values as TLC prints them
fn shown(values: &[CanonValue]) -> Vec<String> {
    values.iter().map(ToString::to_string).collect()
}

fn closed(min: i64, max: i64) -> Bounds {
    Bounds::IntRange {
        min,
        max,
        open_low: false,
        open_high: false,
    }
}

fn int(min: i64, max: i64, bits: u32) -> VarRepr {
    VarRepr::Int {
        min,
        max,
        bits: Width::new(bits),
    }
}

fn with(f: impl FnOnce(&mut CompileOptions)) -> CompileOptions {
    let mut opts = probe();
    f(&mut opts);
    opts
}

const PLAIN: &str = "INIT Init\nNEXT Next\n";

#[test]
fn hour_clock_is_value_pure_with_a_four_bit_hour() {
    let tla = module(
        "HourClock",
        "EXTENDS Naturals\nVARIABLE hr\nHCini == hr \\in (1 .. 12)\n\
         HCnxt == hr' = IF hr # 12 THEN hr + 1 ELSE 1\nHC == HCini /\\ [][HCnxt]_hr",
    );
    with_input(&tla, "INIT HCini\nNEXT HCnxt\n", |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "HCini").0, Some(ExprClass::ValuePure));
        assert_eq!(op_facts(input, &a, "HCnxt").0, Some(ExprClass::ValuePure));
        // the search never evaluates `HC`, so nothing about it is proven, not even that it
        // performs no effect
        let hc = op(input, "HC").index();
        assert_eq!(a.op_facts[hc], OpFacts::Unsolved);
        assert_eq!(a.op_facts[hc].effects(), None);
        assert!(!a.expr_classes.is_empty());
        assert!(a.expr_classes.values().all(|c| *c == ExprClass::ValuePure));
        assert!(
            a.op_recursion
                .iter()
                .all(|r| *r == RecursionKind::NonRecursive)
        );
        assert!(!a.uses_runtime_effects);
        assert!(a.gpu_eligible);
        let hr = var(&plan, "hr");
        assert_eq!(hr.sort, Sort::Int);
        assert_eq!(hr.bounds, closed(1, 12));
        assert_eq!(hr.repr, int(1, 12, 4));
        assert_eq!((hr.bit_offset, hr.bit_width), (Width::ZERO, Width::new(4)));
        assert_eq!(plan.schema.state_words, 1);
        assert_eq!(plan.schema.total_bits, Width::new(4));
        assert!(!plan.schema.uses_intern);
        assert_eq!(plan.view, None);
        assert!(!plan.has_symmetry && !plan.has_constraints);
        // no PROPERTY is active, so there is no liveness to check
        assert!(!plan.has_liveness);
    });
}

#[test]
fn die_hard_jugs_are_explored_exactly_and_never_overflow() {
    let tla = module(
        "DieHard",
        "EXTENDS Naturals\nVARIABLES big, small\n\
         TypeOK == small \\in 0..3 /\\ big \\in 0..5\nInit == big = 0 /\\ small = 0\n\
         FillSmallJug == small' = 3 /\\ big' = big\nFillBigJug == big' = 5 /\\ small' = small\n\
         EmptySmallJug == small' = 0 /\\ big' = big\nEmptyBigJug == big' = 0 /\\ small' = small\n\
         Min(m,n) == IF m < n THEN m ELSE n\n\
         SmallToBig == big' = Min(big + small, 5) /\\ small' = small - (big' - big)\n\
         BigToSmall == small' = Min(big + small, 3) /\\ big' = big - (small' - small)\n\
         Next == FillSmallJug \\/ FillBigJug \\/ EmptySmallJug \\/ EmptyBigJug \\/ \
         SmallToBig \\/ BigToSmall",
    );
    with_input(&tla, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n", |input| {
        let (a, plan) = compile(input, &probe());
        // the 16 reachable states are explored one by one, so every pour stays within the
        // jugs and no operation can pass TLC's 32 bits
        for pure in [
            "Init",
            "FillSmallJug",
            "FillBigJug",
            "EmptySmallJug",
            "Min",
            "SmallToBig",
            "BigToSmall",
            "Next",
        ] {
            assert_eq!(
                op_facts(input, &a, pure).0,
                Some(ExprClass::ValuePure),
                "{pure}"
            );
        }
        let big = var(&plan, "big");
        assert_eq!(big.sort, Sort::Int);
        assert_eq!(big.bounds, closed(0, 5));
        assert_eq!(big.repr, int(0, 5, 3));
        let small = var(&plan, "small");
        assert_eq!(small.bounds, closed(0, 3));
        assert_eq!(small.repr, int(0, 3, 2));
        assert_eq!(
            (small.bit_offset, small.bit_width),
            (Width::new(3), Width::new(2))
        );
        assert_eq!(plan.schema.total_bits, Width::new(5));
    });
}

#[test]
fn a_let_bound_tuple_applied_in_range_is_value_pure() {
    let tla = module(
        "Repro",
        "VARIABLE y\nInit == y = 0\nNext == LET a == <<0>> IN\n        \
         IF y = 0 /\\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]\nTypeOK == y \\in {0, 1}",
    );
    with_input(&tla, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n", |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(
            op_facts(input, &a, "Next"),
            (Some(ExprClass::ValuePure), RecursionKind::NonRecursive)
        );
        assert!(a.expr_classes.values().all(|c| *c == ExprClass::ValuePure));
        let y = var(&plan, "y");
        assert_eq!(y.bounds, closed(0, 1));
        assert_eq!(y.repr, int(0, 1, 1));
    });
}

#[test]
fn reachable_tlc_errors_are_value_faults_the_compiler_keeps() {
    let div = module(
        "DivZero",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = IF x < 3 THEN x + 1 ELSE x \\div (x - x)",
    );
    let head = module(
        "HeadEmpty",
        "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\n\
         Next == x' = IF x < 2 THEN x + 1 ELSE Head(<<>>)",
    );
    for (tla, max) in [(div, 3), (head, 2)] {
        with_input(&tla, PLAIN, |input| {
            let (a, plan) = compile(input, &probe());
            assert_eq!(op_facts(input, &a, "Init").0, Some(ExprClass::ValuePure));
            assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValueFault));
            assert!(a.expr_classes.values().any(|c| *c == ExprClass::ValueFault));
            assert!(a.gpu_eligible);
            let x = var(&plan, "x");
            assert_eq!(x.bounds, closed(0, max));
            assert_eq!(x.repr, int(0, max, 2));
        });
    }
}

#[test]
fn identity_sensitive_operations_decline_at_their_operator() {
    // TLC compares an integer with a string as an error (exit 75), which every state reaches
    let mixed = module(
        "Mixed",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = IF x = \"a\" THEN 1 ELSE (x + 1) % 3",
    );
    with_input(&mixed, PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValueFault));
        assert_eq!(var(&plan, "x").bounds, closed(0, 0));
    });
    // TLC prints a record by its Java class, which a canonical record does not keep
    let printed = module(
        "RecStr",
        "EXTENDS Naturals, TLC\nVARIABLES r, s\nInit == r = [a |-> 0] /\\ s = \"\"\n\
         Next == r' = [r EXCEPT !.a = 1 - @] /\\ s' = ToString(r)",
    );
    with_input(&printed, PLAIN, |input| {
        let next = op(input, "Next");
        match analyze(input, probe()) {
            Err(DeclineReason::IdentitySensitive { op, expr, .. }) => {
                assert_eq!(op, Some(next));
                assert!(expr.is_some());
            }
            other => panic!("expected an identity-sensitive decline, got {other:?}"),
        }
    });
}

#[test]
fn a_reachable_startup_value_without_a_canonical_form_declines() {
    // TLC keeps `Permutations`' set unnormalized, so its order is the heap's
    let tla = module(
        "Sym",
        "EXTENDS TLC\nCONSTANT P\nVARIABLE y\nPerms == Permutations(P)\n\
         Init == Perms # {} /\\ y \\in P\nNext == \\E p \\in P : y' = p",
    );
    let cfg = "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nSYMMETRY Perms\n";
    with_input(&tla, cfg, |input| match analyze(input, probe()) {
        Err(DeclineReason::StartupAdmission { slot, .. }) => {
            assert_eq!(slot, "definition Perms");
        }
        other => panic!("expected a startup admission decline, got {other:?}"),
    });
}

#[test]
fn effects_compile_on_the_cpu_and_decline_elsewhere() {
    let tla = module(
        "Effects",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 3 /\\ TLCSet(1, x) /\\ PrintT(\"tick\")",
    );
    with_input(&tla, PLAIN, |input| {
        let next = op(input, "Next");
        let (a, plan) = compile(input, &probe());
        assert_eq!(a.op_facts[next.index()].class(), Some(ExprClass::Effectful));
        let effects = a.op_facts[next.index()]
            .effects()
            .expect("a solved operator");
        assert!(effects.writes_registers && effects.prints);
        assert!(!effects.writes_files && !effects.reads_seen_states && !effects.unknown_call);
        assert!(a.uses_runtime_effects);
        assert!(!a.gpu_eligible);
        assert_eq!(var(&plan, "x").repr, int(0, 2, 2));
    });
    // the target comes from the input, so the same options decline where it grants no effect
    for request in [GPU, PURE] {
        with_input_for(request, &tla, PLAIN, |input| {
            let next = op(input, "Next");
            match analyze(input, probe()) {
                Err(DeclineReason::UnsupportedEffect { op, .. }) => assert_eq!(op, Some(next)),
                other => panic!("expected an effect decline under {request:?}, got {other:?}"),
            }
        });
    }
}

#[test]
fn open_integers_take_room_from_the_integer_options() {
    let tla = module(
        "Grow",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1",
    );
    with_input(&tla, PLAIN, |input| {
        // the default room is 2^5 - 1 values past the open side's seed: 0..36 in 6 bits;
        // each addition must fit the compiled representation
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValueFault));
        let x = var(&plan, "x");
        assert_eq!(
            x.bounds,
            Bounds::IntRange {
                min: 0,
                max: 261,
                open_low: false,
                open_high: true
            }
        );
        assert_eq!(x.repr, int(0, 292, 9));
        let (_, plan) = compile(input, &with(|o| o.int_bits = Some(3)));
        assert_eq!(var(&plan, "x").repr, int(0, 268, 9));
    });
    with_policy(RUNTIME, IntegerPolicy::Tlc32, &tla, PLAIN, |input| {
        // TLC's own range reaches i32::MAX
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValueFault));
        assert_eq!(var(&plan, "x").repr, int(0, i64::from(i32::MAX), 31));
    });
}

#[test]
fn a_state_constraint_bounds_the_kept_states() {
    let tla = module(
        "Counter",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nBound == x < 10",
    );
    with_input(&tla, "INIT Init\nNEXT Next\nCONSTRAINT Bound\n", |input| {
        let (_, plan) = compile(input, &probe());
        // a successor of a kept state reaches 10 before the constraint prunes it
        let x = var(&plan, "x");
        assert_eq!(x.bounds, closed(0, 10));
        assert_eq!(x.repr, int(0, 10, 4));
        assert!(plan.has_constraints && plan.has_pruned_checks);
        assert!(!plan.has_action_constraints);
    });
}

#[test]
fn sequences_take_their_guarded_or_optioned_length() {
    let queue = module(
        "Queue",
        "EXTENDS Naturals, Sequences\nVARIABLE q\nInit == q = <<>>\n\
         Next == Len(q) < 3 /\\ q' = Append(q, Len(q) + 1)",
    );
    with_input(&queue, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let q = var(&plan, "q");
        assert_eq!(q.sort, Sort::Seq(Box::new(Sort::Int)));
        assert_eq!(
            q.bounds,
            Bounds::SeqLen {
                max_len: 3,
                elem: Box::new(closed(1, 3))
            }
        );
        assert_eq!(
            q.repr,
            VarRepr::Seq {
                max_len: 3,
                elem: Box::new(int(1, 3, 2)),
                word_bits: Width::new(2)
            }
        );
        // three 2-bit elements and a 2-bit length
        assert_eq!(q.bit_width, Width::new(8));
    });
    let open = module(
        "SeqOpen",
        "EXTENDS Naturals, Sequences\nVARIABLE q\nInit == q = <<>>\nNext == q' = Append(q, 1)",
    );
    with_input(&open, PLAIN, |input| {
        let (_, plan) = compile(input, &with(|o| o.seq_words = Some(2)));
        let q = var(&plan, "q");
        assert_eq!(
            q.bounds,
            Bounds::SeqLen {
                max_len: OPEN_LEN,
                elem: Box::new(closed(1, 1))
            }
        );
        let VarRepr::Seq { max_len, .. } = q.repr else {
            panic!("expected a sequence, got {:?}", q.repr);
        };
        assert_eq!(max_len, 128);
    });
}

#[test]
fn sets_pack_as_bitsets_over_small_universes_and_sparse_sets_otherwise() {
    let bag = module(
        "Bag",
        "EXTENDS Naturals\nVARIABLE s\nInit == s = {}\nNext == \\E e \\in 1..4 : s' = s \\cup {e}",
    );
    with_input(&bag, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let s = var(&plan, "s");
        assert_eq!(s.sort, Sort::Set(Box::new(Sort::Int)));
        assert_eq!(
            s.bounds,
            Bounds::SetCap {
                max_len: 4,
                elem: Box::new(closed(1, 4))
            }
        );
        let VarRepr::BitSet { universe, bits } = &s.repr else {
            panic!("expected a bitset, got {:?}", s.repr);
        };
        assert_eq!(shown(universe), ["1", "2", "3", "4"]);
        assert_eq!(*bits, Width::new(4));
    });
    // the guard stops `s` at {0, 1, 2}, which the exact search sees
    let guarded = module(
        "Guarded",
        "EXTENDS Naturals, FiniteSets\nVARIABLES s, n\nInit == s = {} /\\ n = 0\n\
         Next == Cardinality(s) < 3 /\\ n' = n + 1 /\\ s' = s \\cup {n}",
    );
    with_input(&guarded, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let s = var(&plan, "s");
        let VarRepr::BitSet { universe, bits } = &s.repr else {
            panic!("expected a bitset, got {:?}", s.repr);
        };
        assert_eq!(shown(universe), ["0", "1", "2"]);
        assert_eq!(*bits, Width::new(3));
        assert_eq!(s.bit_width, Width::new(3));
    });
    let spread = module(
        "Spread",
        "EXTENDS Naturals\nVARIABLES s, n\nInit == s = {} /\\ n = 0\n\
         Next == n' = n + 1 /\\ s' = s \\cup {n}",
    );
    with_input(&spread, PLAIN, |input| {
        for (opts, want) in [(probe(), 16), (with(|o| o.set_cap = Some(5)), 5)] {
            let (_, plan) = compile(input, &opts);
            let s = var(&plan, "s");
            let VarRepr::SparseSet { cap, .. } = s.repr else {
                panic!("expected a sparse set, got {:?}", s.repr);
            };
            assert_eq!(cap, want);
        }
    });
}

#[test]
fn records_functions_and_strings_pack_and_mixed_shapes_intern() {
    let rec = module(
        "Rec",
        "EXTENDS Naturals\nVARIABLE r\nInit == r = [a |-> 0, b |-> \"x\"]\n\
         Next == r' = [r EXCEPT !.a = (@ + 1) % 3]",
    );
    with_input(&rec, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let r = var(&plan, "r");
        let VarRepr::Record(fields) = &r.repr else {
            panic!("expected a record, got {:?}", r.repr);
        };
        assert_eq!(fields[0], ("a".to_string(), int(0, 2, 2)));
        let (b, VarRepr::Enum { values, bits }) = &fields[1] else {
            panic!("expected an enum field, got {:?}", fields[1]);
        };
        assert_eq!(
            (b.as_str(), shown(values)),
            ("b", vec!["\"x\"".to_string()])
        );
        assert_eq!(*bits, Width::ZERO);
        assert_eq!(r.bit_width, Width::new(2));
    });
    let fun = module(
        "Fun",
        "EXTENDS Naturals\nCONSTANT P\nVARIABLE f\nInit == f = [p \\in P |-> 0]\n\
         Next == \\E p \\in P : f' = [f EXCEPT ![p] = 1 - @]",
    );
    with_input(
        &fun,
        "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\n",
        |input| {
            let (a, plan) = compile(input, &probe());
            assert!(
                a.op_facts
                    .iter()
                    .all(|f| f.class() == Some(ExprClass::ValuePure))
            );
            let f = var(&plan, "f");
            assert_eq!(
                f.sort,
                Sort::Function {
                    dom: Box::new(Sort::Model),
                    range: Box::new(Sort::Int)
                }
            );
            let VarRepr::Function { keys, range } = &f.repr else {
                panic!("expected a function, got {:?}", f.repr);
            };
            assert_eq!(shown(keys), ["p1", "p2"]);
            assert_eq!(**range, int(0, 1, 1));
            assert_eq!(f.bit_width, Width::new(2));
        },
    );
    let strs = module(
        "Strs",
        "VARIABLE s\nInit == s = \"a\"\nNext == s' = IF s = \"a\" THEN \"b\" ELSE \"a\"",
    );
    with_input(&strs, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let s = var(&plan, "s");
        assert_eq!(s.sort, Sort::Str);
        let VarRepr::Enum { values, bits } = &s.repr else {
            panic!("expected an enum, got {:?}", s.repr);
        };
        assert_eq!(shown(values), ["\"a\"", "\"b\""]);
        assert_eq!(*bits, Width::new(1));
    });
    let hetero = module(
        "Hetero",
        "VARIABLE m\nInit == m = [t |-> \"a\"]\n\
         Next == m' = IF m.t = \"a\" THEN [t |-> \"b\", v |-> 1] ELSE [t |-> \"a\"]",
    );
    with_input(&hetero, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let m = var(&plan, "m");
        assert_eq!(m.sort, Sort::Dynamic);
        assert_eq!(m.bounds, Bounds::Dynamic);
        assert_eq!(m.repr, VarRepr::Interned);
        assert_eq!(m.bit_width, Width::new(32));
        assert!(plan.schema.uses_intern);
    });
    with_input_for(GPU, &hetero, PLAIN, |input| {
        let solved = analyze(input, probe()).expect("the analysis admits a GPU target");
        match infer_schema(solved) {
            Err(DeclineReason::InternedHandle {
                variable: Some((var, name)),
            }) => {
                assert_eq!((var.index(), name.as_str()), (0, "m"));
            }
            other => panic!("expected an arena decline on the GPU, got {other:?}"),
        }
    });
}

#[test]
fn a_view_gets_its_own_schema_and_fairness_alone_marks_no_liveness() {
    let tla = module(
        "Viewed",
        "EXTENDS Naturals\nCONSTANT P\nVARIABLES x, y\nInit == x = 0 /\\ y \\in P\n\
         Next == x' = (x + 1) % 5 /\\ \\E p \\in P : y' = p\nV == <<x % 2, y>>\n\
         Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)\nLive == <>(x = 0)",
    );
    // no temporal PROPERTY is active, so nothing reads the fairness
    let cfg = "CONSTANT P = {p1, p2}\nSPECIFICATION Spec\nVIEW V\n";
    with_input(&tla, cfg, |input| {
        let (_, plan) = compile(input, &probe());
        assert_eq!(var(&plan, "x").repr, int(0, 4, 3));
        let y = var(&plan, "y");
        let VarRepr::Enum { values, bits } = &y.repr else {
            panic!("expected an enum, got {:?}", y.repr);
        };
        assert_eq!(shown(values), ["p1", "p2"]);
        assert_eq!(*bits, Width::new(1));
        let view = plan.view.as_ref().expect("a VIEW schema");
        let [key] = view.vars.as_slice() else {
            panic!("expected one VIEW slot, got {:?}", view.vars);
        };
        assert_eq!(key.sort, Sort::Tuple(vec![Sort::Int, Sort::Model]));
        let VarRepr::Tuple(parts) = &key.repr else {
            panic!("expected a tuple, got {:?}", key.repr);
        };
        assert_eq!(parts[0], int(0, 1, 1));
        assert_eq!(key.bit_width, Width::new(2));
        assert!(!plan.has_liveness);
        assert!(!plan.has_symmetry && !plan.has_constraints);
    });
}

#[test]
fn recursion_compiles_only_in_the_shapes_that_end_where_tlc_ends() {
    let tla = module(
        "Loops",
        "EXTENDS Naturals, Sequences\nVARIABLE x\n\
         RECURSIVE Count(_, _)\nCount(s, n) == IF s = <<>> THEN n ELSE Count(Tail(s), n + 1)\n\
         fact[n \\in 0..5] == IF n = 0 THEN 1 ELSE n * fact[n - 1]\n\
         RECURSIVE F(_, _)\nF(n, acc) == IF n <= 0 THEN acc ELSE F(n - 1, acc + 1)\n\
         Init == x = fact[2] - 2\nNext == x' = (Count(<<x, x>>, 0) + fact[3] + F(2, 0)) % 4",
    );
    with_input(&tla, PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        // each self-call shrinks one parameter on one measure: the sequence by `Tail`, the
        // guarded integer by one, and the function's argument within its finite domain
        assert_eq!(op_facts(input, &a, "Count").1, RecursionKind::LoopFoldable);
        assert_eq!(
            op_facts(input, &a, "fact!app").1,
            RecursionKind::FiniteDomain
        );
        assert_eq!(op_facts(input, &a, "fact").1, RecursionKind::NonRecursive);
        assert_eq!(op_facts(input, &a, "F").1, RecursionKind::LoopFoldable);
        assert_eq!(op_facts(input, &a, "Next").1, RecursionKind::NonRecursive);
        // every reachable call stays within `fact`'s domain
        assert_eq!(
            op_facts(input, &a, "fact!app").0,
            Some(ExprClass::ValuePure)
        );
        // Init gives 2 - 2 and every step (2 + 6 + 2) % 4
        let x = var(&plan, "x");
        assert_eq!(x.bounds, closed(0, 2));
        assert_eq!(x.repr, int(0, 2, 2));
    });
    let unbounded = module(
        "Unbounded",
        "EXTENDS Naturals\nVARIABLE x\nRECURSIVE G(_)\nG(n) == IF n = 0 THEN 0 ELSE 1 + G(n - 1)\n\
         Init == x = 0\nNext == x' = (G(x - 1) + 1) % 4",
    );
    with_input(&unbounded, PLAIN, |input| {
        let g = op(input, "G");
        match analyze(input, probe()) {
            Err(DeclineReason::UnboundedRecursion { scc, .. }) => assert_eq!(scc, [g]),
            other => panic!("expected an unbounded recursion decline, got {other:?}"),
        }
    });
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

/// The analysis's decline, failing the test where it accepts
fn declined(input: &CompilerInput<'_>, opts: &CompileOptions) -> DeclineReason {
    match analyze(input, *opts) {
        Err(d) => d,
        Ok(_) => panic!("expected the analysis to decline"),
    }
}

/// The class the analysis gives the check's Next root
fn next_root(input: &CompilerInput<'_>, a: &Analysis) -> ExprClass {
    a.expr_classes[&input.plan.next.as_ref().unwrap().id()]
}

const WITH_INV: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn every_action_path_assigns_as_tlc_walks_it() {
    // `\A` takes its instances as conjuncts, a LET action is walked where it is used, and `=>`
    // walks its consequent where the antecedent holds: each assigns `x'`, so `x` grows and
    // `<<7>>[x + 1]` leaves its domain, as TLC reports
    let forall = "Next == \\A i \\in {1} : x' = x + 1";
    let let_action = "Next == LET A == x' = x + 1 IN A";
    for next in [forall, let_action] {
        let tla = module(
            "Grows",
            &format!(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n{next}\nInv == <<7>>[x + 1] = 7"
            ),
        );
        with_input(&tla, WITH_INV, |input| {
            let (a, plan) = compile(input, &probe());
            assert_eq!(
                var(&plan, "x").bounds,
                Bounds::IntRange {
                    min: 0,
                    max: 261,
                    open_low: false,
                    open_high: true
                }
            );
            assert_eq!(op_facts(input, &a, "Inv").0, Some(ExprClass::ValueFault));
        });
    }
    let implies = module(
        "Implies",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == (x < 100 => x' = x + 1) /\\ (x >= 100 => x' = x)\nInv == <<7>>[x + 1] = 7",
    );
    with_input(&implies, WITH_INV, |input| {
        let (a, plan) = compile(input, &probe());
        // each path assigns `x'` once: the guard bounds the increment, and the search
        // sees the 101 states one by one
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
        assert_eq!(var(&plan, "x").bounds, closed(0, 100));
        assert_eq!(op_facts(input, &a, "Inv").0, Some(ExprClass::ValueFault));
    });
    // an unassigned `x \subseteq S` in Init takes every subset of S
    let subsets = module(
        "Subsets",
        "EXTENDS Naturals\nVARIABLE x\nInit == x \\subseteq {1, 2}\nNext == UNCHANGED x",
    );
    with_input(&subsets, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let x = var(&plan, "x");
        assert_eq!(x.sort, Sort::Set(Box::new(Sort::Int)));
        match &x.repr {
            VarRepr::BitSet { universe, .. } => assert_eq!(shown(universe), ["1", "2"]),
            other => panic!("expected a bitset, got {other:?}"),
        }
    });
    // a second `x' = e` on a path tests the first: from x = 1 the step is disabled
    let retest = module(
        "Retest",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1 /\\ x' = 1",
    );
    with_input(&retest, PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(var(&plan, "x").bounds, closed(0, 1));
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
    });
    // a path that leaves a variable unassigned is TLC's error, on the action itself
    let partial = module(
        "Partial",
        "VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = 1 \\/ y' = 2",
    );
    with_input(&partial, PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(next_root(input, &a), ExprClass::ValueFault);
        assert_eq!(var(&plan, "x").bounds, closed(0, 0));
        assert_eq!(var(&plan, "y").bounds, closed(0, 0));
    });
}

#[test]
fn an_operand_of_several_kinds_keeps_every_success() {
    // `T[i]` is 1 or "a"; the string is TLC's error, but 1 + 1 = 2 is reachable
    let tla = module(
        "Mixed",
        "EXTENDS Naturals\nVARIABLE x\nT == <<1, \"a\">>\nInit == x = 0\n\
         Next == \\E i \\in 1..2 : x' = T[i] + 1\nInv == <<7>>[x + 1] = 7",
    );
    with_input(&tla, WITH_INV, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValueFault));
        let Bounds::IntRange { min, max, .. } = var(&plan, "x").bounds else {
            panic!("expected an integer range");
        };
        assert!(
            min <= 0 && max >= 2,
            "{min}..{max} misses a reachable value"
        );
    });
}

#[test]
fn a_recursive_summary_belongs_to_one_call() {
    // `Get` reads `x`, so each state's call computes its own summary
    let tla = module(
        "Stale",
        "EXTENDS Naturals\nVARIABLES x, y\nRECURSIVE Get(_)\n\
         Get(n) == IF n <= 0 THEN x ELSE Get(n - 1)\nInit == x = 0 /\\ y = 0\n\
         Next == x' = (x + 1) % 5 /\\ y' = Get(3)\nInv == <<7>>[y + 1] = 7",
    );
    with_input(&tla, WITH_INV, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Get").1, RecursionKind::LoopFoldable);
        assert_eq!(var(&plan, "y").bounds, closed(0, 4));
        assert_eq!(op_facts(input, &a, "Inv").0, Some(ExprClass::ValueFault));
    });
}

#[test]
fn integer_operators_fault_and_bound_as_tlc_computes_them() {
    // `(-2)^2 = 4` lies between the powers of the base's ends
    let pow = module(
        "Pow",
        "EXTENDS Integers\nVARIABLES x, y\nInit == x \\in 1..3 /\\ y = (-2)^x\n\
         Next == UNCHANGED <<x, y>>",
    );
    with_input(&pow, PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(var(&plan, "y").bounds, closed(-8, 4));
        assert_eq!(op_facts(input, &a, "Init").0, Some(ExprClass::ValuePure));
    });
    // `0^0` is TLC's error
    let zero = module(
        "ZeroPow",
        "EXTENDS Naturals\nVARIABLES x, y\nInit == x \\in 0..1 /\\ y = x ^ x\n\
         Next == UNCHANGED <<x, y>>",
    );
    with_input(&zero, PLAIN, |input| {
        let (a, _) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Init").0, Some(ExprClass::ValueFault));
    });
    // the runtime guard stops this path before the wide sum enters the state
    let over = module(
        "Over",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 2147483600\nNext == x' = x + 100",
    );
    for policy in [IntegerPolicy::Math, IntegerPolicy::Tlc32] {
        with_policy(RUNTIME, policy, &over, PLAIN, |input| {
            let (a, plan) = compile(input, &probe());
            assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValueFault));
            assert_eq!(var(&plan, "x").bounds, closed(2_147_483_600, 2_147_483_600));
        });
    }
    // comparing a string with `<` is TLC's error
    let typed = module(
        "Typed",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = \"a\"\nNext == UNCHANGED x\nInv == x < 3",
    );
    with_input(&typed, WITH_INV, |input| {
        let (a, _) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Inv").0, Some(ExprClass::ValueFault));
    });
    // an overflowing power leaves `x` no value; the passes say so instead of panicking
    let div = module(
        "BigDiv",
        "EXTENDS Integers\nVARIABLE x\nInit == x = ((-2)^63) \\div (-1)\nNext == UNCHANGED x",
    );
    with_policy(RUNTIME, IntegerPolicy::Tlc32, &div, PLAIN, |input| {
        let solved = analyze(input, probe()).expect("the analysis accepts a reachable TLC error");
        let a = solved.analysis().clone();
        assert_eq!(op_facts(input, &a, "Init").0, Some(ExprClass::ValueFault));
        match infer_schema(solved) {
            Err(DeclineReason::UnsupportedFeature { .. }) => {}
            other => panic!("expected the schema to decline a valueless variable, got {other:?}"),
        }
    });
}

#[test]
fn recursion_without_one_decreasing_measure_declines() {
    let cases = [
        // `SubSeq(s, 2, Len(s))` of a one-element sequence is empty, not shorter forever, but
        // a short sequence never passes the guard, so this never ends
        (
            "SubSeqLoop",
            "EXTENDS Naturals, Sequences\nVARIABLE x\nRECURSIVE F(_)\n\
             F(s) == IF Len(s) > 5 THEN 0 ELSE F(SubSeq(s, 2, Len(s)))\n\
             Init == x = 0\nNext == x' = F(<<x>>)",
            "F",
        ),
        // each call shrinks one parameter and grows the other, alternately
        (
            "Trade",
            "EXTENDS Naturals\nVARIABLE x\nRECURSIVE G(_, _)\n\
             G(a, b) == IF a > 0 /\\ b > 0 THEN (IF a > b THEN G(a - 1, b + 1) \
             ELSE G(a + 1, b - 1)) ELSE 0\nInit == x = 2\nNext == x' = G(x, 1)",
            "G",
        ),
        // constant arguments are no measure: `Fact(-1)` never reaches 0
        (
            "NegFact",
            "EXTENDS Integers\nVARIABLE x\nRECURSIVE Fact(_)\n\
             Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)\nInit == x = 0\n\
             Next == x' = Fact(-1)",
            "Fact",
        ),
        // a finite domain is no measure either: `f[n]` calls itself on the same argument
        (
            "SelfFn",
            "EXTENDS Naturals\nVARIABLE x\nf[n \\in 0..3] == IF n = 0 THEN 0 ELSE f[n]\n\
             Init == x = 0\nNext == x' = f[2]",
            "f!app",
        ),
    ];
    for (name, body, cyclic) in cases {
        with_input(&module(name, body), PLAIN, |input| {
            let id = op(input, cyclic);
            match declined(input, &probe()) {
                DeclineReason::UnboundedRecursion { scc, .. } => assert_eq!(scc, [id], "{name}"),
                other => panic!("{name}: expected an unbounded recursion decline, got {other:?}"),
            }
        });
    }
}

#[test]
fn a_doubling_let_chain_is_evaluated_once_per_definition() {
    let mut body = String::from(
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = LET a0 == x + 1 IN ",
    );
    for i in 1..=18 {
        body.push_str(&format!("LET a{i} == a{} + a{} IN ", i - 1, i - 1));
    }
    body.push_str("a18 % 3");
    with_input(&module("Chain", &body), PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
        assert_eq!(var(&plan, "x").bounds, closed(0, 2));
    });
}

#[test]
fn messages_tlc_shows_follow_the_print_rule() {
    // a failing assertion shows its message, whose text for a set is TLC's Java class's
    let set_message = module(
        "AssertSet",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 3 /\\ Assert(x < 2, <<\"bad\", {x}>>)",
    );
    with_input(&set_message, PLAIN, |input| {
        let next = op(input, "Next");
        match declined(input, &probe()) {
            DeclineReason::IdentitySensitive { op, .. } => assert_eq!(op, Some(next)),
            other => panic!("expected an identity-sensitive decline, got {other:?}"),
        }
    });
    let text_message = module(
        "AssertText",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 3 /\\ Assert(x < 2, \"bad\")",
    );
    with_input(&text_message, PLAIN, |input| {
        let (a, _) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValueFault));
    });
}

#[test]
fn a_register_read_after_startup_declines_at_its_operator() {
    // what `TLCGet` reads depends on the order TLC's workers ran every earlier write in, so
    // the analysis keeps no value for it
    let tla = module(
        "Regs",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0 /\\ TLCSet(1, 0)\n\
         Next == x' = TLCGet(1)\nInv == TLCSet(1, 7)",
    );
    with_input(&tla, WITH_INV, |input| {
        let next = op(input, "Next");
        match declined(input, &probe()) {
            DeclineReason::UnsupportedEffect { op, .. } => assert_eq!(op, Some(next)),
            other => panic!("expected an effect decline, got {other:?}"),
        }
    });
}

/// TLA+ text holding exactly the values the layout `v` bounds, where its bounds say more
/// than their shape
fn bound_text(v: &VarLayout) -> Option<String> {
    bound_of(&v.name, &v.bounds, 0)
}

/// TLA+ text that holds where `e` lies within `b`, naming bound members by `depth`
fn bound_of(e: &str, b: &Bounds, depth: usize) -> Option<String> {
    let m = format!("m{depth}");
    match b {
        Bounds::IntRange {
            min,
            max,
            open_low,
            open_high,
        } => Some(match (open_low, open_high) {
            (false, false) => format!("{e} \\in {min}..{max}"),
            (false, true) => format!("{e} >= {min}"),
            (true, false) => format!("{e} <= {max}"),
            (true, true) => "TRUE".into(),
        }),
        Bounds::FiniteDomain(vs) => Some(format!("{e} \\in {{{}}}", shown(vs).join(", "))),
        Bounds::SetCap { max_len, elem } => {
            let card = match *max_len == OPEN_LEN {
                true => "TRUE".to_string(),
                false => format!("Cardinality({e}) <= {max_len}"),
            };
            let each = bound_of(&m, elem, depth + 1).unwrap_or_else(|| "TRUE".into());
            Some(format!("({card} /\\ \\A {m} \\in {e} : {each})"))
        }
        Bounds::SeqLen { max_len, elem } => {
            let len = match *max_len == OPEN_LEN {
                true => "TRUE".to_string(),
                false => format!("Len({e}) <= {max_len}"),
            };
            let at = format!("{e}[{m}]");
            let each = bound_of(&at, elem, depth + 1).unwrap_or_else(|| "TRUE".into());
            Some(format!("({len} /\\ \\A {m} \\in 1..Len({e}) : {each})"))
        }
        Bounds::Record(fields) => {
            let parts: Vec<String> = fields
                .iter()
                .filter_map(|(f, b)| bound_of(&format!("{e}.{f}"), b, depth))
                .collect();
            match parts.is_empty() {
                true => None,
                false => Some(format!("({})", parts.join(" /\\ "))),
            }
        }
        Bounds::Map { universe, range } => {
            let within = format!("DOMAIN {e} \\subseteq {{{}}}", shown(universe).join(", "));
            let each = bound_of(&format!("{e}[{m}]"), range, depth + 1);
            Some(match each {
                Some(each) => format!("({within} /\\ \\A {m} \\in DOMAIN {e} : {each})"),
                None => format!("({within})"),
            })
        }
        Bounds::None | Bounds::Tuple(_) | Bounds::Dynamic => None,
    }
}

/// `body` with FiniteSets and Sequences added to its first EXTENDS, for the bound checks
fn with_bound_modules(body: &str) -> String {
    let (head, rest) = body.split_once('\n').unwrap_or((body, ""));
    let Some(list) = head.strip_prefix("EXTENDS ") else {
        return format!("EXTENDS FiniteSets, Sequences\n{body}");
    };
    let mut mods: Vec<&str> = list.split(',').map(str::trim).collect();
    for extra in ["FiniteSets", "Sequences"] {
        if !mods.contains(&extra) {
            mods.push(extra);
        }
    }
    format!("EXTENDS {}\n{rest}", mods.join(", "))
}

#[test]
fn every_reachable_state_lies_within_the_inferred_bounds() {
    // the reference machine checks each bound the passes infer as an invariant over every
    // state it reaches, so a bound that misses a reachable value fails here
    let specs = [
        (
            "DiffClock",
            "EXTENDS Naturals\nVARIABLE hr\nInit == hr \\in 1..12\n\
             Next == hr' = IF hr # 12 THEN hr + 1 ELSE 1",
            "",
        ),
        (
            "DiffJugs",
            "EXTENDS Naturals\nVARIABLES big, small\nInit == big = 0 /\\ small = 0\n\
             Min(m,n) == IF m < n THEN m ELSE n\n\
             Next == \\/ small' = 3 /\\ big' = big\n        \
             \\/ big' = 5 /\\ small' = small\n        \
             \\/ small' = 0 /\\ big' = big\n        \
             \\/ big' = 0 /\\ small' = small\n        \
             \\/ big' = Min(big + small, 5) /\\ small' = small - (big' - big)\n        \
             \\/ small' = Min(big + small, 3) /\\ big' = big - (small' - small)",
            "",
        ),
        (
            "DiffImplies",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == (x < 100 => x' = x + 1) /\\ (x >= 100 => x' = x)",
            "",
        ),
        (
            "DiffStale",
            "EXTENDS Naturals\nVARIABLES x, y\nRECURSIVE Get(_)\n\
             Get(n) == IF n <= 0 THEN x ELSE Get(n - 1)\nInit == x = 0 /\\ y = 0\n\
             Next == x' = (x + 1) % 5 /\\ y' = Get(3)",
            "",
        ),
        (
            "DiffPow",
            "EXTENDS Integers\nVARIABLES x, y\nInit == x \\in 1..3 /\\ y = (-2)^x\n\
             Next == x' = (x % 3) + 1 /\\ y' = (-2)^x'",
            "",
        ),
        (
            "DiffForall",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == \\A i \\in {1} : x' = x + 1\n\
             Bound == x < 6",
            "CONSTRAINT Bound\n",
        ),
        (
            "DiffUniversal",
            "EXTENDS Naturals\nVARIABLES x, y, z\nInit == x = 0 /\\ y = 0 /\\ z = 0\n\
             Next == \\A i \\in 1..3 : IF i = 1 THEN x' = 1 ELSE IF i = 2 THEN y' = 2 ELSE z' = 3",
            "",
        ),
        (
            "DiffBinder",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == \\E <<a, b>> \\in {<<(x % 2) + 1, (x % 2) + 2>>} : x' = a",
            "",
        ),
        (
            "DiffPrimeArg",
            "EXTENDS Naturals\nVARIABLES x, y\nP(a) == a'\nInit == x = 0 /\\ y = 0\n\
             Next == IF x = 0 THEN x' = 1 /\\ y' = P(x) ELSE UNCHANGED <<x, y>>",
            "",
        ),
        (
            "DiffEmptyFun",
            "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 1\n\
             Next == x' = Len([i \\in {j \\in BOOLEAN : x # x} |-> 0])",
            "",
        ),
        (
            "DiffStringRank",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == \\A i \\in {\"a-second\", \"z-first\"} : \
             IF i = \"a-second\" THEN x' = 1 ELSE x' > 0",
            "",
        ),
        (
            "DiffPartialKey",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 1\nNext == x' = <<2, 3, 1>>[x]",
            "",
        ),
        (
            "DiffWiden",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nBound == x < 300",
            "CONSTRAINT Bound\n",
        ),
        (
            "DiffRounds",
            "EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == x' = (x + 1) % 150 /\\ y' = (y + x) % 151",
            "",
        ),
        (
            "DiffSets",
            "EXTENDS Naturals\nVARIABLE s\nInit == s = {}\n\
             Next == \\E e \\in 1..3 : s' = s \\cup {e}",
            "",
        ),
        (
            "DiffQueue",
            "EXTENDS Naturals, Sequences\nVARIABLE q\nInit == q = <<>>\n\
             Next == q' = IF Len(q) < 3 THEN Append(q, Len(q) + 1) ELSE <<>>",
            "",
        ),
        (
            "DiffStrings",
            "EXTENDS Naturals\nVARIABLE s\nInit == s = \"a\"\n\
             Next == s' = IF s = \"a\" THEN \"b\" ELSE \"a\"",
            "",
        ),
        (
            "DiffRecord",
            "EXTENDS Naturals\nVARIABLE r\nInit == r = [a |-> 0, b |-> \"x\"]\n\
             Next == r' = [r EXCEPT !.a = (@ + 1) % 3]",
            "",
        ),
    ];
    for (name, body, extra) in specs {
        let cfg = format!("INIT Init\nNEXT Next\n{extra}");
        let mut bounds = Vec::new();
        with_input(&module(name, body), &cfg, |input| {
            let (_, plan) = compile(input, &probe());
            bounds = plan.schema.vars.iter().filter_map(bound_text).collect();
        });
        assert!(!bounds.is_empty(), "{name} has no bound to check");
        let defs: String = bounds
            .iter()
            .enumerate()
            .map(|(i, b)| format!("InBound{i} == {b}\n"))
            .collect();
        let invariants: String = (0..bounds.len())
            .map(|i| format!("INVARIANT InBound{i}\n"))
            .collect();
        let dir = tempfile::tempdir().expect("a spec directory");
        let spec = dir.path().join(format!("{name}.tla"));
        let conf = dir.path().join(format!("{name}.cfg"));
        let text = module(name, &format!("{}\n{defs}", with_bound_modules(body)));
        std::fs::write(&spec, text).expect("write the spec");
        std::fs::write(&conf, format!("{cfg}{invariants}")).expect("write the cfg");
        let report = warpspec_interp::check(&spec, &conf, &Options::default(), Limits::default())
            .unwrap_or_else(|s| panic!("{name}: the reference check stopped: {s:?}"));
        assert!(
            matches!(report.verdict, Verdict::Passed),
            "{name}: {bounds:?} gave {:?}",
            report.verdict
        );
        assert!(report.stats.distinct > 1, "{name} reached too few states");
    }
}

#[test]
fn layouts_keep_every_leaf_within_one_word() {
    // a 1-bit Boolean and two 32-bit integers: the second integer would span bits 33..65, so
    // it starts the next word
    let wide = module(
        "Wide",
        "EXTENDS Integers\nVARIABLES b, x, y\nInit == b = FALSE /\\ x = 0 /\\ y = 0\n\
         Next == \\E d \\in {-1, 1} : b' = ~b /\\ x' = x + d /\\ y' = y - d",
    );
    with_policy(RUNTIME, IntegerPolicy::Tlc32, &wide, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let placed: Vec<_> = plan
            .schema
            .vars
            .iter()
            .map(|v| (v.name.as_str(), v.bit_offset.bits(), v.bit_width.bits()))
            .collect();
        assert_eq!(placed, [("b", 0, 1), ("x", 1, 32), ("y", 33, 63)]);
        assert_eq!(plan.schema.total_bits, Width::new(96));
        assert_eq!(plan.schema.state_words, 2);
    });
    // a variable with one value takes no bits, and the state still has a word
    let single = module("Single", "VARIABLE x\nInit == x = \"only\"\nNext == x' = x");
    with_input(&single, PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        assert_eq!(var(&plan, "x").bit_width, Width::ZERO);
        assert_eq!(plan.schema.total_bits, Width::ZERO);
        assert_eq!(plan.schema.state_words, 1);
    });
    // a mask over 64 members is one word; over 65 it would cross one, so the set is sparse
    let grow = |n: u32| {
        module(
            &format!("Grow{n}"),
            &format!(
                "EXTENDS Naturals\nVARIABLE s\nInit == s = {{}}\n\
                 Next == \\E e \\in 1..{n} : s' = s \\cup {{e}}"
            ),
        )
    };
    with_input(&grow(64), PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let s = var(&plan, "s");
        let VarRepr::BitSet { universe, bits } = &s.repr else {
            panic!("expected a bitset, got {:?}", s.repr);
        };
        assert_eq!(universe.len(), 64);
        assert_eq!((*bits, s.bit_width), (Width::new(64), Width::new(64)));
    });
    with_input(&grow(65), PLAIN, |input| {
        let (_, plan) = compile(input, &probe());
        let s = var(&plan, "s");
        assert_eq!(
            s.repr,
            VarRepr::SparseSet {
                cap: 65,
                elem: Box::new(int(1, 65, 7))
            }
        );
        // a 7-bit count and 8 members fill 63 bits of the first word, 9 members fill each of
        // the next six, and the last 3 members take 21 bits of the eighth
        assert_eq!(s.bit_width, Width::new(7 * 64 + 21));
        assert_eq!(plan.schema.state_words, 8);
    });
}

#[test]
fn a_check_of_no_variables_never_reaches_the_compiler() {
    // TLC refuses a constant initial predicate as it reads the cfg, so no compiler input has an
    // empty state
    let dir = tempfile::tempdir().expect("a spec directory");
    let spec = dir.path().join("NoVars.tla");
    let conf = dir.path().join("NoVars.cfg");
    std::fs::write(&spec, module("NoVars", "Init == TRUE\nNext == TRUE")).expect("write");
    std::fs::write(&conf, PLAIN).expect("write");
    let err = startup(
        &spec,
        &conf,
        RunConfig::recorded(Options::default(), Limits::default()),
        |_| Ok(()),
    )
    .expect_err("startup refuses the check");
    assert_eq!(
        err,
        Stop::Config("The initial predicate Init cannot be a constant.".into())
    );
}

#[test]
fn a_temporal_property_without_fairness_still_marks_liveness() {
    // TLC checks P's []Q as an invariant and reports it violated on the first step; only a
    // temporal PROPERTY such as L leaves liveness to check
    let tla = module(
        "Flips",
        "VARIABLE x\nInit == x = FALSE\nNext == x' = TRUE\nP == [](~x)\nL == <>x",
    );
    with_input_for(PURE, &tla, "INIT Init\nNEXT Next\nPROPERTY P\n", |input| {
        assert!(input.plan.fairness.is_empty());
        let promoted: Vec<_> = (input.checks.invariants.iter())
            .map(|c| c.source.property.as_str())
            .collect();
        assert_eq!(promoted, ["P"]);
        assert!(input.checks.temporal.is_empty());
        let (_, plan) = compile(input, &probe());
        assert!(!plan.has_liveness);
        assert_eq!(var(&plan, "x").repr, VarRepr::Bool);
    });
    with_input_for(PURE, &tla, "INIT Init\nNEXT Next\nPROPERTY L\n", |input| {
        assert!(input.plan.fairness.is_empty());
        assert_eq!(input.checks.temporal.len(), 1);
        let (_, plan) = compile(input, &probe());
        assert!(plan.has_liveness);
    });
}

/// The analysis must decline `tla` under `cfg` with a reason `want` accepts
fn declines_with(name: &str, body: &str, cfg: &str, want: fn(&DeclineReason) -> bool) {
    with_input(&module(name, body), cfg, |input| {
        let opts = probe();
        let d = declined(input, &opts);
        assert!(want(&d), "{name}: unexpected decline {d:?}");
    });
}

fn unsupported(d: &DeclineReason) -> bool {
    matches!(d, DeclineReason::UnsupportedFeature { .. })
}

fn identity(d: &DeclineReason) -> bool {
    matches!(d, DeclineReason::IdentitySensitive { .. })
}

#[test]
fn a_universal_action_threads_each_path_through_every_member() {
    // TLC walks `\A` as one conjunct per member; each instance assigns a different variable,
    // so TLC reaches (1, 2, 3) from (0, 0, 0)
    let three = "EXTENDS Naturals\nVARIABLES x, y, z\nInit == x = 0 /\\ y = 0 /\\ z = 0\n\
                 Next == \\A i \\in 1..3 : IF i = 1 THEN x' = 1 ELSE IF i = 2 THEN y' = 2 \
                 ELSE z' = 3\nInv == <<7>>[x + 1] = 7";
    with_input(&module("UniversalThree", three), WITH_INV, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(var(&plan, "x").bounds, closed(0, 1));
        assert_eq!(var(&plan, "y").bounds, closed(0, 2));
        assert_eq!(var(&plan, "z").bounds, closed(0, 3));
        // <<7>>[2] on the second state is TLC's error
        assert_eq!(op_facts(input, &a, "Inv").0, Some(ExprClass::ValueFault));
    });
    // one member assigns; two members assign different values to one variable, which no
    // step satisfies
    for (name, set, hi) in [("UniversalOne", "{1}", 1), ("UniversalTwo", "{1, 2}", 0)] {
        let body = format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == \\A i \\in {set} : x' = i"
        );
        with_input(&module(name, &body), PLAIN, |input| {
            let (_, plan) = compile(input, &probe());
            assert_eq!(var(&plan, "x").bounds, closed(0, hi), "{name}");
        });
    }
    // members that vary between states are walked in each state's own conjunction
    let varies = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
                  Next == \\A i \\in {x} : x' = (i + 1) % 3";
    with_input(&module("UniversalVaries", varies), PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(var(&plan, "x").bounds, closed(0, 2));
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
    });
}

#[test]
fn a_tuple_bound_binds_only_members_proven_to_be_tuples() {
    // a listed tuple binds, and TLC reaches 0, 1, 2
    with_input(
        &module(
            "BindTuple",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == \\E <<a,b>> \\in {<<(x % 2) + 1, (x % 2) + 2>>} : x' = a",
        ),
        PLAIN,
        |input| {
            let (a, plan) = compile(input, &probe());
            assert_eq!(next_root(input, &a), ExprClass::ValuePure);
            assert_eq!(var(&plan, "x").bounds, closed(0, 2));
        },
    );
    // a function on 1..2 equals that tuple, but TLC refuses to bind it (exit 75), so a member
    // not proven to be a tuple declines
    declines_with(
        "BindFunction",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == \\E <<a,b>> \\in {[i \\in 1..2 |-> (x % 2) + i]} : x' = a",
        PLAIN,
        unsupported,
    );
    // a tuple of the wrong length is TLC's error even where the missing part is never read
    with_input(
        &module(
            "TupleBind",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == \\E <<a,b>> \\in {<<1>>} : x' = a",
        ),
        PLAIN,
        |input| {
            let solved = analyze(input, probe()).expect("analysis");
            let a = solved.analysis().clone();
            assert_eq!(next_root(input, &a), ExprClass::ValueFault);
        },
    );
    // a product's members are tuples of its arity
    with_input(
        &module(
            "BindProduct",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == \\E <<a, b>> \\in {0, 1} \\X {2} : x' = a + b",
        ),
        PLAIN,
        |input| {
            let (a, plan) = compile(input, &probe());
            assert_eq!(next_root(input, &a), ExprClass::ValuePure);
            assert_eq!(var(&plan, "x").bounds, closed(0, 3));
        },
    );
}

#[test]
fn a_call_through_an_operator_parameter_carries_the_callee_s_work() {
    // TLC divides by zero inside Apply's call of F (exit 255)
    let faulting = "EXTENDS Naturals\nVARIABLE x\nApply(F(_), n) == F(n)\nBad(n) == 1 \\div n\n\
                    Init == x = 0\nNext == x' = Apply(Bad, x)";
    with_input(&module("Callback", faulting), PLAIN, |input| {
        let solved = analyze(input, probe()).expect("analysis");
        let a = solved.analysis().clone();
        assert_eq!(op_facts(input, &a, "Apply").0, Some(ExprClass::ValueFault));
        let body = &input.program.ops[op(input, "Apply")].body;
        assert_eq!(a.expr_classes[&body.id()], ExprClass::ValueFault);
        assert_eq!(next_root(input, &a), ExprClass::ValueFault);
    });
    // a printing callback makes the call effectful
    let printing = "EXTENDS Naturals, TLC\nVARIABLE x\nApply(F(_), n) == F(n)\n\
                    Show(n) == Print(n, n)\nInit == x = 0\nNext == x' = Apply(Show, x) /\\ x < 1";
    with_input(&module("CallbackEffect", printing), PLAIN, |input| {
        let solved = analyze(input, probe()).expect("analysis");
        let a = solved.analysis().clone();
        let apply = op(input, "Apply").index();
        assert_eq!(a.op_facts[apply].class(), Some(ExprClass::Effectful));
        assert!(a.op_facts[apply].effects().is_some_and(|e| e.prints));
    });
    // through a LET definition and a lambda alike
    let local = "EXTENDS Naturals\nVARIABLE x\nApply(F(_), n) == F(n)\nInit == x = 0\n\
                 Next == LET Bad(n) == 1 \\div n IN x' = Apply(LAMBDA n : Bad(n), x)";
    with_input(&module("CallbackLocal", local), PLAIN, |input| {
        let solved = analyze(input, probe()).expect("analysis");
        let a = solved.analysis().clone();
        assert_eq!(op_facts(input, &a, "Apply").0, Some(ExprClass::ValueFault));
    });
    // the same formal handed a total operator stays pure
    let safe = "EXTENDS Naturals\nVARIABLE x\nApply(F(_), n) == F(n)\nInc(n) == (n + 1) % 3\n\
                Init == x = 0\nNext == x' = Apply(Inc, x)";
    with_input(&module("CallbackSafe", safe), PLAIN, |input| {
        let solved = analyze(input, probe()).expect("analysis");
        let a = solved.analysis().clone();
        assert_eq!(op_facts(input, &a, "Apply").0, Some(ExprClass::ValuePure));
        assert_eq!(next_root(input, &a), ExprClass::ValuePure);
    });
}

#[test]
fn a_comparison_that_converts_a_set_of_no_proven_size_declines() {
    // TLC converts the left side to compare it, and fails enumerating Nat (exit 75)
    let cfg = "CONSTANT M = m\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (name, inv, want) in [
        (
            "LambdaModel",
            "[i \\in Nat |-> x] # M",
            identity as fn(&DeclineReason) -> bool,
        ),
        ("FilterModel", "{i \\in Nat : i = x} # M", unsupported),
    ] {
        let body = format!(
            "EXTENDS Naturals\nCONSTANT M\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
             Inv == {inv}"
        );
        declines_with(name, &body, cfg, want);
    }
    declines_with(
        "InfiniteEq",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Nat = {x}",
        WITH_INV,
        identity,
    );
    // membership in Nat converts nothing
    with_input(
        &module(
            "NatMember",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n\
             Inv == x \\in Nat",
        ),
        WITH_INV,
        |input| {
            let solved = analyze(input, probe()).expect("analysis");
            let a = solved.analysis().clone();
            assert_eq!(op_facts(input, &a, "Inv").0, Some(ExprClass::ValuePure));
        },
    );
}

#[test]
fn sequence_operations_on_strings_decline() {
    // TLC takes a string as its UTF-16 units here (Len("abc") = 3), which no sequence value
    // abstracts
    declines_with(
        "StringLen",
        "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\n\
         Next == x' = Len(IF x = 0 THEN \"abc\" ELSE \"de\")",
        PLAIN,
        unsupported,
    );
    for (i, op) in [
        "Len(\"\")",
        "Len(Tail(\"ab\"))",
        "Len(\"a\" \\o \"b\")",
        "Len(SubSeq(\"abc\", 1, 2))",
    ]
    .into_iter()
    .enumerate()
    {
        declines_with(
            &format!("StringOp{i}"),
            &format!("EXTENDS Sequences\nVARIABLE x\nInit == x = {op}\nNext == UNCHANGED x"),
            PLAIN,
            unsupported,
        );
    }
    // a sequence keeps its successes
    with_input(
        &module(
            "TupleLen",
            "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\n\
             Next == x' = Len(IF x = 0 THEN <<1, 2, 3>> ELSE <<1, 2>>)",
        ),
        PLAIN,
        |input| {
            let (_, plan) = compile(input, &probe());
            assert_eq!(var(&plan, "x").bounds, closed(0, 3));
        },
    );
}

#[test]
fn a_count_past_tlc_s_integers_is_an_error_not_a_value() {
    // TLC refuses an interval of more than 2^31 - 1 members as it counts it (exit 75)
    let large = "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\n\
                 Next == x' = Cardinality(x..2147483647)";
    let fits = "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\n\
                Next == x' = Cardinality(1..((x + 1) % 4))";
    {
        let opts = probe();
        with_policy(
            RUNTIME,
            IntegerPolicy::Tlc32,
            &module("LargeCard", large),
            PLAIN,
            |input| {
                let (a, plan) = compile(input, &opts);
                assert_eq!(next_root(input, &a), ExprClass::ValueFault);
                // the count fails from the only state, so no step gives `x` another value
                assert_eq!(var(&plan, "x").bounds, closed(0, 0));
            },
        );
        with_input(&module("SmallCard", fits), PLAIN, |input| {
            let (a, plan) = compile(input, &opts);
            assert_eq!(next_root(input, &a), ExprClass::ValuePure);
            assert_eq!(var(&plan, "x").bounds, closed(0, 3));
        });
    }
}

// The cases below pin TLC's own answer (TLC revision 40a7882, one worker): its exit code
// and generated / distinct states, never the reference machine's alone

#[test]
fn a_prime_inside_an_argument_or_let_reads_the_successor() {
    // TLC evaluates a prime where it is used, in the successor: `y' = 1`, then `<<7>>[2]`
    // fails the invariant on the second state (exit 76, 2 / 2) in every form
    let call = "P(a) == a'\nNext == IF x=0 THEN x'=1 /\\ y'=P(x) ELSE UNCHANGED <<x,y>>";
    let let_in = "Next == IF x=0 THEN x'=1 /\\ y'=(LET z == x IN z') ELSE UNCHANGED <<x,y>>";
    let forwarded =
        "P(a) == a'\nQ(b) == P(b)\nNext == IF x=0 THEN x'=1 /\\ y'=Q(x) ELSE UNCHANGED <<x,y>>";
    for (name, next) in [
        ("PrimeArg", call),
        ("PrimeLet", let_in),
        ("ForwardArg", forwarded),
    ] {
        let body = format!(
            "EXTENDS Naturals\nVARIABLES x,y\n{next}\nInit == x=0 /\\ y=0\n\
             Inv == <<7>>[y+1] = 7"
        );
        with_input(&module(name, &body), WITH_INV, |input| {
            let (a, plan) = compile(input, &probe());
            let y = var(&plan, "y");
            assert_eq!(y.bounds, closed(0, 1), "{name}");
            assert!(y.bit_width >= Width::new(1), "{name}");
            assert_eq!(
                op_facts(input, &a, "Next").0,
                Some(ExprClass::ValuePure),
                "{name}"
            );
            assert_eq!(
                op_facts(input, &a, "Inv").0,
                Some(ExprClass::ValueFault),
                "{name}"
            );
        });
    }
}

#[test]
fn a_function_over_an_empty_domain_is_the_empty_sequence() {
    // `Len` of a function over {} is 0, which violates `x = 1` on the second state (exit 12,
    // 2 / 2); over BOOLEAN it is no sequence, TLC's error from the first state (exit 255,
    // 1 / 1)
    for (name, filter, lo, next) in [
        ("EmptyFun", "x # x", 0, ExprClass::ValuePure),
        ("FullFun", "x = x", 1, ExprClass::ValueFault),
    ] {
        let body = format!(
            "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x=1\n\
             Next == x'=Len([i \\in {{j \\in BOOLEAN : {filter}}} |-> 0])\nInv == x = 1"
        );
        with_input(&module(name, &body), WITH_INV, |input| {
            let (a, plan) = compile(input, &probe());
            assert_eq!(var(&plan, "x").bounds, closed(lo, 1), "{name}");
            assert_eq!(op_facts(input, &a, "Next").0, Some(next), "{name}");
            assert_eq!(
                op_facts(input, &a, "Inv").0,
                Some(ExprClass::ValuePure),
                "{name}"
            );
        });
    }
}

#[test]
fn a_universal_action_walks_members_in_tlc_s_order() {
    // TLC takes the first member in its normalized order, then the rest last to first; a
    // member that tests `x'` before another assigns it is TLC's error (exit 75, 1 / 1), and
    // the other order assigns first (exit 0, 3 / 2). Strings order by TLC's intern table:
    // `{"z", "b", "a"}` prints "a", "z", "b"
    for (name, set, first, ok) in [
        (
            "StringOrder",
            "{\"z-first\", \"a-second\"}",
            "\"a-second\"",
            false,
        ),
        (
            "StringRank",
            "{\"a-second\", \"z-first\"}",
            "\"a-second\"",
            true,
        ),
        ("ForallSeen", "{\"z\", \"b\", \"a\"}", "\"a\"", true),
        ("ForallLast", "{\"z\", \"b\", \"a\"}", "\"b\"", false),
    ] {
        let body = format!(
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == \\A i \\in {set} : IF i = {first} THEN x' = 1 ELSE x' > 0"
        );
        with_input(&module(name, &body), PLAIN, |input| {
            let (a, plan) = compile(input, &probe());
            let (class, hi) = match ok {
                true => (ExprClass::ValuePure, 1),
                false => (ExprClass::ValueFault, 0),
            };
            assert_eq!(op_facts(input, &a, "Next").0, Some(class), "{name}");
            assert_eq!(var(&plan, "x").bounds, closed(0, hi), "{name}");
        });
    }
    // the rest of the members run from the last: "a" assigns x', "z" then assigns y' from
    // it, and "b" tests y' (exit 0, 3 / 2); in any other order "b" reads an unassigned y'
    let middle = "EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
                  Next == \\A i \\in {\"z\", \"b\", \"a\"} : \
                  IF i = \"a\" THEN x' = 1 ELSE IF i = \"z\" THEN y' = x' ELSE y' > 0";
    with_input(&module("ForallMiddle", middle), PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
        assert_eq!(var(&plan, "x").bounds, closed(0, 1));
        assert_eq!(var(&plan, "y").bounds, closed(0, 1));
    });
}

#[test]
fn prints_and_register_reads_keep_their_place_or_decline() {
    // TLC prints "a", "z", "b" for the first (exit 0, 2 / 1) and `1  0`, `2  0`, `0  0` for
    // the nested prints; the analysis proves both print, and the order is kept by the
    // stages after it
    for (name, next) in [
        (
            "ForallOrder",
            "Next == (\\A i \\in {\"z\", \"b\", \"a\"} : PrintT(i)) /\\ UNCHANGED x",
        ),
        ("PrintOrder", "Next == x' = Print(Print(1, x), Print(2, x))"),
    ] {
        let body = format!("EXTENDS TLC, Naturals\nVARIABLE x\nInit == x = 0\n{next}");
        with_input(&module(name, &body), PLAIN, |input| {
            let (a, plan) = compile(input, &probe());
            let next = op(input, "Next").index();
            assert_eq!(
                a.op_facts[next].class(),
                Some(ExprClass::Effectful),
                "{name}"
            );
            assert!(
                a.op_facts[next].effects().is_some_and(|e| e.prints),
                "{name}"
            );
            assert_eq!(var(&plan, "x").bounds, closed(0, 0), "{name}");
        });
    }
    // TLC reads the register where the value is used, after the write: 8, which violates
    // `x = 0` (exit 12, 2 / 2); no register value is known before the search runs
    for (name, defs) in [
        (
            "LazyLocal",
            "Next == LET v == TLCGet(1) IN TLCSet(1, 8) /\\ x' = v",
        ),
        (
            "LazyActual",
            "Step(v) == TLCSet(1, 8) /\\ x' = v\nNext == Step(TLCGet(1))",
        ),
    ] {
        let body = format!("EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n{defs}\nInv == x=0");
        with_input(&module(name, &body), WITH_INV, |input| {
            let next = op(input, "Next");
            match declined(input, &probe()) {
                DeclineReason::UnsupportedEffect { op, .. } => assert_eq!(op, Some(next)),
                other => panic!("{name}: expected an effect decline, got {other:?}"),
            }
        });
    }
}

#[test]
fn operator_arguments_to_library_methods_follow_each_method_s_checks() {
    // TLC passes `Op(a) == 1` as its literal value, which `RemoveFirstMatch` refuses before
    // it reads the sequence: exit 75, 1 / 1 even on <<>>. The analysis does not follow the
    // method, so it declines every form rather than give another answer
    for (name, init, arg, op_def) in [
        ("EmptyType", "<<>>", "Op", "Op(a) == 1"),
        ("EmptyString", "<<>>", "Op", "Op(a) == \"hello\""),
        ("EmptyLambda", "<<>>", "LAMBDA a : 1", "Op(a) == 1"),
        ("EmptyValue", "<<>>", "Op", "Op(a) == a"),
        ("RemoveType", "<<0>>", "Op", "Op(a) == 1"),
        ("RemoveTrue", "<<0>>", "Op", "Op(a) == TRUE"),
    ] {
        let body = format!(
            "EXTENDS Naturals, SequencesExt\nVARIABLE x\n{op_def}\nInit == x = {init}\n\
             Next == x' = RemoveFirstMatch(x, {arg})"
        );
        declines_with(name, &body, PLAIN, unsupported);
    }
    // `SelectSeq` returns on <<>> before it looks at its test (exit 0, 2 / 1), and refuses
    // the literal on <<0>> (exit 255, 1 / 1)
    for (name, init, class) in [
        ("EmptySelect", "<<>>", ExprClass::ValuePure),
        ("SelectType", "<<0>>", ExprClass::ValueFault),
    ] {
        let body = format!(
            "EXTENDS Naturals, Sequences\nVARIABLE x\nOp(a) == 1\nInit == x = {init}\n\
             Next == x' = SelectSeq(x, Op)"
        );
        with_input(&module(name, &body), PLAIN, |input| {
            let (a, _) = compile(input, &probe());
            assert_eq!(op_facts(input, &a, "Next").0, Some(class), "{name}");
        });
    }
}

#[test]
fn print_shows_each_operand_as_tlc_renders_it_or_declines() {
    // TLC renders a function, a record or a tuple in either position by its Java class
    // (exit 0, 2 / 1; `[a |-> 0]  0` for the first), which canonical values do not keep
    for (name, next) in [
        (
            "PrintFunction",
            "Next == TLCSet(1, Print(0, [i \\in Nat |-> x])) /\\ UNCHANGED x",
        ),
        (
            "PrintRecord",
            "Next == TLCSet(1, Print(0, [i \\in {\"a\"} |-> x])) /\\ UNCHANGED x",
        ),
        (
            "PrintTuple",
            "Next == TLCSet(1, Print(0, [i \\in {1} |-> x])) /\\ UNCHANGED x",
        ),
        ("PrintFirst", "Next == x' = Print([a |-> x], x)"),
    ] {
        let body = format!("EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n{next}");
        with_input(&module(name, &body), PLAIN, |input| {
            let next = op(input, "Next");
            match declined(input, &probe()) {
                DeclineReason::IdentitySensitive { op, .. } => assert_eq!(op, Some(next)),
                other => panic!("{name}: expected an identity-sensitive decline, got {other:?}"),
            }
        });
    }
}

#[test]
fn is_finite_set_asks_each_operand_as_tlc_does() {
    // a filter over Nat, Nat \cap it and Nat \ it are TLC's error (exit 75, 1 / 1); Nat
    // alone is infinite (exit 0, 3 / 2)
    for (name, set) in [
        ("FiniteFilter", "{i \\in Nat : i > x}"),
        ("FiniteCap", "Nat \\cap {i \\in Nat : i > x}"),
        ("FiniteDiff", "Nat \\ {i \\in Nat : i > x}"),
    ] {
        let body = format!(
            "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\n\
             Next == x' = IF IsFiniteSet({set}) THEN 1 ELSE 2"
        );
        with_input(&module(name, &body), PLAIN, |input| {
            match analyze(input, probe()) {
                Ok(solved) => {
                    let a = solved.analysis().clone();
                    assert_eq!(
                        op_facts(input, &a, "Next").0,
                        Some(ExprClass::ValueFault),
                        "{name}"
                    );
                }
                Err(d) => assert!(unsupported(&d), "{name}: unexpected decline {d:?}"),
            }
        });
    }
    let nat = "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\n\
               Next == x' = IF IsFiniteSet(Nat) THEN 1 ELSE 2";
    with_input(&module("NatFinite", nat), PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
        assert_eq!(var(&plan, "x").bounds, closed(0, 2));
    });
    // TLC returns TRUE on tuples, records and reduced functions, and faults on lazy
    // FcnLambdaValue, so canonical values decline as identity-sensitive instead of faulting
    for (name, val) in [
        ("FiniteTuple", "<<1, 2>>"),
        ("FiniteRec", "[a |-> 1]"),
        ("FiniteFun", "[i \\in {\"p\", \"q\"} |-> 1]"),
    ] {
        let body = format!(
            "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\n\
             Next == x' = IF IsFiniteSet({val}) THEN 7 ELSE 9"
        );
        with_input(&module(name, &body), PLAIN, |input| {
            let err = analyze(input, probe()).expect_err(name);
            assert!(
                matches!(err, DeclineReason::IdentitySensitive { .. }),
                "{name}: expected IdentitySensitive, got {err:?}"
            );
        });
    }
    let dyn_seq = "EXTENDS Naturals, Sequences, FiniteSets\nVARIABLE x\nInit == x = <<>>\n\
                   Next == Len(x) < 2 /\\ IsFiniteSet(x) /\\ x' = Append(x, 1)";
    with_input(&module("FiniteDynSeq", dyn_seq), PLAIN, |input| {
        let err = analyze(input, probe()).expect_err("dynamic seq IsFiniteSet");
        assert!(
            matches!(err, DeclineReason::IdentitySensitive { .. }),
            "expected IdentitySensitive, got {err:?}"
        );
    });
}

#[test]
fn a_proof_covers_only_what_the_search_evaluates() {
    // `Dead` is never evaluated, so nothing is proven of it; Next prints between a guard that
    // may fail and an assignment that may fail, and its proof keeps both
    let tla = module(
        "Bounds",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nDead == 1 \\div 0\n\
         Guard == x < 2 \\/ 1 \\div 0 = 0\nTell == PrintT(x)\n\
         Grow == x' = IF x = 1 THEN 1 \\div 0 ELSE x + 1\nNext == Guard /\\ Tell /\\ Grow",
    );
    with_input(&tla, PLAIN, |input| {
        let solved = analyze(input, probe()).expect("analysis");
        let body = |name: &str| input.program.ops[op(input, name)].body.id();
        assert_eq!(solved.proof(body("Dead")), Proof::Unreached);
        let Proof::Proven { may_fault, effects } = solved.proof(body("Tell")) else {
            panic!("Tell is evaluated");
        };
        assert!(!may_fault && effects.prints);
        let Proof::Proven { may_fault, effects } = solved.proof(body("Grow")) else {
            panic!("Grow is evaluated");
        };
        assert!(may_fault && !effects.any());
        let Proof::Proven { may_fault, effects } = solved.proof(body("Next")) else {
            panic!("Next is evaluated");
        };
        assert!(may_fault && effects.prints);
    });
    // a recursive function whose bound reads a variable keeps no domain at startup
    declines_with(
        "NoKeptDomain",
        "EXTENDS Naturals\nVARIABLE x\nf[n \\in 0..x] == IF n = 0 THEN 0 ELSE f[n - 1]\n\
         Init == x = 2\nNext == x' = f[x]",
        PLAIN,
        |d| matches!(d, DeclineReason::UnboundedRecursion { .. }),
    );
}

#[test]
fn a_smaller_layout_limit_never_narrows_what_a_variable_holds() {
    // `s` reaches all four members, so a cap of two may change the layout or decline but
    // never shrink the bounds
    let bag = module(
        "CapBag",
        "EXTENDS Naturals\nVARIABLE s\nInit == s = {}\nNext == \\E e \\in 1..4 : s' = s \\cup {e}",
    );
    with_input(&bag, PLAIN, |input| {
        for opts in [probe(), with(|o| o.set_cap = Some(2))] {
            let solved = analyze(input, opts).expect("analysis");
            match infer_schema(solved) {
                Ok(layout) => assert_eq!(
                    var(layout.plan(), "s").bounds,
                    Bounds::SetCap {
                        max_len: 4,
                        elem: Box::new(closed(1, 4))
                    }
                ),
                Err(d) => assert!(unsupported(&d), "unexpected decline {d:?}"),
            }
        }
    });
}

#[test]
fn a_search_past_its_state_limit_keeps_every_value_it_cut_short() {
    // all 150 * 151 states are reachable, past the exact search's limit, so each variable's
    // cover comes from the rounds over per-variable covers and must still hold every value
    let tla = module(
        "Rounds",
        "EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
         Next == x' = (x + 1) % 150 /\\ y' = (y + x) % 151",
    );
    with_input(&tla, PLAIN, |input| {
        let (a, plan) = compile(input, &probe());
        assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
        assert_eq!(var(&plan, "x").bounds, closed(0, 149));
        assert_eq!(var(&plan, "y").bounds, closed(0, 150));
    });
}

/// Both passes on the module `name` of `body` under `cfg`, handed to `check`
fn solved(
    name: &str,
    body: &str,
    cfg: &str,
    check: impl FnOnce(&CompilerInput<'_>, &Analysis, &LayoutPlan) + Send,
) {
    with_input(&module(name, body), cfg, |input| {
        let (a, plan) = compile(input, &probe());
        check(input, &a, &plan);
    });
}

/// A module over `VARIABLE x` from `x = 0` whose Next is `next`, the second disjunct of
/// which leaves `x` unchanged so every step TLC takes from 0 is checked
fn from_zero(next: &str) -> String {
    format!(
        "EXTENDS Integers, Sequences, FiniteSets\nVARIABLE x\nInit == x = 0\n\
         Next == (x = 0 /\\ x' = {next}) \\/ UNCHANGED x"
    )
}

#[test]
fn comparing_a_set_with_a_sequence_is_never_unequal() {
    // TLC stops with an error comparing `1..5000` with `<<1, 2>>`: the analysis must not
    // answer FALSE and take the ELSE branch
    declines_with(
        "SetVsSeq",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = IF (1..5000) = <<1, 2>> THEN 1 ELSE 2",
        PLAIN,
        unsupported,
    );
}

#[test]
fn choose_fails_unless_some_member_surely_satisfies() {
    // TLC fails at x = 0: no member of {1} equals 0
    solved(
        "ChooseNone",
        "EXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..260\n\
         Next == x' = CHOOSE z \\in {1} : z = x",
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValueFault);
            assert_eq!(var(plan, "x").bounds, closed(0, 260));
        },
    );
    solved(
        "ChooseSure",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = CHOOSE z \\in {1, 2} : z = 2",
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValuePure);
            assert_eq!(var(plan, "x").bounds, closed(0, 2));
        },
    );
}

#[test]
fn a_set_map_keeps_the_success_beside_its_possible_failure() {
    // the map's one member is 2147483647 only where x = 260, else past TLC's integers: TLC
    // (525 generated, 262 distinct) reaches z = 1 from x = 260. The remainder keeps the
    // analysis from reading that value off the guard
    solved(
        "MapFault",
        "EXTENDS Naturals\nVARIABLES x, z\nInit == x \\in 0..260 /\\ z = 0\n\
         Next == (x % 1000 = 260 /\\ x' = x /\\ z' = IF {(260 - x) + 2147483647 : i \\in {1}} = \
         {2147483647} THEN 1 ELSE 0) \\/ UNCHANGED <<x, z>>",
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValueFault);
            assert_eq!(var(plan, "x").bounds, closed(0, 260));
            assert_eq!(var(plan, "z").bounds, closed(0, 1));
        },
    );
}

#[test]
fn lazy_set_constructors_of_other_kinds_decline_and_eager_ones_fail() {
    // TLC builds each of these lazily and raises no error for an operand that is no set
    // until the value is used: Head never uses it, and TLC takes the step (4 generated, 2
    // distinct)
    let lazy = [
        ("LazyCup", "Head(<<1, x \\cup 2>>)"),
        ("LazyCap", "Head(<<1, x \\cap 2>>)"),
        ("LazyDiff", "Head(<<1, x \\ 2>>)"),
        ("LazySubset", "Head(<<1, SUBSET x>>)"),
        ("LazyUnion", "Head(<<1, UNION x>>)"),
        ("LazyProduct", "Head(<<1, x \\X 2>>)"),
        ("LazyFuncSet", "Head(<<1, [x -> 2]>>)"),
        ("LazyRecSet", "Head(<<1, [a : x]>>)"),
        ("LazyFilter", "Head(<<1, {i \\in x : TRUE}>>)"),
        ("LazyFunc", "Head(<<1, [i \\in x |-> 1]>>)"),
        ("LazySeqSet", "Head(<<1, Seq(x)>>)"),
        // TLC stops on `{1} \cup {"a"}` (exit 75) while keeping `(SUBSET {1}) \cup {"a"}` lazy;
        // canonical values do not track TLC's lazy set wrapper, so union declines conservatively
        ("LazyCupMixed", "Head(<<1, {1} \\cup {\"a\"}>>)"),
    ];
    for (name, next) in lazy {
        declines_with(name, &from_zero(next), PLAIN, unsupported);
    }
    // TLC keeps `{1, "a"}` unbuilt where Head drops it: depends on TLC's comparison order
    declines_with(
        "EagerSetEnum",
        &from_zero("Head(<<1, {1, \"a\"}>>)"),
        PLAIN,
        identity,
    );
    // a powerset test walks the candidate's members and stops at the first outside the
    // base, so an empty candidate never uses the base that is no set: TLC takes the step to
    // x = 1 (4 generated, 2 distinct)
    for (name, next) in [
        ("LazySubseteq", "IF {} \\subseteq (SUBSET x) THEN 1 ELSE 0"),
        ("LazyPowersetMember", "IF {} \\in (SUBSET x) THEN 1 ELSE 0"),
    ] {
        solved(name, &from_zero(next), PLAIN, |_, _, plan| {
            assert_eq!(var(plan, "x").bounds, closed(0, 1), "{name}");
        });
    }
    // TLC evaluates these at once and stops with its error before any step from 0
    for (name, next) in [
        ("EagerMap", "Head(<<1, {1 : i \\in x}>>)"),
        ("EagerDomain", "Head(<<1, DOMAIN x>>)"),
        ("EagerRange", "Head(<<1, x..{}>>)"),
        ("LenSet", "Len({})"),
    ] {
        solved(name, &from_zero(next), PLAIN, |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValueFault, "{name}");
            assert_eq!(var(plan, "x").bounds, closed(0, 0), "{name}");
        });
    }
}

#[test]
fn assignment_targets_resolve_through_names_as_tlc_does() {
    // TLC assigns `x'` through an operator parameter, a definition, a LET name, a label and
    // a primed LET: each reaches x = 1
    let named = [
        ("SetArg", "Set(v, e) == v' = e", "Set(x, 1) \\/ UNCHANGED x"),
        (
            "InArg",
            "In(v, S) == v' \\in S",
            "In(x, {1}) \\/ UNCHANGED x",
        ),
        ("DefAlias", "V == x", "V' = 1 \\/ UNCHANGED x"),
        ("LetAlias", "", "(LET v == x IN v' = 1) \\/ UNCHANGED x"),
        ("LabelLhs", "A == L :: x'", "A = 1 \\/ UNCHANGED x"),
        ("LetLhs", "", "(LET v == x IN v)' = 1"),
    ];
    for (name, defs, next) in named {
        solved(
            name,
            &format!("EXTENDS Naturals\nVARIABLE x\n{defs}\nInit == x = 0\nNext == {next}"),
            PLAIN,
            |input, a, plan| {
                assert_eq!(next_root(input, a), ExprClass::ValuePure, "{name}");
                assert_eq!(var(plan, "x").bounds, closed(0, 1), "{name}");
            },
        );
    }
    solved(
        "InitArg",
        "EXTENDS Naturals\nVARIABLE x\nInitVar(v) == v = 0\nInit == InitVar(x)\n\
         Next == x' = 1 \\/ UNCHANGED x",
        PLAIN,
        |_, _, plan| assert_eq!(var(plan, "x").bounds, closed(0, 1)),
    );
    solved(
        "SubArg",
        "EXTENDS Naturals\nVARIABLE x\nSub(v, S) == v' \\subseteq S\nInit == x = {}\n\
         Next == Sub(x, {1}) \\/ UNCHANGED x",
        PLAIN,
        |_, _, plan| {
            let x = var(plan, "x");
            assert_eq!(x.sort, Sort::Set(Box::new(Sort::Int)));
            match &x.repr {
                VarRepr::BitSet { universe, .. } => assert_eq!(shown(universe), ["1"]),
                other => panic!("expected a bitset, got {other:?}"),
            }
        },
    );
    // a bound value is no variable: `v' = 1` tests v's successor, which TLC cannot take,
    // and the check deadlocks at x = 0
    solved(
        "ValueLhs",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == \\E v \\in {x} : v' = 1",
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValuePure);
            assert_eq!(var(plan, "x").bounds, closed(0, 0));
        },
    );
}

#[test]
fn unchanged_resolves_names_and_compares_every_other_value() {
    // TLC keeps `y` through a parameter, a LET name and a LET wrapper, and compares a
    // constant, a kept definition and a bound value with themselves: x flips, y stays 0
    let stays = [
        (
            "StayArg",
            "Stay(v) == UNCHANGED v",
            "(x = 0 /\\ x' = 1 /\\ Stay(y)) \\/ UNCHANGED <<x, y>>",
        ),
        (
            "StayLet",
            "",
            "(x = 0 /\\ x' = 1 /\\ LET v == y IN UNCHANGED v) \\/ UNCHANGED <<x, y>>",
        ),
        ("UnchLet", "", "x' = 1 - x /\\ UNCHANGED (LET v == y IN v)"),
        (
            "UnchBound",
            "",
            "x' = 1 - x /\\ \\E v \\in {1} : UNCHANGED <<y, v>>",
        ),
        ("UnchKept", "K == 1", "x' = 1 - x /\\ UNCHANGED <<y, K>>"),
        ("UnchConst", "", "x' = 1 - x /\\ UNCHANGED <<y, N>>"),
    ];
    for (name, defs, next) in stays {
        solved(
            name,
            &format!(
                "EXTENDS Naturals\nCONSTANT N\nVARIABLES x, y\n{defs}\n\
                 Init == x = 0 /\\ y = 0\nNext == {next}"
            ),
            "CONSTANT N = 1\nINIT Init\nNEXT Next\n",
            |input, a, plan| {
                assert_eq!(next_root(input, a), ExprClass::ValuePure, "{name}");
                assert_eq!(var(plan, "x").bounds, closed(0, 1), "{name}");
                assert_eq!(var(plan, "y").bounds, closed(0, 0), "{name}");
            },
        );
    }
    // an operator applied to arguments is compared, not unfolded: `Pair(y, y)'` reads the
    // unassigned `y'`, TLC's error
    solved(
        "UnchArgs",
        "EXTENDS Naturals\nVARIABLES x, y\nPair(a, b) == <<a, b>>\nInit == x = 0 /\\ y = 0\n\
         Next == x' = 1 - x /\\ UNCHANGED Pair(y, y)",
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValueFault);
            assert_eq!(var(plan, "x").bounds, closed(0, 0));
        },
    );
    // `x + y` changes as x flips, so the step is disabled and TLC deadlocks at (0, 0)
    solved(
        "UnchExpr",
        "EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
         Next == x' = 1 - x /\\ y' = y /\\ UNCHANGED (x + y)",
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValuePure);
            assert_eq!(var(plan, "x").bounds, closed(0, 0));
        },
    );
}

#[test]
fn a_recursive_function_s_effects_belong_to_its_definition() {
    // TLC prints `1  0` as it applies f
    solved(
        "RecPrint",
        "EXTENDS Naturals, TLC\nVARIABLE x\n\
         f[n \\in {0, 1, 2}] == IF n = 0 THEN Print(1, 0) ELSE f[n - 1]\n\
         Init == x = 0\nNext == x' = f[2]",
        PLAIN,
        |input, a, plan| {
            let f = op(input, "f").index();
            assert_eq!(a.op_facts[f].class(), Some(ExprClass::Effectful));
            assert!(a.op_facts[f].effects().is_some_and(|e| e.prints));
            assert_eq!(next_root(input, a), ExprClass::Effectful);
            assert_eq!(var(plan, "x").bounds, closed(0, 0));
        },
    );
}

#[test]
fn cardinality_fails_wherever_a_size_may_pass_tlc_s_integers() {
    let solved = |name: &str,
                  body: &str,
                  cfg: &str,
                  check: fn(&CompilerInput<'_>, &Analysis, &LayoutPlan)| {
        with_policy(
            RUNTIME,
            IntegerPolicy::Tlc32,
            &module(name, body),
            cfg,
            |input| {
                let (a, plan) = compile(input, &probe());
                check(input, &a, &plan);
            },
        );
    };
    // 3000000001 members: TLC's error
    solved(
        "BigCard",
        "EXTENDS Integers, FiniteSets\nVARIABLE x\nInit == x = 0\n\
         Next == x' = Cardinality((-1000000000)..2000000000)",
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValueFault);
            assert_eq!(var(plan, "x").bounds, closed(0, 0));
        },
    );
    // the set grows past what the search follows one by one, so its size is widened to
    // TLC's limit and Cardinality may fail; TLC itself stops growing it at 300 members
    // (601 generated, 600 distinct)
    solved(
        "Grow",
        "EXTENDS Naturals, FiniteSets\nVARIABLES s, n\nInit == s = {} /\\ n = 0\n\
         Next == s' = s \\cup {n} /\\ n' = (n + 1) % 300\nInv == Cardinality(s) >= 0",
        WITH_INV,
        |input, a, plan| {
            assert_eq!(op_facts(input, a, "Inv").0, Some(ExprClass::ValueFault));
            assert_eq!(var(plan, "n").bounds, closed(0, 299));
            let Bounds::SetCap { elem, .. } = &var(plan, "s").bounds else {
                panic!("expected a set");
            };
            // an open side reaches TLC's limit past the seed it keeps
            let Bounds::IntRange {
                min,
                max,
                open_high,
                ..
            } = **elem
            else {
                panic!("expected integer members");
            };
            assert!(
                min <= 0 && (open_high || max >= 299),
                "{min}..{max} misses a member"
            );
        },
    );
}

#[test]
fn a_huge_set_declines_at_its_layout() {
    // TLC holds `1..150000000` as an interval; its packed members pass any state width
    with_input(
        &module(
            "HugeSet",
            "EXTENDS Naturals\nVARIABLE s\nInit == s = 1..150000000\nNext == UNCHANGED s",
        ),
        PLAIN,
        |input| {
            let solved = analyze(input, probe()).expect("the analysis follows the interval");
            match infer_schema(solved) {
                Err(DeclineReason::LayoutLimit { var, .. }) => {
                    assert_eq!(var.map(|v| v.index()), Some(0));
                }
                other => panic!("expected a layout decline, got {other:?}"),
            }
        },
    );
}

#[test]
fn fairness_leaves_its_effects_unproven() {
    // TLC evaluates the fairness action in its liveness pass and prints "fair" six times
    // (3 generated, 2 distinct); the search never evaluates it
    let tla = module(
        "FairPrint",
        "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n\
         Live == <>(x = 1)\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next /\\ PrintT(\"fair\"))",
    );
    // no operator of the search owns the print, whatever effects the run is granted
    with_input(&tla, "SPECIFICATION Spec\nPROPERTY Live\n", |input| {
        assert!(matches!(
            declined(input, &probe()),
            DeclineReason::UnsupportedEffect { op: None, .. }
        ));
    });
    for request in [GPU, PURE] {
        with_input_for(
            request,
            &tla,
            "SPECIFICATION Spec\nPROPERTY Live\n",
            |input| match analyze(input, probe()) {
                Err(DeclineReason::UnsupportedEffect { op, .. }) => assert_eq!(op, None),
                other => panic!("expected an effect decline under {request:?}, got {other:?}"),
            },
        );
    }
}

#[test]
fn membership_in_an_infinite_set_fails_for_every_other_kind() {
    // TLC stops with "Attempted to check if the value ... is an element of" for each, and
    // with its comparison error for `"a" \in {1}`
    for test in [
        "<<1>> \\in Nat",
        "{1} \\in Nat",
        "TRUE \\in Nat",
        "\"a\" \\in Int",
        "1 \\in STRING",
        "<<>> \\in STRING",
        "{1} \\in STRING",
        "1 \\in Seq({1})",
        "{1} \\in Seq({1})",
        "[a |-> 1] \\in Seq({1})",
        "[i \\in {2, 3} |-> 1] \\in Seq({1})",
        "<<\"a\">> \\in Seq({1})",
        "<<\"a\", 2>> \\in Seq({1})",
        "<<2, \"a\">> \\in Seq({1, 2})",
    ] {
        let next = format!("IF {test} THEN 1 ELSE 2");
        solved("Member", &from_zero(&next), PLAIN, |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValueFault, "{test}");
            assert_eq!(var(plan, "x").bounds, closed(0, 0), "{test}");
        });
    }
    // TLC stops at the first element outside S: <<2, "a">> \in Seq({1}) is FALSE
    solved(
        "MemberShortCircuit",
        &from_zero("IF <<2, \"a\">> \\in Seq({1}) THEN 1 ELSE 2"),
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValuePure);
            assert_eq!(var(plan, "x").bounds, closed(0, 2));
        },
    );
    // the empty function is the empty sequence, which TLC finds in Seq({1})
    solved(
        "Member",
        &from_zero("IF [i \\in {} |-> 1] \\in Seq({1}) THEN 1 ELSE 2"),
        PLAIN,
        |input, a, plan| {
            assert_eq!(next_root(input, a), ExprClass::ValuePure);
            assert_eq!(var(plan, "x").bounds, closed(0, 1));
        },
    );
}

/// TLC evaluates VIEW only on the states it keeps, and an ACTION_CONSTRAINT only where the
/// state constraints keep the successor (`ModelChecker.doNext`), so a fault only the
/// discarded `x = 3` reaches is in neither proof. TLC's answer for both: no error, 3 distinct
/// states and 4 generated
#[test]
fn a_discarded_state_has_no_view_and_meets_no_action_constraint() {
    let body = "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                Bound == x < 3\nView == IF x = 3 THEN 1 \\div 0 ELSE x\n\
                Step == x' = 3 => 1 \\div 0 = 0";
    for (cfg, name) in [
        (
            "INIT Init\nNEXT Next\nCONSTRAINT Bound\nVIEW View\n",
            "View",
        ),
        (
            "INIT Init\nNEXT Next\nCONSTRAINT Bound\nACTION_CONSTRAINT Step\n",
            "Step",
        ),
    ] {
        with_input(&module("Discarded", body), cfg, |input| {
            let solved = analyze(input, probe()).expect("analysis");
            let check = input.program.ops[op(input, name)].body.id();
            let Proof::Proven { may_fault, .. } = solved.proof(check) else {
                panic!("{name}: TLC evaluates it on the kept states");
            };
            assert!(!may_fault, "{name}: TLC never evaluates it on x = 3");
        });
    }
}

/// TLC checks the invariants of a state a constraint discards (`ModelChecker.doNext`,
/// `DoInitFunctor.addElement`), so a fault, print or register access that only a discarded
/// state reaches is in the invariant's proof. TLC's answers: `PrunedInit` stops with exit 75
/// on the Init state the constraint discards, `PrunedNext` prints `"discarded"`,
/// `PrunedAction` reports the invariant's error on the successor the action constraint
/// discards, and `PrunedRegister` reads and writes the register there
#[test]
fn a_discarded_state_still_has_its_invariants_proven() {
    struct Case {
        name: &'static str,
        body: &'static str,
        cfg: &'static str,
        may_fault: bool,
        prints: bool,
    }
    let constrained = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\n";
    let cases = [
        Case {
            name: "PrunedInit",
            body: "EXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 5}\nNext == x' = x\n\
                   Bound == x < 3\nInv == x = 5 => 1 \\div 0 = 0",
            cfg: constrained,
            may_fault: true,
            prints: false,
        },
        Case {
            name: "PrunedNext",
            body: "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\n\
                   Bound == x < 3\nInv == x = 3 => PrintT(\"discarded\")",
            cfg: constrained,
            may_fault: false,
            prints: true,
        },
        Case {
            name: "PrunedAction",
            body: "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\n\
                   Step == x' # 2\nInv == x = 2 => 1 \\div 0 = 0",
            cfg: "INIT Init\nNEXT Next\nACTION_CONSTRAINT Step\nINVARIANT Inv\n",
            may_fault: true,
            prints: false,
        },
    ];
    for case in cases {
        with_input(&module(case.name, case.body), case.cfg, |input| {
            let solved = analyze(input, probe()).expect("analysis");
            let inv = input.program.ops[op(input, "Inv")].body.id();
            let Proof::Proven { may_fault, effects } = solved.proof(inv) else {
                panic!("{}: TLC evaluates Inv", case.name);
            };
            assert_eq!(may_fault, case.may_fault, "{}", case.name);
            assert_eq!(effects.prints, case.prints, "{}", case.name);
        });
    }
    // a register read only the discarded state reaches is an effect no compiled search orders
    let body = "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0 /\\ TLCSet(1, 0)\n\
                Next == x' = x + 1\nBound == x < 3\n\
                Inv == x = 3 => TLCSet(1, TLCGet(1) + 1)";
    with_input(
        &module("PrunedRegister", body),
        constrained,
        |input| match analyze(input, probe()) {
            Err(DeclineReason::UnsupportedEffect { op: at, .. }) => {
                assert_eq!(at, Some(op(input, "Inv")));
            }
            other => panic!("the register read declines: {:?}", other.err()),
        },
    );
}

/// Past the states the walk follows one by one, the rounds over covers still prove the
/// invariants of the successors a constraint discards, once the covers settle: here the
/// covers hold every kept value before the rounds start, and only the discarded successor
/// has `y = 999`. TLC reports Inv's error there after 45002 states generated, 22500 distinct
#[test]
fn a_discarded_successor_past_the_exact_walk_has_its_invariants_proven() {
    let tla = module(
        "PrunedWide",
        "EXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
         Up == x' = (x + 1) % 150 /\\ y' = y\nRight == x' = x /\\ y' = (y + 1) % 150\n\
         Out == x = 149 /\\ y = 149 /\\ x' = 0 /\\ y' = 999\nNext == Up \\/ Right \\/ Out\n\
         Bound == y <= 149\nInv == y = 999 => 1 \\div 0 = 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\n";
    with_input(&tla, cfg, |input| {
        let solved = analyze(input, probe()).expect("analysis");
        let inv = input.program.ops[op(input, "Inv")].body.id();
        let Proof::Proven { may_fault, .. } = solved.proof(inv) else {
            panic!("TLC evaluates Inv");
        };
        assert!(
            may_fault,
            "the discarded successor with y = 999 divides by zero"
        );
    });
}

#[test]
fn a_verdict_is_refused_exactly_where_an_active_check_is_not_compiled() {
    let tla = module(
        "Verdict",
        "EXTENDS Naturals, TLC\nCONSTANTS a, b\nVARIABLE x\n\
         Init == x = 0\nNext == x' = (x + 1) % 3\n\
         TypeOK == x \\in 0..2\nAlways == [](x < 3)\nStarts == x = 0\n\
         Grows == [][x' # x]_x\nReaches == []<>(x = 0)\n\
         Key == x\nSym == Permutations({a, b})",
    );
    let constants = "CONSTANTS a = a b = b\n";
    let verdict = RUNTIME;
    with_input_for(
        verdict,
        &tla,
        &format!("{constants}INIT Init\nNEXT Next\nINVARIANT TypeOK\n"),
        |input| {
            let solved = analyze(input, probe()).expect("a verdict over compiled invariants");
            let layout = infer_schema(solved).expect("schema");
            assert_eq!(layout.input().request, verdict);
            assert_eq!(var(layout.plan(), "x").bounds, closed(0, 2));
        },
    );
    let cfg = |property: &str, reduced: &str| {
        format!("{constants}INIT Init\nNEXT Next\nINVARIANT TypeOK\nPROPERTY {property}\n{reduced}")
    };
    // a cycle of orbits seen through a view need not be a behavior, so only a temporal
    // PROPERTY under both is left out
    for (property, reduced, compiled) in [
        ("Starts", "", true),
        ("Grows", "", true),
        ("Reaches", "", true),
        ("Reaches", "VIEW Key\n", true),
        ("Reaches", "SYMMETRY Sym\n", true),
        ("Grows", "VIEW Key\nSYMMETRY Sym\n", true),
        ("Reaches", "VIEW Key\nSYMMETRY Sym\n", false),
    ] {
        let cfg = cfg(property, reduced);
        with_input_for(verdict, &tla, &cfg, |input| {
            let refused = analyze(input, probe()).err();
            let expected = (!compiled).then(|| DeclineReason::UncompiledTemporal {
                name: property.into(),
            });
            assert_eq!(refused, expected, "{cfg}");
        });
        // a probe reports no verdict, so the same check compiles
        with_input_for(PURE, &tla, &cfg, |input| {
            analyze(input, probe()).expect("a probe of the same check");
        });
    }
}

#[test]
fn a_set_past_what_the_analysis_lists_declines_with_its_typed_limit() {
    // TLC counts each set and assigns 0 for ever; the analysis lists no more than 4,096
    // members of a set and the subsets of 12, an engine limit and never a TLC error or a
    // missing feature
    let cases: [(&str, &str, u64); 5] = [
        ("SUBSET (1 .. 13)", "SUBSET of a set", 13),
        ("(1 .. 100) \\X (1 .. 100)", "a product of sets", 10_000),
        ("[1 .. 5 -> 1 .. 6]", "a set of functions", 7_776),
        ("[a : 1 .. 100, b : 1 .. 100]", "a set of records", 10_000),
        (
            "{i + j : i \\in 1 .. 100, j \\in 1 .. 100}",
            "the contexts of a bound",
            10_000,
        ),
    ];
    for (set, what, size) in cases {
        let tla = module(
            "WideSet",
            &format!(
                "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\n\
                 Next == x' = IF Cardinality({set}) > 0 THEN 0 ELSE 1"
            ),
        );
        with_input(&tla, PLAIN, |input| match declined(input, &probe()) {
            DeclineReason::ResourceLimit { expr, stop } => {
                assert!(expr.is_some(), "{set}");
                assert_eq!(stop, ResourceStop::TooLarge { what, size }, "{set}");
            }
            other => panic!("{set}: expected a resource limit, got {other:?}"),
        });
    }
}

#[test]
fn a_set_tlc_lists_in_its_own_order_declines_where_the_order_decides() {
    // TLC 2026.11.28 walks the lazy union A \cup B in its own order, testing
    // [a |-> 2, b |-> 0] (outside the right set) first and passing, where the normalized
    // order meets [a |-> 1, b |-> 0] first and compares 0 with "bad" (exit 75). A constraint
    // and the invariant of a state the constraint discards see the union before TLC
    // fingerprints the state, so they walk it unnormalized too (TLC: deadlock, exit 11, and
    // exit 0)
    let sets = "EXTENDS Naturals\nA == {[a |-> 2, b |-> 0]}\nB == [a : {1}, b : {0}]\n";
    let test = r#"~(u \subseteq [a : {1}, b : {"bad"}])"#;
    let cases = [
        (
            module(
                "HeldInv",
                &format!(
                    "{sets}VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
                     Inv == x = 0 => ~((A \\cup B) \\subseteq [a : {{1}}, b : {{\"bad\"}}])"
                ),
            ),
            WITH_INV,
            "Inv",
        ),
        (
            module(
                "HeldCon",
                &format!(
                    "{sets}VARIABLES u, x\nInit == u = {{}} /\\ x = 0\n\
                     Next == x = 0 /\\ x' = 1 /\\ u' = A \\cup B\nCon == x = 0 \\/ {test}"
                ),
            ),
            "INIT Init\nNEXT Next\nCONSTRAINT Con\n",
            "Con",
        ),
        (
            module(
                "HeldDiscarded",
                &format!(
                    "{sets}VARIABLES u, x\nInit == u = {{}} /\\ x = 0\n\
                     Next == x = 0 /\\ x' = 1 /\\ u' = A \\cup B\nCon == x = 0\n\
                     Inv == x = 0 \\/ {test}"
                ),
            ),
            "INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\n",
            "Inv",
        ),
    ];
    for (tla, cfg, owner) in cases {
        with_input(&tla, cfg, |input| match analyze(input, probe()) {
            Err(DeclineReason::IdentitySensitive { op: at, expr, .. }) => {
                assert_eq!(at, Some(op(input, owner)), "{tla}");
                assert!(expr.is_some(), "{tla}");
            }
            Err(other) => panic!("{tla}: expected an identity-sensitive decline, got {other:?}"),
            Ok(_) => panic!("{tla}: expected an identity-sensitive decline"),
        });
    }
}

/// Under a VIEW TLC keeps each state as its step assigned it, so a state two steps reach with
/// equal values but different set classes is explored as each holds it: here `s` holds
/// `{[a |-> 1]}` as an enumeration from one step and as a record product from the other, and
/// only the product's membership walks the candidate's fields
#[test]
fn a_view_explores_each_class_a_state_is_held_in() {
    let spec = |name: &str, product: &str| {
        module(
            name,
            &format!(
                "VARIABLES s, t\nInit == s = {{}} /\\ t = 0\n\
                 Next == \\/ t = 0 /\\ t' = 1 /\\ s' = {{[a |-> 1]}}\n\
                 \x20       \\/ t = 0 /\\ t' = 1 /\\ s' = {product}\n\
                 \x20       \\/ t = 1 /\\ t' = 2 /\\ s' = s /\\ [b |-> 0] \\in s\nV == <<s, t>>"
            ),
        )
    };
    let cfg = "INIT Init\nNEXT Next\nVIEW V\n";
    with_input(
        &spec("ViewHeldProduct", "[a : {1}]"),
        cfg,
        |input| match analyze(input, probe()) {
            Err(DeclineReason::IdentitySensitive { op: at, expr, .. }) => {
                assert_eq!(at, Some(op(input, "Next")));
                assert!(expr.is_some());
            }
            Err(other) => panic!("expected an identity-sensitive decline, got {other:?}"),
            Ok(_) => panic!("expected an identity-sensitive decline"),
        },
    );
    // the same state reached twice as an enumeration compares records as values
    with_input(&spec("ViewHeldEnum", "{[a |-> 1]}"), cfg, |input| {
        compile(input, &probe());
    });
}

/// An action that applies a function TLC keeps unbuilt walks its body as an action, one step
/// for each way it holds, where a function TLC built gives one value. TLC generates 3 states
/// on each of these against 2 with the function built, so the analysis declines unless it
/// proves the function built
#[test]
fn an_action_applies_only_a_function_tlc_has_built() {
    let two = r"TRUE \/ TRUE";
    let lazy = format!(r"[S \in SUBSET {{1}} |-> {two}]");
    let declared = |defs: &str, applied: &str| {
        format!("{defs}\nVARIABLE x\nInit == x = 0\nNext == {applied} /\\ UNCHANGED x")
    };
    let stepped = [
        declared(&format!("F == {lazy}"), "F[{}]"),
        declared(&format!("F == {lazy}\nG == F"), "G[{}]"),
        declared(&format!("F[S \\in SUBSET {{1}}] == {two}"), "F[{}]"),
        declared(
            &format!(r"F == [a \in (1..2) \X (1..2) |-> {two}]"),
            "F[<<1, 1>>]",
        ),
        declared(&format!(r"F == [{lazy} EXCEPT ![{{1}}] = FALSE]"), "F[{}]"),
        declared(&format!(r"G == [s \in 1..2 |-> {lazy}]"), "G[1][{}]"),
        declared(&format!("G == [a |-> {lazy}]"), "G.a[{}]"),
        declared(&format!("F == {lazy}\nA(f) == f[{{}}]"), "A(F)"),
        declared(
            &format!("F == {lazy}\nPick == CHOOSE f \\in {{F}} : TRUE"),
            "Pick[{}]",
        ),
        declared(
            &format!(r"F == [S \in SUBSET {{1}} |-> [b \in 1..2 |-> {two}]]"),
            "F[{}][1]",
        ),
        // TLC evaluates the set a target is chosen from under the target's control
        declared(
            "",
            &format!(r"(CHOOSE f \in {{[b \in 1..2 |-> {two}]}} : TRUE)[1]"),
        ),
        declared(
            "",
            &format!(r"(CHOOSE f \in {{g \in {{[b \in 1..2 |-> {two}]}} : TRUE}} : TRUE)[1]"),
        ),
        declared(
            "",
            &format!(r"(CHOOSE f \in {{[b \in 1..2 |-> {two}] : i \in {{1}}}} : TRUE)[1]"),
        ),
        declared(
            &format!("VARIABLE y\nF == {lazy}"),
            "UNCHANGED y /\\ (IF x = 0 THEN F ELSE F)[{}]",
        )
        .replace("Init == x = 0", "Init == x = 0 /\\ y = 0"),
    ];
    let cases = stepped
        .into_iter()
        .map(|body| (body, PLAIN, "Next"))
        .chain([
            (
                format!("F == {lazy}\nVARIABLE x\nInit == F[{{}}] /\\ x = 0\nNext == UNCHANGED x"),
                PLAIN,
                "Init",
            ),
            // a VIEW is fingerprinted in place of the state, which leaves the function unbuilt
            (
                format!("VARIABLE x\nInit == x = {lazy}\nNext == x[{{}}] /\\ UNCHANGED x\nV == 1"),
                "INIT Init\nNEXT Next\nVIEW V\n",
                "Next",
            ),
            // so does a VIEW under a SYMMETRY, whose comparison of the permutations may end at
            // a variable before the one holding the function
            (
                format!(
                    "CONSTANTS A, B\nVARIABLES a, x\nSym == Permutations({{A, B}})\n\
                     Init == a = A /\\ x = {lazy}\nNext == x[{{}}] /\\ UNCHANGED <<a, x>>\n\
                     V == a"
                ),
                "CONSTANTS A = A B = B\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\n",
                "Next",
            ),
            (
                format!(
                    "VARIABLE x\nInit == x = <<[yes |-> TRUE, f |-> {lazy}]>>\n\
                     Next == x[1].f[{{}}] /\\ UNCHANGED x\nV == 1"
                ),
                "INIT Init\nNEXT Next\nVIEW V\n",
                "Next",
            ),
        ]);
    for (body, cfg, owner) in cases {
        declines_as_unbuilt(&body, cfg, owner);
    }
}

/// `Tool` evaluates everything a function target reads with `KeepLazy` set, whatever forms it
/// is written with, so a function constructed anywhere in it is unbuilt. `getInitStatesAppl`
/// alone leaves the flag clear, and an application inside the target sets it there too. A
/// value TLC keeps from its first use (`LazyValue`) stays as that use left it. TLC 2026.11.28
/// takes two steps through each of these actions and gives each initial predicate two states
#[test]
fn a_function_target_keeps_every_function_it_constructs_unbuilt() {
    let f = r"[b \in 1..2 |-> TRUE \/ TRUE]";
    let lazy = r"[S \in SUBSET {1} |-> TRUE \/ TRUE]";
    let next =
        |applied: &str| format!("VARIABLE x\nInit == x = 0\nNext == {applied} /\\ UNCHANGED x");
    let targets = [
        format!(r"(CHOOSE r \in [a : {{{f}}}, unused : {{{lazy}}}] : TRUE).a[1]"),
        format!(r"(CHOOSE t \in {{{f}}} \X {{0}} : TRUE)[1][1]"),
        format!(r"(CHOOSE g \in [{{7}} -> {{{f}}}] : TRUE)[7][1]"),
        format!(r"(CHOOSE g \in {{{f}}} \cup {{}} : TRUE)[1]"),
        format!(r"(CHOOSE g \in {{{f}}} \ {{}} : TRUE)[1]"),
        format!(r"(CHOOSE g \in UNION {{{{{f}}}}} : TRUE)[1]"),
        format!(r"(CHOOSE g \in (CHOOSE s \in SUBSET {{{f}}} : s # {{}}) : TRUE)[1]"),
        format!(r"(CHOOSE t \in {{<<{f}>>}} : TRUE)[1][1]"),
        format!(r"(CHOOSE r \in {{[a |-> {f}]}} : TRUE).a[1]"),
        format!("<<{f}>>[1][1]"),
        format!("[a |-> {f}].a[1]"),
        format!("[[a |-> 0] EXCEPT !.a = {f}].a[1]"),
        format!("[{f} EXCEPT ![2] = FALSE][1]"),
        format!("(IF x = 0 THEN {f} ELSE <<TRUE>>)[1]"),
        format!("(CASE x = 0 -> {f})[1]"),
        format!(r"[q \in {{1}} |-> {f}][1][1]"),
        format!("Head(<<{f}>>)[1]"),
        // an application read for its value sets the flag for its own target
        format!(r"(\E g \in {{<<{f}>>[1]}} : g[1])"),
        format!(r"(\E s \in {{<<[a : {{{f}}}]>>[1]}} : \E g \in s : g.a[1])"),
        // an unbuilt function evaluates an entry with the flag its use gives it
        format!(r"(\E g \in {{[S \in SUBSET {{1}} |-> {f}]}} : g[{{1}}][1])"),
        // the first use leaves the value unbuilt for the next, which is no target
        format!(r"(\E g \in {{LET h == {f} IN IF h[2] THEN h ELSE h}} : g[1])"),
    ];
    for target in &targets {
        declines_as_unbuilt(&next(target), PLAIN, "Next");
    }
    let kept = [
        r"f[2] = TRUE /\ \E g \in {f} : g[1]",
        r"\E h \in {[S \in SUBSET {1} |-> f]} : h[{1}][1]",
        r"\A i \in 1..2 : IF i = 2 THEN \E g \in {f} : g[1] ELSE f[1] = TRUE",
    ];
    for body in kept {
        let body = next(&format!("A({f})")).replace("Init", &format!("A(f) == {body}\nInit"));
        declines_as_unbuilt(&body, PLAIN, "Next");
    }
    // a read inside an unbuilt function's entry, or of the set a membership test names, may be
    // the first
    let shared = [
        r"(\E h \in {[S \in SUBSET {1} |-> f]} : h[{1}][1] = TRUE) /\ \E g \in {f} : g[1]",
        r"(\E h \in {[S \in SUBSET {1}, i \in {1} |-> f]} : h[{1}, 1][1] = TRUE) /\ \E g \in {f} : g[1]",
        r"<<DOMAIN f>>[1] = {1, 2} /\ \E g \in {f} : g[1]",
    ];
    for body in shared {
        let body = next(&format!("A({f})")).replace("Init", &format!("A(f) == {body}\nInit"));
        declines_as_unbuilt(&body, PLAIN, "Next");
    }
    let kept_in_init = [
        format!("A(f) == (f[1] = TRUE) /\\ f[1] /\\ x = 0\nInit == A({f})"),
        format!("B(g) == g[1] = TRUE\nA(f) == B(f) /\\ f[1] /\\ x = 0\nInit == A({f})"),
        format!("A(f) == (IF f[1] THEN f[1] ELSE f[2]) /\\ x = 0\nInit == A({f})"),
        format!(
            "A(f) == <<([a |-> <<TRUE, TRUE>>, b |-> 2] \\in f)>>[1] = FALSE\n\
             \x20       /\\ (\\E g \\in f : g.a[1]) /\\ x = 0\n\
             Init == A([b : {{1}}, a : {{{f}}}])"
        ),
    ];
    for init in kept_in_init {
        let body = format!("VARIABLE x\n{init}\nNext == UNCHANGED x");
        declines_as_unbuilt(&body, PLAIN, "Init");
    }
    let applied_twice = [
        format!("<<{f}>>[1][1]"),
        format!(r"(CHOOSE t \in {{{f}}} \X {{0}} : TRUE)[1][1]"),
        format!(r"(CHOOSE t \in {{<<{f}>>}} : TRUE)[1][1]"),
        format!(r"(CHOOSE g \in [{{7}} -> {{{f}}}] : TRUE)[7][1]"),
    ];
    for target in applied_twice {
        let body = format!("VARIABLE x\nInit == {target} /\\ x = 0\nNext == UNCHANGED x");
        declines_as_unbuilt(&body, PLAIN, "Init");
    }
}

/// A Java method runs its operator with the flag clear, so a function whose domain alone the
/// operator reads is built there, and TLC stops at the entry that fails. A value TLC keeps
/// from its first use fails or not by that use, which the analysis does not follow
#[test]
fn an_entry_that_may_fail_declines_where_tlc_may_or_may_not_build_it() {
    let f = r"[i \in 1..2 |-> IF i = 1 THEN CHOOSE z \in {} : TRUE ELSE 5]";
    let values = [
        format!("LET f == {f} IN IF f[2] = 5 THEN Cardinality({{f}}) ELSE 7"),
        format!("SelectSeq(<<1>>, LAMBDA e : Cardinality(DOMAIN {f}) = 2)[1]"),
    ];
    for value in values {
        let body = format!(
            "EXTENDS Naturals, Sequences, FiniteSets\nVARIABLE x\nInit == x = 0\n\
             Next == x = 0 /\\ x' = {value}"
        );
        declines_with("Fails", &body, PLAIN, unsupported);
    }
}

/// Asserts that the analysis declines `body` at `owner`, or at the operator `A` it passes a
/// function to, for a function TLC may keep unbuilt
fn declines_as_unbuilt(body: &str, cfg: &str, owner: &str) {
    let tla = module(
        "Unbuilt",
        &format!("EXTENDS Naturals, Sequences, TLC\n{body}"),
    );
    with_input(&tla, cfg, |input| match analyze(input, probe()) {
        Err(DeclineReason::IdentitySensitive { op: at, expr, .. }) => {
            let at = at.expect("the decline names its operator");
            assert!(
                at == op(input, owner) || tla.contains("\nA(f)") && at == op(input, "A"),
                "{tla}"
            );
            assert!(expr.is_some(), "{tla}");
        }
        Err(other) => panic!("{tla}: expected an identity-sensitive decline, got {other:?}"),
        Ok(_) => panic!("{tla}: expected an identity-sensitive decline"),
    });
}

/// A value holding a record product compares the product field by field in TLC's intern
/// order, which canonical comparison does not follow, wherever it sits; TLC 2026.11.28 raises
/// exit 76 on each, so the analysis declines at the comparison
#[test]
fn comparisons_of_values_holding_record_products_decline() {
    let (bad, ok) = (r#"[b : {"bad"}, a : {1}]"#, "[b : {0}, c : {1}]");
    let cases = [
        format!("[{bad} -> {{0}}] # [{ok} -> {{0}}]"),
        format!("{{{bad}}} # {{{ok}}}"),
        format!("[k |-> {bad}] # [k |-> {ok}]"),
        format!("<<{bad}>> # <<{ok}>>"),
        format!(r"[i \in {{1}} |-> {bad}] # [i \in {{1}} |-> {ok}]"),
        format!(r"{ok} \notin {{{bad}}}"),
        format!(r"{{{ok}}} \subseteq {{{bad}}}"),
        format!(r"{{{ok}}} \ {{{bad}}} = {{{ok}}}"),
        format!(r"{{{ok}}} \cap {{{bad}}} = {{}}"),
        format!(r"{{{bad}}} \cup {{{ok}}} = {{}}"),
        format!("Cardinality({{{bad}, {{{ok}}}}}) = 7"),
        format!(r"[k |-> {bad}] \in [k : {{{ok}}}]"),
        format!(r"[r \in {{{bad}}} |-> 0][{ok}] = 0"),
        format!(r"[[r \in {{{bad}}} |-> 0] EXCEPT ![{ok}] = 1] = 0"),
        format!("(({bad} :> 0) @@ ({ok} :> 1)) = 0"),
    ];
    let mut specs: Vec<String> = cases
        .iter()
        .map(|inv| {
            module(
                "Nested",
                &format!(
                    "EXTENDS Naturals, TLC, FiniteSets\nVARIABLE x\nInit == x = 0\n\
                     Next == x = 0 /\\ x' = 1\nInv == x = 0 \\/ ({inv})"
                ),
            )
        })
        .collect();
    // DOMAIN of a function over a product the state holds is that product itself
    specs.push(module(
        "Nested",
        "EXTENDS Naturals\nVARIABLES s, x\nInit == s = [b : {\"bad\"}, a : {1}] /\\ x = 0\n\
         Next == s' = s /\\ x' = 1\n\
         Inv == x = 0 \\/ ([b |-> 0, c |-> 1] \\notin DOMAIN [r \\in s |-> 0])",
    ));
    for tla in specs {
        with_input(&tla, WITH_INV, |input| match analyze(input, probe()) {
            Err(DeclineReason::IdentitySensitive { op: at, expr, .. }) => {
                assert_eq!(at, Some(op(input, "Inv")), "{tla}");
                assert!(expr.is_some(), "{tla}");
            }
            Err(other) => panic!("{tla}: expected an identity-sensitive decline, got {other:?}"),
            Ok(_) => panic!("{tla}: expected an identity-sensitive decline"),
        });
    }
    // plain records, and a field of a record holding a product, compare as values
    for inv in [
        r#"[k |-> 1] \in [k : {1}] /\ <<1>> \in {<<1>>, <<2>>}"#.to_string(),
        format!(r#"[f |-> {bad}, g |-> 1]["g"] = 1 /\ [f |-> {bad}, g |-> 1].g = 1"#),
    ] {
        let tla = module(
            "Plain",
            &format!(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' = 1\n\
                 Inv == x = 0 \\/ ({inv})"
            ),
        );
        with_input(&tla, WITH_INV, |input| {
            compile(input, &probe());
        });
    }
}

/// A missing key stops before the second call, not before the first print
#[test]
fn ordered_folds_check_keys_after_prior_effects() {
    use warpspec_gen::pipeline::core_ir::{Action, CoreVal, Effect, Stmt, verify_core};
    use warpspec_gen::pipeline::specialize::specialize;

    let spec = r"---- MODULE Prefix ----
EXTENDS Naturals, Sequences, TLC, Functions
VARIABLE x
Init == x = 0
Step(e,a) == Print(e, a + e)
Next == x' = FoldFunctionOnSet(Step, 0, <<1, 2>>, {1, 3})
====";
    with_input(spec, "INIT Init\nNEXT Next\n", |input| {
        let solved = analyze(input, CompileOptions::default()).unwrap();
        let core = verify_core(specialize(infer_schema(solved).unwrap()).unwrap()).unwrap();
        let Action::Do(stmts, end) = &core.program().next[0].body else {
            panic!("expected the first print before the failure")
        };
        let [
            Stmt::Effect {
                effect: Effect::Print { label, value },
                site,
            },
        ] = stmts.as_slice()
        else {
            panic!("unexpected prefix: {stmts:?}")
        };
        assert_eq!(site.number, Some(1));
        assert_eq!(*label, CoreVal::Static(input.startup.tree.int(1)));
        assert_eq!(label, value);
        assert!(matches!(**end, Action::Raise(_)));
    });
}

#[test]
fn stored_powerset_tests_require_the_original_membership_rule() {
    use warpspec_gen::pipeline::{self, lower::LowerError};

    let power = "SUBSET {1}";
    let union = r"(SUBSET {1}) \cup {{2}}";
    let filter = r"{s \in SUBSET {1} : s # {}}";
    let member = r"m \notin y";
    for (set, view, test) in [
        (power, "x", member),
        (power, "<<x,y>>", member),
        (power, "", member),
        (union, "x", member),
        (union, "", member),
        (power, "", r#"{"a", 2} \notin y"#),
        (power, "x", r"~({m} \subseteq y)"),
        (power, "x", r"{m} \cap y = {}"),
        (power, "x", r"{m} \ y = {m}"),
        (power, "x", r"[i \in y |-> TRUE][m]"),
        (power, "x", r"{m} \notin SUBSET y"),
        (filter, "x", member),
        ("{{}, {1}}", "x", member),
        (filter, "<<x,y>>", member),
    ] {
        let projection = if view.is_empty() { "x" } else { view };
        let tla = module(
            "StoredSet",
            &format!(
                r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {set}
Next == x = 0 /\ x' = 1 /\ y' = y
Inv == IF x = 0 THEN TRUE ELSE {test}
V == {projection}"
            ),
        );
        let mut cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n"
            .to_owned();
        if !view.is_empty() {
            cfg.push_str("VIEW V\n");
        }
        with_input(&tla, &cfg, |input| {
            let result = pipeline::compile(input, probe());
            if set == "{{}, {1}}" {
                result.unwrap();
            } else {
                let err = result.expect_err("expected a membership decline");
                assert!(
                    matches!(&err, LowerError::Declined(DeclineReason::IdentitySensitive { op: Some(id), .. }) if *id == op(input, "Inv")),
                    "{set}, {view}, {test}: {err:?}"
                );
            }
        });
    }
}

/// How each candidate meets a powerset TLC keeps lazily, beside whether the compiled test of
/// the listed members is proven to answer as TLC's rule does
#[test]
fn a_powerset_test_compiles_where_its_candidate_is_proven() {
    use warpspec_gen::pipeline::{self, lower::LowerError};

    let filter = r"{Q \in SUBSET {1, 2} : Q = {}}";
    let pairs = r"{1, 2} \X SUBSET {1, 2}";
    let nested = "SUBSET (SUBSET {1})";
    let cases = [
        // a set's members are only tested in the base, where an untyped model value is absent
        ("SUBSET {1}", r"{m} \notin y", true),
        ("SUBSET {1}", r"{1} \in y", true),
        ("SUBSET {1}", r"{} \in y", true),
        ("SUBSET {1}", r"<<1>> \notin y", false),
        ("SUBSET {1}", r#"{"a"} \notin y"#, false),
        ("SUBSET {1}", r"[i \in y |-> TRUE][{1}]", true),
        ("SUBSET {1}", r"{{1}} \subseteq y", true),
        ("SUBSET {1}", r"Cardinality({{1}, {2}} \cap y) = 1", true),
        ("SUBSET {m, 1}", r"{m} \in y", true),
        // a base that is a powerset fails for a member that is no set
        ("SUBSET {{1}, {2}}", r"{m} \notin y", true),
        (nested, r"{m} \notin y", false),
        (nested, r"{{m}} \notin y", true),
        (nested, r"{{1}} \in y", true),
        // each component is tested in its own factor
        (pairs, r"<<1, {1}>> \in y", true),
        (pairs, r"<<m, {1}>> \notin y", true),
        (pairs, r"<<1, m>> \notin y", false),
        (pairs, r#"<<1, {"a", 2}>> \notin y"#, false),
        ("[{1} -> SUBSET {1}]", r"<<{1}>> \in y", true),
        ("[{1} -> SUBSET {1}]", r"<<m>> \notin y", false),
        // a filter shows only the members it kept
        (filter, r"{} \in y", true),
        (filter, r"{m} \notin y", true),
        (filter, r#"{"a"} \notin y"#, false),
        (r"{Q \in SUBSET {1, 2} : Q # {}}", r"{1} \in y", true),
        (r"{Q \in SUBSET {1, 2} : Q # {}}", r"m \notin y", false),
        (
            r#"{Q \in SUBSET {m, "a"} : Q = {m}}"#,
            r"{1} \notin y",
            false,
        ),
        (
            r"{Q \in SUBSET {{}, {1}} : Q = {{}}}",
            r#"{{"a"}} \notin y"#,
            false,
        ),
        // a set that lists nothing still tests its candidate in its parts
        (r"(SUBSET {1}) \X {}", r"<<m, 1>> \notin y", false),
        (
            r"({1} \X SUBSET {1}) \cup ((SUBSET {1}) \X {})",
            r"<<m, {1}>> \notin y",
            false,
        ),
        (
            r#"{Q \in SUBSET {"a"} : Q = {}} \cup SUBSET {1}"#,
            r"{1} \in y",
            false,
        ),
        (r"UNION {SUBSET {1}, {{2}}}", r"{1} \in y", true),
        (r"UNION {SUBSET {1}, {{2}}}", r"m \notin y", false),
        // what a member holds is no powerset
        (
            pairs,
            r"\A p \in y : (p[1] \in p[2]) = ({p[1]} \subseteq p[2])",
            true,
        ),
        ("SUBSET {1, 2}", r"\A s \in y : m \notin s", true),
        ("{SUBSET {1}}", r"\A s \in y : m \notin s", false),
        ("[a |-> SUBSET {1}]", r"m \notin y.a", false),
        ("[a |-> SUBSET {1}]", r"{1} \in y.a", true),
    ];
    for (set, test, compiles) in cases {
        let tla = module(
            "Candidate",
            &format!(
                r"EXTENDS Integers, FiniteSets
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {set}
Next == x = 0 /\ x' = 1 /\ y' = y
Inv == IF x = 0 THEN TRUE ELSE {test}
V == x"
            ),
        );
        let cfg =
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\nVIEW V\n";
        with_input(&tla, cfg, |input| {
            match (pipeline::compile(input, probe()), compiles) {
                (Ok(_), true) => {}
                (
                    Err(LowerError::Declined(DeclineReason::IdentitySensitive {
                        op: Some(id),
                        ..
                    })),
                    false,
                ) if id == op(input, "Inv") => {}
                (got, _) => panic!("{set}, {test}: {:?}", got.err()),
            }
        });
    }
}

#[test]
fn an_initial_constraint_tests_the_filter_before_the_view_lists_it() {
    let tla = module(
        "FilterConstraint",
        r"CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {s \in SUBSET {1} : s # {}}
Next == UNCHANGED <<x,y>>
Keep == m \notin y
V == <<x,y>>",
    );
    with_input(
        &tla,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nVIEW V\nCONSTANT m = m\n",
        |input| {
            assert!(
                matches!(analyze(input, probe()), Err(DeclineReason::IdentitySensitive { op: Some(id), .. }) if id == op(input, "Keep"))
            );
        },
    );
}

/// How the compiled test of a set hiding members of the sets behind it is proven: by the sort
/// those members share, or by survivors that already have the candidate's
#[test]
fn a_test_of_hidden_members_compiles_where_its_candidate_is_proven() {
    use warpspec_gen::pipeline::{self, lower::LowerError};

    let kept_model = r#"{p \in {m, "a"} \X {1} : p[1] = m}"#;
    let no_edges = r"{e \in {1, 2} \X {1, 2} : FALSE}";
    let same = "y' = y";
    let cases = [
        (kept_model, same, r"<<m, 1>> \in y", true),
        (kept_model, same, r"<<1, 1>> \notin y", false),
        (no_edges, same, r"<<1, 2>> \notin y", true),
        (no_edges, same, r"<<m, 2>> \notin y", true),
        (no_edges, same, r"<<1, 2, 3>> \notin y", true),
        (no_edges, same, r#"<<"a", 2>> \notin y"#, false),
        (no_edges, same, r"{<<1, 2>>} \cap y = {}", true),
        (no_edges, same, r#"{<<1, "a">>} \cap y = {}"#, false),
        // the sort passes through each operator built on the hiding set
        (
            r"{e \in {d \in {1, 2} \X {1, 2} : FALSE} : TRUE}",
            same,
            r#"<<"a", 2>> \notin y"#,
            false,
        ),
        (
            r"{e \in {1, 2} \X {1, 2} : FALSE} \cup ({1} \X {2})",
            same,
            r"<<1, 2>> \in y",
            true,
        ),
        (
            r"SUBSET {e \in {1, 2} \X {1, 2} : FALSE}",
            same,
            r"{<<1, 2>>} \notin y",
            true,
        ),
        (
            r"SUBSET {e \in {1, 2} \X {1, 2} : FALSE}",
            same,
            r#"{<<"a", 2>>} \notin y"#,
            false,
        ),
        // each factor of an empty product keeps its own sort
        ("{}", same, r"<<1, 2>> \notin y \X y", true),
        // a product written at the test is tested factor by factor, so its error compiles, and
        // one behind a definition is a value that lists nothing
        ("{}", same, r#"<<"a", 1>> \notin {1} \X y"#, true),
        (
            "{}",
            same,
            r#"LET S == {1} \X y IN <<"a", 1>> \notin S"#,
            false,
        ),
        (
            r"[{2, 3} -> {}]",
            same,
            r"[i \in {2, 3} |-> 1] \notin y",
            true,
        ),
        (r"[{1, 2} -> {}]", same, r"<<1, 2>> \notin y", true),
        (
            r"{f \in [{2, 3} -> {1}] : FALSE}",
            same,
            r#"[i \in {2, 3} |-> "a"] \notin y"#,
            false,
        ),
        // an enumeration lists all it compares with, and a set taken out of one may not
        (
            r"{{e \in {1, 2} \X {1, 2} : FALSE}}",
            same,
            r"{} \in y",
            true,
        ),
        (
            r"{{e \in {1, 2} \X {1, 2} : FALSE}}",
            same,
            r#"\A s \in y : <<"a", 1>> \notin s"#,
            false,
        ),
        (
            r"{{{e \in {1, 2} \X {1, 2} : FALSE}}}",
            same,
            r#"\A t \in y : \A s \in t : <<"a", 1>> \notin s"#,
            false,
        ),
        (
            r"<<<<{e \in {1, 2} \X {1, 2} : FALSE}>>>>",
            same,
            r#"<<"a", 1>> \notin y[1][1]"#,
            false,
        ),
        // two assignments hiding members of different sorts prove neither
        (
            r"{e \in {1} \X {1} : FALSE}",
            r#"y' = {e \in {"a"} \X {1} : FALSE}"#,
            r"<<1, 1>> \notin y",
            false,
        ),
    ];
    for (set, next, test, compiles) in cases {
        let tla = module(
            "Hidden",
            &format!(
                r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {set}
Next == x = 0 /\ x' = 1 /\ {next}
Inv == IF x = 0 THEN TRUE ELSE {test}
V == x"
            ),
        );
        let cfg =
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\nVIEW V\n";
        with_input(&tla, cfg, |input| {
            match (pipeline::compile(input, probe()), compiles) {
                (Ok(_), true) => {}
                (
                    Err(LowerError::Declined(DeclineReason::IdentitySensitive {
                        op: Some(id),
                        ..
                    })),
                    false,
                ) if id == op(input, "Inv") => {}
                (got, _) => panic!("{set}, {next}, {test}: {:?}", got.err()),
            }
        });
    }
}

/// A sequence variable with too many values to hold one by one is proven by the sort of its
/// elements at each position of the tuples behind the filter
#[test]
fn a_sequence_known_by_its_elements_is_tested_beside_hidden_tuples() {
    use warpspec_gen::pipeline::{self, lower::LowerError};

    for (first, compiles) in [("{1, 2}", true), (r#"{"a"}"#, false)] {
        let tla = module(
            "HiddenTuples",
            &format!(
                r"EXTENDS Integers, Sequences
VARIABLES s, y
Init == s = <<>> /\ y = {{t \in {first} \X {{1, 2}} : FALSE}}
Next == \E n \in 1..5 : Len(s) < 6 /\ s' = Append(s, n) /\ y' = y
Inv == s \notin y
V == s"
            ),
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nVIEW V\n";
        with_input(&tla, cfg, |input| {
            match (pipeline::compile(input, probe()), compiles) {
                (Ok(_), true) => {}
                (
                    Err(LowerError::Declined(DeclineReason::IdentitySensitive {
                        op: Some(id),
                        ..
                    })),
                    false,
                ) if id == op(input, "Inv") => {}
                (got, _) => panic!("{first}: {:?}", got.err()),
            }
        });
    }
}

/// With no VIEW a variable is read through what every step hid in it, joined: a candidate is
/// proven against the join of their sorts, whichever step comes first, and two sorts with no
/// join prove nothing
#[test]
fn hidden_members_of_joinable_sorts_prove_a_candidate_together() {
    use warpspec_gen::pipeline::{self, lower::LowerError};

    let ints = r"{1} \X {1}";
    let pair = r"<<1, 1>> \notin y";
    let string = r#"<<"a", 1>> \notin y"#;
    let cases = [
        (r"{1} \X {}", ints, pair, true),
        (r"{1} \X {m}", ints, pair, true),
        (r"{1} \X {1} \X {1}", ints, pair, true),
        (r"{} \X {1}", r"{1} \X {}", pair, true),
        // the join keeps what each side constrains
        (r"{1} \X {}", ints, string, false),
        (r"{1} \X {m}", ints, string, false),
        (r"{1} \X {1} \X {1}", ints, string, false),
        (r"{} \X {1}", r"{1} \X {}", string, false),
        (r#"{"a"} \X {1}"#, ints, pair, false),
        (r#"{"a"} \X {1}"#, ints, string, false),
    ];
    for (a, b, test, compiles) in cases {
        for (first, second) in [(a, b), (b, a)] {
            let tla = module(
                "Joined",
                &format!(
                    r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {{p \in {first} : FALSE}}
Next == x = 0 /\ x' = 1 /\ y' = {{p \in {second} : FALSE}}
Inv == {test}"
                ),
            );
            let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
            with_input(&tla, cfg, |input| {
                match (pipeline::compile(input, probe()), compiles) {
                    (Ok(_), true) => {}
                    (
                        Err(LowerError::Declined(DeclineReason::IdentitySensitive {
                            op: Some(id),
                            ..
                        })),
                        false,
                    ) if id == op(input, "Inv") => {}
                    (got, _) => panic!("{first}, {second}, {test}: {:?}", got.err()),
                }
            });
        }
    }
}

/// Each step hides members built from what the last one hid, a sort that nests deeper on every
/// walk: the solve gives up on the sort, not on the spec
#[test]
fn a_hidden_sort_that_keeps_growing_settles() {
    for next in [r"{p \in y \X y : FALSE}", r"{s \in SUBSET y : FALSE}"] {
        let tla = module(
            "Growing",
            &format!(
                r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = {{}}
Next == x' = 1 - x /\ y' = {next}
Inv == x \in {{0, 1}}"
            ),
        );
        with_input(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", |input| {
            let (a, plan) = compile(input, &probe());
            assert_eq!(op_facts(input, &a, "Next").0, Some(ExprClass::ValuePure));
            assert_eq!(var(&plan, "x").bounds, closed(0, 1), "{next}");
        });
    }
}

/// A comparison bounds the variable it reads on every path past it, so a counter with more
/// values than the analysis lists keeps the limit its guard gives it, also where another step
/// leaves it unchanged
#[test]
fn a_guard_bounds_a_counter_past_the_exact_limit() {
    let guards = ["y < 600", "600 > y", "~(y >= 600)", "y <= 599"];
    for guard in guards {
        let tla = module(
            "Guarded",
            &format!(
                r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ {guard} /\ y' = y + 1 /\ x' = x
        \/ y = 600 /\ y' = 0 /\ x' = 1 - x
        \/ x' = 1 - x /\ UNCHANGED y"
            ),
        );
        with_input(&tla, "INIT Init\nNEXT Next\n", |input| {
            let (_, plan) = compile(input, &probe());
            assert_eq!(var(&plan, "y").bounds, closed(0, 600), "{guard}");
        });
    }
}

/// A constraint that keeps every other value leaves a list of kept values that grows by one
/// a round, which the solve holds by its bounds rather than following forever
#[test]
fn a_thinned_unbounded_counter_settles() {
    let tla = module(
        "Thinned",
        r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 3 \/ x' = x + 2
Keep == x % 2 = 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\n";
    with_input(&tla, cfg, |input| {
        let (_, plan) = compile(input, &probe());
        let bounds = &var(&plan, "x").bounds;
        assert!(
            matches!(
                bounds,
                Bounds::IntRange {
                    min: 0,
                    open_low: false,
                    open_high: true,
                    ..
                }
            ),
            "{bounds:?}"
        );
    });
}

/// A LET definition is evaluated once for every path that reads it, so no path's guard bounds
/// the value the others read
#[test]
fn a_guard_never_bounds_a_let_value_another_path_reads() {
    let tla = module(
        "Shared",
        r"EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == LET z == y IN
        \/ y < 600 /\ z >= 0 /\ y' = y + 1 /\ x' = x
        \/ y >= 600 /\ y' = 0 /\ x' = z",
    );
    with_input(&tla, "INIT Init\nNEXT Next\n", |input| {
        let (_, plan) = compile(input, &probe());
        assert_eq!(var(&plan, "y").bounds, closed(0, 600));
        assert_eq!(var(&plan, "x").bounds, closed(0, 600));
    });
}

#[test]
fn a_sequence_growing_past_every_listed_length_settles() {
    // the remainder is never below 2, which the analysis cannot tell, so to it q may grow by
    // one constant for ever. TLC: 514 generated, 257 distinct
    solved(
        "Grows",
        "EXTENDS Integers, Sequences\nVARIABLES x, q\nInit == x \\in 1..257 /\\ q = <<1, 2>>\n\
         Next == x' = x /\\ q' = IF (Len(q) * x * 501) % 1000 < 2 THEN Append(q, 1) ELSE q",
        PLAIN,
        |_, _, plan| {
            let q = var(plan, "q");
            assert_eq!(q.sort, Sort::Seq(Box::new(Sort::Int)));
            let Bounds::SeqLen { elem, .. } = &q.bounds else {
                panic!("expected a sequence, got {:?}", q.bounds);
            };
            assert_eq!(**elem, closed(1, 2));
        },
    );
}
