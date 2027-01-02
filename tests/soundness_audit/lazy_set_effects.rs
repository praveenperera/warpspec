//! When TLC tests each member of a set whose test reads a register or prints, by the operation
//! that holds the set. Each expectation is what TLC 2026.11.28 gives
use crate::evaluation_order::{
    Answer, Decline, Refusals, assert_answer, assert_declined, forces_compiled,
};
use crate::gen_error_class::EVERY_BACKEND;
use crate::harness::AUTO_COLD;
use crate::support::{check, modes, write_spec};

/// How a step gives the variable its value
enum Step {
    In(String),
    Is(String),
}

/// A step over one set from Init and from Next: TLC prints the same lines for both
struct Walk {
    name: &'static str,
    step: Step,
    /// Distinct and generated states from Init, then from Next
    init: (u64, u64),
    next: (u64, u64),
    prints: &'static [&'static str],
    engines: Engines,
}

/// Which engines answer. The others stop with no part of an answer
#[derive(Clone, Copy)]
enum Engines {
    All,
    /// A forced compiled search stops from Init, from Next
    Interpreter([Option<Decline>; 2]),
    /// No engine follows TLC from Init, from Next
    None([Refusals; 2]),
}

const UNTOLD_UNION: Decline =
    Decline::Identity("an assignment from a UNION whose order the syntax does not tell");
const UNTOLD_EFFECT: Decline =
    Decline::Generation("an effect in a walk of a set whose order the syntax does not tell");
const INIT_REGISTER: Decline =
    Decline::Generation("a register Init writes, read in a set or function TLC evaluates later");

const PAIRS: &str = "({1,2} \\X {0})";

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

fn run(name: &str, tla: &str, engines: Engines, from: usize, want: &Answer) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), name, tla, CFG);
    for backend in EVERY_BACKEND {
        for (i, mode) in modes(dir.path(), name).iter().enumerate() {
            if i > 0 && backend == "interp" {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, mode);
            let at = format!("{name} {backend} {mode:?}");
            let compiled = i > 0 || forces_compiled(backend);
            let stop = match engines {
                Engines::All => None,
                Engines::Interpreter(why) => why[from].filter(|_| compiled),
                Engines::None(why) if compiled => Some(why[from].compiled),
                Engines::None(why) if backend == AUTO_COLD => Some(why[from].cold),
                Engines::None(why) => Some(why[from].interp),
            };
            match stop {
                Some(why) => assert_declined(&at, code, &v, why),
                None => assert_answer(&at, code, &v, want),
            }
        }
    }
}

fn walk_all(walks: Vec<Walk>) {
    for walk in walks {
        for (from, place) in ["Init", "Next"].into_iter().enumerate() {
            let name = format!("{}{place}", walk.name);
            let var = ["x", "x'"][from];
            let value = match &walk.step {
                Step::In(set) => format!("{var} \\in {set}"),
                Step::Is(value) => format!("{var} = ({value})"),
            };
            let step = format!("{value} /\\ PrintT(<<\"r\", {var}, TLCGet(1)>>) /\\ TLCSet(1, 1)");
            let (body, (distinct, generated), depth) = if from == 0 {
                (format!("Init == {step}\nNext == UNCHANGED x"), walk.init, 1)
            } else {
                let next = format!("Next == TLCGet(\"level\") = 1 /\\ {step}");
                (format!("Init == x = <<0,0>>\n{next}"), walk.next, 2)
            };
            let tla = format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 0)\n{body}\n====\n"
            );
            let want = Answer::passed((distinct, generated, depth)).printing(walk.prints);
            run(&name, &tla, walk.engines, from, &want);
        }
    }
}

/// A lazy set that reads register 1, which the step writes at its end. TLC tests a member as the
/// operation reaches it: the rest of the step for the members before has run where the operation
/// stays lazy, and none has where it lists its members first, as a `SUBSET` does. The step prints
/// the register beside each member
#[test]
fn each_operation_reads_a_register_when_tlc_tests_its_members() {
    const LATE: &str = "{t \\in ({1,2} \\X {0}) : t = <<1,0>> \\/ TLCGet(1) = 1}";
    const READ: &str = "TlcGet in the predicate of a filter TLC keeps lazy";
    let none = Engines::None([
        Refusals {
            interp: Decline::Runner(READ),
            compiled: UNTOLD_UNION,
            cold: Decline::Generation(READ),
        },
        Refusals {
            interp: Decline::Runner(READ),
            compiled: Decline::SetOrder,
            cold: Decline::Runner(READ),
        },
    ]);
    walk_all(vec![
        Walk {
            name: "Filter",
            step: Step::In(format!("{LATE}")),
            init: (2, 4),
            next: (3, 3),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#, r#"<<"r", <<2, 0>>, 1>>"#],
            engines: Engines::All,
        },
        Walk {
            name: "Cap",
            step: Step::In(format!("({PAIRS} \\cap {LATE})")),
            init: (2, 4),
            next: (3, 3),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#, r#"<<"r", <<2, 0>>, 1>>"#],
            engines: Engines::All,
        },
        Walk {
            name: "Diff",
            step: Step::In(format!(
                "({PAIRS} \\ {{t \\in {PAIRS} : t = <<2,0>> /\\ TLCGet(1) = 0}})"
            )),
            init: (2, 4),
            next: (3, 3),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#, r#"<<"r", <<2, 0>>, 1>>"#],
            engines: Engines::All,
        },
        Walk {
            name: "Cup",
            step: Step::In(format!("({LATE} \\cup {{<<5,5>>}})")),
            init: (3, 6),
            next: (4, 4),
            prints: &[
                r#"<<"r", <<5, 5>>, 0>>"#,
                r#"<<"r", <<1, 0>>, 1>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "CupRight",
            step: Step::In(format!("({{<<5,5>>}} \\cup {LATE})")),
            init: (3, 6),
            next: (4, 4),
            prints: &[
                r#"<<"r", <<5, 5>>, 0>>"#,
                r#"<<"r", <<1, 0>>, 1>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "UnionOfTwo",
            step: Step::In(format!("UNION {{{LATE}, {{<<5,5>>}}}}")),
            init: (3, 6),
            next: (4, 4),
            prints: &[
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
                r#"<<"r", <<5, 5>>, 1>>"#,
            ],
            engines: none,
        },
        Walk {
            name: "UnionOfOne",
            step: Step::In(format!("UNION {{{LATE}}}")),
            init: (2, 4),
            next: (3, 3),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#, r#"<<"r", <<2, 0>>, 1>>"#],
            engines: Engines::Interpreter([Some(UNTOLD_UNION), Some(Decline::SetOrder)]),
        },
        Walk {
            name: "Subset",
            step: Step::In(format!("SUBSET {LATE}")),
            init: (2, 4),
            next: (3, 3),
            prints: &[r#"<<"r", {}, 0>>"#, r#"<<"r", {<<1, 0>>}, 1>>"#],
            engines: Engines::Interpreter([Some(INIT_REGISTER), Some(UNTOLD_EFFECT)]),
        },
        Walk {
            name: "Choose",
            step: Step::Is(format!("CHOOSE t \\in {PAIRS} : TLCGet(1) = t[1] - 1")),
            init: (1, 2),
            next: (2, 2),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#],
            engines: Engines::All,
        },
        Walk {
            name: "ChooseIn",
            step: Step::Is(format!("CHOOSE t \\in {LATE} : t[1] = 1")),
            init: (1, 2),
            next: (2, 2),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#],
            engines: Engines::Interpreter([None, Some(UNTOLD_EFFECT)]),
        },
        Walk {
            name: "FilterBuilt",
            step: Step::In(
                "{t \\in {<<2,0>>, <<1,0>>} : t = <<1,0>> \\/ TLCGet(1) = 1}".to_owned(),
            ),
            init: (1, 2),
            next: (2, 2),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#],
            engines: Engines::All,
        },
        Walk {
            name: "CapRev",
            step: Step::In(format!("({LATE} \\cap {PAIRS})")),
            init: (2, 4),
            next: (3, 3),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#, r#"<<"r", <<2, 0>>, 1>>"#],
            engines: Engines::All,
        },
        Walk {
            name: "DiffRev",
            step: Step::In(format!("({LATE} \\ {{<<5,5>>}})")),
            init: (2, 4),
            next: (3, 3),
            prints: &[r#"<<"r", <<1, 0>>, 0>>"#, r#"<<"r", <<2, 0>>, 1>>"#],
            engines: Engines::All,
        },
    ]);
}

/// A set whose test prints each member, alone or under a `\cap` or `\` with a set written out of
/// order with a repeat. TLC tests the written members as they stand, sorts a set it lists, and
/// prints each test before the rest of the step for a member a lazy operation reaches
#[test]
fn each_operation_prints_a_test_when_tlc_runs_it() {
    const TWICE: &str = "{<<2,0>>, <<1,0>>, <<2,0>>}";
    const TEST: &str = "{m \\in ((1..2) \\X {0}) : PrintT(m)}";
    const NONE: &str = "{m \\in ((1..2) \\X {0}) : PrintT(m) /\\ FALSE}";
    walk_all(vec![
        Walk {
            name: "Cap",
            step: Step::In(format!("({TWICE} \\cap {TEST})")),
            init: (2, 4),
            next: (3, 3),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "Diff",
            step: Step::In(format!("({TWICE} \\ {NONE})")),
            init: (2, 4),
            next: (3, 3),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "Cup",
            step: Step::In(format!("({TWICE} \\cup {TEST})")),
            init: (2, 6),
            next: (3, 5),
            prints: &[
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
                "<<1, 0>>",
                r#"<<"r", <<1, 0>>, 1>>"#,
                "<<2, 0>>",
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "CupRev",
            step: Step::In(format!("({TEST} \\cup {TWICE})")),
            init: (2, 6),
            next: (3, 5),
            prints: &[
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
                "<<1, 0>>",
                r#"<<"r", <<1, 0>>, 1>>"#,
                "<<2, 0>>",
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "UnionOfTwo",
            step: Step::In(format!("UNION {{{TWICE}, {TEST}}}")),
            init: (2, 4),
            next: (3, 3),
            prints: &[
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::Interpreter([Some(UNTOLD_UNION), Some(Decline::SetOrder)]),
        },
        Walk {
            name: "UnionOfOne",
            step: Step::In(format!("UNION {{{TEST}}}")),
            init: (2, 4),
            next: (3, 3),
            prints: &[
                "<<1, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
                "<<2, 0>>",
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::Interpreter([Some(UNTOLD_UNION), Some(Decline::SetOrder)]),
        },
        Walk {
            name: "Subset",
            step: Step::In(format!("SUBSET {TEST}")),
            init: (4, 8),
            next: (5, 5),
            prints: &[
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", {}, 0>>"#,
                r#"<<"r", {<<1, 0>>}, 1>>"#,
                r#"<<"r", {<<2, 0>>}, 1>>"#,
                r#"<<"r", {<<1, 0>>, <<2, 0>>}, 1>>"#,
            ],
            engines: Engines::Interpreter([Some(UNTOLD_EFFECT), Some(UNTOLD_EFFECT)]),
        },
        Walk {
            name: "SubsetCap",
            step: Step::In(format!("SUBSET ({TWICE} \\cap {TEST})")),
            init: (4, 8),
            next: (5, 5),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", {}, 0>>"#,
                r#"<<"r", {<<1, 0>>}, 1>>"#,
                r#"<<"r", {<<2, 0>>}, 1>>"#,
                r#"<<"r", {<<1, 0>>, <<2, 0>>}, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "Filter",
            step: Step::In(format!("{{m \\in {TWICE} : PrintT(m)}}")),
            init: (2, 4),
            next: (3, 3),
            prints: &[
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "FilterTwo",
            step: Step::In(format!("{{m \\in {TEST} : PrintT(<<\"f\", m>>)}}")),
            init: (2, 4),
            next: (3, 3),
            prints: &[
                "<<1, 0>>",
                r#"<<"f", <<1, 0>>>>"#,
                r#"<<"r", <<1, 0>>, 0>>"#,
                "<<2, 0>>",
                r#"<<"f", <<2, 0>>>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "Choose",
            step: Step::Is(format!("CHOOSE m \\in {TWICE} : PrintT(m) /\\ m[1] = 2")),
            init: (1, 2),
            next: (2, 2),
            prints: &["<<1, 0>>", "<<2, 0>>", r#"<<"r", <<2, 0>>, 0>>"#],
            engines: Engines::All,
        },
        Walk {
            name: "ChooseIn",
            step: Step::Is(format!(
                "CHOOSE m \\in {TEST} : PrintT(<<\"c\", m>>) /\\ m[1] = 2"
            )),
            init: (1, 2),
            next: (2, 2),
            prints: &[
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"c", <<1, 0>>>>"#,
                r#"<<"c", <<2, 0>>>>"#,
                r#"<<"r", <<2, 0>>, 0>>"#,
            ],
            engines: Engines::Interpreter([Some(UNTOLD_EFFECT), Some(UNTOLD_EFFECT)]),
        },
        Walk {
            name: "ChooseCap",
            step: Step::Is(format!("CHOOSE m \\in ({TWICE} \\cap {TEST}) : m[1] = 1")),
            init: (1, 2),
            next: (2, 2),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "FilterCapIn",
            step: Step::In(format!(
                "{{m \\in ({TWICE} \\cap {TEST}) : PrintT(<<\"f\", m>>)}}"
            )),
            init: (2, 4),
            next: (3, 3),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"f", <<1, 0>>>>"#,
                r#"<<"f", <<2, 0>>>>"#,
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "UnionCap",
            step: Step::In(format!("UNION {{{TWICE} \\cap {TEST}, {{<<5,5>>}}}}")),
            init: (3, 6),
            next: (4, 4),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
                r#"<<"r", <<5, 5>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "CupCap",
            step: Step::In(format!("(({TWICE} \\cap {TEST}) \\cup {{<<5,5>>}})")),
            init: (3, 6),
            next: (4, 4),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", <<1, 0>>, 0>>"#,
                r#"<<"r", <<2, 0>>, 1>>"#,
                r#"<<"r", <<5, 5>>, 1>>"#,
            ],
            engines: Engines::All,
        },
        Walk {
            name: "SubDiff",
            step: Step::In(format!("SUBSET ({TWICE} \\ {NONE})")),
            init: (4, 8),
            next: (5, 5),
            prints: &[
                "<<2, 0>>",
                "<<1, 0>>",
                "<<2, 0>>",
                r#"<<"r", {}, 0>>"#,
                r#"<<"r", {<<1, 0>>}, 1>>"#,
                r#"<<"r", {<<2, 0>>}, 1>>"#,
                r#"<<"r", {<<1, 0>>, <<2, 0>>}, 1>>"#,
            ],
            engines: Engines::All,
        },
    ]);
}

/// TLC evaluates a constant definition once at startup and sorts the set it keeps, so each later
/// test of its members runs in sorted order, whatever order the definition writes
#[test]
fn a_constant_definition_is_tested_in_sorted_order() {
    const TEST: &str = "{m \\in ((1..2) \\X {0}) : PrintT(m)}";
    const NONE: &str = "{m \\in ((1..2) \\X {0}) : PrintT(m) /\\ FALSE}";
    const TWICE: &str = "D == {<<2,0>>, <<1,0>>, <<2,0>>}";
    let untold = Engines::Interpreter([
        None,
        Some(Decline::Walk(
            "a test with effects of each entry of a set TLC may hold unsorted",
        )),
    ]);
    for (name, defs, step, answer, engines) in [
        (
            "Repeated",
            TWICE,
            format!("x' \\in (D \\cap {TEST})"),
            (3, 3, 2),
            Engines::All,
        ),
        (
            "Compared",
            "D == {<<2,0>>, <<1,0>>}\nASSUME D = D",
            format!("x' \\in (D \\cap {TEST})"),
            (3, 3, 2),
            Engines::All,
        ),
        (
            "Once",
            "D == {<<2,0>>, <<1,0>>}",
            format!("x' \\in (D \\cap {TEST})"),
            (3, 3, 2),
            Engines::All,
        ),
        (
            "Union",
            "D == {<<2,0>>, <<1,0>>} \\cup {<<2,0>>}",
            format!("x' \\in (D \\cap {TEST})"),
            (3, 3, 2),
            Engines::All,
        ),
        (
            "Named",
            "B == {<<2,0>>, <<1,0>>, <<2,0>>}\nD == B",
            format!("x' \\in (D \\cap {TEST})"),
            (3, 3, 2),
            Engines::All,
        ),
        (
            "Compare",
            TWICE,
            format!("x' = <<1,0>> /\\ (D \\cap {TEST}) # {{}}"),
            (2, 2, 2),
            Engines::All,
        ),
        (
            "Difference",
            TWICE,
            format!("x' \\in (D \\ {NONE})"),
            (3, 3, 2),
            Engines::All,
        ),
        (
            "InAnArm",
            TWICE,
            format!("x' \\in ((IF x = <<0,0>> THEN D ELSE {{}}) \\cap {TEST})"),
            (3, 3, 2),
            untold,
        ),
        (
            "Let",
            TWICE,
            format!("LET q == D IN x' \\in (q \\cap {TEST})"),
            (3, 3, 2),
            untold,
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{defs}\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ {step}\n====\n"
        );
        let want = Answer::passed(answer).printing(&["<<1, 0>>", "<<2, 0>>"]);
        run(name, &tla, engines, 1, &want);
    }
}
