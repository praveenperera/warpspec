//! Whole published models through the pipeline: the counts TLC gives, every trap and checked
//! store reached on purpose, and hints made wrong

#[path = "support/parity.rs"]
mod parity;

use std::cell::Cell;
use std::ops::ControlFlow;

use parity::{Case, Compiled, Counts, End, Outcome, Reference, invariant_error, on_checker_stack};
use warpspec_gen::pipeline::TrapReason;
use warpspec_gen::pipeline::control::{CompileControl, ControlledError, Halt};

const MODELS: &str = "crates/gen/tests/fixtures/models";

/// A model with the distinct and generated states and the depth TLC gives it
struct Model {
    dir: &'static str,
    name: &'static str,
    counts: Counts,
}

const TWO_PHASE: Model = Model {
    dir: MODELS,
    name: "TwoPhase",
    counts: (288, 1146, 11),
};
/// `TwoPhase` with 5 resource managers
const TWO_PHASE_5: Model = Model {
    dir: MODELS,
    name: "TwoPhase5",
    counts: (8832, 58146, 17),
};
const VOUCHER_ISSUE: Model = Model {
    dir: MODELS,
    name: "VoucherIssue",
    counts: (4199, 26848, 11),
};
const GAME_OF_LIFE: Model = Model {
    dir: MODELS,
    name: "GameOfLife",
    counts: (65536, 131_072, 1),
};
const PAXOS_COMMIT: Model = Model {
    dir: "specs/paxos_commit",
    name: "PaxosCommit",
    counts: (1_321_761, 16_959_159, 28),
};

impl Model {
    fn case(&self) -> Case {
        Case::repo(self.dir, self.name, self.name)
    }

    fn reference(&self) -> Reference {
        Reference {
            end: End::Pass,
            counts: Some(self.counts),
            prints: Vec::new(),
        }
    }

    /// The compiled model, which gives TLC's counts and holds no trap for what the compiler
    /// does not support
    fn answers(&self) -> Compiled {
        let name = self.name;
        let model = (self.case().compile_only()).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        let traps = model.package.traps();
        assert!(
            traps.iter().all(|t| t.reason != TrapReason::Unsupported),
            "{name}: {traps:?}"
        );
        let found = model.found();
        assert!(found.stop.is_none(), "{name}: {found:?}");
        assert_eq!(
            (found.distinct, found.generated, found.depth),
            self.counts,
            "{name}"
        );
        model
    }
}

#[test]
fn small_models_give_tlcs_counts_on_every_engine() {
    on_checker_stack(|| {
        for model in [TWO_PHASE, TWO_PHASE_5, VOUCHER_ISSUE] {
            model.answers().engines_agree_over(10_000);
        }
    });
}

/// 65,536 initial states, which stay one loop over a static domain
#[test]
#[cfg_attr(debug_assertions, ignore = "minutes on an unoptimized LIR interpreter")]
fn a_model_of_many_initial_states_gives_tlcs_counts_on_every_engine() {
    on_checker_stack(|| GAME_OF_LIFE.answers().engines_agree_over(65_536));
}

#[test]
#[cfg_attr(debug_assertions, ignore = "minutes in an unoptimized search")]
fn a_model_of_a_144_member_universe_gives_tlcs_counts() {
    on_checker_stack(|| drop(PAXOS_COMMIT.answers()));
}

#[test]
fn wide_message_sets_lower_to_both_shader_dialects() {
    on_checker_stack(|| {
        let model = PAXOS_COMMIT.case().compile_only().unwrap();
        model.runs_on_gpus();
        assert_eq!(model.package.plan().schema.vars.len(), 3);
    });
}

#[test]
fn large_initial_filters_preserve_product_members() {
    on_checker_stack(|| {
        let product = Case::new(
            "FilterProduct",
            r"EXTENDS Naturals
VARIABLE x
Init == x \in {p \in (0..64) \X (0..64) : p[1] + p[2] = 64}
Next == UNCHANGED x",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for (case, expected) in [
            (product, (65, 130, 1)),
            (
                Case::repo("specs/regress", "InitFilterRuns", "InitFilterRuns"),
                (80601, 160800, 2),
            ),
        ] {
            let found = case.compile_only().unwrap().found();
            assert!(found.stop.is_none(), "{found:?}");
            assert_eq!((found.distinct, found.generated, found.depth), expected);
        }
    });
}

#[test]
fn no_wrong_hint_gives_a_model_a_wrong_answer() {
    on_checker_stack(|| {
        // the largest searches take their share of the seeds
        for (model, seeds) in [
            (TWO_PHASE, 64),
            (VOUCHER_ISSUE, 24),
            (GAME_OF_LIFE, if cfg!(debug_assertions) { 2 } else { 12 }),
            (PAXOS_COMMIT, if cfg!(debug_assertions) { 2 } else { 12 }),
        ] {
            let (case, reference) = (model.case(), model.reference());
            for seed in 0..seeds {
                if let Outcome::Wrong(why) = case.misguessed(&reference, seed) {
                    panic!("{} {seed}: {why}", model.name);
                }
            }
        }
    });
}

/// Each spec reaches a trap in its last state, where TLC answers
#[test]
fn a_run_that_reaches_a_trap_stops_without_an_answer() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let functions = "EXTENDS Integers\nVARIABLES x, s\nInit == x = 0 /\\ s = {1}\n\
                     Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x}\n\
                     Inv == x < 6 \\/ \\E f \\in [s -> s] : f[1] = 1";
    Case::new("ReachUnsupported", functions, cfg).stops(
        End::Pass,
        Some((7, 7, 7)),
        Some(TrapReason::Unsupported),
    );
    let subsets = "EXTENDS Integers, FiniteSets\nVARIABLES x, s\nInit == x = 0 /\\ s = {}\n\
                   Next == x < 6 /\\ x' = x + 1 /\\ s' = s \\cup {x}\n\
                   Inv == x < 5 \\/ Cardinality(SUBSET s) > 1";
    Case::new("ReachCharge", subsets, cfg)
        .max_set_size(16)
        .stops(End::Pass, Some((7, 7, 7)), Some(TrapReason::SetCharge));
    let tuples = "EXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y \\in {<<1>>, <<1, 2>>}\n\
                  Next == x' = 1 - x /\\ UNCHANGED y\nInv == x = 0 \\/ y \\notin {{1}}";
    Case::new("ReachMixed", tuples, cfg).compiles(invariant_error("Inv"), (3, 3, 2));
    let mixed_sub = "EXTENDS Integers\nVARIABLE x\nInit == x = 0\n\
                     Next == x' = 1 - x\nInv == x = 0 \\/ (x \\subseteq {1})";
    Case::new("ReachMixedSubset", mixed_sub, cfg).compiles(invariant_error("Inv"), (2, 2, 2));
    let interval = "EXTENDS Integers, FiniteSets\nVARIABLES x, y\nInit == x = 0 /\\ y = 1\n\
                    Next == x < 14 /\\ x' = x + 1 /\\ y' = (y * 7) % 100003\n\
                    Inv == x < 10 \\/ Cardinality(1 .. y) >= 0";
    Case::new("ReachInterval", interval, cfg).stops(
        End::Pass,
        Some((15, 15, 15)),
        Some(TrapReason::IntervalRoom),
    );
    let wide = "EXTENDS Integers\nVARIABLE x\nInit == x = 1\n\
                Next == x' = IF x > 1000000 THEN 1 ELSE x * 10\nInv == x * 5000 > 0";
    Case::new("ReachCapacity", wide, cfg).stops(
        End::Pass,
        Some((8, 9, 8)),
        Some(TrapReason::Capacity),
    );
    let deep = "EXTENDS Integers\nVARIABLE x\nRECURSIVE Down(_)\n\
                Down(n) == IF n = 0 \\/ n = -40 THEN 0 ELSE Down(n - 1)\n\
                Init == x = 0\nNext == x < 3 /\\ x' = x + 1 + Down(x - 2)";
    let next = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    Case::new("ReachDepth", deep, next).stops(
        End::Pass,
        Some((4, 4, 4)),
        Some(TrapReason::RecursionDepth),
    );
}

/// Each spec stores a value past the room its guess gave the variable
#[test]
fn a_run_that_stores_a_value_past_its_layout_stops_without_an_answer() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let case = |name: &str, init: &str, next: &str| {
        let body = format!(
            "EXTENDS Integers, Sequences\nVARIABLES x, y\nInit == x = 0 /\\ y = {init}\n\
             Next == x < 40 /\\ x' = x + 1 /\\ y' = {next}"
        );
        Case::new(name, &body, cfg)
    };
    let counts = Some((41, 41, 41));
    case("WideInt", "1", "y + 7")
        .int_bits(6)
        .stops(End::Pass, counts, None);
    case("NegativeInt", "1", "y - 7")
        .int_bits(6)
        .stops(End::Pass, counts, None);
    case("ManyMembers", "{}", r"y \cup {x * x * x}").stops(End::Pass, counts, None);
    case(
        "LongSequence",
        "<<>>",
        r"IF x < 40 THEN y \o <<1, x>> ELSE y",
    )
    .stops(End::Pass, counts, None);
}

/// Goes on for `left` polls, then stops the compilation
struct StopsAfter {
    left: Cell<u32>,
    halt: Halt,
}

impl CompileControl for StopsAfter {
    fn poll(&self) -> ControlFlow<Halt> {
        match self.left.get().checked_sub(1) {
            Some(left) => {
                self.left.set(left);
                ControlFlow::Continue(())
            }
            None => ControlFlow::Break(self.halt),
        }
    }
}

#[test]
fn a_compilation_stops_at_whichever_poll_says_so() {
    on_checker_stack(|| {
        let case = VOUCHER_ISSUE.case();
        let mut polls = 0;
        // each poll of a whole compilation in turn, until none is left to stop it
        loop {
            let halt = if polls % 2 == 0 {
                Halt::Answered
            } else {
                Halt::Deadline
            };
            let control = StopsAfter {
                left: Cell::new(polls),
                halt,
            };
            match case.compile_under(&control) {
                Ok(_) => break,
                Err(ControlledError::Halted(h)) => assert_eq!(h, halt, "poll {polls}"),
                Err(other) => panic!("poll {polls}: {other}"),
            }
            polls += 1;
        }
        // long passes poll as they work, not only between passes
        assert!(polls > 10, "{polls} polls");
    });
}

#[test]
fn ewd840_preserves_initial_order_and_both_temporal_checks() {
    use warpspec_lir::ir::Liveness;
    use warpspec_trace::Val;

    on_checker_stack(|| {
        let dir = "corpus/examples/specifications/ewd840";
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        if !root.join("corpus/examples/specifications").is_dir() {
            eprintln!("skipped: no corpus/examples checkout");
            return;
        }
        let cfg = std::fs::read_to_string(root.join(dir).join("EWD840.cfg")).unwrap();
        let tmp = tempfile::tempdir().unwrap();
        let base = tmp.path().join("Seven");
        std::fs::write(base.with_extension("cfg"), cfg.replace("N = 3", "N = 7")).unwrap();
        let case = Case::repo(dir, "EWD840", base.to_str().unwrap());
        let pkg = case
            .compile_under(&warpspec_gen::pipeline::control::Unbounded)
            .unwrap();
        let lir = pkg.lir().unwrap();
        let Liveness::Lowered(live) = &lir.live else {
            panic!("missing temporal checks")
        };
        assert_eq!(
            live.meta()
                .unwrap()
                .checks
                .into_iter()
                .map(|c| c.property)
                .collect::<Vec<_>>(),
            ["Liveness", "TDSpec"]
        );
        assert_eq!(lir.meta.init_generated, 114_688);
        let maps = |a: Val, b: Val| {
            (0..128)
                .map(|index| {
                    Val::Fun(
                        (0..7)
                            .map(|key| {
                                let value = if index & (64 >> key) == 0 { &a } else { &b };
                                (Val::Int(key), value.clone())
                            })
                            .collect(),
                    )
                })
                .collect::<Vec<_>>()
        };
        let active = maps(Val::Bool(false), Val::Bool(true));
        let color = maps(Val::Str("white".into()), Val::Str("black".into()));
        let mut rows = lir
            .meta
            .init
            .chunks_exact(usize::try_from(lir.meta.words).unwrap());
        assert_eq!(rows.len(), 114_688);
        for a in &active {
            for c in &color {
                for pos in 0..7 {
                    let row = pkg.layout().decode(rows.next().unwrap());
                    assert_eq!(&row[0].1, a);
                    assert_eq!(&row[1].1, c);
                    assert_eq!(row[2].1, Val::Int(pos));
                    assert_eq!(row[3].1, Val::Str("black".into()));
                }
            }
        }
    });
}

#[test]
fn a_filtered_initial_product_needs_no_repeat_expansion() {
    use warpspec_gen::pipeline::{DeclineReason, lower::LowerError};
    on_checker_stack(|| {
        let case = Case::new(
            "Filtered",
            r"EXTENDS Naturals
VARIABLES f, g
Init == /\ f \in [1..5 -> 0..3]
        /\ g \in [1..5 -> BOOLEAN]
        /\ \A i \in 1..5 : f[i] > 1 => g[i]
Next == UNCHANGED <<f, g>>",
            "INIT Init\nNEXT Next",
        );
        // one attempt at each unroll limit takes about 950 polls, and repeating the failed
        // expansions takes about 1200
        let control = StopsAfter {
            left: Cell::new(1100),
            halt: Halt::Deadline,
        };
        let outcome = case.compile_under(&control).map(|_| ());
        assert!(
            matches!(
                outcome,
                Err(ControlledError::Lower(LowerError::Declined(
                    DeclineReason::Expansion(_)
                )))
            ),
            "{outcome:?}"
        );
    });
}

#[test]
#[cfg_attr(debug_assertions, ignore = "large search in the LIR interpreter")]
fn shared_initial_rows_agree_on_every_engine() {
    on_checker_stack(|| {
        Case::new(
            "Shared",
            r"EXTENDS Naturals, TLC
VARIABLES x, y, z
Row == x \in 1..193 /\ y \in 1..211 /\ z \in 0..1
Init == Row \/ (x = 1 /\ y = 1 /\ z = 0) \/ (x = 1 /\ y = 2 /\ z = 2)
Keep == z # 2
TypeOK == x \in 1..193 /\ y \in 1..211 /\ z \in 0..2
Next == UNCHANGED <<x, y, z>>",
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK\n",
        )
        .compiles(End::Pass, (81_446, 162_894, 1));
    });
}
