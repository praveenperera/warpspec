//! Claims of a compiled search: ones whose history leaves out the rows a counterexample does not
//! need, failures the search can place but not classify, states it packed, and claims wrong in
//! one fact. The interpreter must reach TLC's verdict from them, or refuse a claim it cannot
//! confirm

use std::num::NonZeroU32;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};

use serde_json::json;
use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::BfsFrontier;
use warpspec_abi::wire::claim::{
    Admission, ArtifactId, BfsExit, Candidate, Check, ConstraintKind, DfidExit, Emission,
    ExitClaim, Expansion, ExpansionExit, ExpansionFault, Fault, History, InitExit, InitFault,
    InitTail, InitialCheck, Later, Occurrence, Passed, Predicate, SearchExit, Standing,
    SuccessorCheck, Visit,
};
use warpspec_interp::{
    CompileRequest, CompileTarget, CompiledRegisters, CompiledSeenStates, EffectGrant, FinalReport,
    Limits, Options, PackedModel, RunConfig, StartupOutcome, Stop, Verdict, startup,
};
use warpspec_sema::startup::StartupIdentity;
use warpspec_value::canon::{CanonValue, Tree};

/// A directory of its own for the spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Row 2 discovers 20, which row 3 generates again before the 3 it discovers. The trace to 3
/// needs rows 0, 1 and 3 alone
const NEXT: &str = "Next == \\/ x = 10 /\\ x' = 20
        \\/ x = 2 /\\ x' = 20
        \\/ x < 4 /\\ x' = x + 1
        \\/ x < 4 /\\ x' = x + 10";

/// How a claim's state word reads as the values of the variables
type Decode = fn(&Tree, u64) -> Vec<CanonValue>;

/// A compiled model whose states are one word each
struct Words<'a> {
    startup: &'a StartupIdentity,
    request: CompileRequest,
    decode: Decode,
}

impl PackedModel for Words<'_> {
    fn startup(&self) -> &StartupIdentity {
        self.startup
    }
    fn projection(&self) -> CompileRequest {
        self.request
    }
    fn artifact_id(&self) -> ArtifactId {
        ArtifactId::from_hex(&"0".repeat(64)).unwrap()
    }
    fn matches_slots(&self, _: &ExitClaim) -> bool {
        true
    }
    fn words(&self) -> u64 {
        1
    }
    fn decode(&self, tree: &Tree, state: &[u64]) -> Result<Vec<CanonValue>, String> {
        Ok((self.decode)(tree, state[0]))
    }
}

/// What the interpreter makes of the claim that the search ended as `exit`
fn settle(body: &str, checks: &str, exit: ExpansionExit) -> Result<FinalReport, Stop> {
    let text = format!("VARIABLE x\nInit == x = 0\n{NEXT}\n{body}");
    let exit = SearchExit::Bfs(BfsExit::ExpansionFailure(exit));
    confirm(&text, checks, None, None, exit)
}

/// [`settle`] for the whole module `text`, searched to depth `dfid` where there is one, whose
/// state words `packed` reads where they are not a word per variable
fn confirm(
    text: &str,
    checks: &str,
    dfid: Option<u32>,
    packed: Option<Decode>,
    exit: SearchExit,
) -> Result<FinalReport, Stop> {
    static NEXT_DIR: AtomicU32 = AtomicU32::new(0);
    let n = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
    let dir = Dir(std::env::temp_dir().join(format!("warpspec-gap-{}-{n}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let (spec, conf) = (dir.0.join("Gap.tla"), dir.0.join("Gap.cfg"));
    let text = format!("---- MODULE Gap ----\nEXTENDS Naturals, TLC\n{text}\n====\n");
    std::fs::write(&spec, text).expect("write the spec");
    let text = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{checks}\n");
    std::fs::write(&conf, text).expect("write the cfg");
    let options = Options {
        dfid: dfid.map(|n| NonZeroU32::new(n).unwrap()),
        ..Options::default()
    };
    startup(
        &spec,
        &conf,
        RunConfig::recorded(options, Limits::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected a search")
            };
            let snapshot = ready.snapshot().unwrap().clone();
            let input = snapshot
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let model = packed.map(|decode| Words {
                startup: input.identity,
                request: input.request,
                decode,
            });
            let request = match &model {
                Some(model) => ready.packed_request(&bound, model)?,
                None => ready.claim_request(&bound)?,
            };
            let claim = ExitClaim::new(request, exit).expect("a sound shape");
            let registers = ready.prove_unused().map_or_else(
                || CompiledRegisters::Supplied(vec![]),
                CompiledRegisters::Unused,
            );
            let seen = CompiledSeenStates::Unused(ready.prove_unused().expect("no seen reads"));
            let exit = match &model {
                Some(model) => ready.bind_packed_claim(&bound, model, claim, registers, seen)?,
                None => ready.bind_claim(&bound, claim, registers, seen)?,
            };
            let (searched, verified) = ready.accept_claim(exit)?;
            searched.finish(verified)
        },
    )
}

fn at(action: u32) -> Occurrence {
    Occurrence {
        action,
        emission: 0,
        slot: action,
        cursor: vec![],
        copy: 0,
    }
}

fn row(parent: u64, visit: Visit, emissions: &[(u32, u64, Admission)]) -> Expansion {
    let emissions = emissions
        .iter()
        .map(|(action, x, admission)| Emission {
            occurrence: at(*action),
            candidate: Candidate {
                state: vec![*x],
                admission: admission.clone(),
            },
        })
        .collect();
    Expansion {
        parent,
        visit,
        emissions,
    }
}

/// The search to row 3, whose predecessor the history leaves out, with `last` emitted there
fn gapped(last: &[(u32, u64, Admission)]) -> History {
    let level = BfsFrontier {
        initial: 1,
        generated: 6,
        distinct: 6,
        width: 3.try_into().unwrap(),
        level: 3.try_into().unwrap(),
    };
    let passed = Passed {
        level,
        generated: 6,
        distinct: 6,
        widest: 2,
    };
    History {
        roots: vec![Candidate {
            state: vec![0],
            admission: Admission::New,
        }],
        rows: vec![
            row(
                0,
                Visit::Dequeue,
                &[(2, 1, Admission::New), (3, 10, Admission::New)],
            ),
            row(
                1,
                Visit::Dequeue,
                &[(2, 2, Admission::New), (3, 11, Admission::New)],
            ),
            row(3, Visit::Resumed(passed), last),
        ],
    }
}

fn recalled(x: u64) -> (u32, u64, Admission) {
    let admission = Admission::Recalled {
        discovery: 5,
        representative: vec![x],
    };
    (1, 20, admission)
}

fn invariant(predicate: Predicate) -> ExpansionFault {
    ExpansionFault::Check(SuccessorCheck::Invariant {
        which: Check {
            index: 0,
            name: "Inv".to_owned().try_into().unwrap(),
        },
        fate: Fate::Kept,
        predicate,
    })
}

fn failed(last: &[(u32, u64, Admission)], failure: ExpansionFault) -> ExpansionExit {
    ExpansionExit {
        history: gapped(last),
        failure,
        step: None,
    }
}

/// Asserts the reported trace takes `x` through `want`
fn assert_trace(r: &FinalReport, want: &[u64]) {
    let trace = &r.report.trace.as_ref().expect("a trace").json["trace"];
    let xs: Vec<_> = trace
        .as_array()
        .expect("states")
        .iter()
        .map(|s| s["vars"]["x"].clone())
        .collect();
    assert_eq!(json!(xs), json!(want));
}

#[test]
fn a_history_with_a_gap_gives_the_whole_trace_and_totals() {
    let last = [recalled(20), (2, 3, Admission::New)];
    let r = settle(
        "Inv == x # 3",
        "INVARIANT Inv",
        failed(&last, invariant(Predicate::Violated {})),
    )
    .expect("a verified violation");
    assert!(matches!(&r.report.verdict, Verdict::Violated { invariant } if invariant == "Inv"));
    assert_trace(&r, &[0, 1, 2, 3]);
}

#[test]
fn a_repeat_must_recall_the_state_it_stands_for() {
    let last = [recalled(21), (2, 3, Admission::New)];
    let r = settle(
        "Inv == x # 3",
        "INVARIANT Inv",
        failed(&last, invariant(Predicate::Violated {})),
    );
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
}

#[test]
fn an_unclassified_invariant_takes_its_class_from_the_replay() {
    const RAISES: &str = "Inv == x # 3 \\/ Assert(FALSE, \"three\")";
    let last = [recalled(20), (2, 3, Admission::New)];
    let check = |later| {
        let which = Check {
            index: 0,
            name: "Inv".to_owned().try_into().unwrap(),
        };
        let fate = Fate::Kept;
        let check = SuccessorCheck::Unclassified { which, fate, later };
        failed(&last, ExpansionFault::Check(check))
    };
    let twelve = |standing| Later {
        state: vec![12],
        standing,
    };
    let claim = || check(vec![twelve(Standing::New {})]);
    let r = settle(RAISES, "INVARIANT Inv", claim()).expect("a verified error");
    assert!(
        matches!(&r.report.verdict, Verdict::InvariantError { invariant, .. } if invariant == "Inv"),
        "{:?}",
        r.report.verdict
    );
    assert_trace(&r, &[0, 1, 2, 3]);
    // TLC passes over the 3 it kept and goes on to 12, so the claim must cover it
    assert!(matches!(
        settle(RAISES, "INVARIANT Inv", check(vec![])),
        Err(Stop::Unsupported(_))
    ));
    let repeat = Standing::Repeats {
        discovery: 4,
        representative: vec![11],
    };
    let r = settle(RAISES, "INVARIANT Inv", check(vec![twelve(repeat)]));
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
    // an invariant that is only false, or holds, raises nothing
    for inv in ["x # 3", "x < 30"] {
        let r = settle(&format!("Inv == {inv}"), "INVARIANT Inv", claim());
        assert!(matches!(r, Err(Stop::Fault(_))), "{inv}: {r:?}");
    }
}

#[test]
fn a_constraint_fault_is_confirmed_on_the_successor_it_names() {
    let claim = |constraint| {
        failed(
            &[recalled(20)],
            ExpansionFault::Constraint {
                occurrence: at(2),
                constraint,
                fault: Fault {
                    site: 0,
                    raised: RaisedKind::Assert,
                },
            },
        )
    };
    let raises = "Fits == x # 3 \\/ Assert(FALSE, \"three\")";
    let r =
        settle(raises, "CONSTRAINT Fits", claim(ConstraintKind::State)).expect("a verified error");
    assert!(
        matches!(&r.report.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.report.verdict
    );
    // the successor's constraint must be the kind that raised, and must raise
    let r = settle(raises, "CONSTRAINT Fits", claim(ConstraintKind::Action));
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
    let r = settle(
        "Fits == x < 30",
        "CONSTRAINT Fits",
        claim(ConstraintKind::State),
    );
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
}

/// [`NEXT`] over a record written out of the order its names were interned in, beside a union
/// TLC builds lazily
const RECORDS: &str = "VARIABLES a, f, n
Init == n = 0 /\\ a = {0} /\\ f = [n |-> 0, a |-> 1]
Go(k) == n' = k /\\ a' = {k} \\cup {0} /\\ f' = [n |-> k, a |-> 1]
Next == \\/ n = 10 /\\ Go(20)
        \\/ n = 2 /\\ Go(20)
        \\/ n < 4 /\\ Go(n + 1)
        \\/ n < 4 /\\ Go(n + 10)
Inv == n # 3";

/// The state of [`RECORDS`] at `n = word`
fn records(tree: &Tree, word: u64) -> Vec<CanonValue> {
    let n = tree.int(word.try_into().unwrap());
    let name = |s| tree.names().get(s).expect("an interned name");
    let fields = vec![(name("n"), n.clone()), (name("a"), tree.int(1))];
    let members = match word {
        0 => vec![n.clone()],
        _ => vec![tree.int(0), n.clone()],
    };
    vec![tree.set(members).unwrap(), tree.record(fields).unwrap(), n]
}

/// Asserts the reported trace takes `n` through `want`, with the record to match
fn assert_records(r: &FinalReport, want: &[u64]) {
    let trace = &r.report.trace.as_ref().expect("a trace").json["trace"];
    let got: Vec<_> = trace
        .as_array()
        .expect("states")
        .iter()
        .map(|s| s["vars"]["n"].clone())
        .collect();
    assert_eq!(json!(got), json!(want));
}

fn packed(exit: ExpansionExit) -> Result<FinalReport, Stop> {
    let exit = SearchExit::Bfs(BfsExit::ExpansionFailure(exit));
    confirm(RECORDS, "INVARIANT Inv", None, Some(records), exit)
}

/// A successor's record keeps the order its step wrote it in until TLC fingerprints it, which
/// is after the run compares it with the claim
#[test]
fn a_record_still_in_the_order_it_was_written_matches_its_packed_state() {
    let last = [recalled(20), (2, 3, Admission::New)];
    let violated = || invariant(Predicate::Violated {});
    let r = packed(failed(&last, violated())).expect("a verified violation");
    assert_eq!(
        r.report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_records(&r, &[0, 1, 2, 3]);
    assert_eq!((r.report.stats.generated, r.report.stats.distinct), (8, 7));
    // the comparison is no weaker for it, for a successor kept or repeated
    let r = packed(failed(&[recalled(20), (2, 4, Admission::New)], violated()));
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
    let r = packed(failed(&[recalled(21), (2, 3, Admission::New)], violated()));
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
}

/// The claim of [`a_history_with_a_gap_gives_the_whole_trace_and_totals`] with one fact wrong
/// gives no verdict
#[test]
fn a_claim_wrong_in_one_fact_gives_no_verdict() {
    let valid = || {
        let last = [recalled(20), (2, 3, Admission::New)];
        failed(&last, invariant(Predicate::Violated {}))
    };
    let run = |exit| settle("Inv == x # 3", "INVARIANT Inv", exit);
    assert!(matches!(
        run(valid())
            .expect("the claim itself stands")
            .report
            .verdict,
        Verdict::Violated { .. }
    ));
    type Corrupt = fn(&mut ExpansionExit);
    let corrupt: [(&str, Corrupt); 9] = [
        ("the failing state", |e| {
            e.history.rows[2].emissions[1].candidate.state[0] = 4;
        }),
        ("a state on the path", |e| {
            e.history.rows[1].emissions[0].candidate.state[0] = 5;
        }),
        ("the initial state", |e| {
            e.history.roots[0].state[0] = 1;
        }),
        ("the failing action", |e| {
            e.history.rows[2].emissions[1].occurrence = at(3);
        }),
        ("an action on the path", |e| {
            e.history.rows[1].emissions[0].occurrence = at(1);
        }),
        ("the failing emission", |e| {
            e.history.rows[2].emissions[1].occurrence.emission = 1;
        }),
        ("the successors before the failure", |e| {
            e.history.rows[2].emissions.remove(0);
        }),
        ("the check", |e| {
            let raised = Fault {
                site: 0,
                raised: RaisedKind::Assert,
            };
            e.failure = invariant(Predicate::Raised { fault: raised });
        }),
        ("the kind of failure", |e| {
            e.history.rows[2].emissions.clear();
            e.failure = ExpansionFault::Deadlock;
        }),
    ];
    for (what, corrupt) in corrupt {
        let mut exit = valid();
        corrupt(&mut exit);
        let r = run(exit);
        assert!(matches!(r, Err(Stop::Fault(_))), "{what}: {r:?}");
    }
}

/// An iterative search generates every initial state before it checks the first, so its claim
/// counts the ones it never checked
#[test]
fn a_claim_that_miscounts_the_initial_states_gives_no_verdict() {
    let run = |remaining| {
        let root = |x| Candidate {
            state: vec![x],
            admission: Admission::New,
        };
        let failure = InitFault::Check(InitialCheck::Invariant {
            which: Check {
                index: 0,
                name: "Inv".to_owned().try_into().unwrap(),
            },
            fate: Fate::Kept,
            predicate: Predicate::Violated {},
        });
        let exit = SearchExit::Dfid(DfidExit::InitFailure(InitExit {
            failure,
            checked: vec![root(0), root(1)],
            tail: InitTail::Batch { remaining },
        }));
        let text = "VARIABLE x\nInit == x \\in 0..3\nNext == x' = x\nInv == x # 1";
        confirm(text, "INVARIANT Inv", Some(4), None, exit)
    };
    let r = run(2).expect("a verified violation");
    assert_eq!(
        r.report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    for miscounted in [1, 3] {
        let r = run(miscounted);
        assert!(matches!(r, Err(Stop::Fault(_))), "{miscounted}: {r:?}");
    }
}
