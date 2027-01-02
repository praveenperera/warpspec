//! Negative controls: each way to lose an answer fails, and for that reason

use std::collections::BTreeSet;
use std::path::Path;

use super::allowed::{ENTRIES, Entry, Flip, Ground};
use super::answer::{
    self, Answer, Answering, Aspect, By, Fallback, Limit, Part, Run, of_report, of_tlc, of_tool_run,
};
use super::differences::Differences;
use super::gpu::{
    self, Column, FalseYes, GpuBackend, GpuGave, GpuRecord, GpuSaid, Said, Was as GpuWas,
};
use super::history::{self, Change, GpuChange, OpenLoss, Rows};
use super::judge::{
    Evidence, Excuse, Excused, Failure, Judgement, Kinds, Loss, Reviewed, Shards, cover, judge,
};
use super::matrix::{self, Outcome, matrix};
use super::open_losses::{self, Cell, Kept, OpenLosses, Place};
use super::options::{self, Ran};
use super::record::{
    self, AskBaseline, Baseline, Case, CaseId, Engine, GpuOnly, Mode, Panel, PerMode, Record, Row,
    Scope, Search, Tlc, Was, Way, classify, sha256,
};
use super::replay::Replay;
use super::reuse::{self, MustRun, Passed, Seconds};
use super::run::{self, without_dir};
use super::walks::{self, Ending};
use crate::verify::expected::TlcBug;
use crate::verify::release_record::CommitSha;
use crate::verify::trace_validate::oracle::ToolRun;

const MODULE: &str = "results/kept-answers/specs/registers/RegisterBreaksInvariant.tla";

fn commit(digit: char) -> CommitSha {
    digit.to_string().repeat(40).parse().unwrap()
}

fn id(name: &str) -> CaseId {
    CaseId::try_from(name.to_owned()).unwrap()
}

/// A violated invariant with prints, register values and a trace
fn answer() -> serde_json::Value {
    serde_json::json!({
        "exit": 12,
        "counts": {"generated": 7, "distinct": 5, "depth": 3},
        "failure": {"invariant": "Inv"},
        "trace": [{"x": "0"}, {"x": "1"}],
        "back_to": null,
        "prints": ["\"a\"", "\"b\""],
        "trace_prints": ["\"b\""],
        "registers": [{"index": 1, "value": "1"}, {"index": 1, "value": "2"}],
    })
}

fn parsed(answer: serde_json::Value) -> Answer {
    serde_json::from_value(answer).unwrap()
}

fn parsed_tlc(tlc: serde_json::Value) -> Tlc {
    serde_json::from_value(tlc).unwrap()
}

fn by(engine: Answering) -> By {
    By {
        engine: Some(engine),
        fallback: None,
    }
}

/// The engine that answers in `mode` where nothing is wrong
fn engine_of(mode: Mode) -> Answering {
    match mode.engine() {
        Engine::Interp => Answering::Interp,
        Engine::AutoCold if mode.is_race() => Answering::Interp,
        Engine::AutoCold | Engine::AutoWarm | Engine::AutoUnprobed | Engine::Jit => Answering::Jit,
    }
}

fn gave(answer: serde_json::Value) -> Run {
    Run::Answered {
        answer: Box::new(parsed(answer)),
        by: by(Answering::Jit),
    }
}

fn was(answer: serde_json::Value) -> Was {
    Was::Answered {
        answer: Box::new(parsed(answer)),
        by: by(Answering::Jit),
    }
}

/// A record of one case, which the baseline answered as TLC did in every mode but the default `dfid`
fn record() -> Record {
    let panel: Panel = toml::from_str(&format!(
        r#"
        tlc = "faafd1753"
        [baseline]
        version = "0.4.0"
        archive_sha256 = "{}"
        [[case]]
        id = "Case"
        spec = "{MODULE}"
        cfg = "RegisterBreaksInvariant"
        "#,
        sha256(b"archive")
    ))
    .unwrap();
    let case = panel.cases()[0].clone();
    let tlc = Tlc::Answered(parsed(answer()));
    let was = PerMode::try_from_fn(|mode| {
        Ok::<_, ()>(match mode {
            Mode::AutoDfid => Was::Stopped {
                kind: "generation:unsupported".to_owned(),
                message: "no".to_owned(),
            },
            _ => Was::MatchedTlc(by(engine_of(mode))),
        })
    })
    .unwrap();
    let row = Row {
        inputs: [].into(),
        tlc_revision: panel.tlc.clone(),
        tlc: serde_json::from_value(serde_json::json!({
            "breadth": tlc, "continue": tlc, "deepening": tlc, "simulate": tlc, "generate": tlc,
        }))
        .unwrap(),
        tlc_by_default: None,
        baseline: panel.baseline.version.clone(),
        was,
        case,
    };
    Record {
        panel,
        rows: [(id("Case"), row)].into(),
        options: [(id("tlc-metadir"), option_row())].into(),
        gpu_only: Vec::new(),
        not_asked: Vec::new(),
        false_yes: Vec::new(),
        gpu: gpu_record(&[("Case", "eligible", "eligible")]),
    }
}

/// `gpu.json` with a case, and what the baseline said of it on CUDA and on Metal, in each row
fn gpu_json(rows: &[(&str, &str, &str)]) -> String {
    let digest = sha256(b"program");
    let cases: Vec<_> = (rows.iter())
        .map(|(case, cuda, metal)| {
            serde_json::json!({"case": case, "gpu_cuda": cuda, "gpu_metal": metal})
        })
        .collect();
    let baseline = serde_json::json!({
        "version": "0.4.0",
        "commit": commit('4'),
        "binary_sha256": {"gpu_cuda": digest, "gpu_metal": digest},
    });
    serde_json::json!({"baseline": baseline, "cases": cases}).to_string()
}

fn gpu_record(rows: &[(&str, &str, &str)]) -> GpuRecord {
    GpuRecord::parse(&gpu_json(rows)).unwrap()
}

/// Evidence in which every mode gave TLC's answer
fn kept(record: &Record) -> Evidence {
    let runs = (Mode::ALL.iter())
        .map(|&mode| {
            let run = Run::Answered {
                answer: Box::new(parsed(answer())),
                by: by(engine_of(mode)),
            };
            (mode, run)
        })
        .collect();
    Evidence {
        commit: commit('a'),
        rows: record.digests().unwrap(),
        runs: [(id("Case"), runs)].into(),
        options: [(id("tlc-metadir"), ran(answer()))].into(),
        gpu: said(&[("Case", Said::Eligible)]),
    }
}

/// What a build says of CUDA, and then of Metal
fn gpus(cuda: &[(&str, Said)], metal: &[(&str, Said)]) -> GpuSaid {
    let said = |cases: &[(&str, Said)]| {
        (cases.iter())
            .map(|(case, said)| (id(case), said.clone()))
            .collect()
    };
    [
        (GpuBackend::GpuCuda, said(cuda)),
        (GpuBackend::GpuMetal, said(metal)),
    ]
    .into()
}

fn said(cases: &[(&str, Said)]) -> GpuSaid {
    gpus(cases, cases)
}

/// `warpspec tlc -metadir`, which the baseline answered as TLC did, and which writes a file
fn option_row() -> options::Row {
    serde_json::from_value(serde_json::json!({
        "list": {
            "id": "tlc-metadir",
            "spec": MODULE,
            "cfg": "RegisterBreaksInvariant",
            "ask": {"tlc": ["-metadir", "md", "-dump", "all.dump"]},
        },
        "tlc_revision": "faafd1753",
        "inputs": {},
        "tlc": {"answered": answer()},
        "baseline": "0.4.0",
        "was": {"run": gave(answer()), "wrote": ["all.dump"]},
    }))
    .unwrap()
}

fn ran(answer: serde_json::Value) -> Ran {
    Ran {
        run: gave(answer),
        wrote: ["all.dump".to_owned()].into(),
    }
}

fn judgement(record: &Record, evidence: &Evidence) -> Judgement {
    judgement_with(record, evidence, &[])
}

fn judgement_with(record: &Record, evidence: &Evidence, entries: &[Entry]) -> Judgement {
    let digest = record.digests().unwrap();
    judge(
        record,
        &digest,
        (Scope::Full, Shards::ALL),
        &commit('a'),
        evidence,
        Reviewed {
            stops: entries,
            differences: &Differences::default(),
            open: &OpenLosses::default(),
        },
    )
}

fn judged(record: &Record, evidence: &Evidence) -> Vec<Failure> {
    judgement(record, evidence).failures
}

/// Evidence in which `mode` gave `run` and every other mode TLC's answer
fn kept_but(record: &Record, mode: Mode, run: Run) -> Evidence {
    let mut evidence = kept(record);
    let runs = evidence.runs.get_mut(&id("Case")).unwrap();
    runs.insert(mode, run);
    evidence
}

fn case(record: &mut Record) -> &mut Row {
    record.rows.get_mut(&id("Case")).unwrap()
}

fn stop() -> Run {
    Run::Stopped {
        kind: "generation:unsupported".to_owned(),
        message: "unsupported effect".to_owned(),
    }
}

/// The failures when the JIT gives `run` and every other mode TLC's answer
fn with_jit(run: Run) -> Vec<Failure> {
    let record = record();
    judged(&record, &kept_but(&record, Mode::Jit, run))
}

fn jit(why: Loss) -> Vec<Failure> {
    vec![Failure::Mode {
        case: id("Case"),
        mode: Mode::Jit,
        why,
    }]
}

/// The failures when the JIT's answer has `value` at `pointer`
fn with_changed(pointer: &str, value: serde_json::Value) -> Vec<Failure> {
    let mut changed = answer();
    *changed.pointer_mut(pointer).unwrap() = value;
    with_jit(gave(changed))
}

#[test]
fn tlcs_answer_in_every_mode_is_kept() {
    let record = record();
    assert_eq!(judged(&record, &kept(&record)), []);
}

#[test]
fn a_stop_where_the_baseline_answered_is_a_lost_answer() {
    let failures = with_jit(stop());
    assert_eq!(
        failures,
        jit(Loss::Stopped {
            kind: "generation:unsupported".to_owned(),
            message: "unsupported effect".to_owned(),
        })
    );
    assert_eq!(
        failures[0].to_string(),
        "LOST Case jit: the baseline answered, now stopped (generation:unsupported): \
         unsupported effect"
    );

    let record = record();
    let evidence = kept_but(&record, Mode::AutoDfid, stop());
    assert_eq!(
        judgement(&record, &evidence),
        Judgement::default(),
        "the baseline stopped too"
    );
}

/// As on a model that defines `\leq` itself, where TLC's trace module brings the standard one in
#[test]
fn an_answer_tlc_gives_only_by_default_is_wrong() {
    let mut passes = answer();
    passes["exit"] = 0.into();
    passes["failure"] = serde_json::Value::Null;
    passes["trace"] = serde_json::json!([]);
    passes["trace_prints"] = serde_json::json!([]);

    let mut record = record();
    case(&mut record).tlc_by_default = Some(Tlc::Answered(parsed(passes.clone())));
    let evidence = kept_but(&record, Mode::AutoCold, gave(passes));
    let failures = judged(&record, &evidence);
    let [
        Failure::Mode {
            mode: Mode::AutoCold,
            why: why @ Loss::NotTlcs(_),
            ..
        },
    ] = &failures[..]
    else {
        panic!("{failures:?}");
    };
    assert!(why.to_string().contains("exit"), "{why}");
}

/// As on a property named through an operator's parameter, which the baseline named otherwise
#[test]
fn a_stop_is_lost_where_the_baseline_only_named_another_failure() {
    let stopped_where = |pointer: &str, value: serde_json::Value| {
        let mut before = answer();
        *before.pointer_mut(pointer).unwrap() = value;
        let mut record = record();
        *case(&mut record).was.get_mut(Mode::Jit) = was(before);
        judgement(&record, &kept_but(&record, Mode::Jit, stop()))
    };
    let named = stopped_where("/failure/invariant", "Other".into());
    assert_eq!(named.failures, jit(stopped()));
    let ended = stopped_where("/exit", 11.into());
    assert_eq!(ended.failures, []);
    assert!(matches!(
        ended.excused.as_slice(),
        [Excused {
            why: Excuse::BaselineWrong,
            ..
        }]
    ));
}

#[test]
fn a_model_that_draws_values_is_wrong_only_if_it_is_so_twice() {
    let known = Tlc::Answered(parsed(answer()));
    let mut passes = answer();
    passes["exit"] = 0.into();
    passes["failure"] = serde_json::Value::Null;
    let asked = |given: [serde_json::Value; 2]| {
        let times = std::cell::Cell::new(0);
        let run = run::drawn(&known, Mode::Jit, || {
            let run = gave(given[times.get()].clone());
            times.set(times.get() + 1);
            Ok(run)
        });
        (run.unwrap(), times.get())
    };
    assert_eq!(asked([answer(), passes.clone()]), (gave(answer()), 1));
    assert_eq!(asked([passes.clone(), answer()]), (gave(answer()), 2));
    assert_eq!(asked([passes.clone(), passes.clone()]), (gave(passes), 2));
}

/// As today's `InternSym --dfid`: the answer is right, and no longer the compiled model's
#[test]
fn a_compiled_answer_the_interpreter_gives_after_a_fallback_is_lost() {
    let fallback = Fallback {
        kind: Some("unsupported".to_owned()),
        reason: "comparison of mixed value kinds".to_owned(),
    };
    let interpreted = |fallback: Option<Fallback>| Run::Answered {
        answer: Box::new(parsed(answer())),
        by: By {
            engine: Some(Answering::Interp),
            fallback,
        },
    };
    let record = record();
    let in_mode = |mode, run| judged(&record, &kept_but(&record, mode, run));
    let failures = in_mode(Mode::AutoUnprobed, interpreted(Some(fallback.clone())));
    assert_eq!(
        failures,
        [Failure::Mode {
            case: id("Case"),
            mode: Mode::AutoUnprobed,
            why: Loss::NoLongerCompiled(fallback.clone()),
        }]
    );
    assert_eq!(
        failures[0].to_string(),
        "LOST Case auto-unprobed: the baseline's compiled model answered, now the interpreter \
         does (unsupported): comparison of mixed value kinds"
    );
    let compact = in_mode(Mode::AutoCompact, interpreted(Some(fallback.clone())));
    assert_eq!(compact.len(), 1, "no probe starts: {compact:?}");
    for by in [None, Some(fallback)] {
        assert_eq!(
            in_mode(Mode::AutoWarm, interpreted(by)),
            [],
            "the probe finishes before or after the compiled model stops"
        );
    }
}

/// The judgement of a JIT stop where the baseline gave `was`
fn stop_after(answer: serde_json::Value) -> Judgement {
    let mut record = record();
    *case(&mut record).was.get_mut(Mode::Jit) = was(answer);
    judgement(&record, &kept_but(&record, Mode::Jit, stop()))
}

#[test]
fn only_a_wrong_baseline_verdict_excuses_a_stop() {
    for (pointer, value) in [
        ("/counts", serde_json::Value::Null),
        ("/counts/generated", 8.into()),
        ("/trace_prints", serde_json::json!([])),
    ] {
        let mut was = answer();
        *was.pointer_mut(pointer).unwrap() = value;
        let judged = stop_after(was);
        assert!(
            matches!(
                judged.failures.as_slice(),
                [Failure::Mode {
                    mode: Mode::Jit,
                    why: Loss::Stopped { .. },
                    ..
                }]
            ),
            "{pointer}: {judged:?}"
        );
        assert_eq!(judged.excused, [], "{pointer}");
    }

    let mut wrong = answer();
    wrong["exit"] = 0.into();
    wrong["failure"] = serde_json::Value::Null;
    assert_eq!(
        stop_after(wrong),
        Judgement {
            failures: vec![],
            excused: vec![Excused {
                case: id("Case"),
                mode: Mode::Jit,
                why: Excuse::BaselineWrong,
            }],
            open: 0,
        }
    );
}

#[test]
fn an_answer_must_be_whole_where_the_baselines_was_not() {
    let mut partial = answer();
    partial["counts"] = serde_json::Value::Null;
    let mut record = record();
    *case(&mut record).was.get_mut(Mode::Jit) = was(partial.clone());
    let run = gave(partial);
    assert_eq!(
        judged(&record, &kept_but(&record, Mode::Jit, run)),
        jit(Loss::NotTlcs(vec![Aspect::Part(Part::Counts)]))
    );
}

#[test]
fn every_violated_property_must_be_named() {
    let violated = |names: &[&str]| {
        let mut answer = answer();
        answer["failure"] = serde_json::json!({"properties": names});
        parsed(answer)
    };
    for (tlc, got, differs) in [
        (&["A", "B"][..], &["A", "B"][..], vec![]),
        (
            &["A", "B"],
            &["A"],
            vec![Aspect::Part(Part::OtherProperties)],
        ),
        (&["A", "B"], &["C"], vec![Aspect::Failure]),
        (&["A"], &["A", "B"], vec![Aspect::Failure]),
        (&[], &["A"], vec![]),
    ] {
        assert_eq!(
            violated(tlc).differences(&violated(got), Mode::Jit),
            differs,
            "{tlc:?} {got:?}"
        );
    }
}

/// An answer of a seeded search, with `trace` as the values `x` takes
fn walk(trace: &[i32]) -> Answer {
    let states: Vec<_> = (trace.iter())
        .map(|x| serde_json::json!({"x": x.to_string()}))
        .collect();
    let mut walk = answer();
    walk["counts"] = serde_json::Value::Null;
    walk["trace"] = states.into();
    parsed(walk)
}

/// The record of answers whose own traces TLC replays
fn seeded(answers: &[Answer], search: Search) -> Vec<Ending> {
    Ending::each(answers, search, |_| Ok::<_, ()>(Replay::Legal)).unwrap()
}

/// What `judge` says where `mode` gave `got` and TLC's runs ended in `endings`
fn judged_against(endings: &[Ending], mode: Mode, got: &Answer) -> Vec<Loss> {
    let mut record = record();
    let tlc = &mut case(&mut record).tlc;
    let of = match mode.search() {
        Search::Breadth => &mut tlc.breadth,
        Search::Continue => &mut tlc.r#continue,
        Search::Deepening => &mut tlc.deepening,
        Search::Simulate => &mut tlc.simulate,
        Search::Generate => &mut tlc.generate,
    };
    *of = Tlc::Walks(endings.to_vec());
    let run = Run::Answered {
        answer: Box::new(got.clone()),
        by: by(Answering::Jit),
    };
    let mut evidence = kept(&record);
    let runs = evidence.runs.get_mut(&id("Case")).unwrap();
    for other in (Mode::ALL.iter()).filter(|other| other.search() == mode.search()) {
        runs.insert(*other, run.clone());
    }
    let failures = judged(&record, &evidence).into_iter();
    failures
        .filter_map(|failure| match failure {
            Failure::Mode { mode: of, why, .. } if of == mode => Some(why),
            _ => None,
        })
        .collect()
}

#[test]
fn a_trace_tlc_draws_at_random_must_be_replayed() {
    let endings = seeded(&[walk(&[0, 1]), walk(&[0, 0, 1])], Search::Simulate);
    let with = |trace: &[i32], replay| {
        let got = Answer {
            replay,
            ..walk(trace)
        };
        judged_against(&endings, Mode::JitSimulate, &got)
    };
    assert_eq!(with(&[0, 0, 0, 1], Replay::Legal), []);
    let why = "state 2 is no successor";
    assert_eq!(
        with(&[0, 2], Replay::Illegal(why.to_owned())),
        [Loss::IllegalTrace(why.to_owned())]
    );
    let why = "Java ended";
    assert_eq!(
        with(&[0, 1], Replay::Unknown(why.to_owned())),
        [Loss::UnjudgedTrace(why.to_owned())]
    );
    assert_eq!(
        with(&[0, 1], Replay::NotAsked),
        [Loss::UnjudgedTrace("not replayed".to_owned())]
    );
    assert_eq!(
        with(&[], Replay::NotAsked),
        [Loss::NotTlcs(vec![Aspect::Part(Part::Trace)])]
    );
}

#[test]
fn an_illegal_trace_is_a_wrong_answer_where_tlc_shows_one_trace_too() {
    let mut got = answer();
    got["trace"] = serde_json::json!([{"x": "0"}, {"x": "2"}]);
    got["replay"] = serde_json::json!({"illegal": "no step"});
    let record = record();
    assert_eq!(
        judged(&record, &kept_but(&record, Mode::Jit, gave(got))),
        [Failure::Mode {
            case: id("Case"),
            mode: Mode::Jit,
            why: Loss::IllegalTrace("no step".to_owned()),
        }]
    );
}

#[test]
fn a_deepening_search_finds_the_failure_at_tlcs_depth() {
    let endings = seeded(&[walk(&[0, 1, 3]), walk(&[0, 2, 3])], Search::Deepening);
    let with = |trace: &[i32]| {
        let got = Answer {
            replay: Replay::Legal,
            ..walk(trace)
        };
        judged_against(&endings, Mode::JitDfid, &got)
    };
    assert_eq!(with(&[0, 2, 3]), []);
    assert_eq!(
        with(&[0, 1, 2, 3]),
        [Loss::NotTlcs(vec![Aspect::Part(Part::Trace)])]
    );
}

#[test]
fn a_deepening_search_has_the_length_of_the_traces_tlc_can_replay() {
    let runs = [walk(&[0]), walk(&[0, 1]), walk(&[0, 2])];
    let legal = |at: usize| {
        Ok::<_, ()>(if runs[at].trace.len() == 1 {
            Replay::Illegal("cut short".to_owned())
        } else {
            Replay::Legal
        })
    };
    let [ending] = Ending::each(&runs, Search::Deepening, legal)
        .unwrap()
        .try_into()
        .unwrap();
    assert_eq!(
        (ending.trace, ending.states),
        (walks::Trace::Replayed, Some(2))
    );
}

#[test]
fn what_every_seed_shows_is_held_to_in_full() {
    let run = |seed: usize| Answer {
        prints: vec!["\"same\"".to_owned()],
        trace_prints: Vec::new(),
        registers: vec![answer::Register {
            index: 1,
            value: seed.to_string(),
        }],
        ..walk(&[7])
    };
    let runs: Vec<_> = (0..8).map(run).collect();
    let endings = seeded(&runs, Search::Deepening);
    assert_eq!(
        endings,
        [Ending {
            exit: runs[0].exit,
            failure: runs[0].failure.clone(),
            trace: walks::Trace::Only {
                states: runs[0].trace.clone(),
                back_to: None,
            },
            states: Some(1),
            prints: Some(runs[0].prints.clone()),
            trace_prints: Some(Vec::new()),
            registers: None,
        }]
    );
    let with = |got: Answer| judged_against(&endings, Mode::JitDfid, &got);
    assert_eq!(with(run(99)), []);
    assert_eq!(
        with(Answer {
            replay: Replay::Legal,
            trace: walk(&[8]).trace,
            ..run(0)
        }),
        [Loss::NotTlcs(vec![Aspect::Part(Part::Trace)])]
    );
    assert_eq!(
        with(Answer {
            prints: vec!["\"other\"".to_owned()],
            ..run(0)
        }),
        [Loss::NotTlcs(vec![Aspect::Part(Part::Prints)])]
    );
}

#[test]
fn few_runs_that_agree_do_not_make_their_trace_the_only_one() {
    let runs = vec![walk(&[0, 1]); 4];
    assert!(Ending::needs_more(&runs));
    assert_eq!(
        seeded(&runs, Search::Simulate)[0].trace,
        walks::Trace::Replayed
    );
    let refused = |replay: Replay| {
        Ending::each(&runs, Search::Simulate, |_| Ok::<_, ()>(replay.clone())).unwrap()[0]
            .trace
            .clone()
    };
    assert_eq!(
        refused(Replay::Unknown("no Java".to_owned())),
        walks::Trace::Unjudged("no Java".to_owned())
    );
    assert_eq!(
        refused(Replay::Illegal("no step".to_owned())),
        walks::Trace::Unjudged("TLC refuses its own trace: no step".to_owned())
    );
}

#[test]
fn one_run_of_a_drawn_search_allows_another_legal_trace_and_no_illegal_one() {
    let known = walk(&[0, 1]);
    let with = |trace: &[i32], replay, search| {
        let got = Answer {
            replay,
            ..walk(trace)
        };
        walks::beside_one(&known, &got, search, Mode::AutoCold)
    };
    let trace = Aspect::Part(Part::Trace);
    assert_eq!(with(&[0, 0, 1], Replay::Legal, Search::Simulate), []);
    assert_eq!(with(&[0, 2], Replay::Legal, Search::Deepening), []);
    assert_eq!(with(&[0, 0, 1], Replay::Legal, Search::Deepening), [trace]);
    assert_eq!(
        with(
            &[0, 0, 1],
            Replay::Unknown("no Java".to_owned()),
            Search::Simulate
        ),
        [trace]
    );
    assert_eq!(
        with(
            &[0, 5],
            Replay::Illegal("no step".to_owned()),
            Search::Simulate
        ),
        [trace, Aspect::IllegalTrace]
    );
    assert_eq!(with(&[0, 2], Replay::Legal, Search::Breadth), [trace]);
}

#[test]
fn another_fair_cycle_is_right_unless_the_baseline_showed_tlcs() {
    let lasso = |states: &[i32], back_to: usize, replay: Replay, prints: &[&str]| {
        let states: Vec<_> = (states.iter())
            .map(|x| serde_json::json!({"x": x.to_string()}))
            .collect();
        let mut lasso = answer();
        lasso["exit"] = 13.into();
        lasso["failure"] = serde_json::json!({"properties": ["Live"]});
        lasso["trace"] = states.into();
        lasso["back_to"] = back_to.into();
        lasso["prints"] = prints.into();
        Answer {
            replay,
            ..parsed(lasso)
        }
    };
    let tlcs = lasso(&[0, 1], 2, Replay::NotAsked, &["searched"]);
    let with = |before: Was, got: &Answer| {
        let mut record = record();
        let row = case(&mut record);
        row.tlc.breadth = Tlc::Answered(tlcs.clone());
        row.was = PerMode::try_from_fn(|_| Ok::<_, ()>(before.clone())).unwrap();
        let run = Run::Answered {
            answer: Box::new(got.clone()),
            by: by(Answering::Interp),
        };
        let mut evidence = kept(&record);
        (evidence.runs.get_mut(&id("Case")).unwrap()).insert(Mode::Interp, run);
        let failures = judged(&record, &evidence).into_iter();
        failures
            .filter_map(|failure| match failure {
                Failure::Mode {
                    mode: Mode::Interp,
                    why,
                    ..
                } => Some(why),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let answered = |answer: &Answer| Was::Answered {
        answer: Box::new(answer.clone()),
        by: by(Answering::Interp),
    };
    let other = lasso(&[0, 2], 2, Replay::NotAsked, &["searched"]);
    let rebuilt = lasso(&[0, 3, 1], 3, Replay::Legal, &["searched", "rebuilt"]);
    let trace = Aspect::Part(Part::Trace);
    let repeated = Aspect::Part(Part::RepeatedPrints);
    assert_eq!(with(answered(&other), &rebuilt), []);
    assert_eq!(
        with(Was::MatchedTlc(by(Answering::Interp)), &rebuilt),
        [Loss::NotTlcs(vec![trace, repeated])]
    );
    assert_eq!(
        with(answered(&tlcs), &rebuilt),
        [Loss::NotTlcs(vec![trace, repeated])]
    );
    let lost_a_print = lasso(&[0, 3, 1], 3, Replay::Legal, &["rebuilt"]);
    assert_eq!(
        with(answered(&other), &lost_a_print),
        [Loss::NotTlcs(vec![Aspect::Part(Part::Prints)])]
    );
    let refused = lasso(
        &[0, 3],
        2,
        Replay::Illegal("unfair".to_owned()),
        &["searched"],
    );
    assert_eq!(
        with(answered(&other), &refused),
        [Loss::IllegalTrace("unfair".to_owned())]
    );
    let unjudged = lasso(
        &[0, 3],
        2,
        Replay::Unknown("no Java".to_owned()),
        &["searched"],
    );
    assert_eq!(
        with(answered(&other), &unjudged),
        [Loss::NotTlcs(vec![trace])]
    );
}

#[test]
fn a_walk_ends_in_one_of_tlcs_verdicts() {
    let endings = seeded(&[walk(&[0, 1]), walk(&[0, 0, 1])], Search::Simulate);
    let with = |change: fn(&mut Answer)| {
        let mut got = walk(&[0, 1]);
        got.replay = Replay::Legal;
        change(&mut got);
        judged_against(&endings, Mode::JitSimulate, &got)
    };
    assert_eq!(
        with(|got| got.failure = Some(answer::Failure::Invariant("Other".to_owned()))),
        [Loss::NotTlcs(vec![Aspect::Failure])]
    );
    assert_eq!(
        with(|got| {
            let mut passed = answer();
            passed["exit"] = 0.into();
            passed["failure"] = serde_json::Value::Null;
            *got = parsed(passed);
        }),
        [Loss::NotTlcs(vec![Aspect::Exit, Aspect::Failure])]
    );
}

#[test]
fn tlcs_answer_fails_where_it_is_a_documented_bugs() {
    let mut record = record();
    let row = case(&mut record);
    row.case.spec = "specs/regress/SymEdges.tla".into();
    row.case.cfg = "SymEdges".to_owned();
    let mut sound = answer();
    sound["exit"] = 13.into();
    sound["failure"] = serde_json::json!({"properties": ["Prop"]});
    *row.was.get_mut(Mode::Jit) = was(sound.clone());
    let with = |run| -> Vec<Failure> {
        judged(&record, &kept_but(&record, Mode::Jit, run))
            .into_iter()
            .filter(|failure| {
                matches!(
                    failure,
                    Failure::Mode {
                        mode: Mode::Jit,
                        ..
                    }
                )
            })
            .collect()
    };
    assert_eq!(with(gave(sound)), []);
    assert_eq!(
        with(gave(answer())),
        jit(Loss::TlcsWrongAnswer(TlcBug::SymmetryLiveness))
    );
    assert!(matches!(
        with(stop()).as_slice(),
        [Failure::Mode {
            why: Loss::Stopped { .. },
            ..
        }]
    ));
    assert!(
        !judged(&record, &kept(&record)).iter().any(
            |failure| matches!(failure, Failure::Mode { mode, .. } if mode.way() == Way::Simulate)
        ),
        "a walk does not use the graph of orbits"
    );
}

#[test]
fn a_walk_shows_what_the_alias_names() {
    let aliased = answer();
    let mut walked = answer();
    walked["trace"] = serde_json::json!([{"x": "0"}, {"x": "2"}]);
    walked["replay"] = "legal".into();
    let mut plain = walked.clone();
    plain["trace"] = serde_json::json!([{"y": "0"}, {"y": "2"}]);
    let differs = |got: &serde_json::Value| {
        let [known, got] = [&aliased, got].map(|one| parsed(one.clone()));
        walks::beside_one(&known, &got, Search::Simulate, Mode::AutoSimulate)
    };
    assert_eq!(differs(&walked), []);
    assert_eq!(differs(&plain), [Aspect::Part(Part::Trace)]);

    let deepened = |got: &serde_json::Value| {
        let [known, got] = [&aliased, got].map(|one| parsed(one.clone()));
        walks::beside_one(&known, &got, Search::Deepening, Mode::AutoDfid)
    };
    assert_eq!(deepened(&plain), []);
    let mut at_once = plain.clone();
    at_once["trace"] = serde_json::json!([{"y": "0"}]);
    assert_eq!(deepened(&at_once), [Aspect::Part(Part::Trace)]);

    let walk = |got| {
        let mut record = record();
        let tlc = parsed_tlc(serde_json::json!({"walks": [{
            "exit": 12, "failure": {"invariant": "Inv"}, "trace": "replayed", "states": null,
            "prints": null, "trace_prints": null, "registers": null,
        }]}));
        case(&mut record).tlc.simulate = tlc;
        let evidence = kept_but(&record, Mode::AutoSimulate, gave(got));
        (judged(&record, &evidence).into_iter())
            .filter(|one| {
                matches!(
                    one,
                    Failure::Mode {
                        mode: Mode::AutoSimulate,
                        ..
                    }
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(walk(walked), []);
    assert_eq!(
        walk(plain),
        [lost(
            Mode::AutoSimulate,
            Loss::NotTlcs(vec![Aspect::Part(Part::Trace)])
        )]
    );
}

/// TLC's simulator never checks an initial property, and its breadth-first search does
#[test]
fn a_walk_fails_as_a_false_initial_property_demands() {
    let of = |exit: i32, failure: serde_json::Value, states: usize, replay: &str| {
        let states: Vec<_> = (0..states)
            .map(|x| serde_json::json!({"x": x.to_string()}))
            .collect();
        serde_json::json!({
            "exit": exit, "counts": null, "failure": failure, "trace": states, "back_to": null,
            "prints": [], "trace_prints": [], "registers": [], "replay": replay,
        })
    };
    let property = |name: &str| serde_json::json!({"properties": [name]});
    let mut record = record();
    let row = case(&mut record);
    row.case.cfg = "InitProp".to_owned();
    row.tlc.breadth = Tlc::Answered(parsed(of(13, property("NoZero"), 1, "not_asked")));
    row.tlc.simulate = Tlc::Answered(parsed(of(0, serde_json::Value::Null, 0, "not_asked")));
    let walk = |answer| -> Vec<Failure> {
        judged(
            &record,
            &kept_but(&record, Mode::AutoSimulate, gave(answer)),
        )
        .into_iter()
        .filter(|one| {
            matches!(
                one,
                Failure::Mode {
                    mode: Mode::AutoSimulate,
                    ..
                }
            )
        })
        .collect()
    };
    let bug = TlcBug::SimulationInitialProperty;
    let lost = |why| vec![lost(Mode::AutoSimulate, why)];

    assert_eq!(walk(of(13, property("NoZero"), 1, "legal")), []);
    assert_eq!(walk(of(13, property("Other"), 1, "legal")), []);
    assert_eq!(
        walk(of(13, property("Other"), 2, "legal")),
        lost(Loss::NotSound(bug))
    );
    assert_eq!(
        walk(of(12, serde_json::json!({"invariant": "Inv"}), 1, "legal")),
        lost(Loss::NotSound(bug))
    );
    assert_eq!(
        walk(of(0, serde_json::Value::Null, 0, "not_asked")),
        lost(Loss::TlcsWrongAnswer(bug))
    );
}

#[test]
fn a_stop_replaces_a_documented_wrong_answer_the_baseline_gave_too() {
    let mut record = record();
    let row = case(&mut record);
    row.case.spec = "specs/regress/ViewPass.tla".into();
    row.case.cfg = "ViewPass".to_owned();
    let stopped = judgement(&record, &kept_but(&record, Mode::Jit, stop()));
    assert_eq!(
        stopped.excused,
        [Excused {
            case: id("Case"),
            mode: Mode::Jit,
            why: Excuse::BaselineWrong,
        }]
    );
    let wrong = Failure::Mode {
        case: id("Case"),
        mode: Mode::Jit,
        why: Loss::TlcsWrongAnswer(TlcBug::ViewLiveness),
    };
    assert!(!stopped.failures.contains(&wrong));
    assert!(judged(&record, &kept(&record)).contains(&wrong));
}

const JAVA_ORDER: Entry = Entry {
    case: "Case",
    ground: Ground::JavaStringOrder {
        jit: &[Way::Plain],
        flip: Flip {
            from: "a",
            to: "b",
            exits: (0, 75),
        },
    },
};

fn lost(mode: Mode, why: Loss) -> Failure {
    Failure::Mode {
        case: id("Case"),
        mode,
        why,
    }
}

fn stopped() -> Loss {
    match stop() {
        Run::Stopped { kind, message } => Loss::Stopped { kind, message },
        run => panic!("{run:?}"),
    }
}

#[test]
fn a_jit_entry_never_covers_the_default_engine_and_needs_its_answer() {
    let record = record();
    let with = |modes: &[Mode]| {
        let mut evidence = kept(&record);
        let runs = evidence.runs.get_mut(&id("Case")).unwrap();
        for &mode in modes {
            runs.insert(mode, stop());
        }
        judgement_with(&record, &evidence, &[JAVA_ORDER])
    };
    let allowed = with(&[Mode::Jit]);
    assert_eq!(allowed.failures, []);
    assert_eq!(
        allowed.excused,
        [Excused {
            case: id("Case"),
            mode: Mode::Jit,
            why: Excuse::Allowed(JAVA_ORDER.ground),
        }]
    );
    for mode in [Mode::AutoCompact, Mode::JitCompact] {
        assert_eq!(with(&[Mode::Jit, mode]).failures, [lost(mode, stopped())]);
    }
    for mode in [Mode::Interp, Mode::AutoCold, Mode::AutoWarm] {
        let both = with(&[mode, Mode::Jit]);
        assert_eq!(
            both.failures,
            [
                lost(mode, stopped()),
                lost(Mode::Jit, Loss::GroundFails(JAVA_ORDER.ground))
            ]
        );
        assert_eq!(both.excused, []);
    }
}

#[test]
fn an_entry_whose_case_answers_or_never_answered_is_stale() {
    let mut record = record();
    let stale = [lost(Mode::Jit, Loss::StaleEntry)];
    let answers = judgement_with(&record, &kept(&record), &[JAVA_ORDER]);
    assert_eq!(answers.failures, stale);

    *case(&mut record).was.get_mut(Mode::Jit) = Was::Stopped {
        kind: "unsupported".to_owned(),
        message: "no".to_owned(),
    };
    let evidence = kept_but(&record, Mode::Jit, stop());
    let unneeded = judgement_with(&record, &evidence, &[JAVA_ORDER]);
    assert_eq!(unneeded.failures, stale);
}

#[test]
fn a_totals_entry_holds_only_where_the_baselines_totals_were_wrong() {
    let entry = Entry {
        case: "Case",
        ground: Ground::InitErrorTotals {
            ways: &[Way::Plain],
        },
    };
    let mut record = record();
    let with = |record: &Record| {
        judgement_with(record, &kept_but(record, Mode::AutoCold, stop()), &[entry]).failures
    };
    let fails = lost(Mode::AutoCold, Loss::GroundFails(entry.ground));
    assert!(with(&record).contains(&fails));

    let mut totals = answer();
    totals["counts"]["generated"] = 1.into();
    *case(&mut record).was.get_mut(Mode::AutoCold) = was(totals);
    let rest = [Mode::Interp, Mode::AutoWarm, Mode::AutoUnprobed, Mode::Jit];
    assert_eq!(with(&record), rest.map(|mode| lost(mode, Loss::StaleEntry)));
}

#[test]
fn an_integer_policy_entry_allows_a_stop_and_a_bounded_pass_and_nothing_else() {
    let entry = Entry {
        case: "Case",
        ground: Ground::IntegerPolicy {
            stops: &[Way::Dfid],
            passes: &[Way::Dfid],
        },
    };
    let mode = Mode::JitDfid;
    let end_of = |message: &str| {
        let mut record = record();
        let row = case(&mut record);
        row.tlc.deepening = Tlc::NoAnswer {
            exit: 255,
            message: message.to_owned(),
        };
        *row.was.get_mut(mode) = was(answer());
        record
    };
    let found = |record: &Record, run: Run, entry: Entry| -> Vec<Failure> {
        let judged = judgement_with(record, &kept_but(record, mode, run), &[entry]);
        (judged.failures.into_iter())
            .filter(|f| matches!(f, Failure::Mode { mode: of, .. } if *of == mode))
            .collect()
    };
    let record = end_of("Overflow when computing 2147483647+1");
    let mut pass = answer();
    for (part, empty) in [
        ("exit", 0.into()),
        ("failure", serde_json::Value::Null),
        ("trace", serde_json::json!([])),
        ("back_to", serde_json::Value::Null),
    ] {
        pass[part] = empty;
    }
    assert_eq!(found(&record, stop(), entry), []);
    assert_eq!(found(&record, gave(pass.clone()), entry), []);

    let no_pass = Entry {
        ground: Ground::IntegerPolicy {
            stops: &[Way::Dfid],
            passes: &[],
        },
        ..entry
    };
    assert_ne!(found(&record, gave(pass), no_pass), []);
    let mut other = answer();
    other["exit"] = 13.into();
    assert_ne!(found(&record, gave(other), entry), []);
    assert_eq!(
        found(&record, gave(answer()), entry),
        [lost(mode, Loss::StaleEntry)]
    );
    assert_eq!(
        found(&end_of("a crash"), stop(), entry),
        [lost(mode, Loss::GroundFails(entry.ground))]
    );
}

#[test]
fn a_rebuild_error_is_passed_over_only_for_tlcs_plain_failure_with_a_trace_tlc_replays() {
    let entry = Entry {
        case: "Case",
        ground: Ground::RebuildError {
            ways: &[Way::Continue],
        },
    };
    let mode = Mode::JitContinue;
    let mut record = record();
    let mut error = answer();
    error["exit"] = 255.into();
    error["failure"] = serde_json::json!({"error": {"invariant": null}});
    error["trace"] = serde_json::json!([{"x": "0"}]);
    error["back_to"] = serde_json::Value::Null;
    case(&mut record).tlc.r#continue = Tlc::Answered(parsed(error));
    let found = |record: &Record, given: serde_json::Value| -> Vec<Failure> {
        judgement_with(record, &kept_but(record, mode, gave(given)), &[entry])
            .failures
            .into_iter()
            .filter(|f| matches!(f, Failure::Mode { mode: of, .. } if *of == mode))
            .collect()
    };
    let with = |part: &str, value: serde_json::Value| {
        let mut given = answer();
        given["replay"] = "legal".into();
        given[part] = value;
        given
    };
    assert_eq!(
        found(&record, with("prints", answer()["prints"].clone())),
        []
    );
    for (part, value) in [
        ("replay", serde_json::json!("not_asked")),
        ("replay", serde_json::json!({"illegal": "no step"})),
        ("exit", 0.into()),
        ("failure", serde_json::json!({"invariant": "Other"})),
        (
            "counts",
            serde_json::json!({"generated": 9, "distinct": 9, "depth": 9}),
        ),
    ] {
        assert!(
            !found(&record, with(part, value.clone())).is_empty(),
            "{part} {value}"
        );
    }
    case(&mut record).tlc.r#continue = Tlc::Answered(parsed(with("exit", 11.into())));
    assert!(!found(&record, with("replay", "legal".into())).is_empty());
}

#[test]
fn a_trace_tlc_refuses_passes_only_as_the_states_its_entry_shows() {
    let document = "## Why";
    let listed = |states: &str| {
        let text = format!(
            "[[difference]]\ncase = \"Case\"\npart = \"trace\"\nmodes = [\"jit\"]\n\
             reason = \"r\"\nshows = {states}\ndocumented = \"Why\"\n"
        );
        Differences::parse(&text, document).unwrap()
    };
    let record = record();
    let mut given = answer();
    given["trace"] = serde_json::json!([{"x": "7"}]);
    given["replay"] = serde_json::json!({"illegal": "no step"});
    let evidence = kept_but(&record, Mode::Jit, gave(given));
    let refused = jit(Loss::IllegalTrace("no step".to_owned()));
    assert_eq!(judged(&record, &evidence), refused);
    let with = |differences: &Differences| {
        let digests = record.digests().unwrap();
        let reviewed = Reviewed {
            stops: &[],
            differences,
            open: &OpenLosses::default(),
        };
        let scope = (Scope::Full, Shards::ALL);
        judge(&record, &digests, scope, &commit('a'), &evidence, reviewed).failures
    };
    assert_eq!(with(&listed("[{ x = \"7\" }]")), []);
    assert_eq!(with(&listed("[{ x = \"8\" }]")), refused);
}

#[test]
fn every_entry_names_a_case_its_flip_and_a_documented_rule() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let panel = Panel::load(root).unwrap();
    let read = |path: &Path| std::fs::read_to_string(root.join(path)).unwrap();
    let mut cases = std::collections::BTreeSet::new();
    for entry in ENTRIES {
        assert!(cases.insert(entry.case), "{} has two entries", entry.case);
        let case = panel.cases().iter().find(|case| case.id == id(entry.case));
        let case = case.unwrap_or_else(|| panic!("{} is no case", entry.case));
        if let Ground::JavaStringOrder { flip, .. } = entry.ground {
            assert!(read(&case.spec).contains(flip.from), "{}", entry.case);
            assert_ne!(flip.exits.0, flip.exits.1, "{}", entry.case);
        }
        let (document, words) = entry.ground.rule();
        assert!(
            read(Path::new(document)).contains(words),
            "{document}: {words}"
        );
    }
}

#[test]
fn a_continued_check_exits_12_where_tlc_passes_over_an_invariant() {
    let mut record = record();
    let mut passed_over = answer();
    passed_over["exit"] = 0.into();
    case(&mut record).tlc.r#continue = Tlc::Answered(parsed(passed_over.clone()));
    assert_eq!(judged(&record, &kept(&record)), []);

    let evidence = kept_but(&record, Mode::JitContinue, gave(passed_over));
    let loss = Loss::NotTlcs(vec![Aspect::Exit]);
    assert_eq!(
        judged(&record, &evidence),
        [lost(Mode::JitContinue, loss)],
        "a check that exits 0 hides the violation"
    );
    assert_eq!(
        judged(&record, &kept_but(&record, Mode::JitContinue, stop())),
        [lost(Mode::JitContinue, stopped())],
        "the baseline answered, so a stop is a loss"
    );
}

#[test]
fn a_changed_part_of_the_answer_is_named() {
    let wrong = |aspect| jit(Loss::NotTlcs(vec![aspect]));
    for (pointer, value, aspect) in [
        ("/counts/generated", 8.into(), Aspect::Part(Part::Counts)),
        ("/counts/distinct", 4.into(), Aspect::Part(Part::Counts)),
        ("/counts/depth", 2.into(), Aspect::Part(Part::Depth)),
        ("/exit", 13.into(), Aspect::Exit),
        ("/failure/invariant", "Other".into(), Aspect::Failure),
        ("/trace/1/x", "2".into(), Aspect::Part(Part::Trace)),
        (
            "/trace",
            serde_json::json!([{"x": "0"}]),
            Aspect::Part(Part::Trace),
        ),
        ("/back_to", 1.into(), Aspect::Part(Part::Trace)),
        (
            "/registers/1/value",
            "3".into(),
            Aspect::Part(Part::Registers),
        ),
    ] {
        assert_eq!(with_changed(pointer, value), wrong(aspect), "{pointer}");
    }
}

#[test]
fn a_missing_repeated_or_reordered_print_is_a_wrong_answer() {
    for prints in [
        serde_json::json!(["\"a\""]),
        serde_json::json!(["\"a\"", "\"a\"", "\"b\""]),
        serde_json::json!(["\"b\"", "\"a\""]),
    ] {
        let mut changed = answer();
        changed["prints"] = prints.clone();
        changed["trace_prints"] = serde_json::json!([]);
        assert_eq!(
            with_jit(gave(changed)),
            jit(Loss::NotTlcs(vec![Aspect::Part(Part::Prints)])),
            "{prints}"
        );
    }
}

#[test]
fn a_wrong_print_of_the_rebuilt_trace_has_its_own_name() {
    for repeated in [serde_json::json!([]), serde_json::json!(["\"b\"", "\"b\""])] {
        assert_eq!(
            with_changed("/trace_prints", repeated.clone()),
            jit(Loss::NotTlcs(vec![Aspect::Part(Part::RepeatedPrints)])),
            "{repeated}"
        );
    }
}

#[test]
fn a_report_names_the_engine_and_why_the_compiled_one_gave_up() {
    let read = |engine: serde_json::Value, attempt: serde_json::Value| {
        let report = serde_json::json!({
            "tool": "warpspec", "version": "0.5.0", "exit_code": 0, "result": "ok", "cpu_backend": engine,
            "tier0": attempt, "prints": [], "trace": [],
        });
        of_report(0, &report.to_string(), Search::Deepening).map(|run| match run {
            Run::Answered { by, .. } => by,
            run => panic!("{run:?}"),
        })
    };
    let reason = "the JIT runner stopped";
    assert_eq!(
        read(
            "interp".into(),
            serde_json::json!({
                "outcome": "fallback", "reason": reason, "fallback_kind": "unsupported",
            })
        )
        .unwrap(),
        By {
            engine: Some(Answering::Interp),
            fallback: Some(Fallback {
                kind: Some("unsupported".to_owned()),
                reason: reason.to_owned(),
            }),
        }
    );
    let probed = serde_json::json!({"outcome": "checked"});
    assert_eq!(
        read("interp".into(), probed).unwrap(),
        by(Answering::Interp)
    );
    let none = serde_json::Value::Null;
    assert_eq!(
        read("jit".into(), none.clone()).unwrap(),
        by(Answering::Jit)
    );
    assert_eq!(read(none.clone(), none.clone()).unwrap(), By::default());
    assert!(
        read("metal2".into(), none).is_err(),
        "an engine nobody knows"
    );
}

#[test]
fn a_run_without_an_answer_to_read_is_broken() {
    for limit in [Limit::Time, Limit::Memory] {
        assert_eq!(with_jit(Run::CutOff(limit)), jit(Loss::CutOff(limit)));
    }
    let unread = of_report(0, "no report", Search::Breadth).unwrap_err();
    let detail = format!("{unread:#}");
    assert!(detail.starts_with("no JSON report"), "{detail}");
    let missing = Run::NoReport {
        detail: detail.clone(),
    };
    assert_eq!(with_jit(missing), jit(Loss::NoReport(detail)));
}

#[test]
fn a_refused_option_list_or_a_changed_answer_to_it_fails() {
    let record = record();
    let failures = |now: Option<Ran>| {
        let mut evidence = kept(&record);
        evidence.options = now
            .map(|now| (id("tlc-metadir"), now))
            .into_iter()
            .collect();
        judged(&record, &evidence)
    };
    let list = id("tlc-metadir");
    let refused = Run::Stopped {
        kind: "refused".to_owned(),
        message: "the TLC option -metadir is not supported".to_owned(),
    };
    let found = failures(Some(Ran {
        run: refused.clone(),
        wrote: [].into(),
    }));
    assert_eq!(
        found[0].to_string(),
        "LOST tlc-metadir: the baseline answered, now stopped (refused): the TLC option \
         -metadir is not supported"
    );
    let why = |why| {
        vec![Failure::Options {
            list: list.clone(),
            why,
        }]
    };
    let mut fewer = answer();
    fewer["counts"]["distinct"] = 4.into();
    assert_eq!(
        failures(Some(ran(fewer))),
        why(Loss::NotTlcs(vec![Aspect::Part(Part::Counts)]))
    );
    let unwritten = Ran {
        wrote: [].into(),
        ..ran(answer())
    };
    assert_eq!(
        failures(Some(unwritten)),
        why(Loss::NotWritten(vec!["all.dump".to_owned()]))
    );
    assert_eq!(failures(None), [Failure::MissingCase(list.clone())]);

    let mut never = option_row();
    never.was.run = refused.clone();
    let stopped = Ran {
        run: refused,
        wrote: [].into(),
    };
    assert_eq!(
        never.loss(&stopped, &Differences::default()),
        None,
        "the baseline refused it too"
    );
}

#[test]
fn evidence_without_a_mode_or_a_case_is_refused() {
    let record = record();
    let mut evidence = serde_json::to_value(kept(&record)).unwrap();
    let case = evidence["runs"]["Case"].as_object_mut().unwrap();
    assert!(case.remove("jit_spill").is_some());
    let skipped: Evidence = serde_json::from_value(evidence).unwrap();
    let missing = judged(&record, &skipped);
    assert_eq!(
        missing,
        [Failure::MissingMode {
            case: id("Case"),
            mode: Mode::JitSpill,
        }]
    );
    assert_eq!(missing[0].to_string(), "MISSING Case jit-spill: no run");

    let mut evidence = kept(&record);
    let runs = evidence.runs.remove(&id("Case")).unwrap();
    assert_eq!(
        judged(&record, &evidence),
        [Failure::MissingCase(id("Case"))]
    );
    evidence.runs.insert(id("Other"), runs);
    assert_eq!(
        judged(&record, &evidence),
        [
            Failure::MissingCase(id("Case")),
            Failure::UnknownCase(id("Other"))
        ]
    );
}

#[test]
fn evidence_of_another_commit_or_row_is_stale() {
    let record = record();
    let mut evidence = kept(&record);
    evidence.commit = commit('b');
    assert_eq!(
        judged(&record, &evidence),
        [Failure::StaleCommit {
            evidence: commit('b'),
            expected: commit('a'),
        }]
    );
    evidence.commit = commit('a');
    for case in ["Case", "tlc-metadir"] {
        let mut evidence = evidence.clone();
        evidence.rows.insert(id(case), sha256(b"another row"));
        assert_eq!(judged(&record, &evidence), [Failure::OtherRow(id(case))]);
        evidence.rows.remove(&id(case));
        assert_eq!(judged(&record, &evidence), [Failure::OtherRow(id(case))]);
    }
}

#[test]
fn a_row_changed_from_an_answer_to_a_stop_needs_its_own_entry() {
    let mut row = record().rows.remove(&id("Case")).unwrap();
    let text = |row: &Row| serde_json::to_string_pretty(row).unwrap() + "\n";
    let was: Rows = [("Case.json".to_owned(), text(&row))].into();
    assert_eq!(history::problems(&was, &was, &[]), Vec::<String>::new());

    *row.was.get_mut(Mode::Jit) = Was::Stopped {
        kind: "generation:unsupported".to_owned(),
        message: "edited".to_owned(),
    };
    let edited = text(&row);
    let digest = sha256(edited.as_bytes());
    let now: Rows = [("Case.json".to_owned(), edited)].into();
    let entry = |row_sha256, reason: &str| Change {
        case: id("Case"),
        row_sha256,
        reason: reason.to_owned(),
    };
    let changed = vec![format!("CHANGED Case.json (now {digest})")];
    assert_eq!(history::problems(&was, &now, &[]), changed);
    for refused in [
        entry(sha256(b"another row"), "why"),
        entry(digest.clone(), " "),
    ] {
        assert_eq!(history::problems(&was, &now, &[refused]), changed);
    }
    let accepted = entry(digest, "TLC was captured again");
    assert_eq!(
        history::problems(&was, &now, &[accepted]),
        Vec::<String>::new()
    );
    assert_eq!(
        history::problems(&was, &Rows::new(), &[]),
        ["REMOVED Case.json"]
    );
}

#[test]
fn tlcs_output_is_read_into_every_part_of_an_answer() {
    let output = [
        message(2219, 0, "SANY finished."),
        "\"a\"\n<<\"register\", 1, 10>>\n".to_owned(),
        message(2110, 1, "Invariant Inv is violated."),
        message(
            2217,
            4,
            "1: <Initial predicate>\n/\\ x = 0\n/\\ y = {1,\n  2}\n",
        ),
        "\"a\"\n".to_owned(),
        message(
            2217,
            4,
            "2: <Next line 1, col 1 to line 1, col 2 of module M>\n/\\ x = 1\n/\\ y = {}\n",
        ),
        message(
            2199,
            0,
            "1,234 states generated, 5 distinct states found, 1 states left on queue.",
        ),
        message(
            2194,
            0,
            "The depth of the complete state graph search is 2.",
        ),
    ]
    .concat();
    let Tlc::Answered(read) = of_tlc(12, &output, Search::Breadth).unwrap() else {
        panic!("no answer")
    };
    assert_eq!(
        serde_json::to_value(read).unwrap(),
        serde_json::json!({
            "exit": 12,
            "counts": {"generated": 1234, "distinct": 5, "depth": 2},
            "failure": {"invariant": "Inv"},
            "trace": [{"x": "0", "y": "{1, 2}"}, {"x": "1", "y": "{}"}],
            "back_to": null,
            "prints": ["\"a\""],
            "trace_prints": ["\"a\""],
            "registers": [{"index": 1, "value": "10"}],
        })
    );
    assert_eq!(
        of_tlc(255, &message(2219, 0, "SANY finished."), Search::Breadth).unwrap(),
        Tlc::NoAnswer {
            exit: 255,
            message: "no message".to_owned(),
        }
    );
}

fn message(code: u32, severity: u8, text: &str) -> String {
    format!("@!@!@STARTMSG {code}:{severity} @!@!@\n{text}\n@!@!@ENDMSG {code} @!@!@\n")
}

/// A heading of the document, and one entry for the counts in two modes
fn listing(fields: &str) -> Differences {
    let text = format!(
        "[[difference]]\ncase = \"Case\"\npart = \"counts\"\nmodes = [\"jit\", \"jit_dfid\"]\n\
         reason = \"counts a state twice\"\n{fields}"
    );
    Differences::parse(&text, "# Policy\n\n## Totals\n").unwrap()
}

/// The judgement where the JIT's `pointer` was `before` in the baseline and is `now`
fn differing(
    (pointer, before, now): (&str, i32, i32),
    differences: &Differences,
    scope: Scope,
) -> Judgement {
    let with = |value: i32| {
        let mut changed = answer();
        *changed.pointer_mut(pointer).unwrap() = value.into();
        changed
    };
    let mut record = record();
    *case(&mut record).was.get_mut(Mode::Jit) = was(with(before));
    let evidence = kept_but(&record, Mode::Jit, gave(with(now)));
    let reviewed = Reviewed {
        stops: &[],
        differences,
        open: &OpenLosses::default(),
    };
    let digest = record.digests().unwrap();
    let scope = (scope, Shards::ALL);
    judge(&record, &digest, scope, &commit('a'), &evidence, reviewed)
}

#[test]
fn a_difference_from_tlc_passes_only_while_it_is_listed_and_unchanged() {
    let counts = |before, now| ("/counts/generated", before, now);
    let lost = |aspect| jit(Loss::NotTlcs(vec![aspect]));
    let of_counts = Aspect::Part(Part::Counts);

    let unlisted = differing(counts(8, 8), &Differences::default(), Scope::Engines);
    assert_eq!(unlisted.failures, lost(of_counts));
    assert_eq!(
        unlisted.failures[0].to_string(),
        "WRONG Case jit: not TLC's counts"
    );

    let listed = differing(counts(8, 8), &listing(""), Scope::Engines);
    assert_eq!(listed.failures, []);
    assert_eq!(
        listed.excused[0].to_string(),
        "DIFFERS Case jit: counts not TLC's, as listed"
    );

    let changed = differing(counts(8, 9), &listing(""), Scope::Engines);
    assert_eq!(changed.failures, lost(of_counts));
    let other = differing(("/counts/depth", 4, 4), &listing(""), Scope::Engines);
    assert!(
        other.failures.contains(&lost(Aspect::Part(Part::Depth))[0]),
        "{other:?}"
    );

    let mut verdict = differing(("/exit", 11, 11), &listing(""), Scope::Engines);
    verdict
        .failures
        .retain(|f| matches!(f, Failure::Mode { .. }));
    assert_eq!(verdict.failures, lost(Aspect::Exit));
}

#[test]
fn a_listed_trace_is_one_that_tlc_replayed_or_the_entry_shows() {
    let listing = |shows: &str| {
        let text = format!(
            "[[difference]]\ncase = \"Case\"\npart = \"trace\"\nmodes = [\"jit\"]\n\
             reason = \"TLC shows the first state only\"\n{shows}"
        );
        Differences::parse(&text, "## Totals\n").unwrap()
    };
    let with = |replay: Replay, differences: &Differences| {
        let record = record();
        let got = Answer {
            replay,
            trace: walk(&[0, 0, 1]).trace,
            ..parsed(answer())
        };
        let run = Run::Answered {
            answer: Box::new(got),
            by: by(Answering::Jit),
        };
        let evidence = kept_but(&record, Mode::Jit, run);
        let reviewed = Reviewed {
            stops: &[],
            differences,
            open: &OpenLosses::default(),
        };
        let digest = record.digests().unwrap();
        let scope = (Scope::Engines, Shards::ALL);
        let judged = judge(&record, &digest, scope, &commit('a'), &evidence, reviewed);
        judged.failures
    };
    let wrong = jit(Loss::NotTlcs(vec![Aspect::Part(Part::Trace)]));
    let unknown = || Replay::Unknown("no Java".to_owned());
    assert_eq!(with(Replay::Legal, &Differences::default()), wrong);
    assert_eq!(with(Replay::Legal, &listing("")), []);
    assert_eq!(with(unknown(), &listing("")), wrong);
    let states = |last: i32| {
        let states = walk(&[0, 0, last]).trace.into_iter().map(|state| {
            let fields = state
                .iter()
                .map(|(name, value)| format!("{name} = {value:?}"));
            format!("{{ {} }}", fields.collect::<Vec<_>>().join(", "))
        });
        format!("shows = [{}]", states.collect::<Vec<_>>().join(", "))
    };
    assert_eq!(with(unknown(), &listing(&states(1))), []);
    assert_eq!(with(unknown(), &listing(&states(2))), wrong);
    assert_eq!(with(Replay::Legal, &listing(&states(2))), wrong);
}

#[test]
fn a_listed_difference_that_is_gone_fails_in_the_modes_that_ran() {
    let gone = differing(("/counts/generated", 8, 7), &listing(""), Scope::Engines);
    assert_eq!(
        gone.failures,
        [Failure::StaleDifference {
            case: id("Case"),
            part: Part::Counts,
            modes: vec![Mode::Jit],
        }]
    );
    assert_eq!(
        gone.failures[0].to_string(),
        "STALE Case: counts is TLC's now in jit; remove that from differences.toml"
    );
}

#[test]
fn a_release_takes_only_differences_the_document_explains() {
    let counts = ("/counts/generated", 8, 8);
    let only_jit = |fields: &str| {
        let text = format!(
            "[[difference]]\ncase = \"Case\"\npart = \"counts\"\nmodes = [\"jit\"]\n\
             reason = \"counts a state twice\"\n{fields}"
        );
        Differences::parse(&text, "## Totals\n").unwrap()
    };
    assert_eq!(differing(counts, &only_jit(""), Scope::Full).failures, []);
    let undocumented = differing(counts, &only_jit(""), Scope::Release).failures;
    assert_eq!(
        undocumented,
        [Failure::Undocumented {
            case: id("Case"),
            part: Part::Counts,
        }]
    );
    assert!(
        undocumented[0]
            .to_string()
            .starts_with("UNDOCUMENTED Case: counts")
    );
    let documented = only_jit("documented = \"Totals\"");
    assert_eq!(differing(counts, &documented, Scope::Release).failures, []);
}

#[test]
fn the_list_has_one_reasoned_entry_for_a_part_and_none_for_a_verdict() {
    let parse = |part: &str, modes: &str, rest: &str| {
        let one = format!(
            "[[difference]]\ncase = \"Case\"\npart = \"{part}\"\nmodes = [{modes}]\n{rest}\n"
        );
        let read = |text: &str| Differences::parse(text, "## Totals\n").map(|_| ());
        (read(&one), read(&one.repeat(2)))
    };
    let reason = "reason = \"why\"";
    let (once, twice) = parse("counts", "\"jit\"", reason);
    assert!(once.is_ok(), "{once:?}");
    assert_eq!(twice.unwrap_err().to_string(), "Case counts: two entries");
    for verdict in ["exit", "failure"] {
        assert!(parse(verdict, "\"jit\"", reason).0.is_err(), "{verdict}");
    }
    for (modes, rest, why) in [
        ("", reason, "Case counts: no mode"),
        ("\"jit\"", "reason = \" \"", "Case counts: no reason"),
        (
            "\"jit\"",
            "reason = \"why\"\ndocumented = \"Nothing\"",
            "Case counts: docs/tlc-compatibility.md has no heading \"Nothing\"",
        ),
    ] {
        assert_eq!(parse("counts", modes, rest).0.unwrap_err().to_string(), why);
    }
    assert_eq!(
        parse("counts", "\"jit\"", "reason = \"why\"\nshows = []")
            .0
            .unwrap_err()
            .to_string(),
        "Case counts: only a trace has states to show"
    );
    let unknown = listing("").check(|case| *case == id("Other")).unwrap_err();
    assert_eq!(
        unknown.to_string(),
        "differences.toml: no case or option list Case"
    );
}

#[test]
fn names_initial_states_and_later_prints_are_read_from_both_tools() {
    let tlc = |exit, severity_one: &str| {
        let output = started() + &message(2102, 1, severity_one);
        match of_tlc(exit, &output, Search::Breadth).unwrap() {
            Tlc::Answered(answer) => serde_json::to_value(answer).unwrap(),
            other => panic!("no answer: {other:?}"),
        }
    };
    let place = "line 23, col 9 to line 23, col 17 of module Grid";
    assert_eq!(
        tlc(12, &format!("Invariant {place} is violated."))["failure"],
        serde_json::json!({"invariant": place})
    );
    let clash = "Attempted to check equality\nWhile working on the initial state:\ns = {0}\n";
    assert_eq!(tlc(75, clash)["trace"], serde_json::json!([{"s": "{0}"}]));

    let read = |version: &str, prints: &[&str]| {
        let report = serde_json::json!({
            "tool": "warpspec", "version": version, "exit_code": 0, "result": "ok",
            "cpu_backend": "interp", "prints": prints, "trace": [],
            "postcondition": {"printed": ["2", "3\n4"]},
            "stats": {"generated": 0, "distinct": 0, "depth": 0},
        });
        of_report(0, &report.to_string(), Search::Breadth)
    };
    for run in [
        read("0.4.0", &["1"]).unwrap(),
        read("0.5.0", &["1", "2", "3\n4"]).unwrap(),
    ] {
        let Run::Answered { answer, .. } = run else {
            panic!("no answer")
        };
        assert_eq!(answer.prints, ["1", "2", "3", "4"]);
        assert_eq!(answer.counts, None, "a search of no state");
    }
    assert!(
        read("0.5.0", &["1"]).is_err(),
        "a postcondition's prints are lost"
    );
}

fn started() -> String {
    message(2219, 0, "SANY finished.")
}

/// TLC's message for an exception of `class`
fn unexpected(class: &str) -> String {
    let text = format!("TLC threw an unexpected exception.\nThe exception was a {class}\n: 1 / 0");
    message(1000, 1, &text)
}

#[test]
fn tlcs_general_error_is_an_answer_only_where_the_model_raises_it() {
    let read = |output: &str, search| of_tlc(255, &(started() + output), search).unwrap();
    let failure = |answer| match answer {
        Tlc::Answered(answer) => answer.verdict().failure,
        other => panic!("no answer: {other:?}"),
    };
    let error = |invariant: Option<&str>| {
        Some(answer::Failure::Error {
            invariant: invariant.map(str::to_owned),
        })
    };
    let raised = unexpected("tlc2.tool.EvalException");
    assert_eq!(failure(read(&raised, Search::Simulate)), error(None));
    assert_eq!(
        failure(read(
            &message(2111, 1, "Evaluating invariant Inv failed."),
            Search::Continue
        )),
        error(Some("Inv"))
    );
    let violated = message(2110, 1, "Invariant Inv is violated.") + &raised;
    assert_eq!(
        failure(read(&violated, Search::Continue)),
        error(None),
        "the search goes on until the error"
    );
    let crash = unexpected("java.lang.NullPointerException");
    for (output, search, said) in [
        (
            &crash,
            Search::Breadth,
            "The exception was a java.lang.NullPointerException",
        ),
        (&violated, Search::Simulate, "Invariant Inv is violated."),
        (
            &message(
                2283,
                1,
                "Depth-First Iterative Deepening mode does not support checking",
            ),
            Search::Deepening,
            "Depth-First Iterative Deepening mode does not support checking",
        ),
    ] {
        assert_eq!(
            read(output, search),
            Tlc::NoAnswer {
                exit: 255,
                message: said.to_owned(),
            }
        );
    }
}

#[test]
fn an_error_on_an_initial_state_is_no_violation_of_what_tlc_names_after_it() {
    let violated = message(
        2108,
        1,
        "Property P is violated by the initial state:\nx = 1\n",
    );
    let asked = "Attempted to access index 3.\nWhile working on the initial state:\nx = 0\n";
    let quoted = message(
        1000,
        1,
        &message(2179, 0, "The second argument of \\div is 0."),
    );
    for (error, trace) in [
        (message(2102, 1, asked), serde_json::json!([{"x": "0"}])),
        (quoted, serde_json::json!([{"x": "1"}])),
    ] {
        let output = started() + &error + &violated;
        let Tlc::Answered(read) = of_tlc(255, &output, Search::Breadth).unwrap() else {
            panic!("no answer")
        };
        let read = serde_json::to_value(read).unwrap();
        assert_eq!(
            read["failure"],
            serde_json::json!({"error": {"invariant": null}})
        );
        assert_eq!(read["trace"], trace);
    }
}

#[test]
fn an_alias_is_read_where_it_fails_and_where_it_formats_the_state() {
    let traced = |state: &str| {
        let output = started()
            + &message(2110, 1, "Invariant Inv is violated.")
            + &message(2217, 4, &format!("1: <Initial predicate>\n{state}\n"));
        match of_tlc(12, &output, Search::Breadth).unwrap() {
            Tlc::Answered(answer) => answer,
            other => panic!("no answer: {other:?}"),
        }
    };
    let failing = traced(
        r#"/\ E = "@!@!@STARTMSG 2132:0 @!@!@\nIt is FALSE:\n\"x\"\n@!@!@ENDMSG 2132 @!@!@""#,
    );
    let plain = traced(r#"/\ E = "It is FALSE:\n\"x\"""#);
    assert_eq!(failing, plain);
    let formatted = traced("x=0y=1");
    assert_eq!(formatted.differences(&plain, Mode::Interp), []);
    assert_eq!(
        plain.differences(&formatted, Mode::Interp),
        [Aspect::Part(Part::Trace)]
    );
}

#[test]
fn a_continued_check_of_random_values_exits_12_where_tlc_passes_over_an_invariant() {
    let with = |exit: i32| {
        let mut changed = answer();
        changed["exit"] = exit.into();
        changed["failure"] = serde_json::json!({"invariant": "Inv"});
        serde_json::from_value::<Answer>(changed).unwrap()
    };
    let tlc = Tlc::Walks(seeded(&[with(0)], Search::Continue));
    let with = |exit| Answer {
        replay: Replay::Legal,
        ..with(exit)
    };
    assert_eq!(
        tlc.differences(&with(12), Mode::JitContinue),
        Some(Vec::new())
    );
    assert_eq!(
        tlc.differences(&with(12), Mode::Jit),
        Some(vec![Aspect::Exit, Aspect::Failure])
    );
}

#[test]
fn a_saved_build_runs_from_any_directory() {
    let here = std::env::current_dir().unwrap();
    let dir = tempfile::tempdir_in(&here).unwrap();
    let [bin, out] = ["built", "out"].map(|name| dir.path().join(name));
    std::fs::write(&bin, "a build").unwrap();
    reuse::save(&bin, commit('a'), &out).unwrap();
    let relative = out.strip_prefix(&here).unwrap();
    assert_eq!(
        reuse::saved(relative, &commit('a')).unwrap(),
        out.join("warpspec")
    );
}

#[test]
fn only_the_binary_built_from_the_commit_is_checked() {
    let dir = tempfile::tempdir().unwrap();
    let [bin, out] = ["built", "out"].map(|name| dir.path().join(name));
    std::fs::write(&bin, "a build").unwrap();
    reuse::save(&bin, commit('a'), &out).unwrap();
    let saved = |of| reuse::saved(&out, &commit(of)).map_err(|e| e.to_string());
    assert_eq!(saved('a'), Ok(out.join("warpspec")));
    assert_eq!(
        saved('b'),
        Err(format!(
            "the build in {} is of {}, not {}",
            out.display(),
            commit('a'),
            commit('b')
        ))
    );
    std::fs::write(out.join("warpspec"), "another build").unwrap();
    assert_eq!(
        saved('a'),
        Err(format!(
            "{} is not the binary that was built",
            out.join("warpspec").display()
        ))
    );
}

#[test]
fn a_resumed_search_finds_no_file_its_first_start_wrote() {
    use std::os::unix::fs::PermissionsExt as _;
    let dir = tempfile::tempdir().unwrap();
    let [bin, seen] = ["warpspec", "seen"].map(|name| dir.path().join(name));
    let script = format!(
        "#!/bin/sh\ncase \"$*\" in\n*--checkpoint*) echo state > saved; echo row > log.csv ;;\n\
         *--recover*) ls > {} ;;\nesac\n",
        seen.display()
    );
    std::fs::write(&bin, script).unwrap();
    std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o755)).unwrap();
    let case = record().rows.remove(&id("Case")).unwrap().case;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let inputs = record::inputs(root, &case).unwrap();
    let warpspec = run::Warpspec { bin };
    let judge = |_: &mut Answer, _| Ok(());
    (warpspec.run(&case, &inputs, Mode::JitRecover, judge)).unwrap();
    let names = std::fs::read_to_string(&seen).unwrap();
    let models: Vec<_> = inputs.digests().into_keys().collect();
    let expected = [&["cache".to_owned()][..], &models, &["saved".to_owned()]].concat();
    let mut names: Vec<_> = names.lines().collect();
    names.sort_by_key(|name| expected.iter().position(|known| known == name));
    assert_eq!(names, expected);
}

#[test]
fn a_case_may_ask_tlc_a_model_that_says_the_same() {
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in [
        ("own/Wide.tla", "the model"),
        ("own/Wide.cfg", "its cfg"),
        ("tlc/ForTlc.tla", "EXTENDS Wide"),
        ("tlc/ForTlc.cfg", "cfg for TLC"),
    ] {
        let path = dir.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let case: record::Case = toml::from_str(
        "id = \"Wide\"\nspec = \"own/Wide.tla\"\ncfg = \"Wide\"\n\
         for_tlc = {spec = \"tlc/ForTlc.tla\", cfg = \"ForTlc\"}",
    )
    .unwrap();
    assert_eq!(case.asked_of_tlc().unwrap(), ("ForTlc", "ForTlc"));
    assert_eq!(case.module().unwrap(), "Wide");
    let files = || record::inputs(dir.path(), &case);
    let names: Vec<_> = files().unwrap().digests().into_keys().collect();
    assert_eq!(names, ["ForTlc.cfg", "ForTlc.tla", "Wide.cfg", "Wide.tla"]);
    std::fs::write(dir.path().join("tlc/Wide.tla"), "another").unwrap();
    let refused = files().err().unwrap().to_string();
    assert_eq!(refused, "Wide: two files are named Wide.tla");
}

#[test]
fn a_check_of_named_cases_has_those_and_no_others() {
    let named = |name: &str| record().named(&[name.to_owned()]);
    let case = named("Case").unwrap();
    assert_eq!((case.rows.len(), case.options.len()), (1, 0));
    let list = named("tlc-metadir").unwrap();
    assert_eq!((list.rows.len(), list.options.len()), (0, 1));
    assert!(named("Other").is_err(), "a check of nothing would pass");
}

/// A repository with what `baseline` reads of the verifier, where `file` has been changed
fn verifier(file: Option<&str>) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let lock = "[[package]]\nname = \"xtask\"\n[[package]]\nname = \"warpspec-lir\"\n\
                [[package]]\nname = \"serde\"\nsource = \"registry\"\n";
    for (name, text) in [
        ("xtask/Cargo.lock", lock),
        ("xtask/src/main.rs", "a"),
        ("crates/lir/lib.rs", "a"),
        ("crates/gen/lib.rs", "a"),
    ] {
        let path = dir.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        let changed = if file == Some(name) { "b" } else { "" };
        std::fs::write(path, format!("{text}{changed}")).unwrap();
    }
    for args in [
        &["init", "-q"][..],
        &["add", "-A"],
        &[
            "-c",
            "user.name=a",
            "-c",
            "user.email=a@b.c",
            "commit",
            "-qm",
            "a",
        ],
    ] {
        let status = std::process::Command::new("git")
            .current_dir(dir.path())
            .args(args)
            .status();
        assert!(status.unwrap().success());
    }
    dir
}

#[test]
fn the_release_runs_again_once_anything_it_is_held_to_changes() {
    let passed = |record: &Record, file: Option<&str>| Passed {
        commit: commit('a'),
        scope: Scope::Full,
        shard: "1/4".parse().unwrap(),
        at: Seconds(1_000),
        inputs: reuse::Inputs::of(verifier(file).path(), record).unwrap(),
    };
    let before = passed(&record(), None);
    let same = passed(&record(), Some("crates/gen/lib.rs"));
    assert_eq!(before.stands_for(&same), Ok(()), "only the product changed");
    let engines = Passed {
        scope: Scope::Engines,
        ..same.clone()
    };
    assert_eq!(before.stands_for(&engines), Ok(()));
    let gpu = Passed {
        scope: Scope::Gpu,
        ..same.clone()
    };
    assert_eq!(engines.stands_for(&gpu), Ok(()));

    let changed = |what: &str| Err(MustRun::Changed(vec![what.to_owned()]));
    let mut row = record();
    *case(&mut row).was.get_mut(Mode::Jit) = Was::NotCaptured(Limit::Time);
    let mut spec = record();
    (case(&mut spec).inputs).insert("Case.tla".to_owned(), sha256(b"another spec"));
    for record in [row, spec] {
        assert_eq!(
            before.stands_for(&passed(&record, None)),
            changed("the record or a model it names")
        );
    }
    let gpu_only = |text: &[u8]| {
        let mut record = gpu_cases();
        (record.gpu_only[0].inputs).insert("Other.tla".to_owned(), sha256(text));
        passed(&record, None)
    };
    assert_eq!(gpu_only(b"a").stands_for(&gpu_only(b"a")), Ok(()));
    assert_eq!(
        gpu_only(b"a").stands_for(&gpu_only(b"b")),
        changed("the record or a model it names")
    );
    let mut other_gpu = before.clone();
    other_gpu.inputs.gpu = match GpuBackend::HOST {
        GpuBackend::GpuCuda => GpuBackend::GpuMetal,
        GpuBackend::GpuMetal => GpuBackend::GpuCuda,
    };
    assert_eq!(
        before.stands_for(&other_gpu),
        changed("the GPU its program is for")
    );
    let mut release = record();
    release.panel.baseline.archive_sha256 = sha256(b"another release");
    assert_eq!(
        before.stands_for(&passed(&release, None)),
        changed("the previous release's archive")
    );
    for (file, dir) in [
        ("xtask/src/main.rs", "xtask"),
        ("crates/lir/lib.rs", "crates/lir"),
    ] {
        assert_eq!(
            before.stands_for(&passed(&record(), Some(file))),
            changed(dir)
        );
    }

    for (at, want) in [
        (1_000 + 7 * 86_400 - 1, Ok(())),
        (1_000 + 7 * 86_400, Err(MustRun::Old)),
        (999, Err(MustRun::Old)),
    ] {
        let now = Passed {
            at: Seconds(at),
            ..before.clone()
        };
        assert_eq!(before.stands_for(&now), want, "at {at}");
    }
    let other = Passed {
        shard: "2/4".parse().unwrap(),
        ..before.clone()
    };
    for (pass, wanted) in [(&before, &other), (&engines, &before), (&gpu, &engines)] {
        assert_eq!(
            pass.stands_for(wanted),
            Err(MustRun::OtherPart {
                scope: pass.scope,
                shard: pass.shard
            })
        );
    }
    let missing = Passed::read(Path::new("/no/such/pass"));
    assert!(matches!(missing, Err(MustRun::NoPass(_))));
}

#[test]
fn a_part_without_cases_is_no_check() {
    let part = |text: &str| text.parse::<Shards>().unwrap();
    let record = record();
    part("1/4").ensure_cases(&record).unwrap();
    assert_eq!(
        part("2/4").ensure_cases(&record).unwrap_err().to_string(),
        "part 2/4 of the record has no case"
    );
}

/// Whether the case's model is in this repository, and not in the corpus, which has its own
fn here(case: &Case) -> bool {
    !case.spec.starts_with("corpus/examples")
}

/// Each row, the panel, the lists beside them and the entries in the code agree, and the models
/// of this repository are as TLC answered them. Those of the corpus need its checkout
#[test]
fn check_accepts_the_record_it_ships_with() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let record = Record::read(root, here).unwrap();
    assert!(record.rows.values().any(|row| here(&row.case)));
    record.ensure_inputs(root, here).unwrap();
    let record = super::shipped(root, record).unwrap().record;
    assert_eq!(record.rows.len(), record.panel.cases().len());
}

#[test]
fn a_continued_search_gives_the_failure_it_exits_for() {
    let state = |at: u32, x: u32| message(2217, 4, &format!("{at}: <Next>\nx = {x}"));
    let failed = |code: u32, text: &str, states: String| {
        message(code, 1, text) + &message(2121, 1, "The behavior up to this point is:") + &states
    };
    let output = started()
        + &failed(2110, "Invariant A is violated.", state(1, 0))
        + &failed(2110, "Invariant B is violated.", state(1, 0) + &state(2, 1))
        + &failed(2114, "Deadlock reached.", state(1, 0) + &state(2, 2));
    let read = |exit| match of_tlc(exit, &output, Search::Continue).unwrap() {
        Tlc::Answered(answer) => {
            let answer = serde_json::to_value(answer).unwrap();
            (answer["failure"].clone(), answer["trace"].clone())
        }
        other => panic!("no answer: {other:?}"),
    };
    assert_eq!(
        read(11),
        (
            "deadlock".into(),
            serde_json::json!([{"x": "0"}, {"x": "2"}])
        )
    );
    assert_eq!(
        read(0),
        (
            serde_json::json!({"invariant": "A"}),
            serde_json::json!([{"x": "0"}])
        ),
        "nothing ended the search"
    );
}

#[test]
fn a_continued_search_goes_on_after_an_error_where_it_exits_for_a_deadlock() {
    let state = |x: u32| message(2217, 4, &format!("1: <Initial predicate>\nx = {x}"));
    let output = started()
        + &message(2280, 1, "In evaluation, the identifier x is undefined.")
        + &state(0)
        + &message(2114, 1, "Deadlock reached.")
        + &state(1);
    let failure = |exit| match of_tlc(exit, &output, Search::Continue).unwrap() {
        Tlc::Answered(answer) => answer.failure,
        other => panic!("no answer: {other:?}"),
    };
    assert_eq!(failure(11), Some(answer::Failure::Deadlock));
    assert_eq!(
        failure(75),
        Some(answer::Failure::Error { invariant: None })
    );
}

#[test]
fn a_null_dereference_in_tlc_is_no_error_of_the_model() {
    let output = started()
        + &message(2105, 1, "Evaluating assumption line 10, col 8 failed.")
        + &message(
            2154,
            0,
            "Attempted to apply the operator overridden by the Java method\nCannot invoke \"tlc2.tool.IWorker.getLocalValue(int)\" because \"this.workers[i]\" is null",
        );
    let read = |exit| of_tlc(exit, &output, Search::Deepening).unwrap();
    for exit in [10, 255] {
        assert!(
            matches!(read(exit), Tlc::NoAnswer { exit: found, .. } if found == exit),
            "{:?}",
            read(exit)
        );
    }
}

#[test]
fn a_false_postcondition_does_not_hide_the_error_that_ended_the_walks() {
    let output = started()
        + &message(
            2113,
            1,
            "Evaluating action property Rises failed.\nAttempted to access index 3 of tuple",
        )
        + &message(
            2404,
            1,
            "Postcondition Done at line 1, col 1 to line 1, col 2 of module M is false.",
        );
    let Tlc::Answered(answer) = of_tlc(13, &output, Search::Simulate).unwrap() else {
        panic!("no answer")
    };
    assert_eq!(
        answer.failure,
        Some(answer::Failure::Error { invariant: None })
    );
}

#[test]
fn both_tools_name_a_failed_postcondition_alike() {
    for (text, kind, want) in [
        (
            "Postcondition Post at line 1, col 1 to line 1, col 2 of module M is false.",
            "postcondition",
            answer::Failure::Postcondition("Post".to_owned()),
        ),
        (
            "Evaluating postcondition Post at line 1, col 1 to line 1, col 2 of module M failed.",
            "postcondition",
            answer::Failure::Postcondition("Post".to_owned()),
        ),
        (
            "The _POSSIBLE predicate Post at line 1, col 1 to line 1, col 2 of module M was never",
            "possible",
            answer::Failure::Possible("Post".to_owned()),
        ),
    ] {
        let Tlc::Answered(tlc) = of_tlc(
            10,
            &(started() + &message(2404, 1, text)),
            Search::Deepening,
        )
        .unwrap() else {
            panic!("no answer")
        };
        let report = serde_json::json!({
            "tool": "warpspec", "version": "0.5.0", "exit_code": 10, "result": "violation", "cpu_backend": "interp",
            "violation": {"kind": kind, "property": "Post"}, "prints": [], "trace": [],
        });
        let Run::Answered { answer, .. } =
            of_report(10, &report.to_string(), Search::Deepening).unwrap()
        else {
            panic!("no answer")
        };
        assert_eq!(*answer, tlc);
        assert_eq!(answer.verdict().failure, Some(want));
    }
}

#[test]
fn a_report_nobody_can_read_is_no_row() {
    let unread = Run::NoReport {
        detail: "no JSON report".to_owned(),
    };
    let record = record();
    let row = &record.rows[&id("Case")];
    let refused = classify(row.tlc.get(Search::Breadth), Mode::Interp, unread.clone());
    assert_eq!(
        refused.unwrap_err().to_string(),
        "interp: no readable report: no JSON report"
    );
    assert!(row.baseline_drift(Mode::Interp, &unread).is_some());
}

#[test]
fn every_regression_and_effect_model_has_a_case() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let panel = Panel::load(root).unwrap();
    let listed = |dir: &str, cfg: &str| {
        panel
            .cases()
            .iter()
            .any(|case| case.spec.parent() == Some(Path::new(dir)) && case.cfg == cfg)
    };
    let mut seen = 0;
    for (dir, prefix) in [
        ("specs/effects", ""),
        ("specs/regress", ""),
        ("tests/specs", "Runtime"),
    ] {
        for entry in std::fs::read_dir(root.join(dir)).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_stem().unwrap().to_str().unwrap();
            if path.extension().is_some_and(|e| e == "cfg") && name.starts_with(prefix) {
                assert!(listed(dir, name), "{dir}/{name}.cfg is in no case");
                seen += 1;
            }
        }
    }
    assert!(seen > 900, "{seen}");
}

#[test]
fn a_model_no_gpu_is_asked_about_has_a_reason_and_is_listed_once() {
    let panel = record().panel;
    let parse = |models: &[(&str, &str)]| {
        let models = (models.iter())
            .map(|(cfg, reason)| {
                format!(
                    "[[not_asked]]\ncfg = {cfg:?}\nbaseline = \"stopped\"\nreason = {reason:?}\n"
                )
            })
            .collect::<String>();
        let case = "[[case]]\nid = \"Gpu\"\nspec = \"specs/Gpu.tla\"\ncfg = \"Gpu\"\n";
        super::record::GpuCases::parse(&format!("{case}{models}"), &panel)
            .map(|listed| listed.not_asked.len())
            .map_err(|e| e.to_string())
    };
    let slow = ("specs/Slow.cfg", "a minute of startup");
    assert_eq!(parse(&[slow]), Ok(1));
    assert_eq!(
        parse(&[("specs/Slow.cfg", " ")]),
        Err("specs/Slow.cfg: no reason".to_owned())
    );
    for (models, name) in [
        (&[slow, slow][..], "specs/Slow.cfg"),
        (&[("specs/Gpu.cfg", "asked above")], "specs/Gpu.cfg"),
    ] {
        assert_eq!(
            parse(models),
            Err(format!("{name} is asked about, or listed twice"))
        );
    }
}

#[test]
fn a_slow_case_is_a_case_like_any_other_with_a_reason() {
    let panel = record().panel;
    let parse = |id: &str, reason: &str| {
        let slow = format!(
            "[[slow]]\nreason = {reason:?}\ncase = {{ id = {id:?}, spec = \"specs/Slow.tla\", cfg = \"Slow\" }}\n"
        );
        let case = "[[case]]\nid = \"Gpu\"\nspec = \"specs/Gpu.tla\"\ncfg = \"Gpu\"\n";
        super::record::GpuCases::parse(&format!("{case}{slow}"), &panel)
            .map(|listed| listed.cases().map(|case| case.id.to_string()).collect())
            .map_err(|e| e.to_string())
    };
    let both: Result<Vec<_>, _> = Ok(["Gpu", "Slow"].map(str::to_owned).to_vec());
    assert_eq!(parse("Slow", "minutes of generation"), both);
    assert_eq!(parse("Slow", ""), Err("Slow: no reason".to_owned()));
    assert_eq!(
        parse("Gpu", "minutes"),
        Err("case Gpu is listed twice".to_owned())
    );

    let mut record = gpu_cases();
    record.gpu_only[0].baseline = AskBaseline::Once;
    let slow = |case| record.is_slow(&id(case));
    assert_eq!(["Case", "Other", "Refused"].map(slow), [false, true, false]);
}

#[test]
fn every_model_of_specs_is_asked_of_the_gpu() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let panel = Panel::load(root).unwrap();
    let gpu_only = super::record::GpuCases::load(root, &panel).unwrap();
    let cases: BTreeSet<_> = (panel.cases().iter().chain(gpu_only.cases()))
        .map(Case::cfg_path)
        .collect();
    // one is for a module of the corpus, and several modules share each of the others
    let no_module_beside = [
        "specs/bench/EWD840_N7.cfg",
        "specs/completion/fixtures/Check.cfg",
        "specs/completion/fixtures/Fair.cfg",
        "specs/completion/fixtures/Scale.cfg",
    ];
    let mut open = vec![root.join("specs")];
    let mut missing = BTreeSet::new();
    while let Some(dir) = open.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let name = path.strip_prefix(root).unwrap();
            if path.is_dir() {
                open.push(path);
            } else if path.extension().is_some_and(|e| e == "cfg") && !cases.contains(name) {
                missing.insert(name.to_str().unwrap().to_owned());
            }
        }
    }
    assert_eq!(missing, no_module_beside.map(str::to_owned).into());
}

#[test]
fn the_engines_scope_judges_its_four_modes_and_names_the_rest() {
    let record = record();
    let in_scope = |evidence: &Evidence| {
        judge(
            &record,
            &record.digests().unwrap(),
            (Scope::Engines, Shards::ALL),
            &commit('a'),
            evidence,
            Reviewed {
                stops: &[],
                differences: &Differences::default(),
                open: &OpenLosses::default(),
            },
        )
        .failures
    };
    let mut evidence = kept(&record);
    let runs = evidence.runs.get_mut(&id("Case")).unwrap();
    for mode in Scope::Engines.leaves_out() {
        runs.remove(&mode);
    }
    assert_eq!(runs.len(), 4);
    assert_eq!(in_scope(&evidence), []);
    let runs = evidence.runs.get_mut(&id("Case")).unwrap();
    runs.insert(Mode::AutoUnprobed, stop());
    runs.remove(&Mode::Interp);
    assert_eq!(
        in_scope(&evidence),
        [
            Failure::MissingMode {
                case: id("Case"),
                mode: Mode::Interp,
            },
            lost(Mode::AutoUnprobed, stopped()),
        ]
    );
    assert_eq!(Scope::Engines.leaves_out().count(), 20);
    assert_eq!(Scope::Full.leaves_out().count(), 0);
}

#[test]
fn a_run_cut_short_is_not_captured_and_never_an_answer_or_a_stop() {
    let out_of_memory =
        "@!@!@STARTMSG 1001:1 @!@!@\nJava ran out of memory.\n@!@!@ENDMSG 1001 @!@!@\n";
    let tlc = |run| of_tool_run(run, Search::Breadth).unwrap();
    let exited = ToolRun::Exited {
        exit: 255,
        stdout: format!(
            "@!@!@STARTMSG 2219:0 @!@!@\nSANY finished.\n@!@!@ENDMSG 2219 @!@!@\n{out_of_memory}"
        ),
    };
    assert_eq!(tlc(exited), Tlc::NotCaptured(Limit::Memory));
    assert_eq!(tlc(ToolRun::Killed), Tlc::NotCaptured(Limit::Memory));
    assert_eq!(tlc(ToolRun::TimedOut), Tlc::NotCaptured(Limit::Time));

    let mut record = record();
    *case(&mut record).was.get_mut(Mode::Jit) = Was::NotCaptured(Limit::Time);
    let stops = judgement(&record, &kept_but(&record, Mode::Jit, stop()));
    assert_eq!(stops.failures, []);
    assert_eq!(
        stops.excused,
        [Excused {
            case: id("Case"),
            mode: Mode::Jit,
            why: Excuse::NotCaptured(Limit::Time),
        }]
    );
    assert_eq!(
        stops.excused[0].to_string(),
        "EXCUSED Case jit: no answer, where the baseline ran out of time"
    );
}

#[test]
fn a_search_tlc_did_not_finish_is_not_run_and_one_only_the_baseline_did_not_is() {
    let mut record = record();
    *case(&mut record).was.get_mut(Mode::JitContinue) = Was::NotCaptured(Limit::Time);
    let cut = kept_but(&record, Mode::JitContinue, Run::CutOff(Limit::Time));
    let verdict = judgement(&record, &cut);
    assert_eq!(verdict.failures, []);
    assert_eq!(
        verdict.excused,
        [Excused {
            case: id("Case"),
            mode: Mode::JitContinue,
            why: Excuse::NotCaptured(Limit::Time),
        }]
    );

    case(&mut record).tlc.r#continue = Tlc::NotCaptured(Limit::Time);
    *case(&mut record).was.get_mut(Mode::JitContinue) = was(answer());
    let row = &record.rows[&id("Case")];
    let left_out: Vec<_> = (Mode::ALL.iter().copied())
        .filter(|mode| !row.modes(Scope::Full).any(|run| run == *mode))
        .collect();
    assert_eq!(left_out, [Mode::AutoContinue, Mode::JitContinue]);
    let mut evidence = kept(&record);
    evidence
        .runs
        .get_mut(&id("Case"))
        .unwrap()
        .remove(&Mode::JitContinue);
    assert_eq!(judged(&record, &evidence), []);
}

#[test]
fn a_recorded_message_does_not_name_the_random_directory_of_its_run() {
    let said = "no operator F (at /tmp/.tmpAb12/M.tla:6:9), in /tmp/other/M.tla";
    assert_eq!(
        without_dir(said, Path::new("/tmp/.tmpAb12")),
        "no operator F (at M.tla:6:9), in /tmp/other/M.tla"
    );
}

/// The list written for `failures`, read back, and the failures it may not have
fn listed(failures: Vec<Failure>) -> (OpenLosses, Vec<Failure>) {
    let (open, others) =
        OpenLosses::of(failures, &record(), &OpenLosses::default(), |_| true).unwrap();
    assert_eq!(OpenLosses::parse(&open.text().unwrap()).unwrap(), open);
    (open, others)
}

/// A list with the JIT's stop on the case
fn jit_stop_listed() -> OpenLosses {
    let (open, others) = listed(with_jit(stop()));
    assert_eq!(others, []);
    open
}

/// The judgement where the JIT gives `run` and `open` is the list of open losses
fn with_open(run: Run, open: &OpenLosses, scope: Scope) -> Judgement {
    let record = record();
    judge(
        &record,
        &record.digests().unwrap(),
        (scope, Shards::ALL),
        &commit('a'),
        &kept_but(&record, Mode::Jit, run),
        Reviewed {
            stops: &[],
            differences: &Differences::default(),
            open,
        },
    )
}

#[test]
fn an_open_loss_passes_only_while_the_build_gives_what_the_list_says() {
    let open = jit_stop_listed();
    let checked = |run| with_open(run, &open, Scope::Engines);
    let listed = checked(stop());
    assert_eq!((listed.failures, listed.open), (vec![], 1));

    let other_stop = Run::Stopped {
        kind: "encoding_overflow".to_owned(),
        message: "a value left its room".to_owned(),
    };
    let failures = checked(other_stop).failures;
    assert_eq!(failures.len(), 1);
    assert_eq!(
        failures[0].to_string(),
        "STALE Case jit: open-losses.toml says stop generation:unsupported, and the build gives \
         stop encoding_overflow"
    );

    let failures = checked(gave(answer())).failures;
    assert_eq!(failures.len(), 1);
    assert_eq!(
        failures[0].to_string(),
        "STALE Case jit: not lost any more; remove it from open-losses.toml"
    );

    let mut wrong = answer();
    wrong["counts"]["distinct"] = 4.into();
    assert_eq!(
        checked(gave(wrong)).failures,
        jit(Loss::NotTlcs(vec![Aspect::Part(Part::Counts)]))
    );
    assert_eq!(
        checked(Run::CutOff(Limit::Time)).failures,
        jit(Loss::CutOff(Limit::Time))
    );
}

#[test]
fn a_loss_the_list_does_not_have_fails() {
    let record = record();
    let mut evidence = kept_but(&record, Mode::Jit, stop());
    let runs = evidence.runs.get_mut(&id("Case")).unwrap();
    runs.insert(Mode::JitCompact, stop());
    let failures = judge(
        &record,
        &record.digests().unwrap(),
        (Scope::Full, Shards::ALL),
        &commit('a'),
        &evidence,
        Reviewed {
            stops: &[],
            differences: &Differences::default(),
            open: &jit_stop_listed(),
        },
    )
    .failures;
    assert_eq!(failures.len(), 1);
    assert!(
        failures[0]
            .to_string()
            .starts_with("LOST Case jit-compact: "),
        "{}",
        failures[0]
    );
}

#[test]
fn a_release_accepts_no_open_loss() {
    let judged = with_open(stop(), &jit_stop_listed(), Scope::Release);
    let lines: Vec<_> = judged.failures.iter().map(ToString::to_string).collect();
    assert_eq!(
        lines,
        [
            "LOST Case jit: the baseline answered, now stopped (generation:unsupported): \
             unsupported effect",
            "OPEN open-losses.toml: a release keeps every answer, and 1 are lost",
        ]
    );
    let kept = with_open(gave(answer()), &OpenLosses::default(), Scope::Release);
    assert_eq!(kept.failures, []);
}

#[test]
fn only_a_lost_answer_can_be_written_as_an_open_loss() {
    for wrong in [
        Loss::NotTlcs(vec![Aspect::Part(Part::Prints)]),
        Loss::NotTheBaselines(vec![Aspect::Exit]),
        Loss::TlcsWrongAnswer(TlcBug::ViewLiveness),
        Loss::CutOff(Limit::Memory),
        Loss::NoReport("no JSON report".to_owned()),
    ] {
        let (open, others) = listed(jit(wrong.clone()));
        assert_eq!((open, others), (OpenLosses::default(), jit(wrong)));
    }
    let entry = |gives: &str| {
        format!(
            "[[loss]]\ncase = \"Case\"\nmodes = [\"jit\"]\ntlc = \"exit 0\"\ntlc_revision = \"a\"\n\
             given_by = \"v0.4.0\"\ngives = {gives:?}\nowner = \"nobody\"\nreason = \"why\"\n"
        )
    };
    assert!(OpenLosses::parse(&entry("stop generation:unsupported")).is_ok());
    assert!(OpenLosses::parse(&entry("wrong counts")).is_err());
    for (has, lacks) in [
        ("tlc = \"exit 0\"\n", ""),
        ("tlc_revision = \"a\"\n", ""),
        ("given_by = \"v0.4.0\"\n", ""),
        ("owner = \"nobody\"\n", ""),
        ("owner = \"nobody\"", "owner = \"\""),
        ("owner = \"nobody\"", "owner = \"one of us\""),
    ] {
        let text = entry("stop a").replace(has, lacks);
        assert!(OpenLosses::parse(&text).is_err(), "{text}");
    }
    let twice = entry("stop a") + &entry("stop b");
    assert!(
        OpenLosses::parse(&twice).is_err(),
        "one answer, two entries"
    );

    let lost = vec![
        Failure::Mode {
            case: id("Case"),
            mode: Mode::AutoCompact,
            why: Loss::NoLongerCompiled(Fallback {
                kind: Some("declined".to_owned()),
                reason: "\n  an effect\nand more".to_owned(),
            }),
        },
        Failure::Options {
            list: id("tlc-metadir"),
            why: Loss::NotWritten(vec!["a.dot".to_owned(), "b.json".to_owned()]),
        },
    ];
    let (open, _) = listed(lost.clone());
    let text = open.text().unwrap();
    let gives = "gives = \"interpreter declined\"\nowner = \"nobody\"\nreason = \"an effect\"";
    assert!(text.contains(gives), "{text}");
    let mut failures = lost;
    let taken = open.settle(&mut failures, |_| true);
    assert_eq!((taken, failures), (2, vec![]));
}

#[test]
fn an_open_loss_names_the_answer_the_record_has() {
    let open = jit_stop_listed();
    let text = open.text().unwrap();
    open.check(&record()).unwrap();
    let named = "tlc = \"exit 12, invariant Inv, 7 generated, 5 distinct, depth 3\"\n\
                 tlc_revision = \"faafd1753\"\ngiven_by = \"v0.4.0\"\n";
    assert!(text.contains(named), "{text}");
    for (is, other) in [
        ("exit 12", "exit 0"),
        ("faafd1753", "another"),
        ("v0.4.0", "v0.3.0"),
    ] {
        let edited = OpenLosses::parse(&text.replacen(is, other, 1)).unwrap();
        let refused = edited.check(&record()).unwrap_err().to_string();
        assert!(
            refused.contains("Case jit names another answer"),
            "{refused}"
        );
    }
    for gone in [text.replace("\"Case\"", "\"Other\""), {
        text.replace("modes = [\"jit\"]\n", "")
    }] {
        let refused = OpenLosses::parse(&gone).unwrap().check(&record());
        let refused = refused.unwrap_err().to_string();
        assert!(refused.contains("the record has no"), "{refused}");
    }
}

#[test]
fn a_branch_owns_the_open_losses_its_build_gives_back() {
    let cell = |mode| Cell::Case(id("Case"), mode);
    let mut lost = with_jit(stop());
    lost.extend(lost.clone().into_iter().map(|failure| match failure {
        Failure::Mode { case, why, .. } => Failure::Mode {
            case,
            mode: Mode::JitCompact,
            why,
        },
        other => other,
    }));
    let (mut open, _) = listed(lost.clone());
    assert_eq!((open.len(), open.without_owner()), (2, 2));
    let back = open_losses::kept(
        open.cells().cloned(),
        &jit(Loss::NotTlcs(vec![Aspect::Exit])),
    );
    assert_eq!(
        back,
        [cell(Mode::JitCompact)].into(),
        "a wrong answer is not back"
    );

    assert_eq!(open.claim("fix/one", &back).unwrap(), 1);
    assert_eq!(open.without_owner(), 1);
    let both = [cell(Mode::Jit), cell(Mode::JitCompact)].into();
    assert_eq!(open.claim("fix/two", &both).unwrap(), 1, "one has an owner");
    assert_eq!(open.without_owner(), 0);
    let (again, _) = OpenLosses::of(lost, &record(), &open, |_| true).unwrap();
    assert_eq!(again, open, "a new list keeps the owners");
    assert_eq!(open.claim("fix/one", &[].into()).unwrap(), 0);
    assert_eq!(open.without_owner(), 1, "the branch lost it again");
    for refused in ["", "nobody", "two words"] {
        assert!(open.claim(refused, &both).is_err());
    }
}

#[test]
fn a_run_for_a_changed_row_replaces_the_older_one() {
    let record = record();
    let digests = record.digests().unwrap();
    let newer = kept(&record);
    let mut older = kept_but(&record, Mode::Jit, stop());
    older.rows.insert(id("Case"), sha256(b"the old row"));
    older.options.clear();
    older.rows.remove(&id("tlc-metadir"));
    for (mut first, second) in [
        (older.clone(), newer.clone()),
        (newer.clone(), older.clone()),
    ] {
        first.join(second, &digests).unwrap();
        assert_eq!(judged(&record, &first), []);
    }
    let twice = newer.clone().join(newer.clone(), &digests).unwrap_err();
    assert!(twice.to_string().starts_with("two parts have "), "{twice}");
    let mut other = older;
    other.commit = commit('b');
    assert!(newer.clone().join(other, &digests).is_err());
}

#[test]
fn an_open_loss_is_added_only_with_an_entry() {
    let none = OpenLosses::default();
    let open = jit_stop_listed();
    let allow = |mode, reason: &str| OpenLoss {
        case: id("Case"),
        modes: [Place::Mode(mode)].into(),
        reason: reason.to_owned(),
    };
    let added = vec!["ADDED Case jit to open-losses.toml".to_owned()];
    assert_eq!(history::added(&none, &open, &[]), added);
    for refused in [allow(Mode::JitCompact, "why"), allow(Mode::Jit, " ")] {
        assert_eq!(history::added(&none, &open, &[refused]), added);
    }
    let allowed = allow(Mode::Jit, "a wrong answer became a stop");
    assert_eq!(
        history::added(&none, &open, &[allowed]),
        Vec::<String>::new()
    );
    assert_eq!(history::added(&open, &open, &[]), Vec::<String>::new());
    assert_eq!(history::added(&open, &none, &[]), Vec::<String>::new());
}

#[test]
fn every_outcome_is_beside_every_pair_of_features() {
    let matrix = matrix();
    assert_eq!((matrix.cases.len(), matrix.lists.len()), (830, 2542));
    let mut models: Vec<_> = (matrix.cases.iter())
        .map(|case| matrix.files(&case.id).unwrap())
        .collect();
    models.sort();
    models.dedup();
    assert_eq!(models.len(), 830, "two crossings are the same model");
}

/// As for a new outcome, feature or setting, whose crossings no row is for yet
#[test]
fn a_crossing_without_a_row_fails() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let record = || Record::read(root, here).unwrap();
    let lists = super::record::option_lists(root).unwrap();
    let (mut no_case, mut no_list) = (record(), record());
    assert!(no_case.rows.remove(&matrix().cases[9].id).is_some());
    assert!(no_list.options.remove(&matrix().lists[9].id).is_some());
    let fails = |record: Record| record.check(&lists).unwrap_err().to_string();
    assert_eq!(
        fails(no_case),
        format!("case {} has no row", matrix().cases[9].id)
    );
    assert_eq!(
        fails(no_list),
        format!("option list {} has no row", matrix().lists[9].id)
    );
    let of_engines = record().for_scope(Scope::Engines);
    assert!(!of_engines.rows.keys().any(|id| matrix().has(id)));
    assert!(!of_engines.options.keys().any(|id| matrix().has(id)));
    assert!(
        record()
            .for_scope(Scope::Full)
            .rows
            .contains_key(&matrix().cases[9].id)
    );
}

#[test]
fn history_reads_each_crossing_as_a_row_of_its_own() {
    let rows = |deep: u32| {
        let text = format!(
            r#"{{"cases": {{"cross-a": {{"depth": {deep}}}}}, "options": {{"cross-b": {{}}}}}}"#
        );
        history::crossed(&text).unwrap()
    };
    let problems = |now| history::problems(&rows(1), &now, &[]);
    assert_eq!(problems(rows(1)), Vec::<String>::new());
    let changed = problems(rows(2));
    assert_eq!(changed.len(), 1);
    assert!(
        changed[0].starts_with("CHANGED cross-a.json"),
        "{changed:?}"
    );
    let mut gone = rows(1);
    gone.remove("cross-b.json");
    assert_eq!(problems(gone), ["REMOVED cross-b.json"]);
}

#[test]
fn a_crossing_is_in_the_cell_tlcs_output_names() {
    let ended = |exit, error: &str| {
        Outcome::of_tlc(
            exit,
            &(started() + error + &message(2217, 4, "1: <Next>\nn = 0")),
        )
        .unwrap()
    };
    let indexed = |mark: u32| {
        let text = format!(
            "Attempted to access index 3 of tuple\n<<{mark}, {mark}>>\nwhich is out of bounds."
        );
        ended(75, &message(2280, 1, &text))
    };
    assert_eq!(indexed(40), Some(Outcome::InitError));
    assert_eq!(indexed(50), Some(Outcome::NextError));
    assert_eq!(indexed(90), Some(Outcome::ViewError));
    assert_eq!(indexed(41), None, "no outcome has this tuple");
    assert_eq!(
        ended(11, &message(2114, 1, "Deadlock reached.")),
        Some(Outcome::Deadlock)
    );
    let violated = |name: &str| {
        ended(
            12,
            &message(2110, 1, &format!("Invariant {name} is violated.")),
        )
    };
    assert_eq!(violated("NotThree"), Some(Outcome::FalseInvariant));
    assert_eq!(violated("Low"), None);
    let behavior = message(2121, 1, "The behavior up to this point is:");
    assert_eq!(ended(255, &behavior), Some(Outcome::TemporalPropertyError));
    assert_eq!(
        ended(255, &(message(2103, 1, "Something else.") + &behavior)),
        None
    );
}

#[test]
fn a_model_tlc_ends_otherwise_is_in_no_cell() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let rows = || matrix::Rows::load(root).unwrap();
    rows().check().unwrap();
    let of = |outcome| {
        let mut cases = matrix().cases.iter().map(|case| &case.id);
        cases
            .find(|id| matrix().outcome(id) == Some(outcome))
            .unwrap()
            .clone()
    };
    let refused = |rows: matrix::Rows| rows.check().unwrap_err().to_string();
    let mut relabelled = rows();
    relabelled
        .ended
        .insert(of(Outcome::NextError), Outcome::InitError);
    assert!(refused(relabelled).contains("cross-next-error: TLC ended it as Some(InitError)"));
    let mut unsaid = rows();
    unsaid.ended.remove(&of(Outcome::Deadlock));
    assert!(refused(unsaid).contains("cross-deadlock: TLC ended it as None"));
    let mut no_control = rows();
    no_control.cases.remove(&of(Outcome::Pass));
    no_control.ended.remove(&of(Outcome::Pass));
    assert!(refused(no_control).ends_with("and cross-pass does not pass"));
}

#[test]
fn a_crossing_tlc_passes_by_a_bug_is_held_to_its_violation() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let rows = || matrix::Rows::load(root).unwrap();
    for (feature, bug) in [
        ("symmetry", TlcBug::SymmetryLiveness),
        ("view", TlcBug::ViewLiveness),
    ] {
        let of = |feature: &str| id(&format!("cross-false-temporal-property{feature}--fairness"));
        let (wrong, without) = (of(&format!("--{feature}")), of(""));
        let all = rows();
        assert_eq!(all.ended[&wrong], Outcome::Pass, "{wrong}");
        assert_eq!(all.ended[&without], Outcome::FalseTemporalProperty);
        let row = all.cases[&wrong].clone();

        let mut tlc_right = rows();
        (tlc_right.ended).insert(wrong.clone(), Outcome::FalseTemporalProperty);
        let mut no_evidence = rows();
        no_evidence.ended.remove(&without);
        no_evidence.cases.remove(&without);
        for rows in [tlc_right, no_evidence] {
            assert!(
                rows.check()
                    .unwrap_err()
                    .to_string()
                    .contains(&format!("{without} does not show that as a bug"))
            );
        }

        let record = Record {
            rows: [(wrong.clone(), row)].into(),
            ..record()
        };
        let found = |run: Run| -> Vec<Loss> {
            let mut evidence = kept(&record);
            evidence.runs = [(wrong.clone(), [(Mode::Jit, run)].into())].into();
            (judged(&record, &evidence).into_iter())
                .filter_map(|failure| match failure {
                    Failure::Mode {
                        mode: Mode::Jit,
                        why,
                        ..
                    } => Some(why),
                    _ => None,
                })
                .collect()
        };
        let gives = |exit: i32, failure: serde_json::Value| {
            let mut given = answer();
            given["exit"] = exit.into();
            given["failure"] = failure;
            gave(given)
        };
        let passed = gives(0, serde_json::Value::Null);
        assert_eq!(found(passed), [Loss::TlcsWrongAnswer(bug)], "{wrong}");
        assert!(
            !found(gives(11, "deadlock".into())).is_empty(),
            "{wrong}: a failure the model does not have"
        );
        if feature == "view" {
            assert_eq!(found(stop()), []);
            let violated = serde_json::json!({"properties": ["Returns"]});
            assert_eq!(found(gives(13, violated)), []);
        }
    }
}

fn refused(kind: &str) -> Said {
    Said::Refused {
        kind: kind.to_owned(),
        reason: "a handle".to_owned(),
    }
}

fn settled(result: &str) -> Said {
    Said::Settled {
        result: result.to_owned(),
    }
}

/// The record with three cases, of which the baseline's GPUs took the first two. Only the first
/// is searched too
fn gpu_cases() -> Record {
    let mut record = record();
    let case = record.rows[&id("Case")].case.clone();
    record.gpu_only = ["Other", "Refused"]
        .map(|name| GpuOnly {
            case: Case {
                id: id(name),
                ..case.clone()
            },
            baseline: AskBaseline::EachTime,
            inputs: [].into(),
        })
        .into();
    record.gpu = gpu_record(&[
        ("Case", "eligible", "eligible"),
        ("Other", "eligible", "eligible"),
        ("Refused", "refused", "stopped"),
    ]);
    record
}

/// What a build says of [`gpu_cases`] that loses nothing
fn taken() -> [(&'static str, Said); 3] {
    [
        ("Case", Said::Eligible),
        ("Other", Said::Eligible),
        ("Refused", refused("cpu_only_builtin")),
    ]
}

/// The judgement where CUDA's answer on `Case` is `now`, and Metal loses nothing
fn with_gpu(now: Said, scope: Scope, open: &OpenLosses) -> Vec<String> {
    let record = gpu_cases();
    let evidence = Evidence {
        runs: [].into(),
        options: [].into(),
        gpu: gpus(
            &[
                ("Case", now),
                ("Other", Said::Eligible),
                ("Refused", refused("cpu_only_builtin")),
            ],
            &taken(),
        ),
        ..kept(&record)
    };
    gpu_lines(&record, &evidence, scope, open)
}

fn gpu_lines(record: &Record, evidence: &Evidence, scope: Scope, open: &OpenLosses) -> Vec<String> {
    let judged = judge(
        record,
        &record.digests().unwrap(),
        (scope, Shards::ALL),
        &commit('a'),
        evidence,
        Reviewed {
            stops: &[],
            differences: &Differences::default(),
            open,
        },
    );
    judged.failures.iter().map(ToString::to_string).collect()
}

fn gpu_open(gives: &str, modes: &str) -> OpenLosses {
    let text = format!(
        "[[loss]]\ncase = \"Case\"\nmodes = [{modes}]\ngiven_by = \"v0.4.0\"\ngives = {gives:?}\nowner = \"nobody\"\nreason = \"why\"\n"
    );
    OpenLosses::parse(&text).unwrap()
}

#[test]
fn a_case_the_gpu_no_longer_takes_is_named() {
    let none = OpenLosses::default();
    let now = |said| with_gpu(said, Scope::Gpu, &none);
    assert_eq!(now(Said::Eligible), [""; 0]);
    assert_eq!(
        now(refused("interned_handle")),
        ["LOST Case gpu-cuda: the baseline took it, now refused (interned_handle): a handle"]
    );
    let stopped = Said::Stopped {
        kind: "generation".to_owned(),
        message: "no".to_owned(),
    };
    assert_eq!(
        now(stopped),
        ["LOST Case gpu-cuda: the baseline took it, now stopped (generation): no"]
    );
    assert_eq!(
        now(settled("ok")),
        [
            "LOST Case gpu-cuda: the baseline took it, now settled at startup (ok), so no model is compiled"
        ]
    );
    let detail = "exit 101".to_owned();
    assert_eq!(
        now(Said::NoReport { detail }),
        ["BROKEN Case gpu-cuda: no readable report: exit 101"]
    );

    let record = gpu_cases();
    let metal = [
        ("Case", Said::Eligible),
        ("Other", refused("interned_handle")),
        ("Refused", Said::Eligible),
    ];
    let evidence = Evidence {
        gpu: gpus(&taken(), &metal),
        ..kept(&record)
    };
    assert_eq!(
        gpu_lines(&record, &evidence, Scope::Gpu, &none),
        ["LOST Other gpu-metal: the baseline took it, now refused (interned_handle): a handle"]
    );
}

#[test]
fn a_case_that_was_not_asked_about_fails() {
    let record = gpu_cases();
    let mut evidence = Evidence {
        runs: [].into(),
        options: [].into(),
        gpu: gpus(
            &[("Case", Said::Eligible), ("Stray", Said::Eligible)],
            &taken(),
        ),
        ..kept(&record)
    };
    let none = OpenLosses::default();
    let lines = |evidence: &_| gpu_lines(&record, evidence, Scope::Gpu, &none);
    assert_eq!(
        lines(&evidence),
        [
            "MISSING Other gpu-cuda: not asked",
            "MISSING Refused gpu-cuda: not asked",
            "UNKNOWN Stray: not in the record",
        ]
    );
    evidence.gpu = said(&taken());
    evidence.gpu.remove(&GpuBackend::GpuMetal);
    assert_eq!(
        lines(&evidence),
        ["Case", "Other", "Refused"].map(|case| format!("MISSING {case} gpu-metal: not asked"))
    );
}

#[test]
fn a_gpu_loss_passes_only_while_it_is_listed_and_unchanged() {
    let open = gpu_open("refused interned_handle", r#""gpu_cuda""#);
    let now = |said| with_gpu(said, Scope::Gpu, &open);
    assert_eq!(now(refused("interned_handle")), [""; 0]);
    assert_eq!(
        now(refused("state_width")),
        [
            "STALE Case gpu-cuda: open-losses.toml says refused interned_handle, and the build gives refused state_width"
        ]
    );
    assert_eq!(
        now(Said::Eligible),
        ["STALE Case gpu-cuda: not lost any more; remove it from open-losses.toml"]
    );
    let broken = now(Said::NoReport {
        detail: "exit 101".to_owned(),
    });
    assert!(broken[0].starts_with("BROKEN Case gpu-cuda"), "{broken:?}");
    let listed = gpu_open("settled ok", r#""gpu_cuda""#);
    let settled = |result| with_gpu(settled(result), Scope::Gpu, &listed);
    assert_eq!(settled("ok"), [""; 0]);
    assert_eq!(
        settled("error"),
        [
            "STALE Case gpu-cuda: open-losses.toml says settled ok, and the build gives settled error"
        ]
    );

    let record = gpu_cases();
    let mut evidence = kept(&record);
    let mut cuda = taken();
    cuda[0].1 = refused("interned_handle");
    evidence.gpu = gpus(&cuda, &taken());
    assert_eq!(
        gpu_lines(&record, &evidence, Scope::Release, &open),
        [
            "LOST Case gpu-cuda: the baseline took it, now refused (interned_handle): a handle",
            "OPEN open-losses.toml: a release keeps every answer, and 1 are lost",
        ]
    );
}

fn false_yes(case: &str, on: &[GpuBackend], gave: GpuGave) -> FalseYes {
    FalseYes {
        case: id(case),
        on: on.iter().copied().collect(),
        gave,
        reason: "its search stopped".to_owned(),
    }
}

#[test]
fn a_false_yes_is_no_loss_on_the_gpu_it_was_seen_on_and_is_not_restored_unseen() {
    let mut record = gpu_cases();
    record.false_yes = vec![false_yes("Case", &[GpuBackend::GpuCuda], GpuGave::NoAnswer)];
    let none = OpenLosses::default();
    let lines = |on_both: Said, scope| {
        let said = [
            ("Case", on_both),
            ("Other", Said::Eligible),
            ("Refused", refused("cpu_only_builtin")),
        ];
        let evidence = Evidence {
            gpu: gpus(&said, &said),
            ..kept(&record)
        };
        gpu_lines(&record, &evidence, scope, &none)
    };
    for scope in [Scope::Gpu, Scope::Release] {
        assert_eq!(
            lines(refused("interned_handle"), scope),
            ["LOST Case gpu-metal: the baseline took it, now refused (interned_handle): a handle"]
        );
        assert_eq!(
            lines(Said::Eligible, scope),
            [
                "TAKEN Case gpu-cuda: the baseline took it and its search gave no answer; compare \
                 the build's search with TLC and remove Case from false_yes of gpu-cases.toml"
            ]
        );
    }
    let detail = "exit 101".to_owned();
    assert_eq!(
        lines(Said::NoReport { detail }, Scope::Gpu),
        [
            "BROKEN Case gpu-cuda: no readable report: exit 101",
            "BROKEN Case gpu-metal: no readable report: exit 101"
        ]
    );
}

#[test]
fn a_false_yes_names_a_case_the_baseline_took_there_once() {
    let record = gpu_record(&[
        ("Case", "eligible", "not_asked"),
        ("Refused", "refused", "eligible"),
    ]);
    let check = |listed: &[FalseYes]| {
        let checked = record.check_false_yes(listed);
        checked.map_err(|e| e.to_string())
    };
    let case = |on: &[GpuBackend]| false_yes("Case", on, GpuGave::WrongAnswer);
    let cuda = case(&[GpuBackend::GpuCuda]);
    assert_eq!(check(std::slice::from_ref(&cuda)), Ok(()));
    let silent = FalseYes {
        reason: " ".to_owned(),
        ..cuda.clone()
    };
    for (listed, error) in [
        (vec![silent], "false yes of Case: no reason"),
        (vec![case(&[])], "false yes of Case: on no GPU"),
        (vec![cuda.clone(), cuda], "false yes of Case: listed twice"),
        (
            vec![case(&GpuBackend::ALL)],
            "false yes of Case: the baseline did not take it on gpu-metal",
        ),
        (
            vec![false_yes("Refused", &GpuBackend::ALL, GpuGave::NoAnswer)],
            "false yes of Refused: the baseline did not take it on gpu-cuda",
        ),
        (
            vec![false_yes("Gone", &[GpuBackend::GpuCuda], GpuGave::NoAnswer)],
            "false yes of Gone: the baseline did not take it on gpu-cuda",
        ),
    ] {
        assert_eq!(check(&listed), Err(error.to_owned()));
    }
}

#[test]
fn the_gpu_record_has_every_case_once() {
    let twice = gpu_json(&[
        ("Case", "eligible", "eligible"),
        ("Case", "refused", "eligible"),
    ]);
    let error = GpuRecord::parse(&twice).unwrap_err().to_string();
    assert_eq!(error, "gpu.json has Case twice");
    for unknown in ["taken", ""] {
        assert!(GpuRecord::parse(&gpu_json(&[("Case", unknown, "eligible")])).is_err());
    }

    let one = gpu_record(&[("Case", "eligible", "eligible")]);
    let baseline = record().panel.baseline;
    let check = |cases: &[&str]| {
        let cases: Vec<_> = cases.iter().map(|case| id(case)).collect();
        let checked = one.check(&baseline, cases.iter());
        checked.map_err(|e| e.to_string())
    };
    assert_eq!(check(&["Case"]), Ok(()));
    assert_eq!(
        check(&["Case", "Other"]),
        Err("gpu.json has no Other".to_owned())
    );
    assert_eq!(
        check(&[]),
        Err("gpu.json has Case, which is no case".to_owned())
    );
    let other = Baseline {
        version: "0.5.0".to_owned(),
        ..baseline
    };
    assert!(one.check(&other, [id("Case")].iter()).is_err());
}

#[test]
fn a_case_without_a_metal_answer_is_refused_by_a_release_alone() {
    let mut record = gpu_cases();
    record.gpu = gpu_record(&[
        ("Case", "eligible", "eligible"),
        ("Other", "eligible", "not_asked"),
        ("Refused", "refused", "stopped"),
    ]);
    let unknown: Vec<_> = super::judge::metal_unknown(&record, Shards::ALL).collect();
    assert_eq!(unknown, [&id("Other")]);
    let evidence = Evidence {
        gpu: said(&taken()),
        ..kept(&record)
    };
    let none = OpenLosses::default();
    let lines = |scope| gpu_lines(&record, &evidence, scope, &none);
    for scope in [Scope::Gpu, Scope::Engines, Scope::Full] {
        assert_eq!(lines(scope), [""; 0]);
    }
    assert_eq!(
        lines(Scope::Release),
        ["UNASKED Other gpu-metal: the baseline was not asked, so a loss would not be seen"]
    );
    assert!(GpuRecord::parse(&gpu_json(&[("Case", "not_asked", "eligible")])).is_err());
}

#[test]
fn answers_of_the_release_are_added_and_never_replaced() {
    let column = |backend, program: &[u8], was: &[(&str, GpuWas)]| Column {
        version: "0.4.0".to_owned(),
        commit: commit('4'),
        backend,
        binary_sha256: sha256(program),
        was: was.iter().map(|(case, was)| (id(case), *was)).collect(),
    };
    let (cuda, metal) = (GpuBackend::GpuCuda, GpuBackend::GpuMetal);
    let mut record = gpu_record(&[("Case", "eligible", "refused")]);
    let add = |record: &mut GpuRecord, column| record.add(column).map_err(|e| e.to_string());

    let early = column(metal, b"program", &[("New", GpuWas::Refused)]);
    assert_eq!(
        add(&mut record, early),
        Err("gpu.json has no New to add a Metal answer to".to_owned())
    );
    let new = column(cuda, b"program", &[("New", GpuWas::Eligible)]);
    assert_eq!(add(&mut record, new), Ok(()));
    let waiting = [
        ("Case", "eligible", "refused"),
        ("New", "eligible", "not_asked"),
    ];
    assert_eq!(record, gpu_record(&waiting));
    let macs = column(
        metal,
        b"program",
        &[("Case", GpuWas::Refused), ("New", GpuWas::Stopped)],
    );
    assert_eq!(add(&mut record, macs), Ok(()));
    let done = [
        ("Case", "eligible", "refused"),
        ("New", "eligible", "stopped"),
    ];
    assert_eq!(record, gpu_record(&done));
    let other = column(metal, b"program", &[("New", GpuWas::Eligible)]);
    assert_eq!(
        add(&mut record, other),
        Err("gpu.json says Stopped of New on gpu-metal, not Eligible".to_owned())
    );
    let build = column(cuda, b"another", &[("Case", GpuWas::Eligible)]);
    assert!(add(&mut record, build).is_err());
    assert_eq!(record, gpu_record(&done));

    let problems = |was: &[_], now: &[_]| {
        history::gpu_problems(&gpu_json(was), Some(&gpu_json(now)), None).unwrap()
    };
    assert_eq!(problems(&waiting, &done), [""; 0]);
    assert_eq!(problems(&done, &waiting).len(), 1);
}

#[test]
fn what_the_release_took_changes_only_with_an_entry() {
    let was = gpu_json(&[("Case", "eligible", "eligible")]);
    let more = gpu_json(&[
        ("Case", "eligible", "eligible"),
        ("New", "refused", "refused"),
    ]);
    let flipped = gpu_json(&[("Case", "eligible", "refused")]);
    let gone = gpu_json(&[("New", "refused", "refused")]);
    let problems = |now: &str, excuse: Option<&GpuChange>| {
        history::gpu_problems(&was, Some(now), excuse).unwrap()
    };
    assert_eq!(problems(&more, None), [""; 0]);
    for now in [&flipped, &gone] {
        let found = problems(now, None);
        assert_eq!(found.len(), 1);
        assert!(
            found[0].starts_with("CHANGED Case in gpu.json"),
            "{found:?}"
        );
    }
    assert_eq!(
        history::gpu_problems(&was, None, None).unwrap(),
        ["REMOVED gpu.json"]
    );
    let excuse = |digest, reason: &str| GpuChange {
        sha256: digest,
        reason: reason.to_owned(),
    };
    let right = sha256(flipped.as_bytes());
    assert_eq!(
        problems(&flipped, Some(&excuse(right.clone(), "why"))),
        [""; 0]
    );
    assert_eq!(problems(&flipped, Some(&excuse(right, " "))).len(), 1);
    assert_eq!(
        problems(&flipped, Some(&excuse(sha256(b"other"), "why"))).len(),
        1
    );
}

#[test]
fn the_products_own_report_is_read_and_nothing_else() {
    let blocker = serde_json::json!({"kind": "interned_handle", "reason": "a handle"});
    let report = |backend: &str, eligible: bool, blockers: &[&serde_json::Value]| {
        serde_json::json!({
            "tool": "warpspec", "kind": "gpu_report", "backend": backend, "eligible": eligible, "blockers": blockers,
            "notes": ["refused"],
        })
        .to_string()
    };
    let ended = |result: &str, exit: i32, error: serde_json::Value| {
        serde_json::json!({
            "tool": "warpspec", "result": result, "exit_code": exit, "error": error,
        })
        .to_string()
    };
    let read = |exit, text: &str| gpu::of_report(GpuBackend::GpuCuda, exit, text).ok();
    assert_eq!(read(0, &report("cuda", true, &[])), Some(Said::Eligible));
    assert_eq!(
        read(0, &report("cuda", false, &[&blocker])),
        Some(refused("interned_handle"))
    );
    for (exit, text) in [
        (0, report("metal", true, &[])),
        (1, report("cuda", true, &[])),
        (0, report("cuda", true, &[&blocker])),
        (0, report("cuda", false, &[])),
        (0, "refused".to_owned()),
        (0, "{}".to_owned()),
        (1, ended("stopped", 1, serde_json::Value::Null)),
        (1, ended("unknown", 1, serde_json::Value::Null)),
        (0, ended("error", 75, serde_json::Value::Null)),
    ] {
        assert_eq!(read(exit, &text), None, "{text}");
    }
    let why = serde_json::json!({
        "kind": "generation", "reason": "unsupported", "message": "no",
    });
    assert_eq!(
        read(1, &ended("stopped", 1, why)),
        Some(Said::Stopped {
            kind: "generation:unsupported".to_owned(),
            message: "no".to_owned()
        })
    );
    assert_eq!(
        read(0, &ended("ok", 0, serde_json::Value::Null)),
        Some(settled("ok"))
    );
    let assumption = serde_json::json!({"kind": "assumption", "message": "false"});
    assert_eq!(
        read(10, &ended("error", 10, assumption)),
        Some(settled("error"))
    );
}

#[test]
fn a_new_answer_of_a_gpu_replaces_only_that_of_a_changed_case() {
    let record = gpu_cases();
    let digests = record.digests().unwrap();
    let newer = Evidence {
        gpu: said(&taken()),
        ..kept(&record)
    };
    let mut lost = taken();
    lost[1].1 = refused("interned_handle");
    let mut older = Evidence {
        gpu: said(&lost),
        ..newer.clone()
    };
    older.rows.insert(id("Other"), sha256(b"the old case"));
    let none = OpenLosses::default();
    let lines = |evidence: &_| gpu_lines(&record, evidence, Scope::Gpu, &none);
    assert_eq!(
        lines(&older),
        ["STALE Other: its row changed after the run"]
    );
    let mut again = newer.clone();
    again.rows.retain(|case, _| *case == id("Other"));
    for (mut first, second) in [(older.clone(), again.clone()), (again, older)] {
        first.join(second, &digests).unwrap();
        assert_eq!(lines(&first), [""; 0]);
    }
    let twice = newer.clone().join(newer, &digests).unwrap_err();
    assert!(twice.to_string().starts_with("two parts have "), "{twice}");
}

#[test]
fn an_open_loss_of_a_gpu_names_no_answer_of_tlc() {
    let record = gpu_cases();
    let cell = Cell::Gpu(id("Case"), GpuBackend::GpuCuda);
    let mut open = gpu_open("refused interned_handle", r#""gpu_cuda""#);
    open.check(&record).unwrap();
    assert_eq!(open.claim("fix/gpu", &[cell].into()).unwrap(), 1);
    assert_eq!(open.without_owner(), 0);

    let text = open.text().unwrap();
    let with = |line: &str| text.replace("given_by", &format!("{line}\ngiven_by"));
    let whole = with("tlc = \"ok\"\ntlc_revision = \"one\"");
    let refused = OpenLosses::parse(&whole).unwrap().check(&record);
    assert_eq!(
        refused.unwrap_err().to_string(),
        "open-losses.toml: Case gpu-cuda names another answer than the record's (taken by the GPU search of v0.4.0)"
    );
    assert_eq!(
        OpenLosses::parse(&with("tlc = \"ok\""))
            .unwrap_err()
            .to_string(),
        "Case: TLC's answer and its revision go together"
    );
    let never = gpu_open("refused interned_handle", r#""gpu_cuda""#)
        .text()
        .unwrap();
    let never = never.replace("\"Case\"", "\"Refused\"");
    assert_eq!(
        OpenLosses::parse(&never)
            .unwrap()
            .check(&record)
            .unwrap_err()
            .to_string(),
        "open-losses.toml: the record has no Refused gpu-cuda"
    );
}

#[test]
fn the_list_is_written_anew_only_for_what_the_evidence_covers() {
    let record = gpu_cases();
    let gpu_only = |cuda: &[(&str, Said)], metal: &[(&str, Said)]| Evidence {
        runs: [].into(),
        options: [].into(),
        gpu: gpus(cuda, metal),
        ..kept(&record)
    };
    let none = Differences::default();
    let now = refused("interned_handle");
    let whole = [
        ("Case", now.clone()),
        ("Other", Said::Eligible),
        ("Refused", Said::Eligible),
    ];
    let both = gpu_only(&whole, &whole);
    let covered = cover(&record, &both, &none).unwrap();
    let answer = Kept::of(&record, &Cell::Case(id("Case"), Mode::Jit)).unwrap();
    let list = Kept::of(&record, &Cell::Options(id("tlc-metadir"))).unwrap();
    let kept_as = |kept: &Kept| match kept {
        Kept::Answer {
            tlc,
            tlc_revision,
            given_by,
        } => format!("tlc = {tlc:?}\ntlc_revision = {tlc_revision:?}\ngiven_by = {given_by:?}\n"),
        Kept::Taken { given_by } => format!("given_by = {given_by:?}\n"),
    };
    let taken = Kept::Taken {
        given_by: "v0.4.0".to_owned(),
    };
    let entry = |case, modes, kept, gives, owner, reason| {
        format!(
            "[[loss]]\ncase = {case:?}\n{modes}{}gives = {gives:?}\nowner = {owner:?}\nreason = {reason:?}\n",
            kept_as(kept)
        )
    };
    let jit = entry(
        "Case",
        "modes = [\"jit\"]\n",
        &answer,
        "stop generation",
        "fix/one",
        "the words of a person",
    );
    let options = entry(
        "tlc-metadir",
        "",
        &list,
        "without a.dot",
        "nobody",
        "a list",
    );
    let handles = "refused interned_handle";
    let before = [
        entry(
            "Case",
            "modes = [\"gpu_cuda\"]\n",
            &taken,
            handles,
            "fix/gpu",
            "old words",
        ),
        jit.clone(),
        entry(
            "Other",
            "modes = [\"gpu_metal\"]\n",
            &taken,
            handles,
            "fix/gpu",
            "back today",
        ),
        options.clone(),
    ]
    .join("\n");
    let before = OpenLosses::parse(&before).unwrap();
    before.check(&record).unwrap();
    let judged = |cell: &Cell| covered.kinds.judge(cell);
    let (open, others) = OpenLosses::of(covered.failures, &record, &before, judged).unwrap();
    assert_eq!(others, []);
    let gpu = |modes, owner| entry("Case", modes, &taken, handles, owner, "a handle");
    let expected = [
        jit,
        gpu("modes = [\"gpu_cuda\"]\n", "fix/gpu"),
        gpu("modes = [\"gpu_metal\"]\n", "nobody"),
        options,
    ];
    let text = open.text().unwrap();
    let (_, body) = text.split_once("none\n\n").unwrap();
    let mut entries: Vec<_> = body.split("\n\n").map(str::trim_end).collect();
    let mut wanted: Vec<_> = expected.iter().map(|entry| entry.trim_end()).collect();
    entries.sort_unstable();
    wanted.sort_unstable();
    assert_eq!(entries, wanted);

    let refused = |build: &Evidence| cover(&record, build, &none).unwrap_err().to_string();
    let part = gpu_only(&whole, &whole[..2]);
    assert_eq!(
        refused(&part),
        "the evidence does not cover the record: MISSING Refused gpu-metal: not asked"
    );
    let searches = Evidence {
        runs: [].into(),
        gpu: said(&whole),
        ..kept(&record)
    };
    assert!(refused(&searches).contains("MISSING Case: no run"));

    let answers = Evidence {
        gpu: [].into(),
        ..kept(&record)
    };
    let covered = cover(&record, &answers, &none).unwrap();
    assert_eq!(covered.kinds, Kinds::Answers);
    let judged = |cell: &Cell| covered.kinds.judge(cell);
    let (open, _) = OpenLosses::of(covered.failures, &record, &before, judged).unwrap();
    let left: Vec<_> = open.cells().cloned().collect();
    assert_eq!(
        left,
        [
            Cell::Gpu(id("Case"), GpuBackend::GpuCuda),
            Cell::Gpu(id("Other"), GpuBackend::GpuMetal),
        ]
    );
}
