//! An action that applies a function walks its body, and takes one step for each way the body
//! holds, where TLC still holds the function unbuilt. A function TLC has built gives one
//! Boolean. The table lists TLC's counts for each way a spec can store, share, update, compare
//! or fingerprint a function first

use std::path::Path;

use warpspec_abi::check_order::KeepCallStack;
use warpspec_interp::{
    ContinueKind, FinalReport, Limits, Options, Recorded, Report, RunConfig, StartupOutcome, Stop,
    Verdict, check, startup,
};

const TABLE: &str = include_str!("support/stored_functions.txt");
const CONTINUED: &str = include_str!("support/stored_functions_continued.txt");

const TWO_PATHS: &str = r"TRUE \/ TRUE";
const FAILING: &str = r"TRUE \/ (1 \div 0 = 1)";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Counts {
    generated: u64,
    distinct: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Answer {
    Passed(Counts),
    Stopped(Counts),
}

fn counts(text: &str) -> Counts {
    let (generated, distinct) = text.split_once('/').expect("generated/distinct");
    let count = |n: &str| n.parse().expect("a count");
    Counts {
        generated: count(generated),
        distinct: count(distinct),
    }
}

fn counted(report: &Report) -> Counts {
    Counts {
        generated: report.stats.generated,
        distinct: report.stats.distinct,
    }
}

impl Answer {
    fn parse(text: &str) -> Self {
        match text.strip_prefix('!') {
            Some(stopped) => Self::Stopped(counts(stopped)),
            None => Self::Passed(counts(text)),
        }
    }

    fn of(report: &Report) -> Self {
        match report.verdict {
            Verdict::Passed => Self::Passed(counted(report)),
            _ => Self::Stopped(counted(report)),
        }
    }
}

struct Row<'a> {
    name: &'a str,
    symmetry: bool,
    definitions: &'a str,
    init: &'a str,
    next: &'a str,
    cfg: &'a str,
    view: &'a str,
    /// For each body, with the VIEW and without it
    answers: [[Answer; 2]; 2],
}

impl<'a> Row<'a> {
    fn parse(line: &'a str) -> Self {
        let fields: Vec<&str> = line.split(" ; ").collect();
        let [name, mode, definitions, init, next, cfg, view, answers] = fields[..] else {
            panic!("eight fields: {line}");
        };
        let present = |text: &'a str| if text == "-" { "" } else { text };
        let answers: Vec<Answer> = answers.split(' ').map(Answer::parse).collect();
        let [two_viewed, two_plain, failing_viewed, failing_plain] = answers[..] else {
            panic!("four answers: {line}");
        };
        Self {
            name,
            symmetry: match mode {
                "symmetry" => true,
                "plain" | "updated" => false,
                other => panic!("{name} has the mode {other}"),
            },
            definitions: present(definitions),
            init,
            next,
            cfg: present(cfg),
            view,
            answers: [[two_viewed, two_plain], [failing_viewed, failing_plain]],
        }
    }

    fn run(&self, dir: &Path, body: &str, view: bool) -> Report {
        let Self { init, next, .. } = self;
        let (declared, permuted, kept) = match self.symmetry {
            true => (
                "CONSTANTS P\nVARIABLES f, x, p\nSym == Permutations(P)",
                r" /\ p \in P",
                r" /\ p' = p",
            ),
            false => ("VARIABLES f, x", "", ""),
        };
        let text = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Sequences\n{declared}\n{}\n\
             Init == ({init}){permuted}\nNext == ({next}){kept}\nV == {}\n====\n",
            self.definitions.replace(" && ", "\n"),
            self.view,
        )
        .replace("@B", body);
        let mut cfg = format!("INIT Init\nNEXT Next\n{}\n", self.cfg);
        if view {
            cfg.push_str("VIEW V\n");
        }
        if self.symmetry {
            cfg.push_str("CONSTANTS P = {a, b} a = a b = b\nSYMMETRY Sym\n");
        }
        let (spec, config) = (dir.join("M.tla"), dir.join("M.cfg"));
        std::fs::write(&spec, text).expect("a spec");
        std::fs::write(&config, cfg).expect("a cfg");
        let options = Options {
            no_deadlock: true,
            ..Options::default()
        };
        check(&spec, &config, &options, Limits::default())
            .unwrap_or_else(|stop| panic!("{} {body} VIEW {view}: {stop:?}", self.name))
    }
}

#[test]
fn an_action_walks_a_function_exactly_where_tlc_holds_it_unbuilt() {
    let dir = tempfile::tempdir().expect("a spec directory");
    let rows: Vec<Row> = (TABLE.lines())
        .filter(|line| !line.starts_with('#'))
        .map(Row::parse)
        .collect();
    assert_eq!(rows.len(), 118);
    let mut wrong = Vec::new();
    for row in &rows {
        for (body, answers) in [TWO_PATHS, FAILING].into_iter().zip(row.answers) {
            for (view, want) in [true, false].into_iter().zip(answers) {
                let found = Answer::of(&row.run(dir.path(), body, view));
                if found != want {
                    wrong.push(format!(
                        "{} {body} VIEW {view}: {found:?}, TLC {want:?}",
                        row.name
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// How a search under `-continue` ends
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Complete,
    /// An error TLC's replay meets again
    Repeated,
    /// An error TLC's replay does not meet, as printing the trace built the function
    Quiet,
}

impl End {
    fn of(verdict: &Verdict) -> Self {
        let mut kinds = match verdict {
            Verdict::Passed => return Self::Complete,
            Verdict::NextError {
                keep_call_stack, ..
            } => return Self::replayed(*keep_call_stack),
            Verdict::InitError { .. } => return Self::Repeated,
            Verdict::Continued(failures) => failures.iter().map(|failure| &failure.kind),
            other => panic!("no spec here ends with {other:?}"),
        };
        match kinds.next_back().expect("a failure") {
            ContinueKind::Invariant(_) => Self::Complete,
            ContinueKind::NextError {
                keep_call_stack, ..
            } => Self::replayed(*keep_call_stack),
            ContinueKind::InitError { .. } => Self::Repeated,
            ContinueKind::InitUnrepeated { .. } => Self::Quiet,
            other => panic!("no spec here fails with {other:?}"),
        }
    }

    fn replayed(stack: KeepCallStack) -> Self {
        match stack {
            KeepCallStack::Kept => Self::Repeated,
            KeepCallStack::Unrepeated => Self::Quiet,
            other => panic!("no spec here leaves the stack {other:?}"),
        }
    }
}

/// The whole run as the CLI makes it, with the finalizers that print each violation
fn finalized(spec: &Path, config: &Path, options: &Options) -> Result<FinalReport, Stop> {
    startup(
        spec,
        config,
        RunConfig {
            grant: Recorded::default(),
            limits: Limits::default(),
            options: options.clone(),
        },
        |outcome| match outcome {
            StartupOutcome::Ready(run) => {
                let (searched, exit) = run.search()?;
                searched.finish(exit)
            }
            StartupOutcome::Settled(s) => panic!("startup settled the check: {:?}", s.verdict),
        },
    )
}

#[test]
fn a_printed_violation_builds_the_functions_tlc_reads() {
    let dir = tempfile::tempdir().expect("a spec directory");
    let (spec, config) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Short\nVIEW V\n";
    let options = Options {
        no_deadlock: true,
        continue_search: true,
        ..Options::default()
    };
    let rows: Vec<&str> = (CONTINUED.lines())
        .filter(|line| !line.starts_with('#'))
        .collect();
    assert_eq!(rows.len(), 52);
    let mut wrong = Vec::new();
    for row in rows {
        let fields: Vec<&str> = row.split(" ; ").collect();
        let [name, variable, definitions, init, next, two_paths, failing] = fields[..] else {
            panic!("seven fields: {row}");
        };
        let alias = if definitions.contains("Show ==") {
            "ALIAS Show\n"
        } else {
            ""
        };
        std::fs::write(&config, format!("{cfg}{alias}")).expect("a cfg");
        for (body, want) in [(TWO_PATHS, two_paths), (FAILING, failing)] {
            let definitions = definitions.replace(" && ", "\n");
            let text = format!(
                "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLES {variable}, x\n\
                 {definitions}\nInit == {init}\nNext == {next}\nV == x\n====\n"
            );
            std::fs::write(&spec, text.replace("@B", body)).expect("a spec");
            let (end, want) = want.split_once(' ').expect("an end and counts");
            let want = match end {
                "complete" => (End::Complete, counts(want)),
                "repeated" => (End::Repeated, counts(want)),
                "quiet" => (End::Quiet, counts(want)),
                other => panic!("{name} ends {other}"),
            };
            let report = finalized(&spec, &config, &options)
                .unwrap_or_else(|stop| panic!("{name} {body}: {stop:?}"))
                .report;
            let found = (End::of(&report.verdict), counted(&report));
            if found != want {
                wrong.push(format!("{name} {body}: {found:?}, TLC {want:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A model whose states share the function `f`, whose entry at 0 is `body`
fn sharing(body: &str, next: &str) -> Result<Counts, Stop> {
    let dir = tempfile::tempdir().expect("a spec directory");
    let (spec, config) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
    let text = format!(
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES f, x\n\
         G(k) == LET g[i \\in 0..2] == IF i = 0 THEN {body} ELSE g[i - 1] IN g\n\
         Init == x = 0 /\\ f = G(0)\nNext == {next}\nV == x\n====\n"
    );
    std::fs::write(&spec, text).expect("a spec");
    std::fs::write(&config, "INIT Init\nNEXT Next\nVIEW V\n").expect("a cfg");
    let options = Options {
        no_deadlock: true,
        ..Options::default()
    };
    check(&spec, &config, &options, Limits::default()).map(|report| counted(&report))
}

/// TLC keeps 8192 states to a page of its queue, and builds the functions in a page it writes
/// to disk
#[test]
fn a_function_is_built_once_tlc_writes_a_page_of_its_queue() {
    let fan_out = |width: u64| {
        format!(
            r"(x = 0 /\ x' \in 1..{width} /\ f' = f) \/ (x \in 1..9999 /\ f[1] /\ x' = x + 50000 /\ f' = f)"
        )
    };
    let walked = sharing(r"TRUE \/ TRUE", &fan_out(8192)).expect("one page");
    assert_eq!(walked, counts("24577/16385"));
    let built = sharing(r"TRUE \/ TRUE", &fan_out(8193)).expect("a second page");
    assert_eq!(built, counts("16387/16387"));
}

#[test]
fn an_action_beside_the_write_of_a_page_needs_an_entry_that_steps_alike_either_way() {
    let beside = r"x = 0 /\ ((x' \in 1..8194 /\ f' = f) \/ (f[1] /\ x' = 50000 /\ f' = f))";
    let alike = sharing("TRUE", beside).expect("one step whether TLC built the function or not");
    assert_eq!(alike, counts("8196/8196"));
    let stop = sharing(r"TRUE \/ TRUE", beside).expect_err("TLC's writer races the action");
    assert!(
        matches!(&stop, Stop::Unsupported(why) if why.contains("when its state queue writes")),
        "{stop:?}"
    );
}
