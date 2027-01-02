//! TLC's second pass over `Init` goes past an error raised on a value that pass built, counting
//! every initial state after it, and stops at any other. Each table starts with invariants that
//! work on the value `s` and the key `k`, a model value. A row for each way `Init` can come by
//! `s` then gives TLC's answer under each

use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_interp::{
    InitStep, InitTotals, InvariantErrorAt, Limits, Options, Report, Stop, Verdict, check,
};

/// Applications and updates
const OPERATIONS: &str = include_str!("support/value_sources.txt");

/// Comparisons and membership tests
const COMPARISONS: &str = include_str!("support/value_comparisons.txt");

/// Less common ways to build `s`: instances, recursive and higher-order operators, set
/// operations, updates, Java modules, substituted constants
const ORIGINS: &str = include_str!("support/value_origins.txt");

/// Operations on a name an expression binds to `s`
const BINDINGS: &str = include_str!("support/value_bindings.txt");

/// Membership in a filtered set TLC keeps unlisted, whose predicate fails on `s`
const FILTERS: &str = include_str!("support/value_filters.txt");

/// Single models: `Init`, the invariant, another configuration line or `-`, and TLC's answer.
/// They cover registers, messages TLC fails to print, symmetry images and views
const CASES: &str = include_str!("support/value_cases.txt");

/// As `CASES`, over ordinary mistakes: sets of mixed members, functions applied outside their
/// domains, bounds TLC cannot list, and arguments a Java module refuses
const MISTAKES: &str = include_str!("support/value_mistakes.txt");

/// As `CASES`, comparing and walking sets TLC cannot list, written in place or defined as
/// constants, which TLC builds before the pass
const UNLISTED: &str = include_str!("support/value_unlisted.txt");

/// States TLC sorts, permutes and fingerprints, and prints after an error: what `f` holds, the
/// VIEW or `-`, the configuration line that asks for it or `-`, and TLC's answer
const STATES: &str = include_str!("support/settled_states.txt");

/// As `STATES`, with two variables that fail: each one's name and what it holds, the
/// configuration line or `-`, and TLC's answer. TLC meets the variables in the order of its
/// symbol table, and one error counts the later initial states where the other does not
const ORDERS: &str = include_str!("support/settled_orders.txt");

/// What a `VIEW` evaluates on the values of an initial state, which hold a source where nothing the
/// `VIEW` builds does: the variable `s` of `Init`, the expression, and TLC's answer
const VIEWS: &str = include_str!("support/value_views.txt");

/// What TLC answers, and whether the interpreter does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expected {
    /// `ok`: the invariant holds
    Passes,
    /// `no`: the invariant is false in an initial state
    Violated,
    /// `2/1`: the invariant fails to evaluate, after TLC counts these generated and distinct
    /// states
    Fails(u64, u64),
}

impl Expected {
    fn parse(cell: &str) -> Self {
        match cell {
            "ok" => Self::Passes,
            "no" => Self::Violated,
            _ => {
                let (generated, distinct) = cell.split_once('/').expect("two counts");
                let count = |n: &str| n.parse().expect("a count");
                Self::Fails(count(generated), count(distinct))
            }
        }
    }

    fn of(answer: &Result<Report, Stop>) -> Result<Self, String> {
        let report = answer.as_ref().map_err(|stop| format!("{stop:?}"))?;
        let totals = match &report.verdict {
            Verdict::Passed => return Ok(Self::Passes),
            Verdict::Violated { invariant } if invariant == "Inv" => return Ok(Self::Violated),
            Verdict::InvariantError {
                invariant,
                at: InvariantErrorAt::Initial(totals),
                ..
            } if invariant == "Inv" => totals,
            Verdict::InitError {
                at: InitStep::State(_, totals),
                ..
            } => totals,
            other => return Err(format!("{other:?}")),
        };
        let generated = match *totals {
            InitTotals::SoFar | InitTotals::Unrepeated => report.stats.generated,
            InitTotals::Replayed(generated) => generated,
            InitTotals::Unknown => return Err("an answer without its count".into()),
        };
        Ok(Self::Fails(generated, report.stats.distinct))
    }
}

/// The module `ORIGINS` instantiates
const INSTANCED: &str = r"---- MODULE SrcInst ----
CONSTANT P
S0 == <<0>>
Mk(x) == <<x>>
Get == P
====
";

/// What the tables' models share
const TABLE_DEFINITIONS: &str = r#"
S0 == <<0>>
R0 == [a |-> 0]
M0 == {<<0>>}
Z0 == {0}
F0 == [i \in {1} |-> <<0>>]
ST == <<"a">>
STT == <<<<"a">>>>
SA == {"a"}
MT == {<<"a">>}
Id(x) == x
Mk(x) == <<x>>
At(f, x) == f[x]
CFG == <<0>>
OvrV == <<0>>
Ap(F(_), x) == F(x)
RECURSIVE Rc(_)
Rc(n) == IF n = 0 THEN <<0>> ELSE Rc(n - 1)
RECURSIVE RcC(_)
RcC(n) == IF n = 0 THEN S0 ELSE RcC(n - 1)
I == INSTANCE SrcInst WITH P <- 0
J(q) == INSTANCE SrcInst WITH P <- q
LS == {y \in Seq(Nat) : y[k] = 0}
LA == {y \in Seq(Nat) : y[A] = 0}
In(x, S) == x \in S
"#;

/// What the models of `CASES` share
const CASE_DEFINITIONS: &str = r#"
S0 == <<0>>
OvrV == <<0>>
VK == k
VKS == <<k, s>>
VB == <<k, {1, "a"}>>
VS == <<k, s[k]>>
GF == {y \in Nat : Head(<<>>) = y}
VGS == <<k, s \cup GF>>
VGM == <<k, 1 \in (s \cup GF)>>
VH == <<k, s[Head(<<>>)]>>
VM == <<k, "a" \in s>>
Rd == TLCGet(1)
Rk(i) == TLCGet(i)
P == Permutations({A, B})
Bad == [i \in {1, 2} |-> IF i = 1 THEN 1 ELSE "a"]
ASSUME TLCSet(1, <<0>>) /\ TLCSet(2, S0) /\ TLCSet(3, [i \in {1} |-> <<0>>])
"#;

/// What the models of `VIEWS` share
const VIEW_DEFINITIONS: &str = r#"
S0 == <<0>>
OvrV == <<0>>
GF == {y \in Nat : Head(<<>>) = y}
ASSUME TLCSet(1, <<0>>)
"#;

/// What the models of `MISTAKES` share
const MISTAKE_DEFINITIONS: &str = r#"
S0 == <<0>>
OvrV == <<0>>
CI == {1}
CS == {"a"}
CT == {<<1>>}
CU == {<<"a">>}
CII == {1, 2}
CTT == {<<1>>, <<2>>}
CQ == {1, "a"}
LZ == {y \in Nat : y > 0}
F == [x \in {1} |-> 1]
G == [x \in {1, 3, 5} |-> x]
"#;

/// What the models of `UNLISTED` share
const UNLISTED_DEFINITIONS: &str = r#"
CQ == {1, "a"}
F == [x \in {1} |-> 1]
G == [x \in {1, 3, 5} |-> x]
DD == Nat \ Nat
DU == {1} \cup Nat
DS == SUBSET Nat
DN == UNION {Nat}
DF == [{1} -> Nat]
DC == Nat \cap Nat
DP == Nat \X {1}
DR == [a : Nat]
DM == UNION ({{1}} \cup UNION {{Nat}})
OvrV == <<0>>
Id(x) == x
Eq(x, y) == x = y
"#;

/// What the models of `STATES` share
const STATE_DEFINITIONS: &str = r#"
Perms == Permutations({p1, p2})
T == <<0>>
Bad == {1, "a"}
R[i \in 0..2] == IF i = 0 THEN 1 \div 0 ELSE R[i - 1]
Q[i \in 0..2] == IF i = 0 THEN <<1>> = 3 ELSE Q[i - 1]
U[i \in 0..2] == IF i = 0 THEN T = 3 ELSE U[i - 1]
V[i \in 0..2] == IF i = 0 THEN T[2] ELSE V[i - 1]
W[i \in 0..2] == IF i = 0 THEN <<1>>[2] ELSE W[i - 1]
B[i \in 0..2] == IF i = 0 THEN {1, "a"} ELSE B[i - 1]
N[i \in 0..2] == IF i = 0 THEN p1 ELSE N[i - 1]
"#;

/// What TLC answers on a model of `STATES`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Settled {
    /// `ok 5/4`: every state is kept, these generated and distinct
    Passes(u64, u64),
    /// `2/0`: an initial state raises an error, after these generated and distinct states
    Stops(u64, u64),
    /// As `Stops`, marked `*`: the interpreter raises the error but cannot tell whether TLC
    /// counts the later initial states, and gives no totals
    Uncounted,
    /// As `Stops`, marked `?`: the interpreter cannot tell which of two values TLC asks, whose
    /// errors differ, and refuses
    Undecided,
    /// `255`: TLC cannot print the state that raised one, and gives no counts
    Unprintable,
}

impl Settled {
    fn parse(cell: &str) -> Self {
        let counts = |cell: &str| {
            let (generated, distinct) = cell.split_once('/').expect("two counts");
            let count = |n: &str| n.parse().expect("a count");
            (count(generated), count(distinct))
        };
        if cell == "255" {
            return Self::Unprintable;
        }
        if cell.ends_with('?') {
            return Self::Undecided;
        }
        if cell.ends_with('*') {
            return Self::Uncounted;
        }
        match cell.strip_prefix("ok ") {
            Some(cell) => {
                let (generated, distinct) = counts(cell);
                Self::Passes(generated, distinct)
            }
            None => {
                let (generated, distinct) = counts(cell);
                Self::Stops(generated, distinct)
            }
        }
    }

    fn of(answer: &Result<Report, Stop>) -> Result<Self, String> {
        let report = match answer {
            Ok(report) => report,
            Err(stop) => {
                let reason = match stop {
                    Stop::Startup { stop, .. } => stop,
                    stop => stop,
                };
                return match reason {
                    Stop::Unsupported(why) if why.contains("TLC raises one of two") => {
                        Ok(Self::Undecided)
                    }
                    stop => Err(format!("{stop:?}")),
                };
            }
        };
        let (generated, distinct) = (report.stats.generated, report.stats.distinct);
        match &report.verdict {
            Verdict::Passed => Ok(Self::Passes(generated, distinct)),
            Verdict::InitError { at, .. } => match at {
                InitStep::Unprintable => Ok(Self::Unprintable),
                InitStep::Predicate
                | InitStep::State(_, InitTotals::SoFar | InitTotals::Unrepeated) => {
                    Ok(Self::Stops(generated, distinct))
                }
                InitStep::State(_, InitTotals::Replayed(replayed)) => {
                    Ok(Self::Stops(*replayed, distinct))
                }
                InitStep::State(_, InitTotals::Unknown) => Ok(Self::Uncounted),
                InitStep::Unrepeated | InitStep::Incomplete => Err(format!("{at:?}")),
            },
            other => Err(format!("{other:?}")),
        }
    }
}

struct Model<'a> {
    definitions: &'a str,
    init: &'a str,
    invariant: &'a str,
    /// Another configuration line, empty for none
    setting: &'a str,
}

fn run(dir: &Path, model: &Model<'_>) -> Result<Report, Stop> {
    let &Model {
        definitions,
        init,
        invariant,
        setting,
    } = model;
    let t = if init.starts_with("t ") {
        ""
    } else {
        r"/\ t = 0"
    };
    let spec = format!(
        r#"---- MODULE Source ----
EXTENDS Integers, Sequences, TLC, FiniteSets, Bags
CONSTANTS A, B, OVR
VARIABLES k, s, t
{definitions}
Init == k \in {{A, B}} /\ ({init}) {t}
Next == UNCHANGED <<k, s, t>>
Inv == {invariant}
====
"#
    );
    let cfg = format!(
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n\
         CONSTANTS A = A B = B OVR <- OvrV\n{setting}\n"
    );
    let (tla, cfg_path) = (dir.join("Source.tla"), dir.join("Source.cfg"));
    std::fs::write(&tla, spec).expect("a spec");
    std::fs::write(&cfg_path, cfg).expect("a configuration");
    std::fs::write(dir.join("SrcInst.tla"), INSTANCED).expect("an instanced module");
    check(&tla, &cfg_path, &Options::default(), Limits::default())
}

/// How many of a table's models run side by side
const WORKERS: usize = 4;

/// Runs every case, and fails naming each that differs from TLC's answer
fn check_cases(cases: &[(String, Model<'_>, Expected)], expected_cases: usize) {
    assert_eq!(cases.len(), expected_cases);
    check_each(cases, |dir, (name, model, expected)| {
        let got = Expected::of(&run(dir, model));
        (got != Ok(*expected)).then(|| format!("{name}: TLC {expected:?}, got {got:?}"))
    });
}

/// Runs `differs` on every case, and fails listing what it says
fn check_each<T: Sync>(cases: &[T], differs: impl Fn(&Path, &T) -> Option<String> + Sync) {
    let next = AtomicUsize::new(0);
    let worker = || {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let mut differ = Vec::new();
        while let Some(case) = cases.get(next.fetch_add(1, Ordering::Relaxed)) {
            differ.extend(differs(dir.path(), case));
        }
        differ
    };
    let differ = std::thread::scope(|threads| {
        let workers = [(); WORKERS].map(|()| threads.spawn(worker));
        workers.map(|w| w.join().expect("a worker")).concat()
    });
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

fn check_table(table: &str, expected_cells: usize) {
    let mut lines = table.lines();
    let operations: Vec<(&str, &str)> = lines
        .by_ref()
        .take_while(|l| !l.is_empty())
        .map(|l| l.split_once(" | ").expect("an operation"))
        .collect();
    let mut cells = Vec::new();
    for line in lines {
        let (init, answers) = line.split_once(" | ").expect("a row");
        let answers: Vec<_> = answers.split_whitespace().collect();
        assert_eq!(answers.len(), operations.len(), "{line}");
        for (&(name, invariant), cell) in operations.iter().zip(answers) {
            let model = Model {
                definitions: TABLE_DEFINITIONS,
                init,
                invariant,
                setting: "",
            };
            cells.push((format!("{init} under {name}"), model, Expected::parse(cell)));
        }
    }
    check_cases(&cells, expected_cells);
}

fn check_models(models: &str, definitions: &str, expected_cases: usize) {
    let cases: Vec<_> = (models.lines())
        .map(|line| {
            let fields: Vec<_> = line.split(" | ").collect();
            let [init, invariant, setting, answer] = *fields.as_slice() else {
                panic!("a case: {line}");
            };
            let model = Model {
                definitions,
                init,
                invariant,
                setting: if setting == "-" { "" } else { setting },
            };
            (line.to_owned(), model, Expected::parse(answer))
        })
        .collect();
    check_cases(&cases, expected_cases);
}

/// Runs a model whose variables `names` keep the values `init` gives them
fn run_state(
    dir: &Path,
    names: &str,
    init: &str,
    view: &str,
    setting: &str,
) -> Result<Report, Stop> {
    let spec = format!(
        r#"---- MODULE Settled ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS p1, p2
VARIABLES {names}, x
{STATE_DEFINITIONS}
Init == x \in 0..1 /\ {init}
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED <<{names}>>
Whole == {view}
Part == x
====
"#
    );
    let setting = setting.replace(" VIEW", "\nVIEW");
    let setting = if setting == "-" { "" } else { &setting };
    let cfg = format!(
        "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{setting}\n"
    );
    let (tla, cfg_path) = (dir.join("Settled.tla"), dir.join("Settled.cfg"));
    std::fs::write(&tla, spec).expect("a spec");
    std::fs::write(&cfg_path, cfg).expect("a configuration");
    check(&tla, &cfg_path, &Options::default(), Limits::default())
}

#[test]
fn a_state_settles_as_tlc_settles_it() {
    let cases: Vec<&str> = STATES.lines().collect();
    assert_eq!(cases.len(), 391);
    check_each(&cases, |dir, line| {
        let fields: Vec<_> = line.split(" | ").collect();
        let [init, view, setting, answer] = *fields.as_slice() else {
            panic!("a case: {line}");
        };
        let expected = Settled::parse(answer);
        let view = if view == "-" { "x" } else { view };
        let init = format!("f = {init}");
        let got = Settled::of(&run_state(dir, "f", &init, view, setting));
        (got != Ok(expected)).then(|| format!("{line}: got {got:?}"))
    });
}

#[test]
fn a_view_raises_an_error_through_the_part_the_state_holds() {
    let cases: Vec<&str> = VIEWS.lines().collect();
    assert_eq!(cases.len(), 335);
    check_each(&cases, |dir, line| {
        let fields: Vec<_> = line.split(" | ").collect();
        let [init, shown, answer] = *fields.as_slice() else {
            panic!("a case: {line}");
        };
        let model = Model {
            definitions: &format!("{VIEW_DEFINITIONS}Shown == <<k, {shown}>>\n"),
            init,
            invariant: "TRUE",
            setting: "VIEW Shown",
        };
        let got = Settled::of(&run(dir, &model));
        (got != Ok(Settled::parse(answer))).then(|| format!("{line}: got {got:?}"))
    });
}

#[test]
fn the_first_variable_tlc_settles_raises_its_error() {
    let cases: Vec<&str> = ORDERS.lines().collect();
    assert_eq!(cases.len(), 168);
    check_each(&cases, |dir, line| {
        let fields: Vec<_> = line.split(" | ").collect();
        let [a, v, b, w, setting, answer] = *fields.as_slice() else {
            panic!("a case: {line}");
        };
        let expected = Settled::parse(answer);
        let (names, init) = (format!("{a}, {b}"), format!(r"{a} = {v} /\ {b} = {w}"));
        let view = format!("<<x, {a}, {b}>>");
        let got = Settled::of(&run_state(dir, &names, &init, &view, setting));
        (got != Ok(expected)).then(|| format!("{line}: got {got:?}"))
    });
}

#[test]
fn an_error_counts_later_initial_states_where_the_pass_built_the_value() {
    check_table(OPERATIONS, 833);
}

#[test]
fn a_comparison_raises_through_each_part_the_pass_built() {
    check_table(COMPARISONS, 961);
}

#[test]
fn each_way_to_build_a_value_gives_it_tlcs_source() {
    check_table(ORIGINS, 888);
}

#[test]
fn a_bound_name_holds_its_values_source() {
    check_table(BINDINGS, 275);
}

#[test]
fn a_model_gives_tlcs_answer() {
    check_models(CASES, CASE_DEFINITIONS, 160);
}

#[test]
fn an_operation_raises_where_tlc_raises_it() {
    check_models(MISTAKES, MISTAKE_DEFINITIONS, 293);
}

#[test]
fn a_set_tlc_cannot_list_raises_through_its_own_source() {
    check_models(UNLISTED, UNLISTED_DEFINITIONS, 218);
}

#[test]
fn a_filter_tests_the_element_its_reader_built() {
    check_table(FILTERS, 286);
}
