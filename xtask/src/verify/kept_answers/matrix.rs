//! Every way a search can end, beside each pair of what a model and a command line may have
//!
//! Each crossing is a model of its own, written here rather than in files. Its rows are in one file
//! for each outcome. A new [`Outcome`], [`Feature`] or [`Setting`] has no rows, which fails the
//! record's own test until TLC has answered its crossings

use std::collections::BTreeMap;
use std::fs;
use std::io::Write as _;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use regex::Regex;
use serde::{Deserialize, Serialize};
use strum_macros::Display;

use super::answer::{self, BEHAVIOR, Failure};
use super::options::{self, List};
use super::record::{Case, CaseId, DIR, Flags, Row, Search, Tlc};
use crate::verify::expected::{BugSource, TlcBug, documented_bug};

/// The module and configuration of every crossing
const MODEL: &str = "Crossing";

/// An enum that knows its variants
macro_rules! every {
    ($(#[$of_all:meta])* enum $name:ident { $($(#[$of_one:meta])* $one:ident,)+ }) => {
        $(#[$of_all])*
        #[derive(
            Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Display, Serialize, Deserialize,
        )]
        #[serde(rename_all = "kebab-case")]
        #[strum(serialize_all = "kebab-case")]
        pub(super) enum $name { $($(#[$of_one])* $one,)+ }

        impl $name {
            const ALL: &[Self] = &[$(Self::$one),+];
        }
    };
}

every!(
    /// How the search ends, from the third step on. Only an error in `Init` comes earlier
    enum Outcome {
        Pass,
        FalseInvariant,
        Deadlock,
        InitError,
        NextError,
        InvariantError,
        ConstraintError,
        ActionConstraintError,
        ViewError,
        ActionPropertyError,
        TemporalPropertyError,
        FalseAssert,
        FalseActionProperty,
        FalseTemporalProperty,
        /// A set past the size TLC lists
        SetTooLarge,
    }
);

every!(
    /// What a model may have
    enum Feature {
        Symmetry,
        View,
        Constraint,
        ActionConstraint,
        TemporalProperty,
        ActionProperty,
        Fairness,
        Alias,
        Postcondition,
        /// `PrintT` and `TLCSet`
        Effects,
    }
);

every!(
    /// What a command line may ask beside the engine. Each case runs in every [`super::record::Mode`]
    /// already, so a crossing of two searches or storages is an option list
    enum Setting {
        Coverage,
        DumpDot,
        TlcInts,
        Threads,
        Continue,
        Dfid,
        Simulate,
        Compact,
        Spill,
        Checkpoint,
    }
);

impl Setting {
    /// Whether no mode of a case has it
    fn needs_a_list(self) -> bool {
        match self {
            Self::Coverage | Self::DumpDot | Self::TlcInts | Self::Threads => true,
            Self::Continue
            | Self::Dfid
            | Self::Simulate
            | Self::Compact
            | Self::Spill
            | Self::Checkpoint => false,
        }
    }

    fn args(self) -> &'static [&'static str] {
        match self {
            Self::Coverage => &["--coverage"],
            Self::DumpDot => &["--dump-dot", "graph.dot"],
            Self::TlcInts => &["--tlc-ints"],
            Self::Threads => &["--threads", "4"],
            Self::Continue => &["--continue"],
            Self::Dfid => &["--dfid", "8"],
            Self::Simulate => &[
                "--simulate",
                "--num-traces",
                "30",
                "--depth",
                "8",
                "--seed",
                "7",
            ],
            Self::Compact => &["--compact", "65536"],
            Self::Spill => &["--compact", "64", "--spill", "spill", "--spill-ram", "0"],
            Self::Checkpoint => &["--checkpoint", "saved", "--checkpoint-interval", "0"],
        }
    }

    /// The options that ask TLC the same, or none where only the cost differs
    fn tlc_args(self) -> &'static [&'static str] {
        match self {
            Self::Coverage => &["-coverage", "1"],
            Self::DumpDot => &["-dump", "dot", "graph.dot"],
            Self::Continue => &["-continue"],
            Self::Dfid => &["-dfid", "8"],
            Self::Simulate => &["-simulate", "num=30", "-depth", "8", "-seed", "7"],
            Self::TlcInts | Self::Threads | Self::Compact | Self::Spill | Self::Checkpoint => &[],
        }
    }

    /// Whether the command line takes both: one search, and one table
    fn goes_with(self, other: Self) -> bool {
        let is_search = |one| matches!(one, Self::Continue | Self::Dfid | Self::Simulate);
        let is_table = |one| matches!(one, Self::Compact | Self::Spill);
        !(is_search(self) && is_search(other) || is_table(self) && is_table(other))
    }
}

impl Feature {
    /// What a model needs to meet `bug`
    fn of(bug: TlcBug) -> Option<Self> {
        match bug {
            TlcBug::SymmetryLiveness => Some(Self::Symmetry),
            TlcBug::ViewLiveness => Some(Self::View),
            TlcBug::LazyExcept
            | TlcBug::UnicodeFingerprint
            | TlcBug::TemporalDnfLimit
            | TlcBug::SimulationInitialProperty
            | TlcBug::NonPermutationSymmetry => None,
        }
    }
}

impl Outcome {
    /// The number in the tuple this outcome indexes past its end, which TLC's error shows
    fn mark(self) -> usize {
        let at = Self::ALL.iter().position(|one| *one == self);
        10 * (1 + at.expect("ALL has each outcome"))
    }

    /// What TLC's own output says of how a breadth-first search of a crossing ended, and where an
    /// error was raised. None for an end no outcome has
    pub fn of_tlc(exit: i32, stdout: &str) -> Result<Option<Self>> {
        static RAISED: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"of tuple\s+<<(?<mark>\d+), \d+>>").expect("static regex")
        });
        static ERRORS: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"STARTMSG (?<code>\d+):1 ").expect("static regex"));
        let Tlc::Answered(answer) = answer::of_tlc(exit, stdout, Search::Breadth)? else {
            return Ok(None);
        };
        Ok(match answer.failure {
            None => Some(Self::Pass),
            Some(Failure::Deadlock) => Some(Self::Deadlock),
            Some(Failure::Invariant(name)) => (name == "NotThree").then_some(Self::FalseInvariant),
            Some(Failure::Properties(names)) => match names.as_slice() {
                [one] if one == "NoStepToThree" => Some(Self::FalseActionProperty),
                [one] if one == "Returns" => Some(Self::FalseTemporalProperty),
                _ => None,
            },
            Some(Failure::Error { .. }) => match RAISED.captures(stdout) {
                Some(found) => {
                    let mark = found["mark"].parse();
                    (Self::ALL.iter().copied()).find(|one| mark == Ok(one.mark()))
                }
                None if stdout.contains("The first argument of Assert evaluated to FALSE") => {
                    Some(Self::FalseAssert)
                }
                None if stdout.contains("too many elements") => Some(Self::SetTooLarge),
                // TLC shows the behavior and says nothing of an error in a temporal formula
                None => ERRORS
                    .captures_iter(stdout)
                    .all(|found| &found["code"] == BEHAVIOR)
                    .then_some(Self::TemporalPropertyError),
            },
            Some(Failure::Postcondition(_) | Failure::Possible(_)) => None,
        })
    }
}

/// One small model
#[derive(Clone, Debug, PartialEq, Eq)]
struct Crossing {
    outcome: Outcome,
    /// At most two
    features: Vec<Feature>,
}

/// Each set of at most two of `all`, the smaller sets first
fn up_to_two<T: Copy>(all: &[T]) -> Vec<Vec<T>> {
    let pairs = (all.iter().enumerate())
        .flat_map(|(at, &one)| all[at + 1..].iter().map(move |&other| vec![one, other]));
    [vec![]]
        .into_iter()
        .chain(all.iter().map(|&one| vec![one]))
        .chain(pairs)
        .collect()
}

impl Crossing {
    fn all() -> Vec<Self> {
        (Outcome::ALL.iter())
            .flat_map(|&outcome| {
                let models = up_to_two(Feature::ALL).into_iter();
                models.map(move |features| Self { outcome, features })
            })
            // a model has one view, which is then the one that raises the error
            .filter(|one| one.outcome != Outcome::ViewError || !one.has(Feature::View))
            .collect()
    }

    fn has(&self, feature: Feature) -> bool {
        self.features.contains(&feature)
    }

    fn name(&self) -> String {
        let parts = self.features.iter().map(ToString::to_string);
        [format!("cross-{}", self.outcome)]
            .into_iter()
            .chain(parts)
            .collect::<Vec<_>>()
            .join("--")
    }

    fn module(&self) -> String {
        let is = |outcome| self.outcome == outcome;
        let when = |on: bool, text: &str| if on { text.to_owned() } else { String::new() };
        let raised = |by: Outcome, at: &str| {
            let mark = by.mark();
            format!("<<{mark}, {mark}>>[{at}]")
        };
        let raises = |by| format!("(n = 3 => {} > 0)", raised(by, "n"));
        let init = when(
            is(Outcome::InitError),
            &format!(
                r" /\ (n = 1 => {} > 0)",
                raised(Outcome::InitError, "n + 2")
            ),
        );
        let start = if is(Outcome::InitError) {
            r"n \in 0..1"
        } else {
            "n = 0"
        };
        let step = match self.outcome {
            Outcome::Deadlock => " /\\ n # 3".to_owned(),
            Outcome::NextError => format!(" /\\ {}", raises(Outcome::NextError)),
            Outcome::FalseAssert => " /\\ Assert(n < 3, \"three\")".to_owned(),
            Outcome::SetTooLarge => {
                " /\\ (n = 3 => Cardinality({x \\in 1..1000001 : x > 0}) > 0)".to_owned()
            }
            _ => String::new(),
        };
        let effects = when(
            self.has(Feature::Effects),
            r#" /\ (n = 1 => PrintT("one") /\ TLCSet(1, n))"#,
        );
        let fair = when(self.has(Feature::Fairness), r" /\ WF_vars(Next)");
        format!(
            r#"---- MODULE {MODEL} ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS a, b
VARIABLES n, who
vars == <<n, who>>
Init == {start} /\ who \in {{a, b}}{init}
Next ==
    \/ n < 4{step}{effects} /\ n' = n + 1 /\ who' \in {{a, b}}
    \/ n = 2 /\ n' \in {{7, 8}} /\ who' = who
    \/ n \in {{4, 7, 8}} /\ n' = n /\ who' \in {{a, b}}
Spec == Init /\ [][Next]_vars{fair}
Swaps == Permutations({{a, b}})
Rank == n
Near == n # 7
Straight == n' # 8
Shown == [n |-> n, next |-> n + 1]
Done == TLCGet("stats").distinct > 0
Low == n < 9
Keeps == (n = 7) ~> (n = 7)
Rises == [][n' >= n]_vars
NotThree == n # 3
RaisingInvariant == {invariant}
RaisingConstraint == {constraint}
RaisingActionConstraint == {action_constraint}
RaisingRank == IF n = 3 THEN {rank} ELSE n
RaisingOnStep == [][{on_step}]_vars
RaisingInTime == []<>{in_time}
NoStepToThree == [][n' # 3]_vars
Returns == (n = 3) ~> (n = 0)
====
"#,
            invariant = raises(Outcome::InvariantError),
            constraint = raises(Outcome::ConstraintError),
            action_constraint = raises(Outcome::ActionConstraintError),
            rank = raised(Outcome::ViewError, "n"),
            on_step = raises(Outcome::ActionPropertyError),
            in_time = raises(Outcome::TemporalPropertyError),
        )
    }

    fn cfg(&self) -> String {
        let outcome = match self.outcome {
            Outcome::FalseInvariant => "INVARIANT NotThree",
            Outcome::InvariantError => "INVARIANT RaisingInvariant",
            Outcome::ConstraintError => "CONSTRAINT RaisingConstraint",
            Outcome::ActionConstraintError => "ACTION_CONSTRAINT RaisingActionConstraint",
            Outcome::ViewError => "VIEW RaisingRank",
            Outcome::ActionPropertyError => "PROPERTY RaisingOnStep",
            Outcome::TemporalPropertyError => "PROPERTY RaisingInTime",
            Outcome::FalseActionProperty => "PROPERTY NoStepToThree",
            Outcome::FalseTemporalProperty => "PROPERTY Returns",
            Outcome::Pass
            | Outcome::Deadlock
            | Outcome::InitError
            | Outcome::NextError
            | Outcome::FalseAssert
            | Outcome::SetTooLarge => "",
        };
        let features = self.features.iter().map(|feature| match feature {
            Feature::Symmetry => "SYMMETRY Swaps",
            Feature::View => "VIEW Rank",
            Feature::Constraint => "CONSTRAINT Near",
            Feature::ActionConstraint => "ACTION_CONSTRAINT Straight",
            Feature::TemporalProperty => "PROPERTY Keeps",
            Feature::ActionProperty => "PROPERTY Rises",
            Feature::Alias => "ALIAS Shown",
            Feature::Postcondition => "POSTCONDITION Done",
            Feature::Fairness | Feature::Effects => "",
        });
        let lines = [
            "CONSTANTS a = a b = b",
            "SPECIFICATION Spec",
            "INVARIANT Low",
            outcome,
        ];
        let lines = lines
            .into_iter()
            .chain(features)
            .filter(|line| !line.is_empty());
        lines.map(|line| format!("{line}\n")).collect()
    }

    fn files(&self) -> BTreeMap<String, Vec<u8>> {
        [
            (format!("{MODEL}.tla"), self.module().into_bytes()),
            (format!("{MODEL}.cfg"), self.cfg().into_bytes()),
        ]
        .into()
    }

    /// The command lines no mode of its case has: each setting of its own, and for a model without
    /// features each pair of settings
    fn lists(&self) -> Vec<(String, Vec<Setting>)> {
        up_to_two(Setting::ALL)
            .into_iter()
            .filter(|asked| match asked.as_slice() {
                [one] => self.features.len() < 2 && one.needs_a_list(),
                [one, other] => self.features.is_empty() && one.goes_with(*other),
                _ => false,
            })
            .map(|asked| {
                let parts: Vec<_> = asked.iter().map(ToString::to_string).collect();
                (format!("{}---{}", self.name(), parts.join("--")), asked)
            })
            .collect()
    }
}

/// Every crossing as the record has it
pub(super) struct Matrix {
    pub cases: Vec<Case>,
    pub lists: Vec<List>,
    models: BTreeMap<CaseId, Model>,
}

struct Model {
    outcome: Outcome,
    files: BTreeMap<String, Vec<u8>>,
}

static MATRIX: LazyLock<Matrix> = LazyLock::new(|| {
    let mut matrix = Matrix {
        cases: Vec::new(),
        lists: Vec::new(),
        models: BTreeMap::new(),
    };
    let spec = PathBuf::from(format!("{DIR}/matrix/{MODEL}.tla"));
    let id = |name: String| CaseId::try_from(name).expect("made of plain words");
    for one in Crossing::all() {
        let case = id(one.name());
        let mut add = |id: &CaseId| {
            let model = Model {
                outcome: one.outcome,
                files: one.files(),
            };
            let had = matrix.models.insert(id.clone(), model);
            assert!(had.is_none(), "{id} is two crossings");
        };
        add(&case);
        matrix.cases.push(Case {
            id: case.clone(),
            spec: spec.clone(),
            cfg: MODEL.to_owned(),
            flags: Flags::default(),
            for_tlc: None,
        });
        for (name, asked) in one.lists() {
            for engine in ["interp", "jit"] {
                let id = id(format!("{name}--{engine}"));
                add(&id);
                let text =
                    |args: &[&str]| args.iter().map(|&arg| arg.to_owned()).collect::<Vec<_>>();
                let args = [&["--cpu", "--cpu-backend", engine][..]]
                    .into_iter()
                    .chain(asked.iter().map(|one| one.args()))
                    .flat_map(text)
                    .collect();
                let tlc = asked.iter().flat_map(|one| text(one.tlc_args())).collect();
                matrix.lists.push(List::crossing(
                    id,
                    spec.clone(),
                    MODEL.to_owned(),
                    args,
                    tlc,
                ));
            }
        }
    }
    matrix
});

pub(super) fn matrix() -> &'static Matrix {
    &MATRIX
}

impl Matrix {
    /// The files of the crossing `id` names
    pub fn files(&self, id: &CaseId) -> Option<&BTreeMap<String, Vec<u8>>> {
        self.models.get(id).map(|model| &model.files)
    }

    /// How the crossing `id` is to end
    pub fn outcome(&self, id: &CaseId) -> Option<Outcome> {
        self.models.get(id).map(|model| model.outcome)
    }

    /// The failure of the crossing `id`, where a documented bug makes TLC give another answer
    pub fn sound(&self, id: &CaseId) -> Option<&Failure> {
        static RETURNS: LazyLock<Failure> =
            LazyLock::new(|| Failure::Properties(vec!["Returns".to_owned()]));
        documented_bug(BugSource::KeptAnswers, &id.to_string())?;
        (self.outcome(id) == Some(Outcome::FalseTemporalProperty)).then(|| &*RETURNS)
    }

    pub fn has(&self, id: &CaseId) -> bool {
        self.models.contains_key(id)
    }
}

/// The rows of some crossings, in one file for each outcome
#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Rows {
    /// How each model's search ended, as TLC's output says, and where its error was raised
    pub ended: BTreeMap<CaseId, Outcome>,
    pub cases: BTreeMap<CaseId, Row>,
    pub options: BTreeMap<CaseId, options::Row>,
}

impl Rows {
    pub fn load(root: &Path) -> Result<Self> {
        let mut all = Self::default();
        let dir = root.join(DIR).join("matrix");
        if !dir.is_dir() {
            return Ok(all);
        }
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            let text = fs::read_to_string(&path)?;
            let Self {
                ended,
                cases,
                options,
            } = serde_json::from_str(&text)
                .wrap_err_with(|| format!("parsing {}", path.display()))?;
            all.ended.extend(ended);
            all.cases.extend(cases);
            all.options.extend(options);
        }
        Ok(all)
    }

    /// Fails on a row whose model TLC did not end as its name says, except by a documented bug
    /// that the same model without the bug's feature does not meet
    pub fn check(&self) -> Result<()> {
        for (id, row) in &self.cases {
            let (ended, named) = (self.ended.get(id).copied(), MATRIX.outcome(id));
            if let Some(bug) = row.case.tlc_bug(Search::Breadth) {
                let without = Feature::of(bug)
                    .map(|feature| id.to_string().replacen(&format!("--{feature}"), "", 1))
                    .ok_or_else(|| eyre!("{id}: no feature of a model meets TLC's {bug} bug"))?;
                let without = CaseId::try_from(without).map_err(|e| eyre!(e))?;
                ensure!(
                    ended.is_some() && ended != named && self.ended.get(&without) == named.as_ref(),
                    "{id}: TLC ended it as {ended:?}, and {without} does not show that as a bug"
                );
                continue;
            }
            ensure!(
                ended.is_some() && ended == named,
                "{id}: TLC ended it as {ended:?}, so it is in no such cell"
            );
        }
        // the same model without the error passes, so the error is where the name says
        for id in self.cases.keys() {
            if MATRIX.outcome(id) == Some(Outcome::TemporalPropertyError) {
                let (raising, pass) = (Outcome::TemporalPropertyError, Outcome::Pass);
                let without = id
                    .to_string()
                    .replace(&raising.to_string(), &pass.to_string());
                let without = CaseId::try_from(without).map_err(|e| eyre!(e))?;
                ensure!(
                    self.ended.get(&without) == Some(&pass),
                    "{id}: TLC names no place, and {without} does not pass"
                );
            }
        }
        Ok(())
    }

    /// Adds a row and writes its outcome's file, whole or not at all
    pub fn add(&mut self, root: &Path, row: Crossed) -> Result<()> {
        let id = match row {
            Crossed::Case(row, ended) => {
                let id = row.case.id.clone();
                self.ended.insert(id.clone(), ended);
                self.cases.insert(id.clone(), *row);
                id
            }
            Crossed::Options(row) => {
                let id = row.list.id.clone();
                self.options.insert(id.clone(), *row);
                id
            }
        };
        let outcome = MATRIX
            .outcome(&id)
            .ok_or_else(|| eyre!("{id} is no crossing"))?;
        let is_its = |id: &CaseId| MATRIX.outcome(id) == Some(outcome);
        let ended = lines(&self.ended, is_its)?;
        let [cases, options] = [lines(&self.cases, is_its)?, lines(&self.options, is_its)?];
        let text = [("ended", ended), ("cases", cases), ("options", options)]
            .map(|(part, rows)| format!("\"{part}\": {{\n{rows}\n}}"))
            .join(", ");
        let text = format!("{{{text}}}\n");
        let dir = root.join(DIR).join("matrix");
        fs::create_dir_all(&dir)?;
        let mut file = tempfile::NamedTempFile::new_in(&dir)?;
        file.write_all(text.as_bytes())?;
        file.as_file()
            .set_permissions(fs::Permissions::from_mode(0o644))?;
        file.persist(dir.join(format!("{outcome}.json")))?;
        Ok(())
    }
}

/// A row of a crossing
pub(super) enum Crossed {
    /// With the way TLC ended it
    Case(Box<Row>, Outcome),
    Options(Box<options::Row>),
}

fn lines<T: Serialize>(
    rows: &BTreeMap<CaseId, T>,
    wanted: impl Fn(&CaseId) -> bool,
) -> Result<String> {
    let rows = rows.iter().filter(|(id, _)| wanted(id));
    let lines: Result<Vec<_>> = rows
        .map(|(id, row)| Ok(format!("\"{id}\": {}", serde_json::to_string(row)?)))
        .collect();
    Ok(lines?.join(",\n"))
}
