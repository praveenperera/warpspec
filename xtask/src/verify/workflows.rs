//! `cargo xtask verify workflows`: structural rules for `.github/workflows/` that actionlint
//! cannot check, such as a job running `cargo` before any step installs a Rust toolchain
//!
//! Each workflow is parsed once into [`Workflow`], whose steps are either a [`StepAction::Uses`]
//! with a parsed [`ActionRef`] or a [`StepAction::Run`] with its shell comments removed, so the
//! rules never look at raw YAML

use std::fmt;
use std::path::Path;

use color_eyre::eyre::{Context, Result, bail, eyre};
use yaml_rust2::{Yaml, YamlLoader};

/// Actions that install a Rust toolchain when a step uses them
const TOOLCHAIN_ACTIONS: &[&str] = &[
    "dtolnay/rust-toolchain",
    "actions-rust-lang/setup-rust-toolchain",
];

/// A parsed workflow file
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Workflow {
    /// The file, as reported in diagnostics (such as `.github/workflows/ci.yml`)
    pub file: String,
    /// Its jobs, in file order
    pub jobs: Vec<Job>,
}

/// One job of a workflow
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Job {
    /// The job's key under `jobs:`
    pub id: String,
    /// What the job runs
    pub body: JobBody,
}

/// What a job runs: its own steps, or another workflow
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JobBody {
    /// A job with `steps:`, in order
    Steps(Vec<Step>),
    /// A job that calls a reusable workflow with a job-level `uses:`
    Calls(ActionRef),
}

/// One step of a job
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// Its 1-based position in the job
    pub number: usize,
    /// Its `name:`, when it has one
    pub name: Option<String>,
    /// What it does
    pub action: StepAction,
}

/// What a step does: GitHub requires exactly one of `uses:` and `run:`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepAction {
    /// A `uses:` step
    Uses(ActionRef),
    /// A `run:` step
    Run(Script),
}

/// The target of a `uses:`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActionRef {
    /// An action or workflow in this repository (`./...`)
    Local(String),
    /// A Docker image (`docker://...`)
    Docker(String),
    /// An action or reusable workflow in another repository, `owner/repo[/path]@git_ref`
    Remote {
        /// `owner/repo[/path]`
        path: String,
        /// What follows `@`
        git_ref: String,
    },
}

impl ActionRef {
    fn parse(text: &str) -> Result<Self> {
        if let Some(local) = text.strip_prefix("./") {
            return Ok(Self::Local(local.to_string()));
        }
        if let Some(image) = text.strip_prefix("docker://") {
            return Ok(Self::Docker(image.to_string()));
        }
        match text.rsplit_once('@') {
            Some((path, git_ref)) if !path.is_empty() && !git_ref.is_empty() => Ok(Self::Remote {
                path: path.to_string(),
                git_ref: git_ref.to_string(),
            }),
            _ => bail!("`uses: {text}` names no ref after `@`"),
        }
    }

    /// Whether this action installs a Rust toolchain
    pub fn installs_toolchain(&self) -> bool {
        matches!(self, Self::Remote { path, .. } if TOOLCHAIN_ACTIONS.contains(&path.as_str()))
    }

    /// Whether a remote ref is a full commit SHA; local and Docker targets have none
    fn pinned(&self) -> bool {
        match self {
            Self::Remote { git_ref, .. } => is_commit_sha(git_ref),
            Self::Local(_) | Self::Docker(_) => true,
        }
    }
}

impl fmt::Display for ActionRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local(p) => write!(f, "./{p}"),
            Self::Docker(i) => write!(f, "docker://{i}"),
            Self::Remote { path, git_ref } => write!(f, "{path}@{git_ref}"),
        }
    }
}

fn is_commit_sha(text: &str) -> bool {
    text.len() == 40 && text.bytes().all(|b| b.is_ascii_hexdigit())
}

/// A `run:` script as shell words, line by line, with comments removed
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    /// The first non-blank line, for naming an unnamed step
    pub first_line: String,
    /// Each line's words outside comments, split at shell separators
    words: Vec<Vec<String>>,
}

impl Script {
    /// Parses the text of a `run:`
    pub fn parse(text: &str) -> Self {
        let first_line = text
            .lines()
            .map(str::trim)
            .find(|l| !l.is_empty())
            .unwrap_or_default()
            .to_string();
        let words = text
            .lines()
            .map(|l| shell_words(strip_comment(l)))
            .collect();
        Self { first_line, words }
    }

    /// Whether any word outside a comment is the `cargo` command, bare or by path
    pub fn runs_cargo(&self) -> bool {
        self.words
            .iter()
            .flatten()
            .any(|w| w.rsplit('/').next() == Some("cargo"))
    }

    /// Whether the script runs `rustup toolchain install` or its alias `rustup install`
    pub fn installs_toolchain(&self) -> bool {
        self.words.iter().any(|line| {
            line.windows(3)
                .any(|w| w[0] == "rustup" && w[1] == "toolchain" && w[2] == "install")
                || line
                    .windows(2)
                    .any(|w| w[0] == "rustup" && w[1] == "install")
        })
    }
}

/// `line` up to a shell comment: a `#` that starts a word outside quotes
fn strip_comment(line: &str) -> &str {
    let mut quote = None;
    let mut prev_blank = true;
    for (i, c) in line.char_indices() {
        match (quote, c) {
            (None, '#') if prev_blank => return &line[..i],
            (None, '\'' | '"') => quote = Some(c),
            (Some(q), c) if c == q => quote = None,
            _ => {}
        }
        prev_blank = c.is_whitespace() || matches!(c, ';' | '&' | '|' | '(');
    }

    line
}

/// Splits at whitespace and shell operators, dropping quotes around a word
fn shell_words(line: &str) -> Vec<String> {
    line.split(|c: char| c.is_whitespace() || matches!(c, ';' | '&' | '|' | '(' | ')' | '`'))
        .map(|w| w.trim_matches(|c| c == '"' || c == '\'' || c == '$'))
        .filter(|w| !w.is_empty())
        .map(str::to_string)
        .collect()
}

impl Step {
    /// How diagnostics name the step: its `name:`, else what it uses or runs
    pub fn label(&self) -> String {
        let what = match (&self.name, &self.action) {
            (Some(n), _) => n.clone(),
            (None, StepAction::Uses(a)) => format!("uses {a}"),
            (None, StepAction::Run(s)) => format!("run {}", s.first_line),
        };
        format!("{what} (step {})", self.number)
    }
}

fn string_field(node: &Yaml, key: &str, at: &str) -> Result<Option<String>> {
    match &node[key] {
        Yaml::BadValue | Yaml::Null => Ok(None),
        Yaml::String(s) => Ok(Some(s.clone())),
        // a name such as `name: 1` loads as a number
        Yaml::Integer(i) => Ok(Some(i.to_string())),
        Yaml::Real(r) => Ok(Some(r.clone())),
        Yaml::Boolean(b) => Ok(Some(b.to_string())),
        other => bail!("{at}: `{key}` is not a string: {other:?}"),
    }
}

fn parse_step(node: &Yaml, number: usize, at: &str) -> Result<Step> {
    let at = format!("{at} step {number}");
    if node.as_hash().is_none() {
        bail!("{at} is not a mapping");
    }
    let name = string_field(node, "name", &at)?;
    let action = match (
        string_field(node, "uses", &at)?,
        string_field(node, "run", &at)?,
    ) {
        (Some(uses), None) => StepAction::Uses(ActionRef::parse(&uses).wrap_err(at.clone())?),
        (None, Some(run)) => StepAction::Run(Script::parse(&run)),
        (Some(_), Some(_)) => bail!("{at} has both `uses:` and `run:`"),
        (None, None) => bail!("{at} has neither `uses:` nor `run:`"),
    };
    Ok(Step {
        number,
        name,
        action,
    })
}

impl Workflow {
    /// Parses a workflow's YAML; `file` names it in diagnostics
    pub fn parse(file: &str, text: &str) -> Result<Self> {
        let docs = YamlLoader::load_from_str(text).wrap_err_with(|| format!("{file}: bad YAML"))?;
        let [doc] = docs.as_slice() else {
            bail!("{file}: expected one YAML document, found {}", docs.len());
        };
        let jobs = doc["jobs"]
            .as_hash()
            .ok_or_else(|| eyre!("{file}: no `jobs:` mapping"))?;
        let jobs = jobs
            .iter()
            .map(|(id, job)| {
                let id = id
                    .as_str()
                    .ok_or_else(|| eyre!("{file}: a job key is not a string: {id:?}"))?
                    .to_string();
                let at = format!("{file}: job `{id}`");
                let body = match (&job["steps"], string_field(job, "uses", &at)?) {
                    (Yaml::Array(steps), None) => JobBody::Steps(
                        steps
                            .iter()
                            .enumerate()
                            .map(|(i, s)| parse_step(s, i + 1, &at))
                            .collect::<Result<_>>()?,
                    ),
                    (Yaml::BadValue, Some(uses)) => {
                        JobBody::Calls(ActionRef::parse(&uses).wrap_err(at.clone())?)
                    }
                    (Yaml::BadValue, None) => bail!("{at} has neither `steps:` nor `uses:`"),
                    (Yaml::Array(_), Some(_)) => bail!("{at} has both `steps:` and `uses:`"),
                    (other, _) => bail!("{at}: `steps` is not a list: {other:?}"),
                };
                Ok(Job { id, body })
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            file: file.to_string(),
            jobs,
        })
    }
}

/// A broken rule, naming the workflow file, job and step
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Violation {
    /// A step runs `cargo` with no earlier step in its job installing a Rust toolchain
    CargoWithoutToolchain {
        /// The workflow file
        file: String,
        /// The job's id
        job: String,
        /// The step that runs cargo
        step: String,
        /// A later step of the job that installs a toolchain, when one does
        installed_later: Option<String>,
    },
    /// A remote action or reusable workflow is not pinned to a full commit SHA
    UnpinnedAction {
        /// The workflow file
        file: String,
        /// The job's id
        job: String,
        /// The step, or `None` for a job-level `uses:`
        step: Option<String>,
        /// The action as written
        action: String,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CargoWithoutToolchain {
                file,
                job,
                step,
                installed_later,
            } => {
                write!(
                    f,
                    "{file}: job `{job}`, step `{step}` runs cargo, but no earlier step in the job \
                     installs a Rust toolchain (uses: dtolnay/rust-toolchain@<sha>, or run: \
                     rustup toolchain install)"
                )?;
                match installed_later {
                    Some(later) => write!(f, "; `{later}` installs one only after it"),
                    None => Ok(()),
                }
            }
            Self::UnpinnedAction {
                file,
                job,
                step,
                action,
            } => {
                let at = match step {
                    Some(s) => format!("step `{s}`"),
                    None => "the job".to_string(),
                };
                write!(
                    f,
                    "{file}: job `{job}`, {at} uses `{action}`, which is not pinned to a \
                     40-character commit SHA"
                )
            }
        }
    }
}

/// Every rule's violations in one workflow, in job and step order
pub fn check(workflow: &Workflow) -> Vec<Violation> {
    let mut out = Vec::new();
    for job in &workflow.jobs {
        let steps = match &job.body {
            JobBody::Steps(steps) => steps,
            JobBody::Calls(action) => {
                if !action.pinned() {
                    out.push(Violation::UnpinnedAction {
                        file: workflow.file.clone(),
                        job: job.id.clone(),
                        step: None,
                        action: action.to_string(),
                    });
                }
                continue;
            }
        };

        let installs = |s: &Step| match &s.action {
            StepAction::Uses(a) => a.installs_toolchain(),
            StepAction::Run(r) => r.installs_toolchain(),
        };
        let mut installed = false;
        for (i, step) in steps.iter().enumerate() {
            match &step.action {
                StepAction::Uses(a) if !a.pinned() => out.push(Violation::UnpinnedAction {
                    file: workflow.file.clone(),
                    job: job.id.clone(),
                    step: Some(step.label()),
                    action: a.to_string(),
                }),
                // a step that installs a toolchain may also run cargo with it
                StepAction::Run(r) if r.runs_cargo() && !installed && !installs(step) => {
                    out.push(Violation::CargoWithoutToolchain {
                        file: workflow.file.clone(),
                        job: job.id.clone(),
                        step: step.label(),
                        installed_later: steps[i + 1..]
                            .iter()
                            .find(|s| installs(s))
                            .map(Step::label),
                    });
                }
                _ => {}
            }
            installed |= installs(step);
        }
    }

    out
}

/// The workflow files under `root/.github/workflows`, sorted
pub fn workflow_files(root: &Path) -> Result<Vec<std::path::PathBuf>> {
    let dir = root.join(".github/workflows");
    let mut files = Vec::new();
    for entry in std::fs::read_dir(&dir).wrap_err_with(|| format!("reading {}", dir.display()))? {
        let path = entry?.path();
        if matches!(
            path.extension().and_then(|e| e.to_str()),
            Some("yml" | "yaml")
        ) {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

/// Parses and checks every workflow under `root`; a file that does not parse is an error
pub fn check_repo(root: &Path) -> Result<Vec<Violation>> {
    let mut out = Vec::new();
    for path in workflow_files(root)? {
        let file = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .into_owned();
        let text = std::fs::read_to_string(&path)
            .wrap_err_with(|| format!("reading {}", path.display()))?;
        out.extend(check(&Workflow::parse(&file, &text)?));
    }

    Ok(out)
}

/// `cargo xtask verify workflows`: prints each violation; true when there are none
pub fn run(root: &Path) -> Result<bool> {
    let files = workflow_files(root)?.len();
    let violations = check_repo(root)?;
    for v in &violations {
        eprintln!("{v}");
    }
    if violations.is_empty() {
        println!("workflows: {files} files, no violations");
    } else {
        eprintln!(
            "workflows: {} violations in {files} files",
            violations.len()
        );
    }
    Ok(violations.is_empty())
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::{Violation, Workflow, check, check_repo};

    const SHA: &str = "b725eda525362e7cf34af9a7243cac1e3f01a7ec";

    fn violations(text: &str) -> Vec<Violation> {
        check(&Workflow::parse("release.yml", text).unwrap())
    }

    #[test]
    fn every_workflow_in_the_checkout_passes() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let violations = check_repo(root).unwrap();
        assert!(violations.is_empty(), "{violations:#?}");
        // the checkout's workflows hold cargo jobs, so an empty parse cannot pass this
        let ci = std::fs::read_to_string(root.join(".github/workflows/ci.yml")).unwrap();
        let parsed = Workflow::parse("ci.yml", &ci).unwrap();
        assert!(parsed.jobs.iter().any(|j| j.id == "lint"), "{parsed:#?}");
        // without its toolchain action, the same file breaks the rule in its lint job
        let stripped = ci.replace("dtolnay/rust-toolchain@", "example/not-a-toolchain@");
        let broken = check(&Workflow::parse("ci.yml", &stripped).unwrap());
        assert!(
            broken.iter().any(|v| matches!(
                v,
                Violation::CargoWithoutToolchain { job, .. } if job == "lint"
            )),
            "{broken:#?}"
        );
    }

    #[test]
    fn cargo_in_a_node_only_job_names_the_job_and_step() {
        let text = r#"
on: push
jobs:
  check-versions:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803
      - uses: actions/setup-node@249970729cb0ef3589644e2896645e5dc5ba9c38
      - name: Check the versions
        run: node npm/scripts/npm.mjs check-versions
      - name: Test the generator
        run: cargo test --locked -p warpspec-gen --lib
"#;
        let v = violations(text);
        assert_eq!(
            v,
            vec![Violation::CargoWithoutToolchain {
                file: "release.yml".into(),
                job: "check-versions".into(),
                step: "Test the generator (step 4)".into(),
                installed_later: None,
            }]
        );
        let msg = v[0].to_string();
        assert!(
            msg.contains("release.yml: job `check-versions`, step `Test the generator (step 4)`"),
            "{msg}"
        );
    }

    #[test]
    fn toolchain_after_cargo_still_fails() {
        let text = format!(
            r#"
jobs:
  test:
    steps:
      - run: |
          set -e
          cargo test --locked
      - name: Install Rust
        uses: dtolnay/rust-toolchain@{SHA}
"#
        );
        assert_eq!(
            violations(&text),
            vec![Violation::CargoWithoutToolchain {
                file: "release.yml".into(),
                job: "test".into(),
                step: "run set -e (step 1)".into(),
                installed_later: Some("Install Rust (step 2)".into()),
            }]
        );
    }

    #[test]
    fn toolchain_before_cargo_passes() {
        let text = format!(
            r#"
jobs:
  test:
    steps:
      - uses: dtolnay/rust-toolchain@{SHA}
      - run: cargo test --locked
  nightly:
    steps:
      - run: rustup toolchain install nightly && cargo +nightly test
  pathed:
    steps:
      - run: rustup install stable
      - run: ~/.cargo/bin/cargo build
"#
        );
        assert_eq!(violations(&text), vec![]);
    }

    #[test]
    fn cargo_only_in_comments_or_paths_is_not_a_cargo_step() {
        let text = r##"
jobs:
  docs:
    steps:
      - name: Build the site
        run: |
          # cargo test runs in the ci workflow, not here
          npm run build # then cargo doc, one day
          ls ~/.cargo/registry "#not a comment" cargo-binstall
          echo "${#ARR}"
"##;
        assert_eq!(violations(text), vec![]);
        // and the same job with cargo outside the comment fails
        let bad = text.replace("echo \"${#ARR}\"", "(cd crates && cargo build)");
        assert_eq!(violations(&bad).len(), 1, "{bad}");
    }

    #[test]
    fn toolchain_actions_and_reusable_workflows_must_pin_a_sha() {
        let text = r#"
jobs:
  test:
    steps:
      - uses: dtolnay/rust-toolchain@stable
      - uses: ./local-action
      - run: cargo test
  audit:
    uses: ./.github/workflows/soundness-audit.yml
  remote:
    uses: org/repo/.github/workflows/x.yml@v1
"#;
        let v = violations(text);
        assert_eq!(v.len(), 2, "{v:#?}");
        assert!(matches!(
            &v[0],
            Violation::UnpinnedAction { job, step: Some(_), action, .. }
                if job == "test" && action == "dtolnay/rust-toolchain@stable"
        ));
        assert!(matches!(
            &v[1],
            Violation::UnpinnedAction { job, step: None, .. } if job == "remote"
        ));
    }

    #[test]
    fn malformed_steps_are_errors() {
        let both = "jobs:\n  a:\n    steps:\n      - run: x\n        uses: a/b@c\n";
        assert!(Workflow::parse("w.yml", both).is_err());
        let neither = "jobs:\n  a:\n    steps:\n      - name: x\n";
        assert!(Workflow::parse("w.yml", neither).is_err());
        let no_jobs = "on: push\n";
        assert!(Workflow::parse("w.yml", no_jobs).is_err());
    }
}
