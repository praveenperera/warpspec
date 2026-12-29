//! The suites `cargo xtask verify-conformance --suite` checks, each pinned to an upstream
//! revision and turned into a list of models
//!
//! - `pstack`: the statechart corpus of a local `pstack` checkout
//! - `tlc-test-model`: TLC's own `test-model` directory at [`tlc_suite::TLAPLUS_REV`]
//! - `validation-test-suite`: the TLA+ Foundation's tool qualification suite
//!   (tlaplus/ValidationTestSuite). Its Python generator writes the models; every TLC model
//!   it pairs with Apalache or with a second TLC model is one model here, run with one worker.
//!   The anomalous-condition cases, which starve TLC of memory, disk or file handles, are left
//!   out, as they test the JVM rather than an answer
//! - `community-modules`: the `tests/` of tlaplus/CommunityModules, each `*Tests.tla` module on
//!   its own plus every cfg there, with TLC given the CommunityModules jar released from the
//!   same revision, whose Java overrides the tests exercise
//! - `mch-conformance`: the TLA+ modules in the `conformance/` and `findings/` reports of
//!   tlaplus/model-checker-hardening, each with the cfg printed beside it, else the entry
//!   points FuzzTLA itself checks (`INIT Init`, `NEXT Next`, `INVARIANT Inv`, no deadlock)
//! - `value-module-semantics`: TLC's `ValueSemantics` and `ModuleSemantics` models from
//!   `test-model`
//!
//! Upstream checkouts go under the gitignored `third_party/suites/`, shallow and sparse, and
//! generated or extracted models under `target/conformance-suites/<suite>-<rev>/`, so nothing
//! upstream is vendored into this repository.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;

use clap::ValueEnum;
use color_eyre::eyre::{Context, Result, bail, eyre};
use regex::Regex;
use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::conformance::{SuiteModel, SuiteTarget};
use super::tlc_suite::{self, Model};
use crate::util;

/// One suite `--suite` names
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
pub enum SuiteName {
    Pstack,
    TlcTestModel,
    ValidationTestSuite,
    CommunityModules,
    MchConformance,
    ValueModuleSemantics,
}

impl SuiteName {
    /// The name reports record
    pub fn label(self) -> &'static str {
        match self {
            Self::Pstack => "pstack",
            Self::TlcTestModel => "tlc-test-model",
            Self::ValidationTestSuite => "validation-test-suite",
            Self::CommunityModules => "community-modules",
            Self::MchConformance => "mch-conformance",
            Self::ValueModuleSemantics => "value-module-semantics",
        }
    }
}

/// An upstream git repository checked out at one revision
#[derive(Clone, Copy, Debug)]
pub struct Pin {
    pub upstream: &'static str,
    pub rev: &'static str,
    /// The checkout's directory under the repository root
    pub checkout: &'static str,
    /// Non-cone sparse-checkout patterns, so large files the suite does not use (the
    /// ValidationTestSuite's git-lfs jars) are never fetched
    pub sparse: &'static [&'static str],
}

impl Pin {
    fn short(&self) -> &'static str {
        &self.rev[..12]
    }
}

/// tlaplus/ValidationTestSuite, the TLA+ Foundation's tool qualification suite
pub const VALIDATION_TEST_SUITE: Pin = Pin {
    upstream: "https://github.com/tlaplus/ValidationTestSuite",
    rev: "29f6579509dee8a1c39c0a1df0c2aee91fc74e00",
    checkout: "third_party/suites/ValidationTestSuite",
    sparse: &["/testgen/", "/explanation.yaml", "/requirements.txt"],
};

/// tlaplus/model-checker-hardening (FuzzTLA), whose reports hold reduced TLA+ modules
pub const MODEL_CHECKER_HARDENING: Pin = Pin {
    upstream: "https://github.com/tlaplus/model-checker-hardening",
    rev: "68911d6554b475ea71cc2794d585d4d644588e7c",
    checkout: "third_party/suites/model-checker-hardening",
    sparse: &["/conformance/", "/findings/"],
};

/// tlaplus/CommunityModules at the revision its `202612012002` release was built from, the
/// revision of the modules warpspec bundles
pub const COMMUNITY_MODULES: Pin = Pin {
    upstream: "https://github.com/tlaplus/CommunityModules",
    rev: "debd73dfc00836b85ce6691ca6a1273c4308f68c",
    checkout: "third_party/suites/CommunityModules",
    sparse: &["/tests/", "/modules/"],
};

pub(crate) const COMMUNITY_SHA256: &str =
    "8271a0f6aeba89b4491c597a19ddf9c08e38405455d767af622d887892f4d71d";

/// The CommunityModules jar released from [`COMMUNITY_MODULES`], with its Java overrides
const COMMUNITY_MODULES_JAR: PinnedFile = PinnedFile {
    url: "https://github.com/tlaplus/CommunityModules/releases/download/202612012002/CommunityModules-deps-202612012002.jar",
    file: "third_party/suites/CommunityModules-deps-202612012002.jar",
    sha256: COMMUNITY_SHA256,
};

/// The variables CommunityModules' own test target sets for `IOUtilsTests`
const COMMUNITY_MODULES_ENV: [(&str, &str); 3] = [
    ("SOME_TEST_ENV_VAR", "TLCFTW"),
    ("SOME-TEST-ENV-VAR", "TLCFTW"),
    ("SOME_TEST_ENV_VAR_N23", "23"),
];

/// A downloaded file checked against its digest
struct PinnedFile {
    url: &'static str,
    /// Its path under the repository root
    file: &'static str,
    sha256: &'static str,
}

/// Where generated and extracted models of `pin` go
fn materialized(root: &Path, suite: SuiteName, pin: &Pin) -> PathBuf {
    root.join("target/conformance-suites")
        .join(format!("{}-{}", suite.label(), pin.short()))
}

/// Checks `pin` out into its directory under `root`, shallow and sparse, unless it is there
/// at that revision already; returns the checkout
pub fn checkout(root: &Path, pin: &Pin) -> Result<PathBuf> {
    let dir = root.join(pin.checkout);
    let git = |args: &[&str]| -> Result<String> {
        let out = Command::new("git")
            .args(args)
            .current_dir(&dir)
            // never run git-lfs's smudge filter on a pointer the sparse patterns let through
            .env("GIT_LFS_SKIP_SMUDGE", "1")
            .output()
            .wrap_err("run git")?;
        if !out.status.success() {
            bail!(
                "git {} in {}: {}",
                args.join(" "),
                dir.display(),
                String::from_utf8_lossy(&out.stderr).trim()
            );
        }
        Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    if !dir.join(".git").exists() {
        fs::create_dir_all(&dir)?;
        git(&["init", "--quiet"])?;
        git(&["remote", "add", "origin", pin.upstream])?;
        let mut args = vec!["sparse-checkout", "set", "--no-cone"];
        args.extend(pin.sparse);
        git(&args)?;
    }
    if git(&["rev-parse", "HEAD"]).ok().as_deref() != Some(pin.rev) {
        println!(
            "fetching {} {} into {}",
            pin.upstream,
            pin.short(),
            dir.display()
        );
        git(&["fetch", "--quiet", "--depth", "1", "origin", pin.rev])?;
        git(&["checkout", "--quiet", "--detach", pin.rev])?;
    }
    Ok(dir)
}

/// Downloads `f` under `root` unless it is there with the pinned digest, checking a fresh
/// download's digest before it takes its name. A cached copy with another digest (stale,
/// truncated or swapped) is removed and fetched again
fn download(root: &Path, f: &PinnedFile) -> Result<PathBuf> {
    let target = root.join(f.file);
    if target.is_file() {
        let got = hex(&Sha256::digest(fs::read(&target)?));
        if got == f.sha256 {
            return Ok(target);
        }
        println!(
            "{} has digest {got}, not the pinned {}; downloading it again",
            target.display(),
            f.sha256
        );
        fs::remove_file(&target)?;
    }
    if let Some(parent) = target.parent() {
        fs::create_dir_all(parent)?;
    }
    let partial = target.with_extension("part");
    println!("downloading {}", f.url);
    util::run_checked(
        Command::new("curl")
            .args(["-fsSL", "-o"])
            .arg(&partial)
            .arg(f.url),
    )?;
    let got = hex(&Sha256::digest(fs::read(&partial)?));
    if got != f.sha256 {
        fs::remove_file(&partial)?;
        bail!("{} has digest {got}, not the pinned {}", f.url, f.sha256);
    }
    fs::rename(&partial, &target)?;
    Ok(target)
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

/// Fetches, generates or extracts what `suite` needs and lists its models
pub fn prepare(root: &Path, suite: SuiteName, pstack_dir: Option<&Path>) -> Result<SuiteTarget> {
    match suite {
        SuiteName::Pstack => {
            let dir = super::conformance::resolve_pstack_dir(root, pstack_dir)?;
            SuiteTarget::discover(suite.label(), dir)
        }
        SuiteName::TlcTestModel => SuiteTarget::discover(suite.label(), tlc_suite::fetch(root)?),
        SuiteName::ValueModuleSemantics => {
            let mut target = SuiteTarget::discover(suite.label(), tlc_suite::fetch(root)?)?;
            target.models.retain(|m| is_semantics_model(&m.model.name));
            target.unpaired.clear();
            Ok(target)
        }
        SuiteName::ValidationTestSuite => validation_test_suite(root),
        SuiteName::CommunityModules => community_modules(root),
        SuiteName::MchConformance => mch_conformance(root),
    }
}

/// TLC's value and module semantics models in `test-model`
fn is_semantics_model(name: &str) -> bool {
    matches!(name, "ValueSemanticsAssume" | "ModuleSemanticsAssume")
}

/// A test case in the ValidationTestSuite's `specification/` tree
#[derive(Debug, Deserialize)]
#[serde(tag = "type")]
enum VtsCase {
    /// A TLC model checked against an equivalent Apalache model
    #[serde(rename = "ref-apalache")]
    Apalache { tlc: VtsModel },
    /// A TLC model checked against an equivalent TLC model
    #[serde(rename = "ref-tlc")]
    Tlc {
        tlc: VtsModel,
        #[serde(rename = "ref")]
        reference: VtsModel,
    },
    /// TLC run with too little memory, disk or file handles
    #[serde(rename = "ref-anomalous")]
    Anomalous {},
}

/// One TLC model of a ValidationTestSuite case
#[derive(Clone, Debug, Deserialize)]
struct VtsModel {
    id: String,
    /// Its directory under `specification/`
    path: String,
    main_module: String,
    /// Directories, relative to `path`, TLC gets as `-DTLA-Library`
    search_paths: Vec<String>,
    cmd_options: Vec<String>,
    cfg: VtsCfg,
}

#[derive(Clone, Debug, Deserialize)]
struct VtsCfg {
    file: String,
}

/// The ValidationTestSuite's TLC models, generating them first unless they are there
fn validation_test_suite(root: &Path) -> Result<SuiteTarget> {
    let pin = VALIDATION_TEST_SUITE;
    let src = checkout(root, &pin)?;
    let out = materialized(root, SuiteName::ValidationTestSuite, &pin);
    let spec = out.join("specification");
    let done = out.join(".generated");
    if !done.is_file() {
        if out.exists() {
            fs::remove_dir_all(&out)?;
        }
        fs::create_dir_all(&out)?;
        println!(
            "generating the ValidationTestSuite {} models into {}",
            pin.short(),
            out.display()
        );
        // the generator only runs from its own top-level directory
        let mut cmd = Command::new("python3");
        cmd.current_dir(&src)
            .args(["-m", "testgen", "-o"])
            .arg(&out)
            .args(["-s", "--reduced-workers", "--no-anomalous"]);
        let ran = util::capture_now(&mut cmd)?;
        if !ran.status.success() {
            bail!(
                "the ValidationTestSuite generator failed (it needs PyYAML and jinja2: `pip install -r {}`):\n{}",
                src.join("requirements.txt").display(),
                util::tail_lines(&ran.both(), 20)
            );
        }
        fs::write(&done, pin.rev)?;
    }
    let (models, skipped) = vts_models(&spec)?;
    if skipped > 0 {
        println!("validation-test-suite: left out {skipped} anomalous-condition cases");
    }
    Ok(SuiteTarget {
        name: SuiteName::ValidationTestSuite.label().into(),
        root: spec,
        models,
        unpaired: Vec::new(),
        deps_jar: None,
        library: None,
        env: Vec::new(),
    })
}

/// A case's model path from `specification/`: the case file gives it from the directory its
/// case folder sits in, which is `specification/` itself or a variant folder such as
/// `-workers 2/`
fn vts_path(spec: &Path, meta: &Path, path: &str) -> Result<String> {
    let rel = Path::new(path);
    let case_dir = meta.parent().unwrap_or(spec);
    let base = rel
        .parent()
        .into_iter()
        .flat_map(Path::components)
        .try_fold(case_dir, |dir, _| dir.parent())
        .filter(|base| base.join(rel.parent().unwrap_or(Path::new(""))) == case_dir)
        .ok_or_else(|| eyre!("{} names {path}, outside its own folder", meta.display()))?;
    let full = base.join(rel);
    let from_spec = full.strip_prefix(spec).wrap_err_with(|| {
        format!(
            "{} names {path}, outside {}",
            meta.display(),
            spec.display()
        )
    })?;
    Ok(from_spec
        .components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/"))
}

/// Every one-worker TLC model under the generator's `specification/` directory, by id, and how
/// many anomalous-condition cases were left out
fn vts_models(spec: &Path) -> Result<(Vec<SuiteModel>, usize)> {
    let mut seen = BTreeMap::new();
    let mut anomalous = 0;
    let mut dirs = vec![spec.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
                continue;
            }
            if p.extension().is_none_or(|x| x != "meta") {
                continue;
            }
            let case: VtsCase = serde_json::from_slice(&fs::read(&p)?)
                .wrap_err_with(|| format!("parse {}", p.display()))?;
            let sides = match case {
                VtsCase::Apalache { tlc } => vec![tlc],
                VtsCase::Tlc { tlc, reference } => vec![tlc, reference],
                VtsCase::Anomalous {} => {
                    anomalous += 1;
                    continue;
                }
            };
            for mut side in sides {
                if side.cmd_options != ["-workers", "1"] {
                    continue;
                }
                side.path = vts_path(spec, &p, &side.path)?;
                // one model the suite writes under several paths runs once, under its shortest
                // path whatever order the directories are read in, and `--only` matches each
                let (kept, aliases): &mut (VtsModel, Vec<String>) = seen
                    .entry(side.id.clone())
                    .or_insert_with(|| (side.clone(), Vec::new()));
                let rank = |path: &str| (path.matches('/').count(), path.to_string());
                if rank(&side.path) < rank(&kept.path) {
                    aliases.push(std::mem::replace(kept, side).path);
                } else if side.path != kept.path {
                    aliases.push(side.path);
                }
            }
        }
    }
    let mut models: Vec<SuiteModel> = seen
        .into_values()
        .map(|(side, mut aliases)| {
            aliases.sort();
            let dir = spec.join(&side.path);
            SuiteModel {
                lib: side.search_paths.iter().map(|p| dir.join(p)).collect(),
                model: Model {
                    name: side.path,
                    dir,
                    spec: side.main_module,
                    cfg: side.cfg.file,
                },
                aliases,
            }
        })
        .collect();
    models.sort_by(|a, b| a.model.name.cmp(&b.model.name));
    Ok((models, anomalous))
}

/// Returns the verified CommunityModules jar for TLC campaigns
pub fn community_jar(root: &Path) -> Result<PathBuf> {
    download(root, &COMMUNITY_MODULES_JAR)
}

/// CommunityModules' tests: each cfg in `tests/`, and each `*Tests.tla` module beside
/// `AllTests.tla` on its own
fn community_modules(root: &Path) -> Result<SuiteTarget> {
    let pin = COMMUNITY_MODULES;
    let src = checkout(root, &pin)?;
    let jar = community_jar(root)?;
    let tests = src.join("tests");
    let out = materialized(root, SuiteName::CommunityModules, &pin);
    fs::create_dir_all(&out)?;

    let (discovered, unpaired) = tlc_suite::models(&tests)?;
    let mut models: Vec<SuiteModel> = discovered
        .into_iter()
        .map(|model| SuiteModel {
            model,
            lib: Vec::new(),
            aliases: Vec::new(),
        })
        .collect();

    let all_tests_cfg = fs::read_to_string(tests.join("AllTests.cfg"))?;
    let mut singles = Vec::new();
    for e in fs::read_dir(&tests)? {
        let p = e?.path();
        let Some(stem) = p.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        if p.extension().is_none_or(|x| x != "tla")
            || !stem.ends_with("Tests")
            || stem.starts_with("AllTests")
            || tests.join(format!("{stem}.cfg")).is_file()
        {
            continue;
        }
        singles.push(stem.to_string());
    }
    singles.sort();
    for stem in singles {
        let text = fs::read_to_string(tests.join(format!("{stem}.tla")))?;
        // the one constant AllTests.cfg sets; every other test module declares no constant
        let cfg_text = if text.contains("ModelValueConstant") {
            all_tests_cfg.clone()
        } else {
            String::new()
        };
        let cfg = out.join(format!("{stem}.cfg"));
        write_if_changed(&cfg, &cfg_text)?;
        models.push(SuiteModel {
            model: Model {
                name: stem.clone(),
                dir: tests.clone(),
                spec: stem,
                cfg: cfg.display().to_string(),
            },
            lib: Vec::new(),
            aliases: Vec::new(),
        });
    }
    // CommunityModules' Unix test target checks AllTestsUnix with AllTests.cfg
    if tests.join("AllTestsUnix.tla").is_file() {
        models.push(SuiteModel {
            model: Model {
                name: "AllTestsUnix".into(),
                dir: tests.clone(),
                spec: "AllTestsUnix".into(),
                cfg: "AllTests.cfg".into(),
            },
            lib: Vec::new(),
            aliases: Vec::new(),
        });
    }
    models.sort_by(|a, b| a.model.name.cmp(&b.model.name));
    Ok(SuiteTarget {
        name: SuiteName::CommunityModules.label().into(),
        root: tests,
        models,
        unpaired,
        deps_jar: Some(jar),
        library: Some(src.join("modules")),
        env: COMMUNITY_MODULES_ENV
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect(),
    })
}

fn write_if_changed(path: &Path, text: &str) -> Result<()> {
    if fs::read_to_string(path).ok().as_deref() != Some(text) {
        fs::write(path, text).wrap_err_with(|| format!("write {}", path.display()))?;
    }
    Ok(())
}

/// The modules in model-checker-hardening's reports, extracted into one directory per model
fn mch_conformance(root: &Path) -> Result<SuiteTarget> {
    let pin = MODEL_CHECKER_HARDENING;
    let src = checkout(root, &pin)?;
    let out = materialized(root, SuiteName::MchConformance, &pin);
    if out.exists() {
        fs::remove_dir_all(&out)?;
    }
    fs::create_dir_all(&out)?;

    let mut docs = Vec::new();
    let mut dirs = vec![src.join("conformance"), src.join("findings")];
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "md") {
                docs.push(p);
            }
        }
    }
    docs.sort();

    let mut models = Vec::new();
    let mut unpaired = Vec::new();
    for doc in docs {
        let rel = doc
            .strip_prefix(&src)
            .unwrap_or(&doc)
            .with_extension("")
            .to_string_lossy()
            .into_owned();
        let text = fs::read_to_string(&doc)?;
        let extracted = extract_models(&text);
        unpaired.extend(extracted.unpaired.iter().map(|u| format!("{rel}/{u}")));
        for m in extracted.models {
            let name = format!("{rel}/{}", m.label);
            let dir = out.join(&name);
            fs::create_dir_all(&dir)?;
            for (module, body) in &m.modules {
                fs::write(dir.join(format!("{module}.tla")), body)?;
            }
            fs::write(dir.join(format!("{}.cfg", m.cfg_stem)), &m.cfg)?;
            models.push(SuiteModel {
                model: Model {
                    name,
                    dir,
                    spec: m.main.clone(),
                    cfg: format!("{}.cfg", m.cfg_stem),
                },
                lib: Vec::new(),
                aliases: Vec::new(),
            });
        }
    }
    models.sort_by(|a, b| a.model.name.cmp(&b.model.name));
    Ok(SuiteTarget {
        name: SuiteName::MchConformance.label().into(),
        root: out,
        models,
        unpaired,
        deps_jar: None,
        library: None,
        env: Vec::new(),
    })
}

/// The models one Markdown report holds
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Extracted {
    pub models: Vec<ExtractedModel>,
    /// The modules no cfg was printed for and that have no entry points to check
    pub unpaired: Vec<String>,
}

/// One model taken from a Markdown report
#[derive(Debug, PartialEq, Eq)]
pub struct ExtractedModel {
    /// Unique within the report: the block's position, the module and any cfg name
    pub label: String,
    /// The module checked
    pub main: String,
    /// Every module written beside it: the checked one, then the report's other modules it
    /// may extend or instantiate
    pub modules: BTreeMap<String, String>,
    pub cfg_stem: String,
    pub cfg: String,
}

/// One fenced block of a Markdown report
#[derive(Debug)]
struct Fence {
    lang: String,
    /// The last non-empty line before the fence, such as ``"`Foo.cfg`:"``
    caption: String,
    body: String,
}

static MODULE_HEADER: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^\s*-{4,}\s*MODULE\s+([A-Za-z0-9_]+)\s*-{4,}").expect("valid regex")
});
static CFG_CAPTION: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"`([A-Za-z0-9_]+)\.cfg`\s*:\s*$").expect("valid regex"));
static DECLARES_CONSTANT: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^\s*CONSTANTS?\b").expect("valid regex"));
static DECLARES_VARIABLE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^\s*VARIABLES?\b").expect("valid regex"));

fn fences(text: &str) -> Vec<Fence> {
    let mut out = Vec::new();
    let mut caption = String::new();
    let mut open: Option<(String, String, Vec<&str>)> = None;
    for line in text.lines() {
        let trimmed = line.trim_start();
        match &mut open {
            Some((lang, cap, body)) => {
                if trimmed.starts_with("```") {
                    out.push(Fence {
                        lang: std::mem::take(lang),
                        caption: std::mem::take(cap),
                        body: body.join("\n") + "\n",
                    });
                    open = None;
                    caption.clear();
                } else {
                    body.push(line);
                }
            }
            None => {
                if let Some(lang) = trimmed.strip_prefix("```") {
                    open = Some((lang.trim().to_string(), caption.clone(), Vec::new()));
                } else if !trimmed.is_empty() {
                    caption = trimmed.to_string();
                }
            }
        }
    }
    out
}

/// Defines operator `name` at the start of a line
fn defines(text: &str, name: &str) -> bool {
    Regex::new(&format!(
        r"(?m)^\s*{}\s*(\([^)]*\))?\s*==",
        regex::escape(name)
    ))
    .expect("valid regex")
    .is_match(text)
}

/// The cfg FuzzTLA checks a module of its own shape with, if it has those entry points
fn synthesized_cfg(module: &str) -> Option<String> {
    if DECLARES_CONSTANT.is_match(module) {
        return None;
    }
    let inv = if defines(module, "Inv") {
        "INVARIANT Inv\n"
    } else {
        ""
    };
    if defines(module, "Init") && defines(module, "Next") {
        return Some(format!("INIT Init\nNEXT Next\n{inv}CHECK_DEADLOCK FALSE\n"));
    }
    if defines(module, "Spec") {
        return Some(format!("SPECIFICATION Spec\n{inv}CHECK_DEADLOCK FALSE\n"));
    }
    // a constant module: TLC evaluates its ASSUMEs and stops
    (!DECLARES_VARIABLE.is_match(module)).then(String::new)
}

/// The models a Markdown report holds: each printed cfg with the module it names, and each
/// other module FuzzTLA's own entry points can check
pub fn extract_models(text: &str) -> Extracted {
    let fences = fences(text);
    // (fence index, module name, text)
    let modules: Vec<(usize, String, String)> = fences
        .iter()
        .enumerate()
        .filter(|(_, f)| f.lang == "tla")
        .filter_map(|(i, f)| {
            MODULE_HEADER
                .captures(&f.body)
                .map(|c| (i, c[1].to_string(), f.body.clone()))
        })
        .collect();
    let names: BTreeSet<&str> = modules.iter().map(|(_, n, _)| n.as_str()).collect();

    // the latest occurrence of each module before fence `at`, else its first
    let context = |at: usize| -> BTreeMap<String, String> {
        let mut by_name: BTreeMap<String, String> = BTreeMap::new();
        for (i, name, body) in &modules {
            if *i < at || !by_name.contains_key(name) {
                by_name.insert(name.clone(), body.clone());
            }
        }
        by_name
    };

    let mut out = Extracted::default();
    let mut used = BTreeSet::new();
    for (ci, f) in fences.iter().enumerate() {
        if f.lang == "tla" || f.lang == "sh" {
            continue;
        }
        let Some(cap) = CFG_CAPTION.captures(&f.caption) else {
            continue;
        };
        let stem = cap[1].to_string();
        // the module the cfg names, else the longest module name it starts with
        let Some(main) = names
            .iter()
            .filter(|n| stem.starts_with(**n))
            .max_by_key(|n| n.len())
            .map(|n| n.to_string())
        else {
            out.unpaired.push(format!("{stem}.cfg"));
            continue;
        };
        let owner = modules
            .iter()
            .filter(|(i, n, _)| *n == main && *i < ci)
            .map(|(i, _, _)| *i)
            .next_back()
            .or_else(|| {
                modules
                    .iter()
                    .find(|(_, n, _)| *n == main)
                    .map(|(i, _, _)| *i)
            });
        if let Some(owner) = owner {
            used.insert(owner);
        }
        let mut mods = context(owner.map_or(ci, |o| o + 1));
        if let Some(owner) = owner
            && let Some((_, _, body)) = modules.iter().find(|(i, _, _)| *i == owner)
        {
            mods.insert(main.clone(), body.clone());
        }
        out.models.push(ExtractedModel {
            label: format!("{ci:02}-{main}-{stem}"),
            main,
            modules: mods,
            cfg_stem: stem,
            cfg: f.body.clone(),
        });
    }
    for (i, name, body) in &modules {
        if used.contains(i) {
            continue;
        }
        let Some(cfg) = synthesized_cfg(body) else {
            out.unpaired.push(format!("{i:02}-{name}"));
            continue;
        };
        let mut mods = context(i + 1);
        mods.insert(name.clone(), body.clone());
        out.models.push(ExtractedModel {
            label: format!("{i:02}-{name}"),
            main: name.clone(),
            modules: mods,
            cfg_stem: name.clone(),
            cfg,
        });
    }
    out.models.sort_by(|a, b| a.label.cmp(&b.label));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cached_file_is_kept_only_with_the_pinned_digest() {
        let root = std::env::temp_dir().join(format!("xtask-download-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        let good = b"the pinned bytes";
        let source = root.join("source.bin");
        fs::write(&source, good).unwrap();
        let leak = |s: String| -> &'static str { Box::leak(s.into_boxed_str()) };
        let pinned = |url: String| PinnedFile {
            url: leak(url),
            file: "cache/file.bin",
            sha256: leak(hex(&Sha256::digest(good))),
        };
        let cached = root.join("cache/file.bin");
        fs::create_dir_all(cached.parent().unwrap()).unwrap();

        // the pinned copy is returned as it is, without fetching the unreachable URL
        fs::write(&cached, good).unwrap();
        let unreachable = pinned(format!("file://{}", root.join("missing").display()));
        assert_eq!(download(&root, &unreachable).unwrap(), cached);
        assert_eq!(fs::read(&cached).unwrap(), good);

        // a swapped copy is replaced by a fresh, checked download
        fs::write(&cached, b"tampered").unwrap();
        let reachable = pinned(format!("file://{}", source.display()));
        assert_eq!(download(&root, &reachable).unwrap(), cached);
        assert_eq!(fs::read(&cached).unwrap(), good);

        // a swapped copy whose source also fails the digest is refused, not returned
        fs::write(&cached, b"tampered").unwrap();
        fs::write(&source, b"also wrong").unwrap();
        assert!(download(&root, &reachable).is_err());
        assert!(!cached.exists());
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn a_case_names_its_models_from_its_own_folder() {
        // a `-workers 2` case's one-worker reference is its own copy, not the top-level
        // case's model of the same path
        let spec = Path::new("/s/specification");
        let at = |meta: &str, path: &str| vts_path(spec, &spec.join(meta), path);
        assert_eq!(
            at(
                "-workers 2/symmetry-symm1-dl/t.meta",
                "symmetry-symm1-dl/ref"
            )
            .unwrap(),
            "-workers 2/symmetry-symm1-dl/ref"
        );
        assert_eq!(
            at("symmetry-symm1-dl/t.meta", "symmetry-symm1-dl/ref").unwrap(),
            "symmetry-symm1-dl/ref"
        );
        assert_eq!(
            at("And/AndMultiLine/dl/t.meta", "And/AndMultiLine/dl/ref").unwrap(),
            "And/AndMultiLine/dl/ref"
        );
        assert!(at("other/t.meta", "symmetry-symm1-dl/ref").is_err());
    }

    const REPORT: &str = r#"# A finding

`FoldedIf.tla`:

```tla
---- MODULE FoldedIf ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
Prop == (IF 1 = x % x THEN <>FALSE ELSE FALSE) ~> FALSE
====
```

`FoldedIf.cfg`:

```text
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
```

TLC exits 255:

```text
Error: The second argument of % should be a positive number
```

## Representative MWE

```tla
---- MODULE DivisionByZero ----
EXTENDS Integers
VARIABLE
\* @type: Int;
result
Init == result = 1 \div 0
Next == UNCHANGED result
Inv == TRUE
====
```

```tla
---- MODULE WithConstant ----
CONSTANT N
VARIABLE x
Init == x = N
Next == UNCHANGED x
====
```

```tla
---- MODULE Pure ----
EXTENDS Naturals
ASSUME 1 + 1 = 2
====
```
"#;

    #[test]
    fn extracts_printed_cfgs_and_fuzztla_entry_points() {
        let got = extract_models(REPORT);
        let summary: Vec<(&str, &str, &str, &str)> = got
            .models
            .iter()
            .map(|m| {
                (
                    m.label.as_str(),
                    m.main.as_str(),
                    m.cfg_stem.as_str(),
                    m.cfg.as_str(),
                )
            })
            .collect();
        assert_eq!(
            summary,
            vec![
                (
                    "01-FoldedIf-FoldedIf",
                    "FoldedIf",
                    "FoldedIf",
                    "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n"
                ),
                (
                    "03-DivisionByZero",
                    "DivisionByZero",
                    "DivisionByZero",
                    "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
                ),
                ("05-Pure", "Pure", "Pure", ""),
            ]
        );
        assert_eq!(got.unpaired, vec!["04-WithConstant".to_string()]);
        // every model carries the report's other modules, for EXTENDS and INSTANCE
        assert_eq!(
            got.models[0].modules.keys().collect::<Vec<_>>(),
            vec!["DivisionByZero", "FoldedIf", "Pure", "WithConstant"]
        );
        assert!(got.models[0].modules["FoldedIf"].contains("x % x"));
    }

    #[test]
    fn a_cfg_pairs_with_the_latest_module_of_its_name() {
        let text = "```tla\n---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = 1\n====\n```\n\n`M.cfg`:\n\n```\nINIT Init\nNEXT Next\n```\n\n```tla\n---- MODULE M ----\nVARIABLE x\nInit == x = 5\nNext == x' = 6\n====\n```\n\n`MB.cfg`:\n\n```text\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n```\n";
        let got = extract_models(text);
        assert_eq!(got.models.len(), 2, "{got:?}");
        assert!(got.models[0].modules["M"].contains("x = 0"));
        assert_eq!(got.models[0].cfg_stem, "M");
        assert!(got.models[1].modules["M"].contains("x = 5"));
        assert_eq!(got.models[1].cfg_stem, "MB");
        assert!(got.unpaired.is_empty());
    }

    #[test]
    fn vts_lists_one_worker_tlc_models_once_and_skips_anomalous_cases() {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path();
        let side = |id: &str, path: &str, workers: &str, search: &[&str]| {
            serde_json::json!({
                "main_module": "TLC_M0",
                "search_paths": search,
                "cmd_options": ["-workers", workers],
                "modules": [],
                "cfg": {"digest": "d", "file": "TLC_M0.cfg"},
                "id": id,
                "path": path,
            })
        };
        let write = |rel: &str, v: serde_json::Value| {
            let p = spec.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, v.to_string()).unwrap();
        };
        write(
            "And/Or/dl/testcase-1.meta",
            serde_json::json!({"type": "ref-apalache", "desc": {}, "tlc": side("a", "And/Or/dl/tlc", "1", &["x3"]), "ref": {}, "id": "1", "path": "And/Or/dl"}),
        );
        write(
            "And/Cmt/dl/testcase-2.meta",
            serde_json::json!({"type": "ref-tlc", "desc": {}, "tlc": side("b", "And/Cmt/dl/tlc", "1", &[]), "ref": side("c", "And/Cmt/dl/ref", "1", &[]), "id": "2", "path": "And/Cmt/dl"}),
        );
        // a `-workers 2` case names its paths from its own `-workers 2/` folder, and its
        // one-worker reference, the same model as `a`, is listed once, under the shorter path
        write(
            "-workers 2/And/Or/dl/testcase-3.meta",
            serde_json::json!({"type": "ref-tlc", "desc": {}, "tlc": side("d", "And/Or/dl/tlc", "2", &[]), "ref": side("a", "And/Or/dl/ref", "1", &["x3"]), "id": "3", "path": "And/Or/dl"}),
        );
        write(
            "anomalous-conditions/OutOfMemory/testcase-5.meta",
            serde_json::json!({"type": "ref-anomalous", "desc": {}, "tlc": side("e", "anomalous-conditions/OutOfMemory/tlc", "2", &[]), "id": "5", "path": "y"}),
        );
        let (models, anomalous) = vts_models(spec).unwrap();
        let names: Vec<&str> = models.iter().map(|m| m.model.name.as_str()).collect();
        assert_eq!(
            names,
            vec!["And/Cmt/dl/ref", "And/Cmt/dl/tlc", "And/Or/dl/tlc"]
        );
        assert_eq!(anomalous, 1);
        assert_eq!(models[2].lib, vec![spec.join("And/Or/dl/tlc/x3")]);
        assert_eq!(models[2].model.spec, "TLC_M0");
        assert_eq!(models[2].model.cfg, "TLC_M0.cfg");
        assert_eq!(models[2].aliases, vec!["-workers 2/And/Or/dl/ref"]);
    }
}
