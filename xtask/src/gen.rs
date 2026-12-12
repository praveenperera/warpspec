//! The generator runs: `cargo xtask gen models` regenerates `model/gen/`, and `cargo xtask
//! gen sweep` tries every corpus model and writes `results/gen/sweep.tsv`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, eyre};
use regex::Regex;
use tempfile::TempDir;

use crate::util::{self, Waited, capture, merged_now, py_splitlines, py_strip, say, strip_ansi};

/// One model `model/gen/` holds: what the generator reads and the flags it gets
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GenModel {
    /// The model's name, which is its file stem and its kernels' prefix
    pub name: &'static str,
    /// Its spec directory under `specs/`
    pub dir: &'static str,
    /// The spec module
    pub spec: &'static str,
    /// The cfg
    pub cfg: &'static str,
    /// Extra generator flags; `--int-bits` widens a leaf whose range has an unbounded side
    /// after a run reported encoding overflow
    pub extra: &'static [&'static str],
    /// When present, stage only the spec, cfg and these imported modules
    isolated_imports: Option<&'static [&'static str]>,
}

impl GenModel {
    fn stage_sources(&self, source: &Path) -> Result<Option<TempDir>> {
        let Some(imports) = self.isolated_imports else {
            return Ok(None);
        };
        let dir = tempfile::tempdir()?;
        for file in [self.spec, self.cfg]
            .into_iter()
            .chain(imports.iter().copied())
        {
            let path = source.join(file);
            fs::copy(&path, dir.path().join(file))
                .wrap_err_with(|| format!("{}: copying {}", self.name, path.display()))?;
        }
        Ok(Some(dir))
    }
}

const fn m(
    name: &'static str,
    dir: &'static str,
    spec: &'static str,
    cfg: &'static str,
    extra: &'static [&'static str],
) -> GenModel {
    GenModel {
        name,
        dir,
        spec,
        cfg,
        extra,
        isolated_imports: None,
    }
}

const WIDE: &[&str] = &["--int-bits", "6"];
const SAFETY: &[&str] = &["--skip-liveness"];

/// Every model in `model/gen/`, in generation order
pub const GEN_MODELS: &[GenModel] = &[
    m(
        "ewd998_n3",
        "ewd998",
        "EWD998.tla",
        "EWD998_N3_safety.cfg",
        &[],
    ),
    m(
        "ewd998_n4",
        "ewd998",
        "EWD998.tla",
        "EWD998_N4_safety.cfg",
        WIDE,
    ),
    m(
        "ewd998big_n2",
        "ewd998",
        "MC_EWD998_big.tla",
        "MC_EWD998_big_N2.cfg",
        &[],
    ),
    m(
        "ewd998big_n4",
        "ewd998",
        "MC_EWD998_big.tla",
        "MC_EWD998_big_N4.cfg",
        WIDE,
    ),
    m(
        "ewd998p5_n4",
        "ewd998",
        "MC_EWD998_big.tla",
        "MC_EWD998_p5_N4.cfg",
        WIDE,
    ),
    m(
        "lm_c6",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MCLamportMutex.cfg",
        &[],
    ),
    m(
        "lm_c7",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MC_c7.cfg",
        &[],
    ),
    m(
        "lm_c8",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MC_c8.cfg",
        &[],
    ),
    m(
        "lm_c9",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MC_c9.cfg",
        &[],
    ),
    m(
        "lm_c10",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MC_c10.cfg",
        &[],
    ),
    m(
        "lm_n4c3",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MC_n4_c3.cfg",
        &[],
    ),
    m(
        "lm_n4c4",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MC_n4_c4.cfg",
        &[],
    ),
    m(
        "lm_n4c5",
        "lamport_mutex",
        "MCLamportMutex.tla",
        "MC_n4_c5.cfg",
        &[],
    ),
    m(
        "pc_r2",
        "paxos_commit",
        "PaxosCommit.tla",
        "PaxosCommit.cfg",
        &[],
    ),
    m(
        "pc_a4",
        "paxos_commit",
        "PaxosCommit.tla",
        "PaxosCommit_a4.cfg",
        &[],
    ),
    m(
        "pc_r3",
        "paxos_commit",
        "PaxosCommit.tla",
        "PaxosCommit_rm3.cfg",
        &[],
    ),
    m("kvs_small", "kvs", "MCKVS.tla", "MCKVSSafetySmall.cfg", &[]),
    m(
        "kvs_medium",
        "kvs",
        "MCKVS.tla",
        "MCKVSSafetyMedium.cfg",
        &[],
    ),
    m("kvs_large", "kvs", "MCKVS.tla", "MCKVSSafetyLarge.cfg", &[]),
    m(
        "kvs_medium_nosym",
        "kvs",
        "MCKVS.tla",
        "MCKVSSafetyMediumNoSym.cfg",
        &[],
    ),
    m(
        "voting",
        "sym/Paxos",
        "MCVoting.tla",
        "MCVoting.cfg",
        SAFETY,
    ),
    m(
        "german_control",
        "sym/GermanProtocol",
        "MCGermanControl.tla",
        "MCGermanControl.cfg",
        SAFETY,
    ),
    m(
        "german_data",
        "sym/GermanProtocol",
        "MCGermanData.tla",
        "MCGermanData.cfg",
        SAFETY,
    ),
    m(
        "german_cmp",
        "sym/GermanProtocol",
        "MCGermanCMPWithMutex.tla",
        "MCGermanCMPWithMutex.cfg",
        SAFETY,
    ),
    // counterexample trace fixtures (host/src/trace.rs tests); the corpus ones need corpus/examples
    m(
        "trace_diehard",
        "../corpus/examples/specifications/DieHard",
        "DieHard.tla",
        "DieHard.cfg",
        &[],
    ),
    m(
        "trace_mcdieharder",
        "../corpus/examples/specifications/DieHard",
        "MCDieHarder.tla",
        "MCDieHarder.cfg",
        &[],
    ),
    m(
        "trace_missionaries",
        "../corpus/examples/specifications/MissionariesAndCannibals",
        "MissionariesAndCannibals.tla",
        "MissionariesAndCannibals.cfg",
        &[],
    ),
    // the pinned Toolbox directory also contains a Java override for Bits
    GenModel {
        name: "trace_hanoi",
        dir: "../corpus/examples/specifications/tower_of_hanoi/Hanoi.toolbox/Model_1",
        spec: "MC.tla",
        cfg: "MC.cfg",
        extra: &[],
        isolated_imports: Some(&["Hanoi.tla", "Bits.tla"]),
    },
    m(
        "trace_deadlock",
        "regress",
        "TraceDeadlock.tla",
        "TraceDeadlock.cfg",
        &[],
    ),
    m(
        "trace_rich",
        "regress",
        "TraceRich.tla",
        "TraceRich.cfg",
        &[],
    ),
    m(
        "trace_values",
        "regress",
        "TraceValues.tla",
        "TraceValues.cfg",
        &[],
    ),
    m(
        "trace_wideseq",
        "regress",
        "TraceWideSeq.tla",
        "TraceWideSeq.cfg",
        &[],
    ),
    m(
        "trace_twoinv",
        "regress",
        "TraceTwoInv.tla",
        "TraceTwoInv.cfg",
        &[],
    ),
    m(
        "continue_all",
        "regress",
        "ContinueAll.tla",
        "ContinueAll.cfg",
        &[],
    ),
    m(
        "trace_overflow",
        "regress",
        "TraceOverflow.tla",
        "TraceOverflow.cfg",
        &[],
    ),
    m(
        "trace_familycut",
        "regress",
        "FamilyCut.tla",
        "FamilyCut.cfg",
        &[],
    ),
    m(
        "trace_widedead",
        "regress",
        "WideThenDead.tla",
        "WideThenDead.cfg",
        &[],
    ),
    m(
        "trace_initinv",
        "regress",
        "WideThenDead.tla",
        "WideThenDeadInit.cfg",
        &[],
    ),
    m(
        "trace_widenext",
        "regress",
        "WideThenDead.tla",
        "WideThenDeadNext.cfg",
        &[],
    ),
    m(
        "trace_deadinv",
        "regress",
        "DeadBeforeInv.tla",
        "DeadBeforeInv.cfg",
        &[],
    ),
    m(
        "trace_samelevel",
        "regress",
        "SameLevel.tla",
        "SameLevel.cfg",
        &[],
    ),
    m(
        "trace_invdepths",
        "regress",
        "TraceInvDepths.tla",
        "TraceInvDepths.cfg",
        &[],
    ),
    // liveness counterexample fixtures (host/src/liveness.rs tests)
    m(
        "live_stayslow",
        "regress",
        "LiveCounter.tla",
        "LiveCounterStaysLow.cfg",
        &[],
    ),
    m(
        "live_weak",
        "regress",
        "LiveStrong.tla",
        "LiveWeak.cfg",
        &[],
    ),
    m("live_idle", "regress", "LiveIdle.tla", "LiveIdle.cfg", &[]),
    m(
        "live_strong",
        "regress",
        "LiveStrong.tla",
        "LiveStrong.cfg",
        &[],
    ),
    m(
        "live_unfair",
        "regress",
        "LiveCounter.tla",
        "LiveCounterUnfair.cfg",
        &[],
    ),
    m(
        "live_eachdone",
        "regress",
        "LiveTerm.tla",
        "LiveTermEachDone.cfg",
        &[],
    ),
    m("live_loop", "regress", "LiveLoop.tla", "LiveLoop.cfg", &[]),
    m(
        "live_anglestutter",
        "regress",
        "LiveReview.tla",
        "LiveReviewAngleStutter.cfg",
        &[],
    ),
    m(
        "live_square_order",
        "regress",
        "LiveSquareOrder.tla",
        "LiveSquareOrder.cfg",
        &[],
    ),
    m(
        "live_source_atom",
        "regress",
        "LiveSourceAtom.tla",
        "LiveSourceAtom.cfg",
        &[],
    ),
    // the coloring pass's fixtures (host/src/fair.rs) besides the ones above, all with GPU
    // kernels in kernels/src/lib.rs; the corpus ones need corpus/examples
    m(
        "live_counter",
        "regress",
        "LiveCounter.tla",
        "LiveCounter.cfg",
        &[],
    ),
    m(
        "live_counter_action",
        "regress",
        "LiveCounter.tla",
        "LiveCounterAction.cfg",
        &[],
    ),
    m(
        "live_counter_init",
        "regress",
        "LiveCounter.tla",
        "LiveCounterInit.cfg",
        &[],
    ),
    m("live_term", "regress", "LiveTerm.tla", "LiveTerm.cfg", &[]),
    m(
        "live_review_enabled",
        "regress",
        "LiveReview.tla",
        "LiveReviewEnabled.cfg",
        &[],
    ),
    m(
        "live_review_mixed",
        "regress",
        "LiveReview.tla",
        "LiveReviewMixed.cfg",
        &[],
    ),
    m(
        "live_strong_only",
        "regress",
        "LiveStrong.tla",
        "LiveStrongOnly.cfg",
        &[],
    ),
    m(
        "live_action_order",
        "regress",
        "LiveActionOrder.tla",
        "LiveActionOrder.cfg",
        &[],
    ),
    m(
        "live_pure_order",
        "regress",
        "LivePureOrder.tla",
        "LivePureOrder.cfg",
        &[],
    ),
    m(
        "live_init_order",
        "regress",
        "LiveInitOrder.tla",
        "LiveInitOrder.cfg",
        &[],
    ),
    m(
        "live_init_replay",
        "regress",
        "LiveInitReplay.tla",
        "LiveInitReplay.cfg",
        &[],
    ),
    m(
        "live_init_prune_div",
        "regress",
        "LiveInitPruneDiv.tla",
        "LiveInitPruneDiv.cfg",
        &[],
    ),
    m(
        "live_safety_order",
        "regress",
        "LiveSafetyOrder.tla",
        "LiveSafetyOrder.cfg",
        &[],
    ),
    m(
        "live_safety_order_dead",
        "regress",
        "LiveSafetyOrder.tla",
        "LiveSafetyOrderDead.cfg",
        &[],
    ),
    m(
        "live_fair_walk",
        "regress",
        "LiveFairWalk.tla",
        "LiveFairWalk.cfg",
        &[],
    ),
    m(
        "live_ewd998_atd",
        "../corpus/examples/specifications/ewd998",
        "AsyncTerminationDetection.tla",
        "AsyncTerminationDetection.cfg",
        &[],
    ),
    m(
        "live_aba_asyn_byz",
        "../corpus/examples/specifications/aba-asyn-byz",
        "aba_asyn_byz.tla",
        "aba_asyn_byz.cfg",
        &[],
    ),
    m(
        "trace_pruned",
        "regress",
        "TracePruned.tla",
        "TracePruned.cfg",
        &[],
    ),
    m(
        "trace_pruned_init",
        "regress",
        "PrunedStart.tla",
        "PrunedStartInv.cfg",
        &[],
    ),
    m(
        "pruned_unshown",
        "regress",
        "PrunedUnshown.tla",
        "PrunedUnshown.cfg",
        &[],
    ),
    m(
        "pruned_kept_trace",
        "regress",
        "PrunedKeptTrace.tla",
        "PrunedKeptTrace.cfg",
        &[],
    ),
    m(
        "trace_constraint_fault",
        "regress",
        "TraceConstraintFault.tla",
        "TraceConstraintFault.cfg",
        &[],
    ),
    m(
        "pruned_seq_prop",
        "regress",
        "PrunedSeqProp.tla",
        "PrunedSeqProp.cfg",
        &[],
    ),
    m(
        "init_prop_error",
        "regress",
        "InitPropError.tla",
        "InitPropError.cfg",
        &[],
    ),
    m(
        "init_prop_error_pruned",
        "regress",
        "InitPropError.tla",
        "InitPropErrorPruned.cfg",
        &[],
    ),
    m(
        "seq_cap_enabled",
        "regress",
        "SeqCapEnabled.tla",
        "SeqCapEnabled.cfg",
        &[],
    ),
    m(
        "pruned_seq_guard_fold",
        "regress",
        "PrunedSeqGuard.tla",
        "PrunedSeqGuardFold.cfg",
        &[],
    ),
    m(
        "pruned_seq_guard_fork",
        "regress",
        "PrunedSeqGuard.tla",
        "PrunedSeqGuardFork.cfg",
        &[],
    ),
    m(
        "pruned_seq_guard_elem",
        "regress",
        "PrunedSeqGuard.tla",
        "PrunedSeqGuardElem.cfg",
        &[],
    ),
    m(
        "spill_all_pruned",
        "regress",
        "SpillAllPruned.tla",
        "SpillAllPruned.cfg",
        &[],
    ),
    m(
        "spill_full_pruned",
        "regress",
        "SpillFullPruned.tla",
        "SpillFullPruned.cfg",
        &[],
    ),
    m(
        "view_init_error",
        "regress",
        "ViewEvalError.tla",
        "ViewEvalErrorInit.cfg",
        &[],
    ),
    m(
        "view_init_inv",
        "regress",
        "ViewEvalError.tla",
        "ViewEvalErrorInitInv.cfg",
        &[],
    ),
    m(
        "sym_sparse",
        "regress",
        "SymSparse.tla",
        "SymSparse.cfg",
        &[],
    ),
    m(
        "sym_wide_seq",
        "regress",
        "SymWideSeq.tla",
        "SymWideSeq.cfg",
        &[],
    ),
    m(
        "sym_wide_split",
        "regress",
        "SymWideSplit.tla",
        "SymWideSplit.cfg",
        &[],
    ),
];

/// Builds `warpspec-gen` from `root/gen` into `target` and returns the binary
pub fn build_generator(root: &Path, target: &Path) -> Result<PathBuf> {
    let mut cmd = util::cargo();
    cmd.args(["build", "-q", "--release"])
        .current_dir(root.join("crates/gen"))
        .env("CARGO_TARGET_DIR", target);
    util::run_checked(&mut cmd)?;
    Ok(target.join("release/warpspec-gen"))
}

/// Where `gen models` writes and what it does with the files
#[derive(Clone, Debug)]
pub struct ModelsOpts {
    /// The generator; built from `gen/` into `target` when absent
    pub gen_bin: Option<PathBuf>,
    /// The generator's cargo target directory (`GEN_TARGET`)
    pub target: PathBuf,
    /// Write into this directory instead of `model/gen`
    pub out: Option<PathBuf>,
    /// Generate into a scratch directory and fail on any file that differs from `model/gen`
    pub check: bool,
}

/// `cargo xtask gen models`: regenerates every `model/gen/*.rs`; a model the generator now
/// refuses fails the run rather than keeping its old file. Returns whether every model
/// generated (and, with `check`, matched)
pub fn models(root: &Path, opts: &ModelsOpts) -> Result<bool> {
    let bin = match &opts.gen_bin {
        Some(b) => util::absolute(b)?,
        None => build_generator(root, &opts.target)?,
    };
    let committed = root.join("model/gen");
    let out = match (&opts.out, opts.check) {
        (Some(o), _) => util::absolute(o)?,
        (None, true) => opts.target.join("gen-models-check"),
        (None, false) => committed.clone(),
    };
    if opts.check && out == committed {
        bail!("--check compares against model/gen, so it can't write there");
    }

    fs::create_dir_all(&out)?;
    let mut failed = false;
    for g in GEN_MODELS {
        let source = root.join("specs").join(g.dir);
        let staged = g.stage_sources(&source)?;
        let mut cmd = Command::new(&bin);
        // the committed models keep the `--inline` ablation, which the kernels' expand_inline
        // and the hand-versus-generated benchmarks run
        cmd.args([g.spec, g.cfg])
            .arg(out.join(format!("{}.rs", g.name)))
            .arg("--inline")
            .args(g.extra)
            .current_dir(staged.as_ref().map_or(source.as_path(), TempDir::path));
        let (status, log) = merged_now(&mut cmd)?;
        // as `log=$(...)` did: trailing newlines go, and an empty log is one empty line
        let log = log.trim_end_matches('\n');
        if !status.success() {
            eprintln!("{}: {log}", g.name);
            failed = true;
        }

        for line in log.split('\n').filter(|l| !l.starts_with("note:")) {
            say(line);
        }
    }

    if opts.check && !failed {
        let mut differ = Vec::new();
        for g in GEN_MODELS {
            let file = format!("{}.rs", g.name);
            let fresh = fs::read(out.join(&file))?;
            if fs::read(committed.join(&file)).ok().as_deref() != Some(fresh.as_slice()) {
                differ.push(file);
            }
        }

        for entry in fs::read_dir(&committed)? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            if name.ends_with(".rs") && !GEN_MODELS.iter().any(|g| format!("{}.rs", g.name) == name)
            {
                differ.push(format!("{name} (in model/gen but not generated)"));
            }
        }

        for d in &differ {
            eprintln!("differs from model/gen: {d}");
        }

        if differ.is_empty() {
            say(&format!("{} models match model/gen", GEN_MODELS.len()));
        }

        failed = !differ.is_empty();
    }

    Ok(!failed)
}

/// How a corpus model fared with the generator
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenOutcome {
    /// It generated; the detail is the generator's first line
    Ok(String),
    /// The generator refused it; the detail is its reason
    Rejected(String),
    /// The generator ran past the limit
    Timeout(u64),
}

impl GenOutcome {
    /// The outcome column
    pub fn label(&self) -> &'static str {
        match self {
            Self::Ok(_) => "ok",
            Self::Rejected(_) => "rejected",
            Self::Timeout(_) => "timeout",
        }
    }

    /// The detail column, before tabs are replaced and it is cut to 300 characters
    pub fn detail(&self) -> String {
        match self {
            Self::Ok(d) | Self::Rejected(d) => d.clone(),
            Self::Timeout(secs) => format!("over {secs} s"),
        }
    }
}

static REASON: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"0: (.*)").expect("static regex"));

/// Parses a generator run's exit and output (stdout then stderr) into its outcome
pub fn gen_outcome(success: bool, output: &str) -> GenOutcome {
    let text = strip_ansi(output);
    let stripped = py_strip(&text);
    if success {
        let first = py_splitlines(stripped).first().copied().unwrap_or("");
        let detail = first.split_once(": ").map_or(first, |(_, rest)| rest);
        return GenOutcome::Ok(detail.to_string());
    }

    match REASON.captures(&text) {
        Some(c) => GenOutcome::Rejected(c[1].to_string()),
        None => GenOutcome::Rejected(util::last_chars(stripped, 200).to_string()),
    }
}

/// One row of `results/gen/sweep.tsv`
#[derive(Clone, Debug)]
pub struct SweepRow {
    /// The cfg path as the manifest writes it
    pub cfg: String,
    /// How the generator fared
    pub outcome: GenOutcome,
    /// TLC's distinct states from the manifest, if recorded
    pub tlc_distinct: Option<String>,
}

impl SweepRow {
    /// The TSV line
    pub fn line(&self) -> String {
        let detail = self.outcome.detail().replace('\t', " ");
        format!(
            "{}\t{}\t{}\t{}",
            self.cfg,
            self.outcome.label(),
            self.tlc_distinct.as_deref().unwrap_or(""),
            util::first_chars(&detail, 300)
        )
    }
}

/// The header of `results/gen/sweep.tsv`
pub const SWEEP_HEADER: &str = "cfg\toutcome\ttlc_distinct\tdetail";

/// `cargo xtask gen sweep`: runs the generator (with `--skip-liveness`, so a model with
/// PROPERTY entries counts as generated for its safety part) on every exhaustive-search
/// model the tlaplus/Examples manifests list, and writes one row per model to `out`
pub fn sweep(root: &Path, gen_bin: &Path, out: &Path, limit: Duration) -> Result<()> {
    let gen_bin = util::absolute(gen_bin)?;
    let ex = root.join("corpus/examples");
    let mut rows = Vec::new();
    for man in util::corpus_manifests(root)? {
        for model in util::load_manifest(&ex, &man)? {
            if !model.exhaustive {
                continue;
            }

            let spec_dir = model
                .spec
                .parent()
                .ok_or_else(|| eyre!("{}: spec path has no directory", model.cfg_path))?;
            let spec_name = model
                .spec
                .file_name()
                .ok_or_else(|| eyre!("{}: spec path has no file name", model.cfg_path))?;
            let mut cmd = Command::new(&gen_bin);
            cmd.arg(spec_name)
                .arg(&model.cfg)
                .arg("/dev/null")
                .arg("--skip-liveness")
                .current_dir(spec_dir);
            let outcome = match capture(&mut cmd, Some(limit))? {
                Waited::Done(c) => gen_outcome(c.status.success(), &c.both()),
                Waited::TimedOut => GenOutcome::Timeout(limit.as_secs()),
            };
            rows.push(SweepRow {
                cfg: model.cfg_path.clone(),
                outcome,
                tlc_distinct: model.distinct_text.clone(),
            });
        }
    }

    let mut lines = vec![SWEEP_HEADER.to_string()];
    lines.extend(rows.iter().map(SweepRow::line));
    util::write_lines(out, &lines)?;
    let ok = rows
        .iter()
        .filter(|r| matches!(r.outcome, GenOutcome::Ok(_)))
        .count();
    say(&format!("{ok}/{} generated; {}", rows.len(), out.display()));
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::GEN_MODELS;

    #[test]
    fn hanoi_stages_only_its_four_sources_and_requires_each_one() {
        let hanoi = GEN_MODELS.iter().find(|g| g.name == "trace_hanoi").unwrap();
        let source = tempfile::tempdir().unwrap();
        let files = ["MC.tla", "MC.cfg", "Hanoi.tla", "Bits.tla"];
        for file in files.into_iter().chain(["Bits.class", "Other.tla"]) {
            fs::write(source.path().join(file), file).unwrap();
        }

        let staged = hanoi.stage_sources(source.path()).unwrap().unwrap();
        assert_eq!(fs::read_dir(staged.path()).unwrap().count(), files.len());
        for file in files {
            assert_eq!(fs::read_to_string(staged.path().join(file)).unwrap(), file);
            let path = source.path().join(file);
            fs::remove_file(&path).unwrap();
            let error = hanoi.stage_sources(source.path()).unwrap_err();
            assert!(error.to_string().contains(file), "{error}");
            fs::write(path, file).unwrap();
        }
        assert!(source.path().join("Bits.class").is_file());
    }
}
