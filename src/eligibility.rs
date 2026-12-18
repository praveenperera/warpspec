//! Checks a GPU backend cannot run, whatever found why: the machine (no device or toolchain),
//! the flags (a mode the backend lacks, such as `--simulate` on cuda-oxide), the generator (liveness PROPERTIES, what the lowering
//! refused) or the kernel compiler. Each reason is a warpspec-lir `gpu::Blocker`, naming the
//! TLA+ variable, property or flag it concerns, where the spec declares it, and how to make
//! the model GPU-eligible. Under the auto choice the check goes on on the CPU with a note;
//! `--gpu` stops with the blockers' hints and `or rerun with --cpu`. Either way the report's
//! `gpu_ineligible` holds the blockers

use std::path::Path;

use serde::Serialize;
use warpspec_abi::check_order::CheckMode;
use warpspec_lir::gpu::{Blocker, Kind};

use crate::backend::BackendChoice;
use crate::capability::{self, Engine, SpecFeature, StorageMode};
use crate::check::CheckOptions;
use crate::outcome::{Stop, StopKind};
use crate::report::Draft;

/// A GPU backend
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Gpu {
    /// Apple silicon through Metal
    Metal,
    /// NVIDIA GPUs through CUDA
    Cuda,
}

impl Gpu {
    /// The GPU backend this build of warpspec has: Metal on macOS, CUDA elsewhere
    pub fn of_build() -> Self {
        if cfg!(all(feature = "metal", target_os = "macos")) {
            Gpu::Metal
        } else {
            Gpu::Cuda
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Gpu::Metal => "Metal",
            Gpu::Cuda => "CUDA",
        }
    }

    /// The engine the capability table answers for
    pub fn engine(self) -> Engine {
        match self {
            Gpu::Metal => Engine::Metal,
            Gpu::Cuda => Engine::Cuda,
        }
    }
}

/// Why a check did not run on its GPU backend, as the JSON report's `gpu_ineligible` gives it
#[derive(Clone, Debug, Serialize)]
pub struct Ineligible {
    pub backend: Gpu,
    pub outcome: Outcome,
    pub blockers: Vec<Blocker>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    /// The check went on on the CPU
    CpuFallback,
    /// The check stopped
    Refused,
}

/// Records why `gpu` cannot run the check: under the auto choice the check goes on on the CPU
/// with a note saying why; under `--gpu` it stops
pub fn off_gpu(
    opts: &CheckOptions,
    report: &mut Draft,
    gpu: Gpu,
    blockers: Vec<Blocker>,
) -> Result<(), Stop> {
    fall_back(opts, report, gpu, blockers, true)
}

/// [`off_gpu`] for a machine with no GPU for `gpu` at all, as most CPU-only machines are:
/// under the auto choice the report and `--json` keep why, but stderr stays quiet, as the
/// probe finding nothing is no news on every check such a machine runs
pub fn no_gpu(
    opts: &CheckOptions,
    report: &mut Draft,
    gpu: Gpu,
    blocker: Blocker,
) -> Result<(), Stop> {
    fall_back(opts, report, gpu, vec![blocker], false)
}

fn fall_back(
    opts: &CheckOptions,
    report: &mut Draft,
    gpu: Gpu,
    blockers: Vec<Blocker>,
    loud: bool,
) -> Result<(), Stop> {
    if opts.backend == BackendChoice::Gpu {
        return Err(refuse(opts, report, gpu, blockers));
    }
    // a machine whose GPU setup is incomplete sees this on every check, so it says how to
    // skip the probe
    let lead = if blockers.iter().all(|b| b.kind == Kind::Device) {
        "checking on the CPU (--cpu skips this probe)"
    } else {
        "checking on the CPU"
    };
    if loud {
        print(opts, &format!("note: {lead}"), gpu, &blockers);
    }
    report
        .notes
        .push(format!("{lead}: {}", summary(gpu, &blockers)));
    report.gpu_ineligible = Some(Ineligible {
        backend: gpu,
        outcome: Outcome::CpuFallback,
        blockers,
    });
    Ok(())
}

/// The stop under `--gpu` for what keeps `gpu` from the check
pub fn refuse(opts: &CheckOptions, report: &mut Draft, gpu: Gpu, blockers: Vec<Blocker>) -> Stop {
    // the stop names a lone blocker with its place and every hint, so only several blockers,
    // whose places the stop's one line leaves out, are listed first
    if opts.progress && blockers.len() > 1 {
        for line in lines(gpu, &blockers, &[]) {
            crate::progress::diagnostic(line.replace("{lead}", "error: --gpu"));
        }
    }
    let message = format!("--gpu: {}", summary(gpu, &blockers));
    let cpu = cpu_rerun(opts);
    let hint = format!("{}, or {cpu}", hints(&blockers).join("; "));
    let kind = stop_kind(&blockers[0]);
    report.gpu_ineligible = Some(Ineligible {
        backend: gpu,
        outcome: Outcome::Refused,
        blockers,
    });
    let stop = Stop::new(kind, message).with_hint(hint);
    if matches!(kind, StopKind::Generation | StopKind::Usage) {
        stop.classified(warpspec_abi::wire::StopDisposition::Unsupported)
    } else {
        stop
    }
}

/// How to rerun a refused `--gpu` check on the CPU: clap refuses the flags only the GPU
/// takes beside `--cpu`, so the rerun drops those the check was given
fn cpu_rerun(opts: &CheckOptions) -> String {
    let gpu_only: Vec<&str> = [
        (opts.frontier.is_some(), "--frontier"),
        (opts.gpu_device.is_some(), "--gpu-device"),
    ]
    .into_iter()
    .filter_map(|(given, flag)| given.then_some(flag))
    .collect();
    if gpu_only.is_empty() {
        "rerun with --cpu".to_string()
    } else {
        format!(
            "rerun with --cpu in place of --gpu and without {}",
            gpu_only.join(" or ")
        )
    }
}

/// The blockers on stderr, after `lead`, when the check shows progress
fn print(opts: &CheckOptions, lead: &str, gpu: Gpu, blockers: &[Blocker]) {
    if opts.progress {
        for line in lines(gpu, blockers, &hints(blockers)) {
            crate::progress::diagnostic(line.replace("{lead}", lead));
        }
    }
}

/// The Stop a refusal is, by what blocks the GPU
fn stop_kind(b: &Blocker) -> StopKind {
    match b.kind {
        Kind::Device => StopKind::GpuUnavailable,
        Kind::Mode | Kind::Liveness | Kind::PrunedChecks => StopKind::Usage,
        Kind::KernelCompile => StopKind::Build,
        Kind::Capacity => StopKind::Capacity,
        Kind::WideInteger { .. }
        | Kind::UnsupportedConstruct
        | Kind::CpuOnlyBuiltin
        | Kind::InternedHandle => StopKind::Generation,
    }
}

/// One line for the report: a lone blocker with where it is, several by their reasons after
/// the backend's name (the JSON and the stderr list give each one's place)
fn summary(gpu: Gpu, blockers: &[Blocker]) -> String {
    match blockers {
        [b] => short(b),
        bs => format!(
            "the {} backend cannot check this model: {}",
            gpu.name(),
            bs.iter()
                .map(|b| b.reason.as_str())
                .collect::<Vec<_>>()
                .join("; ")
        ),
    }
}

/// The blocker's reason and its place in the spec, by file name: every place is in the spec
/// the check names
pub(crate) fn short(b: &Blocker) -> String {
    match &b.location {
        Some(l) => {
            let file = Path::new(&l.file)
                .file_name()
                .map_or_else(|| l.file.clone(), |f| f.to_string_lossy().into_owned());
            format!("{} ({file}:{}:{})", b.reason, l.line, l.column)
        }
        None => b.reason.clone(),
    }
}

/// The blockers' distinct hints, in order
fn hints(blockers: &[Blocker]) -> Vec<&str> {
    let mut out: Vec<&str> = Vec::new();
    for b in blockers {
        if !out.contains(&b.hint.as_str()) {
            out.push(&b.hint);
        }
    }
    out
}

/// The stderr lines, each after `warpspec: `, with `{lead}` for what happens to the check
fn lines(gpu: Gpu, blockers: &[Blocker], hints: &[&str]) -> Vec<String> {
    let mut out = match blockers {
        [b] => vec![format!("{{lead}}: {}", short(b))],
        bs => std::iter::once(format!(
            "{{lead}}: the {} backend cannot check this model:",
            gpu.name()
        ))
        .chain(bs.iter().map(|b| format!("  - {}", short(b))))
        .collect(),
    };
    out.extend(hints.iter().map(|h| format!("  to check on the GPU: {h}")));
    out
}

/// The blockers the generator wrote with `--gpu-eligibility`
pub fn read(path: &Path) -> Result<Vec<Blocker>, Stop> {
    #[derive(serde::Deserialize)]
    struct File {
        blockers: Vec<Blocker>,
    }
    let bad = |e: String| {
        Stop::new(
            StopKind::Generation,
            format!("the generator's GPU eligibility {}: {e}", path.display()),
        )
    };
    let text = std::fs::read_to_string(path).map_err(|e| bad(e.to_string()))?;
    let file: File = serde_json::from_str(&text).map_err(|e| bad(e.to_string()))?;
    Ok(file.blockers)
}

/// Features present in a lowered model's metadata, for querying the capability table
fn meta_features(opts: &CheckOptions, meta: &warpspec_lir::meta::ModelMeta) -> Vec<SpecFeature> {
    let mut features = Vec::new();
    if meta.view {
        features.push(SpecFeature::View);
    }
    if meta.symmetry {
        features.push(SpecFeature::Symmetry);
        if !meta.invariant_names.is_empty() {
            features.push(SpecFeature::AsymmetricInvariant);
        }
    }
    if !opts.generator.skip_liveness && opts.simulate.is_none() {
        match &meta.liveness {
            Some(warpspec_lir::meta::Liveness::Lowered(live)) => {
                features.push(SpecFeature::Liveness);
                if !live.action.is_empty() {
                    features.push(SpecFeature::ActionProperty);
                }
            }
            Some(warpspec_lir::meta::Liveness::Unsupported(_)) => {
                features.push(SpecFeature::Liveness);
            }
            None => {}
        }
    }
    if !meta.pruned.is_none() {
        features.push(SpecFeature::Constraint);
    }
    if features.is_empty() {
        features.push(SpecFeature::Plain);
    }
    features
}

/// The stop for a GPU mode a VIEW breaks, worded as the CPU runner refuses it, so the CPU is
/// no way out: `--compact` and `--spill` check the invariants of states whose view the
/// compact set already holds, and the generated Init keeps one state per view, so a
/// simulation could not start from every initial state
pub fn view_mode(
    opts: &CheckOptions,
    gpu: Gpu,
    meta: &warpspec_lir::meta::ModelMeta,
) -> Option<Stop> {
    let (mode, storage, hint) = if opts.simulate.is_some() {
        (
            CheckMode::Simulate,
            StorageMode::Exact,
            "drop --simulate, or drop the VIEW to simulate",
        )
    } else if opts.compact.is_some() {
        (
            CheckMode::Bfs,
            StorageMode::Compact,
            "drop --compact and --spill",
        )
    } else {
        return None;
    };
    let features = meta_features(opts, meta);
    if !features.contains(&SpecFeature::View) {
        return None;
    }
    let why = features
        .into_iter()
        .find_map(|f| capability::support(gpu.engine(), mode, storage, f).refused())?;
    Some(
        Stop::new(StopKind::Usage, why)
            .classified(warpspec_abi::wire::StopDisposition::Unsupported)
            .with_hint(hint),
    )
}

#[cfg(test)]
mod tests {
    use warpspec_lir::gpu::{Location, SubjectKind};

    use super::*;

    fn live(name: &str, line: u32) -> Blocker {
        Blocker::new(
            Kind::Liveness,
            format!("PROPERTY {name} needs the liveness pass"),
            "rerun with --skip-liveness",
        )
        .about(SubjectKind::Property, name)
        .at(Some(Location {
            file: "/specs/Spec.tla".into(),
            line,
            column: 1,
        }))
    }

    /// The `--cpu` rerun a refused `--gpu` check suggests parses: it drops each GPU-only flag
    /// the check was given, which clap refuses beside `--cpu`
    #[test]
    fn the_cpu_rerun_drops_the_gpu_only_flags() {
        use clap::Parser;
        let parse = |extra: &[&str]| {
            let args = [&["warpspec", "check", "S.tla"], extra].concat();
            crate::Cli::try_parse_from(args).map(|cli| {
                let crate::Cmd::Check(args) = cli.cmd else {
                    panic!("a check")
                };
                crate::check_options(*args, crate::cpu_backend::CpuBackendChoice::Auto)
            })
        };
        let rerun = |extra: &[&str]| cpu_rerun(&parse(extra).expect("parses"));
        assert_eq!(rerun(&["--gpu"]), "rerun with --cpu");
        assert_eq!(
            rerun(&["--gpu", "--gpu-device", "1"]),
            "rerun with --cpu in place of --gpu and without --gpu-device"
        );
        assert_eq!(
            rerun(&["--gpu", "--frontier", "64", "--gpu-device", "0"]),
            "rerun with --cpu in place of --gpu and without --frontier or --gpu-device"
        );
        // what the hint warns of: clap takes neither beside --cpu
        assert!(parse(&["--cpu", "--gpu-device", "0"]).is_err());
        assert!(parse(&["--cpu", "--frontier", "64"]).is_err());
    }

    #[test]
    fn several_blockers_list_each_and_share_a_hint() {
        let bs = [live("A", 3), live("B", 4)];
        let hs = hints(&bs);
        assert_eq!(hs, ["rerun with --skip-liveness"]);
        assert_eq!(
            lines(Gpu::Metal, &bs, &hs),
            [
                "{lead}: the Metal backend cannot check this model:",
                "  - PROPERTY A needs the liveness pass (Spec.tla:3:1)",
                "  - PROPERTY B needs the liveness pass (Spec.tla:4:1)",
                "  to check on the GPU: rerun with --skip-liveness",
            ]
        );
        assert_eq!(
            summary(Gpu::Metal, &bs),
            "the Metal backend cannot check this model: PROPERTY A needs the liveness pass; \
             PROPERTY B needs the liveness pass"
        );
        assert_eq!(
            summary(Gpu::Cuda, &bs[..1]),
            "PROPERTY A needs the liveness pass (Spec.tla:3:1)"
        );
        assert_eq!(stop_kind(&bs[0]), StopKind::Usage);
    }
}
