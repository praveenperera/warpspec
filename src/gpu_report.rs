//! `warpspec check --gpu-report`: whether this build's GPU backend can check a spec, and if
//! not, every reason why, without checking it. Two separate facts make the report: what the
//! spec and the check's flags allow (the generator's GPU eligibility, as a check reads it) and
//! whether this machine has a GPU the backend can use. A spec can be GPU-eligible on a
//! machine with no GPU, so a report on a CI runner says what a GPU machine would do with it

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};
use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};

use crate::backend::{Backend, BackendChoice, GpuSetup, NoGpu};
use crate::cache::{Cache, CacheUse};
use crate::check::{self, CheckOptions, Inputs, Threads, ViewOrder};
use crate::download::Consent;
use crate::eligibility::{self, Gpu};
use crate::generator::{self, EffectMode, Lowering};
use crate::outcome::{Stop, StopKind, Verdict};
use crate::report::{Draft, Mode, Report};

/// What `--gpu-report` found for one spec and cfg on this machine
#[derive(Clone, Debug)]
pub struct GpuReport {
    /// The GPU backend this build has
    pub backend: Gpu,
    /// The spec, absolute
    pub spec: PathBuf,
    /// The cfg the check reads, absolute
    pub cfg: PathBuf,
    /// Whether the spec, under the check's flags, can run on `backend`
    pub eligibility: Eligibility,
    /// Whether this machine has a GPU `backend` can use
    pub device: Device,
}

/// Whether a spec can run on a GPU backend
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Eligibility {
    /// Nothing in the spec or the flags keeps it off the GPU
    Eligible,
    /// What keeps it off, at least one
    Blocked(Blocked),
}

/// The blockers of a spec the GPU cannot check, never empty
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Blocked(Vec<Blocker>);

impl Blocked {
    /// The blockers, in the order the check meets them
    pub fn blockers(&self) -> &[Blocker] {
        &self.0
    }
}

impl Eligibility {
    /// Eligible when nothing blocks the GPU, else blocked by `blockers`
    pub fn of(blockers: Vec<Blocker>) -> Self {
        if blockers.is_empty() {
            Self::Eligible
        } else {
            Self::Blocked(Blocked(blockers))
        }
    }

    /// The blockers, none for an eligible spec
    pub fn blockers(&self) -> &[Blocker] {
        match self {
            Self::Eligible => &[],
            Self::Blocked(b) => b.blockers(),
        }
    }
}

/// This machine's GPU for a backend
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Device {
    /// A GPU the backend can check on, named as a check's report names it
    Found(String),
    /// None, or one the backend cannot use, and why
    Unusable(Blocker),
}

impl GpuReport {
    /// The report for a person: the bottom line first, then each blocker with where it is
    /// and what to change, then this machine's GPU
    pub fn text(&self) -> String {
        let name = self.backend.name();
        let mut out = match &self.eligibility {
            Eligibility::Eligible => format!("GPU eligible: yes ({name})\n"),
            Eligibility::Blocked(b) => {
                let n = b.blockers().len();
                let noun = if n == 1 { "blocker" } else { "blockers" };
                format!("GPU eligible: no ({name}): {n} {noun}\n")
            }
        };
        for b in self.eligibility.blockers() {
            let _ = writeln!(out, "  - {}", eligibility::short(b));
            let _ = writeln!(out, "    to run on the GPU: {}", b.hint);
        }
        match &self.device {
            Device::Found(name) => {
                let _ = writeln!(out, "device: {name}");
            }
            Device::Unusable(b) => {
                let _ = writeln!(out, "device: none usable: {}", eligibility::short(b));
                let _ = writeln!(out, "  to use a GPU here: {}", b.hint);
            }
        }
        out
    }

    /// The report as `--json` prints it, docs/schema/gpu-report-v1.json's one object
    pub fn to_json(&self) -> Value {
        let (name, blocker) = match &self.device {
            Device::Found(name) => (Some(name.as_str()), None),
            Device::Unusable(b) => (None, Some(b)),
        };
        json!({
            "tool": "warpspec",
            "kind": "gpu_report",
            "schema_version": 1,
            "version": env!("CARGO_PKG_VERSION"),
            "backend": self.backend,
            "spec": self.spec.to_string_lossy(),
            "cfg": self.cfg.to_string_lossy(),
            "eligible": self.eligibility == Eligibility::Eligible,
            "blockers": self.eligibility.blockers(),
            "device": {
                "usable": name.is_some(),
                "name": name,
                "blocker": blocker,
            },
        })
    }
}

/// Runs `--gpu-report` and prints it: exit 0 with the report, or a check's report and exit
/// code when the spec or cfg stops it as it would stop the check
pub fn main(opts: CheckOptions, json: bool) -> std::process::ExitCode {
    match run(opts) {
        Ok(r) => {
            if json {
                println!("{}", r.to_json());
            } else {
                print!("{}", r.text());
            }
            std::process::ExitCode::SUCCESS
        }
        Err(report) => {
            if json {
                println!("{}", report.to_json());
            } else {
                report.print_human();
            }
            std::process::ExitCode::from(report.exit_code())
        }
    }
}

/// The report for `opts`, or the check's report of what stopped it first, such as a spec
/// that does not parse
pub fn run(mut opts: CheckOptions) -> Result<GpuReport, Box<Report>> {
    let mut draft = Draft::new(Some(&opts.spec));
    draft.mode = Mode::of(opts.simulate.is_some(), opts.dfid.is_some());
    report_into(&mut opts, &mut draft).map_err(|verdict| Box::new(Report { draft, verdict }))
}

fn report_into(opts: &mut CheckOptions, draft: &mut Draft) -> Result<GpuReport, Verdict> {
    let backend = Gpu::of_build();
    let inputs = Inputs::resolve(&opts.spec, opts.cfg.as_deref())?;
    draft.spec = Some(inputs.spec.clone());
    draft.cfg = Some(inputs.cfg.clone());
    let mut blockers = flag_blockers(opts, &inputs.cfg)?;
    // as `check::run` settles the options: TLC's simulator starts from every state Init emits
    if opts.simulate.is_some() {
        opts.generator.init = generator::InitStates::Emitted;
    }
    check::check_options_with_generate(opts, false)?;
    let generator = generator::CheckGenerator::default().get()?;
    let usage = |m: String| Stop::new(StopKind::Usage, m);
    let use_ = if opts.no_cache {
        CacheUse::Bypass
    } else {
        CacheUse::Reuse
    };
    let cache = Cache::locate_with(opts.cache_dir.as_deref(), opts.cache_max, use_)
        .map_err(|e| usage(format!("{e:#}")))?;
    let bundled = crate::runtime::bundled(&cache)
        .map_err(|e| Stop::new(StopKind::Build, format!("{e:#}")))?;
    let scratch = cache
        .scratch("gpu-report")
        .map_err(|e| usage(format!("{e:#}")))?;
    let dir = scratch.path();
    let (lowering, lowered) = match backend {
        Gpu::Cuda => (Lowering::Cuda, dir.join("model.cu")),
        Gpu::Metal => (Lowering::Msl, dir.join("model.metal")),
    };
    // the report never performs a spec's prints, writes or processes: it is not a check
    let effects = EffectMode::Skip {
        replay: None,
        record: None,
    };
    let generated = match generator::generate(
        &generator,
        &inputs.spec,
        &inputs.cfg,
        &dir.join("model.rs"),
        Some(&dir.join("gpu.json")),
        Some((lowering, &lowered)),
        &check::gen_flags(opts),
        &effects,
        &bundled.modules_dir(),
        None,
    ) {
        Ok(g) => g,
        Err(f) if f.withheld => {
            return Err(Stop::new(
                StopKind::Usage,
                "--gpu-report cannot tell whether the GPU can check this spec without running \
                 the processes or writes its ASSUMEs and constants need, such as IOExec's, and a \
                 report performs none",
            )
            .with_hint("run `warpspec check` on the spec, which performs them")
            .into());
        }
        Err(f) => {
            check::refuse_init_cut(opts, f.init_cut)?;
            draft.set_startup_prints(f.prints);
            draft.generator_effects = Some(f.effects);
            return Err(*f.verdict);
        }
    };
    check::refuse_init_cut(opts, generated.init_cut)?;
    let spec = generated
        .gpu_blockers
        .expect("a generation asked for its GPU eligibility holds its blockers");
    // a simulation checks the PROPERTIES on each behavior, on the CPU
    let spec = match &opts.simulate {
        Some(sim) => crate::gpu_sim::for_simulation(spec, sim.seed),
        None => spec,
    };
    // the generator writes the lowering only for a model it leaves on the GPU, whose
    // metadata says what the backend's stage refuses before it compiles anything
    if spec.is_empty() {
        blockers.extend(lowered_blockers(opts, backend, &lowered)?);
    }
    blockers.splice(0..0, spec);
    Ok(GpuReport {
        backend,
        spec: inputs.spec,
        cfg: inputs.cfg,
        eligibility: Eligibility::of(blockers),
        device: probe(opts, &cache),
    })
}

/// What the check's flags keep off the GPU whatever the spec, as `check`'s choice of backend
/// sends those checks to the CPU
fn flag_blockers(opts: &mut CheckOptions, cfg: &Path) -> Result<Vec<Blocker>, Stop> {
    // the flag combinations a check refuses outright stop the report as they stop the check
    check::spill_conflict(opts)?;
    check::continue_conflict(opts)?;
    let mut out = Vec::new();
    // one worker's order matters only under a VIEW, as `check::run` keeps it
    let view = warpspec_syntax::cfg::parse_file(cfg).is_ok_and(|c| c.view.is_some());
    match (opts.view_order, view) {
        (ViewOrder::Queue, true) => {
            opts.threads = Threads::Fixed(std::num::NonZeroUsize::MIN);
            out.push(
                Blocker::new(
                    Kind::Mode,
                    "one worker under the cfg's VIEW keeps the first state of each view in TLC's \
                     queue order, which the GPU searches, expanding a level's states in parallel, \
                     do not",
                    "drop --threads 1 to accept any order TLC's several workers could take",
                )
                .about(SubjectKind::Flag, "--threads"),
            );
        }
        _ => opts.view_order = ViewOrder::Free,
    }
    if opts.spill.is_some()
        && !opts.fp128
        && opts.compact.is_none()
        && let Some(why) = crate::capability::support(
            Gpu::of_build().engine(),
            warpspec_abi::check_order::CheckMode::Bfs,
            crate::capability::StorageMode::Spill,
            crate::capability::SpecFeature::Liveness,
        )
        .refused()
    {
        out.push(
            Blocker::new(
                Kind::Mode,
                why,
                "add --compact to spill the GPU search's visited set",
            )
            .about(SubjectKind::Flag, "--spill"),
        );
    }
    if opts.continue_search {
        out.push(check::continue_blocker());
    }
    if opts.fp128 {
        out.extend(check::fp128_blocker(crate::capability::SpecFeature::Plain));
    }
    out.extend(check::possible_blockers(
        &crate::postcondition::Configured::read(cfg),
    ));
    Ok(out)
}

/// What the backend's stage refuses from the lowering's metadata at `lowered`: a mode a VIEW
/// breaks stops the check on every backend; a simulation's PROPERTIES, which only the CPU
/// runner checks on each behavior, and a liveness pass the backend cannot run send it to the
/// CPU
fn lowered_blockers(
    opts: &CheckOptions,
    backend: Gpu,
    lowered: &Path,
) -> Result<Vec<Blocker>, Stop> {
    let meta = match backend {
        Gpu::Cuda => crate::cuda::load(lowered)?.0.meta,
        #[cfg(all(feature = "metal", target_os = "macos"))]
        Gpu::Metal => crate::metal::load(lowered)?.0.meta,
        #[cfg(not(all(feature = "metal", target_os = "macos")))]
        Gpu::Metal => unreachable!("only a Metal build reports on Metal"),
    };
    if backend == Gpu::Cuda
        && let Some(b) = crate::cuda::wide_blocker(opts, &meta)
    {
        return Ok(vec![b]);
    }
    if let Some(stop) = eligibility::view_mode(opts, backend, &meta) {
        return Err(stop);
    }
    if opts.simulate.is_some() {
        return Ok(crate::gpu_sim::property_blockers(opts, &meta));
    }
    let refused = match backend {
        // the report is of the default build, whose direct PTX kernels run the pass
        Gpu::Cuda => crate::cuda_live::refusal(opts, &meta, false)?,
        #[cfg(all(feature = "metal", target_os = "macos"))]
        Gpu::Metal => crate::metal::liveness_refusal(opts, &meta)?,
        #[cfg(not(all(feature = "metal", target_os = "macos")))]
        Gpu::Metal => unreachable!("only a Metal build reports on Metal"),
    };
    Ok(refused.into_iter().collect())
}

/// This machine's GPU, probed as `--gpu` probes it, but never prompting, downloading NVRTC or
/// building a toolchain
fn probe(opts: &CheckOptions, cache: &Cache) -> Device {
    let setup = GpuSetup {
        cache_root: &cache.base,
        nvrtc: Consent::Refused,
        progress: false,
        simulate: opts.simulate.is_some(),
        no_compiler: true,
        device: opts.device(),
    };
    match Backend::resolve(BackendChoice::Gpu, setup) {
        // a check under WARPSPEC_ARCH builds for that arch on whatever GPU it then finds, so
        // the report has no device to name
        Ok(_)
            if let (Gpu::Cuda, Some(arch)) = (Gpu::of_build(), crate::backend::arch_override()) =>
        {
            Device::Unusable(
                Blocker::new(
                    Kind::Device,
                    format!("WARPSPEC_ARCH={arch} builds for that arch without looking for a GPU"),
                    "unset WARPSPEC_ARCH to probe this machine's GPU",
                )
                .about(SubjectKind::Env, "WARPSPEC_ARCH"),
            )
        }
        Ok(b) => Device::Found(b.device().expect("a GPU backend names its device")),
        Err((_, NoGpu::Absent(b) | NoGpu::Unusable(b))) => Device::Unusable(b),
    }
}

#[cfg(test)]
mod tests {
    use warpspec_lir::gpu::Location;

    use super::*;

    fn builtin(name: &str, line: u32) -> Blocker {
        Blocker::new(
            Kind::CpuOnlyBuiltin,
            format!("`{name}` is a CPU-only runtime builtin"),
            format!("remove the {name} calls"),
        )
        .about(SubjectKind::Operator, name)
        .at(Some(Location {
            file: "/specs/Spec.tla".into(),
            line,
            column: 12,
        }))
    }

    fn no_gpu() -> Blocker {
        Blocker::new(
            Kind::Device,
            "WARPSPEC_NO_GPU is set",
            "unset WARPSPEC_NO_GPU (it keeps every check off the GPU)",
        )
        .about(SubjectKind::Env, "WARPSPEC_NO_GPU")
    }

    fn report(blockers: Vec<Blocker>, device: Device) -> GpuReport {
        GpuReport {
            backend: Gpu::Cuda,
            spec: "/specs/Spec.tla".into(),
            cfg: "/specs/Spec.cfg".into(),
            eligibility: Eligibility::of(blockers),
            device,
        }
    }

    #[test]
    fn an_eligible_spec_says_so_and_names_the_device() {
        let r = report(Vec::new(), Device::Found("NVIDIA RTX 5090 (sm_120)".into()));
        assert_eq!(r.eligibility, Eligibility::Eligible);
        assert_eq!(
            r.text(),
            "GPU eligible: yes (CUDA)\ndevice: NVIDIA RTX 5090 (sm_120)\n"
        );
        assert_eq!(
            r.to_json(),
            json!({
                "tool": "warpspec",
                "kind": "gpu_report",
                "schema_version": 1,
                "version": env!("CARGO_PKG_VERSION"),
                "backend": "cuda",
                "spec": "/specs/Spec.tla",
                "cfg": "/specs/Spec.cfg",
                "eligible": true,
                "blockers": [],
                "device": { "usable": true, "name": "NVIDIA RTX 5090 (sm_120)", "blocker": null },
            })
        );
    }

    #[test]
    fn a_blocked_spec_lists_each_blocker_with_its_place_and_hint() {
        let unplaced = Blocker::new(
            Kind::Mode,
            "--continue searches on the CPU",
            "drop --continue",
        )
        .about(SubjectKind::Flag, "--continue");
        let r = report(
            vec![builtin("PrintT", 7), builtin("Print", 10), unplaced],
            Device::Unusable(no_gpu()),
        );
        assert_eq!(
            r.text(),
            "GPU eligible: no (CUDA): 3 blockers\n\
             \x20 - `PrintT` is a CPU-only runtime builtin (Spec.tla:7:12)\n\
             \x20   to run on the GPU: remove the PrintT calls\n\
             \x20 - `Print` is a CPU-only runtime builtin (Spec.tla:10:12)\n\
             \x20   to run on the GPU: remove the Print calls\n\
             \x20 - --continue searches on the CPU\n\
             \x20   to run on the GPU: drop --continue\n\
             device: none usable: WARPSPEC_NO_GPU is set\n\
             \x20 to use a GPU here: unset WARPSPEC_NO_GPU (it keeps every check off the GPU)\n"
        );
        let v = r.to_json();
        assert_eq!(v["eligible"], false);
        assert_eq!(
            v["blockers"],
            json!([
                {
                    "kind": "cpu_only_builtin",
                    "subject": { "kind": "operator", "name": "PrintT" },
                    "location": { "file": "/specs/Spec.tla", "line": 7, "column": 12 },
                    "reason": "`PrintT` is a CPU-only runtime builtin",
                    "hint": "remove the PrintT calls",
                },
                {
                    "kind": "cpu_only_builtin",
                    "subject": { "kind": "operator", "name": "Print" },
                    "location": { "file": "/specs/Spec.tla", "line": 10, "column": 12 },
                    "reason": "`Print` is a CPU-only runtime builtin",
                    "hint": "remove the Print calls",
                },
                {
                    "kind": "mode",
                    "subject": { "kind": "flag", "name": "--continue" },
                    "location": null,
                    "reason": "--continue searches on the CPU",
                    "hint": "drop --continue",
                },
            ])
        );
        assert_eq!(
            v["device"],
            json!({
                "usable": false,
                "name": null,
                "blocker": {
                    "kind": "device",
                    "subject": { "kind": "env", "name": "WARPSPEC_NO_GPU" },
                    "location": null,
                    "reason": "WARPSPEC_NO_GPU is set",
                    "hint": "unset WARPSPEC_NO_GPU (it keeps every check off the GPU)",
                },
            })
        );
    }

    #[test]
    fn one_blocker_is_counted_in_the_singular() {
        let r = report(vec![builtin("Print", 10)], Device::Unusable(no_gpu()));
        assert!(
            r.text()
                .starts_with("GPU eligible: no (CUDA): 1 blocker\n  - `Print`"),
            "{}",
            r.text()
        );
    }
}
