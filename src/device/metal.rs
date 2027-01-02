//! The Metal runner: a verified model's breadth-first search on Apple silicon, settled
//! through [`super::settle_with`], and its random walks, settled through
//! [`super::settle_walks`]
//!
//! The runner takes a [`DeviceRequest`] bound to a verified MSL artifact, which admits it
//! for [`Backend::Metal`] ([`DeviceRequest::for_runnable`]), and the `warpspec_metal::Model`
//! sealed from that very artifact, its kernel code as well as its metadata, and refuses
//! anything else before a kernel compiles. It runs `warpspec_metal::bfs::search`, or
//! `warpspec_metal::compact::search` under `--compact`, and hands the result to [`super::settle_with`], the one owner of the claim, which compiles the ordered
//! tracer only for an end the trace walk settles. A host without Metal gets a typed
//! [`DeviceStop::Device`], never a claim
//!
//! [`DeviceRequest`]: super::DeviceRequest
//! [`DeviceRequest::for_runnable`]: super::DeviceRequest::for_runnable
//! [`Backend::Metal`]: super::Backend::Metal
//! [`DeviceStop::Device`]: super::DeviceStop::Device

#[cfg(all(target_os = "macos", feature = "metal"))]
pub use available::{
    MetalRun, Options, build_search, build_walks, run, run_reporting, search, walk, with_pipelines,
};
#[cfg(not(all(target_os = "macos", feature = "metal")))]
pub use unavailable::{run, walk};

use warpspec_lir::{Dialect, RunnableGpu};

use std::time::Duration;

use super::{Artifact, Backend, DeviceRequest, DeviceStop, Mismatch, Runner};

/// Why a host without Metal gives no claim
pub const UNAVAILABLE: &str = "the Metal backend runs only in a macOS build with Metal";

/// What a build without a run compiled
#[derive(Clone, Debug)]
pub struct Built {
    /// The GPU's name
    pub device: String,
    pub kept: Kept,
    pub spent: Duration,
}

/// What a build leaves in the cache
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kept {
    /// Nothing: the search's MSL compiled, and no pipeline was built
    Search,
    /// Every pipeline of the walks' kernels
    Walks,
    /// Nothing of the walks' kernels, whose pipelines had nowhere to go
    NoWalks,
}

/// The request must be Metal's and bound to a verified artifact, and `sealed` that very MSL
/// artifact; None is a model no compiler verified
fn admit(request: &DeviceRequest<'_>, sealed: Option<&RunnableGpu>) -> Result<(), DeviceStop> {
    match request.backend() {
        Backend::Metal => {}
        other @ Backend::Cuda(_) => {
            return Err(DeviceStop::Request(Mismatch::Backend {
                request: other,
                runner: Runner::Metal,
            }));
        }
    }
    let gpu = sealed
        .filter(|gpu| gpu.dialect() == Dialect::Msl)
        .ok_or(DeviceStop::Request(Mismatch::Model))?;
    request
        .binds(Artifact::runnable(gpu))
        .map_err(DeviceStop::Request)
}

#[cfg(all(target_os = "macos", feature = "metal"))]
mod available {
    use std::time::{Duration, Instant};

    use warpspec_lir::RunnableGpu;
    use warpspec_lir::admission::Admitted;
    use warpspec_metal::Model;
    use warpspec_metal::live::{self, TableFull, TooLarge};
    use warpspec_metal::runtime::{ArchiveUse, Gpu, archive_writes};
    use warpspec_metal::trace::{MAX_RUN, Tracer};

    use warpspec_metal::sim::Simulator;

    use super::super::options::{METAL_CANDIDATES, METAL_FRONTIER, METAL_SLOTS_LOG2};
    use super::super::{
        DeviceExit, DeviceRequest, DeviceStop, GraphSize, MetalLimits, MetalSizes, Mismatch,
        PassEnd, SearchOptions, Visited, WalkRequest, settle_walks, settle_with,
        toolchain::{KernelCache, Toolchain},
    };
    use super::{Built, Kept, admit};

    use warpspec_metal::bfs::{MAX_FRONTIER, MAX_SLOTS_LOG2, MIN_SLOTS_LOG2};
    use warpspec_metal::compact;

    pub use warpspec_metal::bfs::Options;

    const _: () = assert!(
        METAL_SLOTS_LOG2.0 == MIN_SLOTS_LOG2
            && METAL_SLOTS_LOG2.1 == MAX_SLOTS_LOG2
            && METAL_FRONTIER == MAX_FRONTIER
            && METAL_CANDIDATES == compact::MAX_CANDS
    );

    /// Hands `run` the model sealed from `gpu`, whose compiled pipelines go in the toolchain's
    /// cache
    pub fn with_pipelines<T>(
        gpu: &RunnableGpu,
        toolchain: Toolchain<'_, impl KernelCache>,
        run: impl FnOnce(&Model) -> Result<T, DeviceStop>,
    ) -> Result<T, DeviceStop> {
        let mut model =
            Model::from_runnable(gpu).map_err(|_| DeviceStop::Request(Mismatch::Model))?;
        model.set_pipeline_cache(toolchain.directory().cloned());
        let before = archive_writes();
        let ran = run(&model);
        toolchain.finish(archive_writes() != before);
        ran
    }

    /// Compiles the MSL of the search `options` asks for, and of the liveness pass the model
    /// needs, without the pipelines a run builds from it
    pub fn build_search(
        request: &DeviceRequest<'_>,
        model: &Model,
        options: &SearchOptions,
    ) -> Result<Built, DeviceStop> {
        admit(request, model.sealed())?;
        let gpu = Gpu::new().map_err(|e| DeviceStop::Device(e.to_string()))?;
        let search = match options.visited {
            Visited::Table { .. } => model.source(),
            Visited::Compact { .. } => model.compact_source(),
        };
        let live = request.meta().live().then(|| model.live_source());
        let mut spent = Duration::ZERO;
        for source in std::iter::once(search).chain(live) {
            let compiled = gpu
                .compile(&source)
                .map_err(|e| DeviceStop::Load(e.to_string()))?;
            spent += Duration::from_secs_f64(compiled.compile_s);
        }
        Ok(Built {
            device: gpu.name(),
            kept: Kept::Search,
            spent,
        })
    }

    /// Compiles the kernels that walk `model`, whose pipelines a later walk loads
    pub fn build_walks(request: &WalkRequest<'_>, model: &Model) -> Result<Built, DeviceStop> {
        admit(request.device(), model.sealed())?;
        let sim = Simulator::open(model, request.rule()).map_err(DeviceStop::of_search)?;
        Ok(Built {
            device: sim.device(),
            kept: match sim.archive {
                ArchiveUse::On { stored: true, .. } => Kept::Walks,
                ArchiveUse::On { stored: false, .. } | ArchiveUse::Off => Kept::NoWalks,
            },
            spent: Duration::from_secs_f64(sim.compile_s),
        })
    }

    /// Runs the search `options` asks for, in the buffers this GPU has room for, and settles it
    /// into the canonical claim or a typed stop
    pub fn search(
        request: &DeviceRequest<'_>,
        model: &Model,
        options: &SearchOptions,
    ) -> Result<DeviceExit, DeviceStop> {
        admit(request, model.sealed())?;
        let gpu = Gpu::new().map_err(|e| DeviceStop::Device(e.to_string()))?;
        let limits = MetalLimits {
            max_buffer: gpu.max_buffer() as u64,
            working_set: gpu.working_set(),
            device: gpu.name(),
        };
        drop(gpu);
        let sizes = options
            .metal(model.meta().words, &limits)
            .map_err(|why| DeviceStop::Options(Box::new(why)))?;
        let sizes = match sizes {
            MetalSizes::Table {
                slots_log2,
                max_slots_log2,
                frontier,
                max_frontier,
                bitmap,
            } => {
                let mut opts = Options::fixed(slots_log2, frontier);
                opts.max_slots_log2 = max_slots_log2;
                opts.max_frontier = max_frontier;
                opts.dense = bitmap;
                return run(request, model, &opts);
            }
            MetalSizes::Compact(sizes) => sizes,
        };
        let spill = match &options.visited {
            Visited::Table { .. } => None,
            Visited::Compact { spill, .. } => spill.as_ref(),
        };
        let opts = compact::Options {
            buckets: sizes.buckets,
            level_slots_log2: sizes.level_slots_log2,
            chunk: sizes.chunk,
            cands: sizes.candidates,
            group: warpspec_metal::DEFAULT_GROUP,
            levels: false,
            spill: spill.map(|s| compact::SpillOptions {
                dir: s.dir.clone(),
                ram: s.ram,
            }),
        };
        settle_with(
            request,
            compact::search(model, &opts),
            || Tracer::open(model, MAX_RUN).map(Box::new),
            |_| Err(DeviceStop::Request(Mismatch::Liveness)),
        )
    }

    /// A Metal run's settled claim or stop, with how the model's binary archive served the
    /// search's pipelines
    #[derive(Debug)]
    pub struct MetalRun {
        /// What the run settled to
        pub exit: Result<DeviceExit, DeviceStop>,
        /// The search program's binary-archive use, None when the search gave no outcome:
        /// the run was refused, or the search failed before or while it ran
        pub archive: Option<ArchiveUse>,
    }

    /// Runs `model` under `request` with `opts` and settles it into the canonical claim or a
    /// typed stop
    pub fn run(
        request: &DeviceRequest<'_>,
        model: &Model,
        opts: &Options,
    ) -> Result<DeviceExit, DeviceStop> {
        run_reporting(request, model, opts).exit
    }

    /// `run`, reporting how the binary archive served the search
    pub fn run_reporting(request: &DeviceRequest<'_>, model: &Model, opts: &Options) -> MetalRun {
        let admitted = admit(request, model.sealed())
            .and_then(|()| Ok((Admitted::check(model)?, Admitted::check(model)?)));
        let (search, trace) = match admitted {
            Ok(admitted) => admitted,
            Err(stop) => {
                return MetalRun {
                    exit: Err(stop),
                    archive: None,
                };
            }
        };
        let searched = warpspec_metal::bfs::search(search, opts);
        let archive = searched.as_ref().ok().map(|s| s.archive);
        let build = searched.as_ref().map_or(0.0, |s| s.compile_s);
        let build = Duration::try_from_secs_f64(build).unwrap_or_default();
        let search = searched.map(|s| s.plain.into_searched(s.dense));
        let exit = settle_with(
            request,
            search,
            || Tracer::open(trace, MAX_RUN).map(Box::new),
            |size| properties(model, size, opts),
        )
        .map(|exit| exit.built_in(build));
        MetalRun { exit, archive }
    }

    /// Runs the liveness pass over the graph the model's search found
    fn properties(model: &Model, size: GraphSize, opts: &Options) -> Result<PassEnd, DeviceStop> {
        let sized = live::Options::of_graph(size.states, size.edges, opts.group);
        match live::run(Admitted::check(model)?, &sized) {
            Ok(out) => Ok(out.verdict.into()),
            Err(e) if e.is::<TooLarge>() || e.is::<TableFull>() => {
                Err(DeviceStop::GraphMemory(e.to_string()))
            }
            Err(e) => Err(DeviceStop::Driver(e.to_string())),
        }
    }

    /// Walks `model` as `request` asks and settles its behaviors, compiling the trace kernels
    /// only for a failing one
    pub fn walk(request: &WalkRequest<'_>, model: &Model) -> Result<DeviceExit, DeviceStop> {
        admit(request.device(), model.sealed())?;
        let building = Instant::now();
        let mut sim = Simulator::open(Admitted::check(model)?, request.rule())
            .map_err(DeviceStop::of_search)?;
        let build = building.elapsed();
        settle_walks(request, &mut sim, || {
            Tracer::open(Admitted::check(model)?, MAX_RUN)
                .map(Box::new)
                .map_err(DeviceStop::of_search)
        })
        .map(|exit| exit.built_in(build))
    }
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
mod unavailable {
    use warpspec_lir::RunnableGpu;

    use super::super::{DeviceExit, DeviceRequest, DeviceStop, WalkRequest};
    use super::{UNAVAILABLE, admit};

    /// `run` for the random walks of the admitted artifact
    pub fn walk(
        request: &WalkRequest<'_>,
        sealed: Option<&RunnableGpu>,
    ) -> Result<DeviceExit, DeviceStop> {
        run(request.device(), sealed)
    }

    /// No Metal on this host: the request and the artifact `sealed` from the model are
    /// admitted as on macOS, then the run stops with a typed device reason
    pub fn run(
        request: &DeviceRequest<'_>,
        sealed: Option<&RunnableGpu>,
    ) -> Result<DeviceExit, DeviceStop> {
        admit(request, sealed)?;
        Err(DeviceStop::Device(UNAVAILABLE.into()))
    }
}
