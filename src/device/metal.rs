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
pub use available::{MetalRun, Options, run, run_reporting, search, walk};
#[cfg(not(all(target_os = "macos", feature = "metal")))]
pub use unavailable::{run, walk};

use warpspec_lir::{Dialect, RunnableGpu};

use super::{Artifact, Backend, DeviceRequest, DeviceStop, Mismatch, Runner};

/// Why a host without Metal gives no claim
pub const UNAVAILABLE: &str = "the Metal backend runs only in a macOS build with Metal";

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
    use warpspec_metal::Model;
    use warpspec_metal::live::{self, TableFull, TooLarge};
    use warpspec_metal::runtime::{ArchiveUse, Gpu};
    use warpspec_metal::trace::{MAX_RUN, Tracer};

    use warpspec_metal::sim::Simulator;

    use super::super::options::{METAL_CANDIDATES, METAL_FRONTIER, METAL_SLOTS_LOG2};
    use super::super::{
        DeviceExit, DeviceRequest, DeviceStop, GraphSize, MetalLimits, MetalSizes, Mismatch,
        PassEnd, SearchOptions, Visited, WalkRequest, settle_walks, settle_with,
    };
    use super::admit;

    use warpspec_metal::bfs::{MAX_FRONTIER, MAX_SLOTS_LOG2, MIN_SLOTS_LOG2};
    use warpspec_metal::compact;

    pub use warpspec_metal::bfs::Options;

    const _: () = assert!(
        METAL_SLOTS_LOG2.0 == MIN_SLOTS_LOG2
            && METAL_SLOTS_LOG2.1 == MAX_SLOTS_LOG2
            && METAL_FRONTIER == MAX_FRONTIER
            && METAL_CANDIDATES == compact::MAX_CANDS
    );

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
        if let Err(stop) = admit(request, model.sealed()) {
            return MetalRun {
                exit: Err(stop),
                archive: None,
            };
        }
        let searched = warpspec_metal::bfs::search(model, opts);
        let archive = searched.as_ref().ok().map(|s| s.archive);
        let search = searched.map(|s| s.plain.into_searched(s.dense));
        let exit = settle_with(
            request,
            search,
            || Tracer::open(model, MAX_RUN).map(Box::new),
            |size| properties(model, size, opts),
        );
        MetalRun { exit, archive }
    }

    /// Runs the liveness pass over the graph the model's search found
    fn properties(model: &Model, size: GraphSize, opts: &Options) -> Result<PassEnd, DeviceStop> {
        let sized = live::Options::of_graph(size.states, size.edges, opts.group);
        match live::run(model, &sized) {
            Ok(out) => Ok(out.verdict.into()),
            Err(e) if e.is::<TooLarge>() || e.is::<TableFull>() => {
                Err(DeviceStop::Memory(e.to_string()))
            }
            Err(e) => Err(DeviceStop::Driver(e.to_string())),
        }
    }

    /// Walks `model` as `request` asks and settles its behaviors, compiling the trace kernels
    /// only for a failing one
    pub fn walk(request: &WalkRequest<'_>, model: &Model) -> Result<DeviceExit, DeviceStop> {
        admit(request.device(), model.sealed())?;
        let mut sim = Simulator::open(model, request.rule()).map_err(DeviceStop::of_search)?;
        settle_walks(request, &mut sim, || {
            Tracer::open(model, MAX_RUN)
                .map(Box::new)
                .map_err(DeviceStop::of_search)
        })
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
