//! The Metal runner: a verified model's plain breadth-first search on Apple silicon, settled
//! through [`super::settle`]
//!
//! The runner takes a [`DeviceRequest`] admitted for [`Backend::Metal`] and the
//! `warpspec_metal::Model` sealed from the very `RunnableGpu` whose metadata the request
//! admitted, and refuses anything else before a kernel compiles. It runs
//! `warpspec_metal::bfs::search`, then compiles the ordered tracer only for an end the trace
//! walk settles, and hands both to [`super::settle`], the one owner of the claim. A host
//! without Metal gets a typed [`DeviceStop::Device`], never a claim
//!
//! [`DeviceRequest`]: super::DeviceRequest
//! [`Backend::Metal`]: super::Backend::Metal
//! [`DeviceStop::Device`]: super::DeviceStop::Device

#[cfg(all(target_os = "macos", feature = "metal"))]
pub use available::{MetalRun, Options, run, run_reporting};
#[cfg(not(all(target_os = "macos", feature = "metal")))]
pub use unavailable::run;

use warpspec_lir::{Dialect, RunnableGpu};

use super::{Backend, DeviceRequest, DeviceStop, Mismatch};

/// Why a host without Metal gives no claim
pub const UNAVAILABLE: &str = "the Metal backend runs only in a macOS build with Metal";

/// The request must be Metal's, and `sealed` the verified MSL artifact whose metadata it
/// admitted; None is a model no compiler verified
fn admit(request: &DeviceRequest<'_>, sealed: Option<&RunnableGpu>) -> Result<(), DeviceStop> {
    match request.backend() {
        Backend::Metal => {}
        other @ Backend::Cuda(_) => {
            return Err(DeviceStop::Request(Mismatch::Backend {
                request: other,
                runner: Backend::Metal,
            }));
        }
    }
    match sealed {
        Some(gpu) if gpu.dialect() == Dialect::Msl && gpu.meta() == request.meta() => Ok(()),
        Some(_) | None => Err(DeviceStop::Request(Mismatch::Model)),
    }
}

#[cfg(all(target_os = "macos", feature = "metal"))]
mod available {
    use warpspec_gpu::SearchError;
    use warpspec_gpu::bfs::{PlainEnd, PlainOutcome};
    use warpspec_metal::Model;
    use warpspec_metal::runtime::ArchiveUse;
    use warpspec_metal::trace::{MAX_RUN, Tracer};
    use warpspec_trace::{Expand, Expansion, States};

    use super::super::{DeviceExit, DeviceRequest, DeviceStop, settle};
    use super::admit;

    pub use warpspec_metal::bfs::Options;

    /// A Metal run's settled claim or stop, with how the model's binary archive served the
    /// search's pipelines: None when the run stopped before compiling them
    #[derive(Debug)]
    pub struct MetalRun {
        /// What the run settled to
        pub exit: Result<DeviceExit, DeviceStop>,
        /// The search program's binary-archive use, None when no search kernel compiled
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
        let search = searched.map(|s| s.plain);
        let exit = if traced(request, &search) {
            match Tracer::open(model, MAX_RUN) {
                Ok(mut tracer) => settle(request, search, &mut tracer),
                // the tracer's own failure settles as a search failure would, through the one
                // owner that types it
                Err(e) => settle(request, Err(e), &mut Untraced(model.meta().words)),
            }
        } else {
            settle(request, search, &mut Untraced(model.meta().words))
        };
        MetalRun { exit, archive }
    }

    /// Whether `settle` reads the ordered walk for this search's end: a drained search for
    /// its distinct roots, and a failed check for the failure TLC meets first
    fn traced(request: &DeviceRequest<'_>, search: &Result<PlainOutcome, SearchError>) -> bool {
        let Ok(outcome) = search else {
            return false;
        };
        match outcome.end(request.meta()) {
            Ok(PlainEnd::Finished { .. } | PlainEnd::Failed { .. }) => true,
            Ok(PlainEnd::EmptyInit | PlainEnd::Capacity { .. }) | Err(_) => false,
        }
    }

    /// The expander of an end no ordered walk settles: display-only, so a `settle` that
    /// reached it would stop on missing evidence rather than read anything
    struct Untraced(usize);

    const NO_TRACER: &str = "no trace kernels were compiled for this end";

    impl Expand for Untraced {
        type Error = &'static str;

        fn words(&self) -> usize {
            self.0
        }

        fn init(&mut self) -> Result<States, Self::Error> {
            Err(NO_TRACER)
        }

        fn expand(&mut self, _: &[u64]) -> Result<Expansion, Self::Error> {
            Err(NO_TRACER)
        }

        fn max_run(&self) -> usize {
            1
        }

        fn init_pruned(&self) -> &[u32] {
            &[]
        }
    }
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
mod unavailable {
    use warpspec_lir::RunnableGpu;

    use super::super::{DeviceExit, DeviceRequest, DeviceStop};
    use super::{UNAVAILABLE, admit};

    /// No Metal on this host: the request and artifact are admitted as on macOS, then the
    /// run stops with a typed device reason
    pub fn run(
        request: &DeviceRequest<'_>,
        sealed: &RunnableGpu,
    ) -> Result<DeviceExit, DeviceStop> {
        admit(request, Some(sealed))?;
        Err(DeviceStop::Device(UNAVAILABLE.into()))
    }
}
