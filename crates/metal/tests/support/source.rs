//! Compile the original spec and configuration, including any imported modules

use std::path::Path;
use warpspec_gen::pipeline::{self, CompileOptions, CompileRequest, CompileTarget, EffectGrant};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
use warpspec_lir::VerifiedModule;

mod catalog {
    // the catalog uses only the eyre re-export of the xtask error reporter
    mod color_eyre {
        pub use eyre;
    }
    include!("../../../../xtask/src/gen/catalog.rs");
}

pub fn compile(name: &str) -> VerifiedModule {
    use catalog::GenModel;
    let entry = match name {
        "view_init_grow" => GenModel {
            name: "view_init_grow",
            dir: "../tests/specs",
            spec: "ViewInitGrow.tla",
            cfg: "ViewInitGrow.cfg",
            extra: &[],
            isolated_imports: None,
        },
        "live_range" => GenModel {
            name: "live_range",
            dir: "../crates/ptx/fixtures",
            spec: "LiveRange.tla",
            cfg: "LiveRange.cfg",
            extra: &[],
            isolated_imports: None,
        },
        _ => *catalog::GEN_MODELS
            .iter()
            .find(|m| m.name == name)
            .unwrap_or_else(|| panic!("unknown model: {name}")),
    };
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs")
        .join(entry.dir);
    let staged = entry.stage_sources(&dir).expect("stage model imports");
    let dir = staged.as_ref().map_or(dir.as_path(), |tmp| tmp.path());
    let mut options = CompileOptions::default();
    let mut startup_options = Options::default();
    match entry.extra {
        ["--int-bits", width] => options.int_bits = Some(width.parse().expect("integer width")),
        ["--skip-liveness"] => startup_options.skip_liveness = true,
        [] => {}
        args => panic!("{name}: unsupported catalog options {args:?}"),
    }
    startup(
        &dir.join(entry.spec),
        &dir.join(entry.cfg),
        RunConfig::recorded(startup_options, Limits::default()),
        |outcome| {
            let ready = match outcome {
                StartupOutcome::Ready(ready) => ready,
                StartupOutcome::Settled(report) => {
                    panic!("{name}: startup verdict: {:?}", report.verdict)
                }
            };
            let snapshot = ready.snapshot().unwrap_or_else(|e| panic!("{name}: {e}"));
            // request effect-free verdict LIR; lower_module checks Metal eligibility separately
            let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
            let input = snapshot
                .compiler_input(request)
                .unwrap_or_else(|e| panic!("{name}: {e}"));
            let package =
                pipeline::compile(&input, options).unwrap_or_else(|e| panic!("{name}: {e}"));
            Ok(package.lir().expect("verified verdict module").clone())
        },
    )
    .unwrap_or_else(|e| panic!("{name}: startup stopped: {e:?}"))
}
