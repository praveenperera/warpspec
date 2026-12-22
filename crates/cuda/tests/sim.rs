//! `--simulate` on an NVIDIA GPU: NVRTC compiles cu/sim.cuh around the generator's CUDA
//! lowering of checked-in models, and its walks must be the CPU's from the same seed, so their
//! counts are those `warpspec check --simulate` gives on the CPU, whatever the chunk size.
//! Skipped with a note where no NVRTC is installed or no device runs the kernels;
//! lir/tests/cuda_host.rs checks the same walks built for the host everywhere

use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};

use warpspec_cuda::compile::{compile_program, options};
use warpspec_cuda::nvrtc::{Nvrtc, NvrtcError};
use warpspec_cuda::search::SearchError;
use warpspec_cuda::sim::{CHUNK, ERR_DEADLOCK, ERR_INVARIANT, Options, Simulator};
use warpspec_cuda::{Model, Program, StepRule};
use warpspec_lir::Dialect;

fn nvrtc() -> Option<Nvrtc> {
    match Nvrtc::load() {
        Ok(n) => Some(n),
        Err(e @ NvrtcError::Missing { .. }) => {
            eprintln!("skipped: {e}");
            None
        }
        Err(e) => panic!("{e}"),
    }
}

fn compile_file(name: &str, spec: &std::path::Path, cfg: &std::path::Path) -> Model {
    use warpspec_gen::pipeline::compile;
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let compiled: Result<Model, String> = startup(
        spec,
        cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                return Ok(Err(format!("{name}: startup settled before search")));
            };
            let snapshot = match ready.snapshot() {
                Ok(s) => s,
                Err(e) => return Ok(Err(format!("{name}: snapshot: {e:?}"))),
            };
            let input = match snapshot.compiler_input(request) {
                Ok(i) => i,
                Err(e) => return Ok(Err(format!("{name}: input: {e:?}"))),
            };
            let package = match compile(&input, Default::default()) {
                Ok(p) => p,
                Err(e) => return Ok(Err(format!("{name}: compile: {e:?}"))),
            };
            let runnable = match warpspec_lir::lower_module(
                package.lir().expect("verdict module").clone(),
                name,
                Dialect::Cuda,
            ) {
                Ok(l) => l.into_runnable(),
                Err(e) => return Ok(Err(format!("{name}: lower: {e}"))),
            };
            Ok(Model::from_runnable(&runnable).map_err(|e| format!("{name}: {e}")))
        },
    )
    .unwrap_or_else(|e| panic!("{name}: startup: {e:?}"));
    compiled.unwrap_or_else(|e| panic!("{e}"))
}

fn lowered(name: &str) -> Model {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    match name {
        "trace_diehard" => compile_file(
            name,
            &root.join("crates/gen/fixtures/examples/DieHard.tla"),
            &root.join("crates/gen/fixtures/examples/DieHard.cfg"),
        ),
        "trace_widedead" => compile_file(
            name,
            &root.join("specs/regress/WideThenDead.tla"),
            &root.join("specs/regress/WideThenDead.cfg"),
        ),
        _ => panic!("unknown simulation model: {name}"),
    }
}

/// The newest target this NVRTC compiles for
fn target(nvrtc: &Nvrtc) -> String {
    let archs = nvrtc.supported_archs().expect("NVRTC lists its targets");
    format!("sm_{}", archs.last().expect("a target"))
}

/// The simulation program compiles to PTX for any target, with no device
#[test]
fn nvrtc_compiles_the_simulation_program() {
    let Some(nvrtc) = nvrtc() else { return };
    let model = lowered("trace_diehard");
    let arch = target(&nvrtc).replace("sm_", "compute_");
    for rule in [by_action(&model), StepRule::Successor] {
        let out = nvrtc
            .compile(
                &model.program_source(Program::Simulate(rule)).unwrap(),
                "diehard.cu",
                &options(&arch),
            )
            .unwrap_or_else(|e| panic!("{e}"));
        let ptx = out.ptx.expect("PTX for a virtual target");
        for k in [
            "ws_sim_start",
            "ws_sim_walk",
            "ws_sim_replay",
            "ws_sim_init",
        ] {
            assert!(ptx.contains(&format!(".entry {k}(")), "{k}");
        }
    }
    // a rule its tables have no room for is refused before any compile
    let none = StepRule::Action { actions: 0 };
    assert!(model.program_source(Program::Simulate(none)).is_err());
}

/// The rule `--simulate` steps the model by
fn by_action(model: &Model) -> StepRule {
    let actions = model.meta().tlc_action_ids.iter().max();
    StepRule::Action {
        actions: actions.map_or(1, |a| a + 1),
    }
}

/// `model`'s simulation kernels on device 0, or None with a note when there is none
fn simulator_of(nvrtc: &Nvrtc, model: &Model, rule: StepRule) -> Option<Simulator> {
    let arch = match warpspec_cuda::driver::Driver::load().and_then(|d| d.device(0)) {
        Ok(dev) => dev.arch(),
        Err(e) => {
            eprintln!("skipped: {e}");
            return None;
        }
    };
    let kernels = compile_program(nvrtc, model, Program::Simulate(rule), &arch, None)
        .unwrap_or_else(|e| panic!("{e}"));
    match Simulator::open(&kernels, 0) {
        Ok(s) => Some(s),
        Err(SearchError::Device(e)) => {
            eprintln!("skipped: {e}");
            None
        }
        Err(e) => panic!("{e}"),
    }
}

fn opts(model: &Model, traces: u64, depth: u64, seed: u64) -> Options {
    Options {
        first: 0,
        traces,
        depth,
        seed,
        deadlock: model.meta().check_deadlock,
        chunk: CHUNK,
    }
}

#[test]
fn walks_the_cpu_s_behaviors_on_the_gpu() {
    let Some(nvrtc) = nvrtc() else { return };
    let model = lowered("trace_diehard");
    // the lowest failing behavior and the states the CPU counts up to it
    for (rule, behavior, states) in [
        (by_action(&model), 265, 7976),
        (StepRule::Successor, 230, 6909),
    ] {
        let Some(sim) = simulator_of(&nvrtc, &model, rule) else {
            return;
        };
        let o = opts(&model, 2000, 30, 7);
        let out = sim.run(&o).expect("the walks run");
        let failed = out.failed.expect("the jugs reach 4 gallons");
        assert_eq!((failed.id, failed.err), (behavior, ERR_INVARIANT));
        assert_eq!(out.totals.completed, behavior);
        assert_eq!(
            out.totals.generated + model.meta().init_generated,
            states,
            "{rule:?}"
        );
        for chunk in [7, 64, behavior, behavior + 1] {
            let again = sim.run(&Options { chunk, ..o }).expect("the walks run");
            assert_eq!(
                (again.totals, again.failed),
                (out.totals, out.failed),
                "chunk {chunk}"
            );
        }
        // the failing behavior alone, as --replay selects it
        let alone = Options {
            first: behavior,
            traces: 1,
            ..o
        };
        assert_eq!(sim.run(&alone).unwrap().failed, out.failed);
        let (path, walk) = sim.replay(&o, failed.id, failed.steps + 1).unwrap();
        assert_eq!((walk.steps, walk.code), (failed.steps, failed.code));
        assert_eq!(path.len() as u64, failed.steps + 1);

        let safe = sim.run(&opts(&model, 200, 30, 7)).unwrap();
        assert_eq!(safe.failed, None);
        assert_eq!(
            (
                safe.totals.completed,
                safe.totals.steps,
                safe.totals.max_depth
            ),
            (200, 6000, 30)
        );
        assert_eq!(safe.totals.generated, 6000);
    }

    let model = lowered("trace_widedead");
    let Some(sim) = simulator_of(&nvrtc, &model, by_action(&model)) else {
        return;
    };
    let out = sim.run(&opts(&model, 50, 100, 1)).unwrap();
    assert_eq!(out.failed.map(|f| f.err), Some(ERR_DEADLOCK));
}

/// With no initial state neither the walks nor a replay start, as the kernels would read past
/// Init's buffer
#[test]
fn no_initial_state_walks_nothing() {
    let Some(nvrtc) = nvrtc() else { return };
    let mut raw = warpspec_gen::fixtures::width(1).into_module();
    raw.meta.init.clear();
    raw.meta.init_generated = 0;
    raw.meta.init_at.clear();
    let verified = warpspec_lir::verify(raw).expect("verified");
    let runnable = warpspec_lir::lower_module(verified, "empty_init", warpspec_lir::Dialect::Cuda)
        .expect("CUDA lower")
        .into_runnable();
    let model = Model::from_runnable(&runnable).expect("sealed model");
    let Some(sim) = simulator_of(&nvrtc, &model, StepRule::Successor) else {
        return;
    };
    let o = opts(&model, 10, 5, 1);
    for e in [sim.run(&o).err(), sim.replay(&o, 0, 5).err()] {
        assert!(
            matches!(&e, Some(SearchError::Stopped(m)) if m.contains("no initial")),
            "{e:?}"
        );
    }
}
