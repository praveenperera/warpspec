//! Shared Metal test setup: the device the GPU queue assigned, models sealed from verified
//! modules, and verified LIR fixtures for the paths the generator does not emit yet

// the boundary serves every backend's runner and tests, more than this suite reads
#[allow(dead_code, unused_imports)]
#[path = "../../src/device.rs"]
pub mod device;
#[allow(dead_code)]
#[path = "../support/pipeline.rs"]
pub mod pipeline;

use std::num::NonZeroU64;

use device::{ConstraintNames, DeviceExit, DeviceRequest, DeviceStop};
use warpspec_abi::wire::NonEmpty;
use warpspec_abi::wire::claim::{Request, Search, UnkeyedInit};
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, CompiledPackage};
use warpspec_lir::{Dialect, RunnableGpu, ir::Module, lower_module, verify};
use warpspec_metal::{
    Model,
    bfs::{MAX_FRONTIER, MIN_SLOTS_LOG2},
    compact,
    runtime::Gpu,
};

/// The Metal device this process was given. An explicit run of the ignored tests must reach
/// Metal, so a disabled or missing GPU fails the test rather than passing it on the CPU
pub fn gpu() -> Gpu {
    assert!(
        std::env::var_os("WARPSPEC_NO_GPU").is_none_or(|v| v.is_empty()),
        "WARPSPEC_NO_GPU is set, but the Metal matrix runs only on a Metal GPU"
    );
    Gpu::new().unwrap_or_else(|e| panic!("the Metal matrix needs a Metal GPU: {e:#}"))
}

/// Compile `src` under `cfg` for a GPU verdict, with integers `int_bits` wide when given
pub fn package(name: &str, src: &str, cfg: &str, int_bits: Option<u32>) -> CompiledPackage {
    pipeline::Fixture::load(name, src, cfg)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .compile(
            CompileRequest::verdict(CompileTarget::Gpu),
            CompileOptions {
                int_bits,
                ..Default::default()
            },
        )
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The verified MSL artifact of `module`, named `name`
pub fn seal(module: Module, name: &str) -> RunnableGpu {
    let verified = verify(module).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    lower_module(
        verified
            .with_startup(warpspec_abi::wire::claim::StartupId::fresh())
            .unwrap(),
        name,
        Dialect::Msl,
    )
    .unwrap_or_else(|e| panic!("{name}: {e}"))
    .into_runnable()
}

/// The Metal model sealed from `gpu`
pub fn model(gpu: &RunnableGpu) -> Model {
    Model::from_runnable(gpu).expect("an MSL artifact")
}

/// The supervisor's request for a breadth-first search of `gpu`, bound to it, as startup
/// would admit it, with the cfg's state constraints `state`
pub fn request<'g>(gpu: &'g RunnableGpu, state: &[&str]) -> DeviceRequest<'g> {
    let meta = gpu.meta();
    let (startup, artifact) = gpu.module().origin().unwrap();
    let claim = Request {
        startup,
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Packed { artifact },
        model: meta.name.clone().try_into().unwrap(),
        words: NonZeroU64::new(meta.words as u64).unwrap(),
        deadlock: meta.check_deadlock,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    };
    let constraints = ConstraintNames {
        state: state
            .iter()
            .map(|n| NonEmpty::try_from((*n).to_owned()).unwrap())
            .collect(),
        action: Vec::new(),
    };
    DeviceRequest::for_runnable(claim, gpu, constraints, NonZeroU64::new(10_000).unwrap()).unwrap()
}

/// A fixed table of the fewest slots and frontiers of `frontier` states, as the CLI's Metal
/// runner starts, growing toward `max_frontier`
pub fn options(frontier: u64, max_frontier: u64) -> device::metal::Options {
    let mut o = device::metal::Options::fixed(MIN_SLOTS_LOG2, frontier);
    o.max_frontier = max_frontier;
    o
}

/// The CLI's Metal runner options: a growing table and growing frontiers
pub fn growing(frontier: u64) -> device::metal::Options {
    let mut o = options(frontier, MAX_FRONTIER);
    o.max_slots_log2 = warpspec_metal::bfs::MAX_SLOTS_LOG2;
    o
}

/// Search `gpu` on Metal and settle it through the device boundary, as the CLI does,
/// requiring the claim came from this device
pub fn settle(
    gpu: &RunnableGpu,
    state: &[&str],
    opts: &device::metal::Options,
) -> Result<DeviceExit, DeviceStop> {
    let request = request(gpu, state);
    let exit = device::metal::run(&request, &model(gpu), opts)?;
    assert_eq!(
        exit.device.as_deref(),
        Some(self::gpu().name().as_str()),
        "a claim without or from another device"
    );
    Ok(exit)
}

/// A compact set of `buckets` buckets, with `--spill` to `dir` and `ram` bytes of host
/// memory when given
pub fn compact_options(buckets: u64, spill: Option<(&std::path::Path, u64)>) -> compact::Options {
    compact::Options {
        buckets,
        level_slots_log2: MIN_SLOTS_LOG2,
        chunk: 1 << 12,
        cands: 1 << 15,
        group: warpspec_metal::DEFAULT_GROUP,
        levels: false,
        spill: spill.map(|(dir, ram)| compact::SpillOptions {
            dir: dir.into(),
            ram: Some(ram),
        }),
    }
}

/// Which invariant the two-counter SYMMETRY fixture checks
#[derive(Clone, Copy, Debug)]
pub enum OrbitCheck {
    /// `f[P1] >= f[P2]`, which only the orbit member TLC keeps satisfies
    Lead,
    /// `f[P2] < 2`, which TLC finds violated at `(2, 2)`
    Low,
}

/// Two counters, each stepping from 0 to 2, under a SYMMETRY that swaps them
///
/// TLC keeps the first member of an orbit it meets: 9 states generated, 6 distinct, depth 5,
/// `Lead` holds, and `Low` fails at `(2, 2)` through `(1, 0)`, `(2, 0)` and `(2, 1)`. Without the
/// SYMMETRY, `Lead` fails at `(0, 1)`
const ORBIT: &str = "---- MODULE Orbit ----
EXTENDS Naturals, TLC
CONSTANTS P1, P2
VARIABLE f
Proc == {P1, P2}
Swap == Permutations(Proc)
Init == f = [p \\in Proc |-> 0]
Next == \\E p \\in Proc : f[p] < 2 /\\ f' = [f EXCEPT ![p] = @ + 1]
Lead == f[P1] >= f[P2]
Low == f[P2] < 2
====
";

/// The swapped counters with their Metal module, checking one asymmetric invariant
pub fn orbit(check: OrbitCheck) -> (CompiledPackage, RunnableGpu) {
    let cfg = format!(
        "CONSTANTS P1 = P1 P2 = P2\nINIT Init\nNEXT Next\nSYMMETRY Swap\nINVARIANT {check:?}\nCHECK_DEADLOCK FALSE\n"
    );
    let package = package("Orbit", ORBIT, &cfg, None);
    let gpu = package
        .runnable_gpu(Dialect::Msl)
        .unwrap_or_else(|e| panic!("Orbit {check:?}: {e}"));
    (package, gpu)
}

/// SpillAllPruned's verified module with the one initial state its CONSTRAINT prunes,
/// sealed for Metal, and that state's `x`
///
/// The generator emits no packed Init stream that is wholly pruned, so the module is compiled
/// with a second, kept initial state that gives Next a reachable parent, which is then removed
/// before verification: the device sees only the pruned Init TLC fails `Inv` on
pub fn all_pruned() -> (CompiledPackage, RunnableGpu, i64) {
    let source = include_str!("../../specs/regress/SpillAllPruned.tla");
    let cfg = include_str!("../../specs/regress/SpillAllPruned.cfg");
    let seeded = source.replace("Init == x = 1", r"Init == x \in 0..1");
    let package = package("SpillAllPruned", &seeded, cfg, None);
    let mut ir = package.lir().unwrap().clone().into_module();
    assert_eq!(ir.meta.init_generated, 2);
    assert_eq!(ir.meta.init_at, [0, 1]);
    assert_eq!(ir.meta.checks.pruned_codes().unwrap().init, [1]);
    ir.meta.init.clear();
    ir.meta.init_generated = 1;
    ir.meta.init_at = vec![0];
    let [UnkeyedInit::Pruned { at, state }] = ir.meta.unkeyed_init.as_mut_slice() else {
        panic!("the pruned Init state has no words")
    };
    assert_eq!((*at, state.as_slice()), (1, &[1][..]));
    *at = 0;
    let verified = verify(ir).unwrap();
    let decoder = warpspec_lir::pruned::Decoder::new(verified.module()).unwrap();
    let [warpspec_lir::ir::VisitOp::Int(x)] = decoder.init_var(0, 0) else {
        panic!("missing pruned x")
    };
    let x = *x;
    let gpu = lower_module(
        verified
            .with_startup(warpspec_abi::wire::claim::StartupId::fresh())
            .unwrap(),
        "SpillAllPruned",
        Dialect::Msl,
    )
    .unwrap()
    .into_runnable();
    (package, gpu, x)
}
