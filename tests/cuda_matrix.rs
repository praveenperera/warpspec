//! CUDA integration tests. Run the prebuilt test binary in the GPU queue.
//! The expected exits, counts and state sequences come from single-worker TLC

#[path = "cuda_matrix/initial.rs"]
pub mod fixture;
#[path = "support/toolchain.rs"]
mod toolchain;
#[path = "../crates/lir/tests/support/trap_order.rs"]
mod trap_order;
#[path = "../crates/lir/tests/support/trapped_key.rs"]
mod trapped_key;
use fixture::{
    compile, device,
    device::{CudaCompiler, DeviceRequest, cuda},
    options, pipeline,
};
use serde_json::{Value, json};
use std::{
    fs,
    num::NonZeroU64,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};
use warpspec_abi::wire::claim::{Request, Search};
use warpspec_cuda::{
    CacheDir, Compiler, Kernels, Model, Program, live,
    nvrtc::Nvrtc,
    search::{self, CompactOptions, SpillConfig},
    trace::Tracer,
};
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, CompiledPackage};
use warpspec_gpu::{CapacityKind, Ended, LevelStop};
use warpspec_lir::admission::Admitted;
use warpspec_lir::{Dialect, meta::Stop};
use warpspec_trace::{Candidate, OrderedEnd, Target, reconstruct, reconstruct_ordered};

const RING: &str = "---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Safe == x < 2
Keep == x < 2
====
";
const CFG: &str = "INIT Init\nNEXT Next\n";
const PRUNED: &str = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Safe\n";

fn package(name: &str, src: &str, cfg: &str) -> CompiledPackage {
    pipeline::Fixture::load(name, src, cfg)
        .unwrap()
        .compile(
            CompileRequest::verdict(CompileTarget::Gpu),
            CompileOptions::default(),
        )
        .unwrap()
}

fn build_only(backend: CudaCompiler) {
    let pkg = package("Ring", RING, CFG);
    let model = cuda::model(&pkg).unwrap();
    let claim = Request {
        startup: pkg.startup_id(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: pkg.encoding(),
        model: "Ring".to_owned().try_into().unwrap(),
        words: NonZeroU64::MIN,
        deadlock: model.meta().check_deadlock,
        search: Search::Bfs,
        liveness: false,
        seen_states: false,
    };
    let gpu;
    let request = match backend {
        CudaCompiler::DirectPtx => DeviceRequest::for_module(
            claim,
            cuda::sealed(&model).unwrap(),
            Default::default(),
            NonZeroU64::MAX,
        ),
        CudaCompiler::Nvrtc => {
            gpu = pkg.runnable_gpu(Dialect::Cuda).unwrap();
            DeviceRequest::for_runnable(claim, &gpu, Default::default(), NonZeroU64::MAX)
        }
    }
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let cache = CacheDir::root(dir.path());
    let mut opts = options(&model);
    // starting a search would fail before allocating any buffers
    opts.frontier = 0;
    let build =
        || cuda::build(&request, &model, &opts, &toolchain::installed(Some(&cache))).unwrap();
    let cold = build();
    let dev = device();
    assert_eq!(cold.arch(), dev.arch());
    assert!(matches!(
        (backend, cold.compiler()),
        (CudaCompiler::DirectPtx, Compiler::DirectPtx) | (CudaCompiler::Nvrtc, Compiler::Nvrtc(_))
    ));
    assert!(!cold.cached() && cold.cache_written());
    assert!(cold.cubin().unwrap().starts_with(b"\x7fELF"));
    let warm = build();
    assert!(warm.cached() && !warm.cache_written());
    assert_eq!(warm.cubin(), cold.cubin());
    let other = match backend {
        CudaCompiler::DirectPtx => CudaCompiler::Nvrtc,
        CudaCompiler::Nvrtc => CudaCompiler::DirectPtx,
    };
    let foreign = compile(&dev, other, &model, Program::Search, Some(&cache)).unwrap();
    assert_ne!(foreign.key(), cold.key());
    let path = |k: &Kernels| dir.path().join(format!("{}.cubin", k.key()));
    fs::copy(path(&foreign), path(&cold)).unwrap();
    let rebuilt = build();
    assert!(!rebuilt.cached() && rebuilt.cache_written());
    assert!(build().cached());
    opts.frontier = 64;
    let result = search::run(Admitted::check(&rebuilt).unwrap(), &opts).unwrap();
    assert_eq!(drained(&result), (4, 3, 3));
}

/// The generated and distinct states and the depth of a search that drained its queue
fn drained(out: &search::Searched) -> (u64, u64, u64) {
    let totals = out.drained().expect("a drained search");
    (totals.gen_all, totals.distinct, totals.depth)
}

/// The stop of a search that counted the level it stopped in, with its distinct states
fn stopped(out: &search::Searched) -> (Stop, u64) {
    match out.ended {
        Ended::Stopped {
            stop,
            partial: Some(partial),
        } => (stop, partial.distinct),
        Ended::Stopped { partial: None, .. } | Ended::Drained(_) => panic!("{out:?}"),
    }
}

fn storage(backend: CudaCompiler) {
    let pkg = package("Ring", RING, CFG);
    let mut ir = pkg.lir().unwrap().clone().into_module();
    // exercise the bitmap with the verified width of this one-word state
    ir.meta.dense_key_bits = pkg.plan().schema.total_bits.bits();
    let module = warpspec_lir::GpuModule::try_from(warpspec_lir::verify(ir).unwrap()).unwrap();
    let model = Model::from_module(module, "Ring").unwrap();
    let kernels = compile(&device(), backend, &model, Program::Search, None).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let mut opts = options(&model);
    opts.dense = true;
    let dense = search::run(Admitted::check(&kernels).unwrap(), &opts).unwrap();
    assert!(dense.extra["dense"].is_object(), "{dense:?}");
    assert_eq!(drained(&dense), (4, 3, 3));
    for spill in [
        None,
        Some(SpillConfig {
            dir: dir.path().into(),
            ram: 1,
            threads: 1,
        }),
    ] {
        let tier = CompactOptions {
            buckets: 1024,
            spill,
        };
        let out = search::compact(Admitted::check(&kernels).unwrap(), &opts, &tier).unwrap();
        assert_eq!(out.extra["compact"]["buckets"], 1024);
        assert_eq!(out.extra["spill"].is_object(), tier.spill.is_some());
        assert_eq!(drained(&out), (4, 3, 3));
    }
}

fn full_table(backend: CudaCompiler) {
    let model = cuda::model(&package("Ring", RING, CFG)).unwrap();
    let kernels = compile(&device(), backend, &model, Program::Search, None).unwrap();
    let mut opts = options(&model);
    opts.slots = 1;
    opts.max_slots = 1;
    let start = Instant::now();
    let out = search::verdict(Admitted::check(&kernels).unwrap(), &opts).unwrap();
    assert!(start.elapsed() < Duration::from_secs(15));
    let (stop, distinct) = stopped(&out);
    assert_eq!(stop.err, search::ERR_TABLE_FULL);
    assert_eq!(
        LevelStop::try_from(stop).unwrap(),
        LevelStop::Capacity(CapacityKind::TableFull)
    );
    assert_eq!(distinct, 1);
}

/// A successor whose fingerprint traps stops the search, the liveness pass and the trace
/// kernels with the steps before it, as `metal_stops_at_a_successor_whose_fingerprint_traps`
/// checks on Metal. None takes it for a repeat of Init's state
fn state_without_a_key(backend: CudaCompiler) {
    let model = |live| {
        let verified = warpspec_lir::verify(trapped_key::module(live)).unwrap();
        let module = warpspec_lir::GpuModule::try_from(verified).unwrap();
        Model::from_module(module, "trapped_key").unwrap()
    };
    let m = model(false);
    let dev = device();
    let kernels = compile(&dev, backend, &m, Program::Search, None).unwrap();
    let opts = options(&m);
    let exact = search::run(Admitted::check(&kernels).unwrap(), &opts).unwrap();
    let Ended::Stopped { stop, partial } = &exact.ended else {
        panic!("the trapped key passed");
    };
    assert_eq!(stop.err, search::ERR_ENCODING);
    assert_eq!(partial.as_ref().map(|totals| totals.distinct), Some(1));
    let dir = tempfile::tempdir().unwrap();
    for spill in [
        None,
        Some(SpillConfig {
            dir: dir.path().into(),
            ram: 1,
            threads: 1,
        }),
    ] {
        let tier = CompactOptions {
            buckets: 1024,
            spill,
        };
        let out = search::compact(Admitted::check(&kernels).unwrap(), &opts, &tier).unwrap();
        assert_eq!(out.stop().map(|s| s.err), Some(search::ERR_ENCODING));
    }

    let mut tracer = Tracer::open(Admitted::check(&kernels).unwrap(), 0).unwrap();
    assert!(matches!(
        reconstruct(&mut tracer, Target::Invariant(1), 100),
        Err(warpspec_trace::search::Error::Evidence(_))
    ));
    let path = reconstruct_ordered(&mut tracer, 100).unwrap();
    assert_eq!(path.end, OrderedEnd::Successor);
    let results: Vec<_> = path.edges().map(|e| e.result.clone()).collect();
    assert_eq!(results, [Candidate::Trapped(vec![1])]);

    // only direct PTX has liveness kernels
    if backend == CudaCompiler::DirectPtx {
        let m = model(true);
        let kernels = live::compile_direct_live(&m, &dev.arch(), None).unwrap();
        let opts = live::Options {
            states: 2,
            edges: 1,
            deadlock: m.meta().check_deadlock,
            device: 0,
        };
        let out = live::run_cuda(Admitted::check(&kernels).unwrap(), &opts).unwrap();
        let live::Verdict::Stopped(stop) = out.verdict else {
            panic!("the liveness pass answered {:?}", out.verdict);
        };
        assert_eq!(stop.err, search::ERR_ENCODING);
    }
}

/// A level that holds a trap and a violation ends at the first of them in the order TLC checks
/// successors: a violation that comes first is reported, and a trap that comes first is never
/// taken for one, nor for a pass
fn trap_beside_a_violation(backend: CudaCompiler) {
    let dev = device();
    for pair in trap_order::LEVELS {
        let verified = warpspec_lir::verify(trap_order::module(trap_order::parent(pair))).unwrap();
        let module = warpspec_lir::GpuModule::try_from(verified).unwrap();
        let m = Model::from_module(module, "trap_order").unwrap();
        let kernels = compile(&dev, backend, &m, Program::Search, None).unwrap();
        let out = search::verdict(Admitted::check(&kernels).unwrap(), &options(&m)).unwrap();
        let (err, code) = trap_order::End::level(pair);
        let stop = out.stop().expect("neither a trap nor a violation passes");
        assert_eq!((stop.err, stop.inv), (err, code), "{pair:?}");

        let mut tracer = Tracer::open(Admitted::check(&kernels).unwrap(), 0).unwrap();
        let path = reconstruct_ordered(&mut tracer, 100).unwrap();
        assert_eq!(path.end, OrderedEnd::Successor, "{pair:?}");
        let last = path.edges().last().expect("a step").result.clone();
        let end = trap_order::End::first(pair);
        let violated =
            matches!(&last, Candidate::Kept { state, code: 1, .. } if *state == [end.state()]);
        let trapped = last == Candidate::Trapped(vec![end.state()]);
        assert_eq!(
            (violated, trapped),
            (end.code() == 1, end.code() != 1),
            "{pair:?}: {last:?}"
        );
    }
}

fn cli(spec: &Path, cache: &Path, backend: Option<&str>) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("check")
        .arg(spec)
        .args(["--gpu", "--json", "--cache-dir"])
        .arg(cache)
        .env_remove("WARPSPEC_NO_GPU")
        .env_remove("WARPSPEC_ARCH")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env_remove("WARPSPEC_CACHE_MAX");
    if let Some(b) = backend {
        cmd.env("WARPSPEC_CUDA_BACKEND", b);
    }
    cmd
}

fn json_of(cmd: &mut Command, expected: i32) -> Value {
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(expected), "{cmd:?}: {out:?}");
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["exit_code"], expected, "{v}");
    v
}

/// The CPU's report of a check whose GPU search met a failure it cannot settle
fn settled_on_cpu(cmd: &mut Command, expected: i32, blocker: &str) -> Value {
    let v = json_of(cmd, expected);
    assert_eq!(v["backend"], "cpu", "{v}");
    let gpu = &v["gpu_ineligible"];
    assert_eq!(
        json!([gpu["backend"], gpu["outcome"], gpu["blockers"][0]["kind"]]),
        json!(["cuda", "cpu_settled", blocker]),
        "{v}"
    );
    v
}

fn report(cmd: &mut Command, expected: i32) -> Value {
    let v = json_of(cmd, expected);
    if expected != 1 {
        assert_eq!(v["backend"], "gpu", "{v}");
        let dev = device();
        assert!(!dev.name().trim().is_empty());
        assert_eq!(v["device"], dev.name(), "{v}");
        assert!(v["gpu_ineligible"].is_null(), "{v}");
    }
    v
}

fn ring(dir: &Path, cfg: &str) -> std::path::PathBuf {
    let spec = dir.join("Ring.tla");
    fs::write(&spec, RING).unwrap();
    fs::write(spec.with_extension("cfg"), cfg).unwrap();
    spec
}

fn counts(v: &Value) -> Value {
    let s = match &v["stats"] {
        Value::Null => match &v["compiled_bfs"] {
            Value::Null => &v["stopped_bfs"],
            bfs => bfs,
        },
        stats => stats,
    };
    json!([s["generated"], s["distinct"], s["depth"], s["queue"]])
}

fn pruned_successor(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = ring(dir.path(), PRUNED);
    let v = report(&mut cli(&spec, dir.path(), Some(backend)), 12);
    assert_eq!(v["violation"]["property"], "Safe");
    assert_eq!(counts(&v), json!([3, 2, 2, 0]));
    let trace = v["trace"].as_array().unwrap();
    assert_eq!(trace.len(), 3);
    for (i, step) in trace.iter().enumerate() {
        assert_eq!(step["vars"]["x"], i);
        assert_eq!(step.get("pruned"), (i == 2).then_some(&Value::Bool(true)));
    }
    let area = if backend == "ptx" {
        "v1/ptx"
    } else {
        "v1/cuda"
    };
    assert!(
        fs::read_dir(dir.path().join(area)).unwrap().any(|e| e
            .unwrap()
            .path()
            .extension()
            .is_some_and(|e| e == "cubin"))
    );
}

fn wide(backend: &str) {
    const WIDE: &str = r"---- MODULE Wide ----
EXTENDS Naturals
VARIABLES a, b, c, d
Init == /\ a = 0 /\ b = 0 /\ c = 0 /\ d = 0
Next == /\ a' = a + 1 /\ b' = b + 2 /\ c' = c + 3 /\ d' = d + 4
Safe == d < 12
====
";
    const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT Safe\n";
    let pkg = pipeline::Fixture::load("Wide", WIDE, CONFIG)
        .unwrap()
        .compile(
            CompileRequest::verdict(CompileTarget::Gpu),
            CompileOptions {
                int_bits: Some(32),
                ..Default::default()
            },
        )
        .unwrap();
    assert_eq!(pkg.layout().words(), 2);
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Wide.tla");
    fs::write(&spec, WIDE).unwrap();
    fs::write(spec.with_extension("cfg"), CONFIG).unwrap();
    let v = report(
        cli(&spec, dir.path(), Some(backend)).args(["--int-bits", "32"]),
        12,
    );
    assert_eq!(v["violation"]["property"], "Safe");
    assert_eq!(counts(&v), json!([4, 4, 4, 0]));
    let trace = v["trace"].as_array().unwrap();
    assert_eq!(trace.len(), 4);
    for (i, step) in trace.iter().enumerate() {
        assert_eq!(step["vars"], json!({"a": i, "b": i*2, "c": i*3, "d": i*4}));
    }
}

/// The regression specs the liveness pass checks: the spec, its cfg, and the PROPERTY that
/// fails, if any
const LIVE: [(&str, &str, Option<&str>); 7] = [
    ("LiveCounter", "LiveCounter", None),
    ("LiveStrong", "LiveStrong", None),
    ("LiveStrong", "LiveWeak", Some("EventuallyHit")),
    ("LiveCounter", "LiveCounterStaysLow", Some("StaysLow")),
    ("LiveLoop", "LiveLoop", Some("BackHome")),
    ("LiveIdle", "LiveIdle", Some("ReachesTwo")),
    ("LiveTerm", "LiveTermEachDone", Some("EachDone")),
];

/// The GPU gives a temporal PROPERTY the verdict, counts and closed trace the interpreter
/// does, which admits the cycle the GPU found by its own rules, and leaves a PROPERTY that
/// fails on a step to the CPU
fn liveness(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let regress = Path::new(env!("CARGO_MANIFEST_DIR")).join("specs/regress");
    let command = |spec: &str, cfg: &str| {
        let spec = regress.join(spec).with_extension("tla");
        let mut cmd = cli(&spec, dir.path(), Some(backend));
        cmd.arg(regress.join(cfg).with_extension("cfg"));
        cmd
    };
    for (spec, cfg, violated) in LIVE {
        let v = report(
            &mut command(spec, cfg),
            if violated.is_some() { 13 } else { 0 },
        );
        let mut cpu = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cpu.arg("check")
            .arg(regress.join(spec).with_extension("tla"))
            .arg(regress.join(cfg).with_extension("cfg"))
            .args(["--cpu-backend", "interp", "--json"]);
        let want: Value = serde_json::from_slice(&cpu.output().unwrap().stdout).unwrap();
        assert_eq!(want["backend"], "cpu", "{want}");
        assert_eq!(counts(&v), counts(&want), "{cfg}: {v}");
        assert_eq!(v["exit_code"], want["exit_code"], "{cfg}");
        let Some(property) = violated else {
            assert!(v["violation"].is_null(), "{cfg}: {v}");
            continue;
        };
        for r in [&v, &want] {
            assert_eq!(r["violation"]["kind"], "temporal", "{cfg}: {r}");
            assert_eq!(r["violation"]["property"], property, "{cfg}: {r}");
        }
        // either cycle is a counterexample, and the interpreter admits only one it checked
        let cycle = v["lasso_trace"]["cycle"].as_array().unwrap();
        assert!(!cycle.is_empty(), "{cfg}: {v}");
        assert_eq!(v["violation"]["lasso"]["cycle"], cycle.len(), "{cfg}: {v}");
        assert!(v["lasso_trace"]["back_to"]["state"].is_u64(), "{cfg}: {v}");
    }
    let v = settled_on_cpu(
        &mut command("LiveCounter", "LiveCounterAction"),
        13,
        "liveness",
    );
    assert_eq!(v["violation"]["kind"], "action", "{v}");
    assert_eq!(v["violation"]["property"], "OnlyInc", "{v}");
}

/// `--gpu` gives no answer for a PROPERTY a finite behavior violates, which TLC reports from its
/// search at (2, 2) with the trace `x = 0`, and still checks the PROPERTIES only a cycle violates
fn finite_failure(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let check = |name: &str, prop: &str, exit: i32| {
        let spec = dir.path().join(name).with_extension("tla");
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
             Next == x < 3 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nProp == {prop}\n====\n"
        );
        fs::write(&spec, text).unwrap();
        let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        fs::write(spec.with_extension("cfg"), cfg).unwrap();
        report(&mut cli(&spec, dir.path(), Some(backend)), exit)
    };
    let v = check("FiniteFails", "~<>(x = 0)", 1);
    assert_eq!(v["result"], "stopped", "{v}");
    for part in ["stats", "trace", "lasso_trace", "violation"] {
        assert!(v[part].is_null(), "{part}: {v}");
    }
    assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
    assert_eq!(
        v["gpu_ineligible"]["blockers"][0]["kind"], "liveness",
        "{v}"
    );
    let v = check("CycleHolds", "<>(x = 0)", 0);
    assert!(v["violation"].is_null(), "{v}");
    assert_eq!(counts(&v), json!([4, 4, 4, 0]), "{v}");
    let v = check("CycleFails", "[]<>(x = 0)", 13);
    assert_eq!(v["violation"]["kind"], "temporal", "{v}");
    assert_eq!(v["violation"]["property"], "Prop", "{v}");
    assert_eq!(counts(&v), json!([4, 4, 4, 0]), "{v}");
}

fn write_spec(dir: &Path, name: &str, tla: &str, cfg: &str) -> std::path::PathBuf {
    let spec = dir.join(format!("{name}.tla"));
    fs::write(&spec, tla).unwrap();
    fs::write(spec.with_extension("cfg"), cfg).unwrap();
    spec
}

/// Duplicate VIEW keys in Init: CUDA (Direct PTX & NVRTC) must seed Init in exact Init order
/// so state 0 `(x = 0, h = 0)` wins `VIEW = 0` deterministically, matching 1-worker TLC
fn view_dup_init(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let tla_a = "---- MODULE ViewDupInitA ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h \\in 0..7
Next == IF h = 0 THEN x < 2 /\\ x' = x + 1 /\\ h' = 0 ELSE x < 1 /\\ x' = x + 1 /\\ h' = h
View == x
Inv == x < 2
====
";
    let spec_a = write_spec(dir.path(), "ViewDupInitA", tla_a, cfg);
    let v = report(&mut cli(&spec_a, dir.path(), Some(backend)), 12);
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(counts(&v), json!([10, 3, 3, 0]), "{v}");
    let trace_a: Vec<Value> = v["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["vars"].clone())
        .collect();
    assert_eq!(
        trace_a,
        [
            json!({"h": 0, "x": 0}),
            json!({"h": 0, "x": 1}),
            json!({"h": 0, "x": 2}),
        ],
        "{v}"
    );

    let tla_b = "---- MODULE ViewDupInitB ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h \\in 0..7
Next == IF h = 0 THEN x < 2 /\\ x' = x + 1 /\\ h' = 0 ELSE x < 1 /\\ x' = x + 1 /\\ h' = h
View == x
Inv == h = 0
====
";
    let spec_b = write_spec(dir.path(), "ViewDupInitB", tla_b, cfg);
    let v = report(&mut cli(&spec_b, dir.path(), Some(backend)), 0);
    assert!(v["violation"].is_null(), "{v}");
    assert_eq!(counts(&v), json!([10, 3, 3, 0]), "{v}");

    let tla_f0 = "---- MODULE ViewDupInitFail0 ----
EXTENDS Integers
VARIABLES x, h
Init == x = 0 /\\ h \\in 0..7
Next == x' = x /\\ h' = h
View == x
Inv == h # 0
====
";
    let spec_f0 = write_spec(dir.path(), "ViewDupInitFail0", tla_f0, cfg);
    let v = report(&mut cli(&spec_f0, dir.path(), Some(backend)), 12);
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    let trace_f0: Vec<Value> = v["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["vars"].clone())
        .collect();
    assert_eq!(trace_f0, [json!({"h": 0, "x": 0})], "{v}");
}

/// Asymmetric VIEW collisions at depth >= 1: CUDA (Direct PTX & NVRTC) must pick the earliest
/// `(parent_idx, succ_ord)` representative deterministically, matching 1-worker TLC, and keep
/// GPU liveness under VIEW refused
fn view_asym(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let tla_a = "---- MODULE ViewAsymA ----
EXTENDS Integers
VARIABLES x, y, h
Init == x = 0 /\\ y = 0 /\\ h = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in 0..7 /\\ h' = 0)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y + 8)
  \\/ (x = 2 /\\ h = 0 /\\ x' = 3 /\\ y' = 0 /\\ h' = 0)
  \\/ (x = 2 /\\ h > 0 /\\ x' = 2 /\\ y' = 0 /\\ h' = h)
View == <<x, y>>
Inv == x < 3
====
";
    let spec_a = write_spec(dir.path(), "ViewAsymA", tla_a, cfg);
    let v = report(&mut cli(&spec_a, dir.path(), Some(backend)), 12);
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(counts(&v), json!([26, 11, 4, 0]), "{v}");
    let trace_a: Vec<Value> = v["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["vars"].clone())
        .collect();
    assert_eq!(
        trace_a,
        [
            json!({"h": 0, "x": 0, "y": 0}),
            json!({"h": 0, "x": 1, "y": 0}),
            json!({"h": 0, "x": 2, "y": 0}),
            json!({"h": 0, "x": 3, "y": 0}),
        ],
        "{v}"
    );

    let tla_b = "---- MODULE ViewAsymB ----
EXTENDS Integers
VARIABLES x, y, h
Init == x = 0 /\\ y = 0 /\\ h = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in 0..7 /\\ h' = 0)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y)
  \\/ (x = 1 /\\ x' = 2 /\\ y' = 0 /\\ h' = y + 8)
  \\/ (x = 2 /\\ h = 0 /\\ x' = 3 /\\ y' = 0 /\\ h' = 0)
  \\/ (x = 2 /\\ h > 0 /\\ x' = 2 /\\ y' = 0 /\\ h' = h)
View == <<x, y>>
Inv == h = 0
====
";
    let spec_b = write_spec(dir.path(), "ViewAsymB", tla_b, cfg);
    let v = report(&mut cli(&spec_b, dir.path(), Some(backend)), 0);
    assert!(v["violation"].is_null(), "{v}");
    assert_eq!(counts(&v), json!([26, 11, 4, 0]), "{v}");

    let live_tla = "---- MODULE ViewLiveRefused ----
EXTENDS Naturals
VARIABLES x, h
Init == x = 0 /\\ h = 0
Next == x' = (x + 1) % 3 /\\ h' \\in 0..1
View == x
Ends == <>(x = 2)
====
";
    let live_cfg = "INIT Init\nNEXT Next\nVIEW View\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n";
    let live_spec = write_spec(dir.path(), "ViewLiveRefused", live_tla, live_cfg);
    let v = report(&mut cli(&live_spec, dir.path(), Some(backend)), 1);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
    assert_eq!(
        v["gpu_ineligible"]["blockers"][0]["kind"], "liveness",
        "{v}"
    );
    assert!(v["stats"].is_null(), "{v}");
}

/// Asymmetric `VIEW` + `SYMMETRY` combined: two distinct depth-1 frontier states collide into
/// one view/symmetry equivalence class at depth 2, so CUDA (Direct PTX & NVRTC) must pick the
/// earliest representative deterministically, matching 1-worker TLC
fn view_symmetry_asym(backend: &str) {
    const VIEW_SYM_ASYM_A: &str = "---- MODULE ViewSymAsymA ----
EXTENDS Naturals, TLC
CONSTANTS P1, P2
VARIABLES f, h
Proc == {P1, P2}
Swap == Permutations(Proc)
Init == f = [p \\in Proc |-> 0] /\\ h = 0
Next ==
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 1] /\\ h' = 0)
  \\/ (f[P1] = 2 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 2] /\\ h' = 1)
  \\/ (f[P1] = 2 /\\ f[P2] = 1 /\\ h = 0 /\\ f' = [p \\in Proc |-> 2] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 2 /\\ h = 1 /\\ f' = f /\\ h' = h)
View == f
Inv == f[P1] >= f[P2] /\\ h = 0
====
";
    const VIEW_SYM_ASYM_B: &str = "---- MODULE ViewSymAsymB ----
EXTENDS Naturals, TLC
CONSTANTS P1, P2
VARIABLES f, h
Proc == {P1, P2}
Swap == Permutations(Proc)
Init == f = [p \\in Proc |-> 0] /\\ h = 0
Next ==
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 0 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 0] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 2 ELSE 1] /\\ h' = 0)
  \\/ (f[P1] = 2 /\\ f[P2] = 0 /\\ f' = [p \\in Proc |-> IF p = P1 THEN 1 ELSE 2] /\\ h' = 1)
  \\/ (f[P1] = 2 /\\ f[P2] = 1 /\\ h = 0 /\\ f' = [p \\in Proc |-> 2] /\\ h' = 0)
  \\/ (f[P1] = 1 /\\ f[P2] = 2 /\\ h = 1 /\\ f' = f /\\ h' = h)
View == f
Inv == ~(f[P1] = 2 /\\ f[P2] = 2)
====
";
    const VIEW_SYM_CFG: &str = "CONSTANTS P1 = P1 P2 = P2
INIT Init
NEXT Next
SYMMETRY Swap
VIEW View
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
    let dir = tempfile::tempdir().unwrap();

    // Case A: TLC exit=0, 6 generated, 5 distinct, depth 4
    let spec_a = write_spec(dir.path(), "ViewSymAsymA", VIEW_SYM_ASYM_A, VIEW_SYM_CFG);
    let v = report(&mut cli(&spec_a, dir.path(), Some(backend)), 0);
    assert!(v["violation"].is_null(), "{v}");
    assert_eq!(counts(&v), json!([6, 5, 4, 0]), "{v}");

    // Case B: TLC exit=12, 6 generated, 5 distinct, depth 4, exact 4-state trace
    let spec_b = write_spec(dir.path(), "ViewSymAsymB", VIEW_SYM_ASYM_B, VIEW_SYM_CFG);
    let v = report(&mut cli(&spec_b, dir.path(), Some(backend)), 12);
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(counts(&v), json!([6, 5, 4, 0]), "{v}");
    let trace_b: Vec<Value> = v["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["vars"].clone())
        .collect();
    assert_eq!(
        trace_b,
        [
            json!({"f": {"P1": 0, "P2": 0}, "h": 0}),
            json!({"f": {"P1": 1, "P2": 0}, "h": 0}),
            json!({"f": {"P1": 2, "P2": 1}, "h": 0}),
            json!({"f": {"P1": 2, "P2": 2}, "h": 0}),
        ],
        "{v}"
    );
}

/// Successor `ViewEvalError`: `VIEW` succeeds on `Init` and depths 1..3, then raises on
/// successor `x = 4`. CUDA stops at the erroring level with `ERR_ENCODING`, and the CPU
/// settles the check on TLC's exit 75, counts and trace
fn view_successor_eval_error(compiler: CudaCompiler, backend: &str) {
    const VIEW_EVAL_ERROR_SUCC: &str = "---- MODULE ViewEvalErrorSucc ----
EXTENDS Naturals
VARIABLES x, steps
Init == x = 0 /\\ steps = 0
Next == x < 5 /\\ x' = x + 1 /\\ steps' = steps + 1
Weight == [i \\in 0..3 |-> i * 10]
View == Weight[x]
====
";
    const VIEW_EVAL_ERROR_SUCC_CFG: &str =
        "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n";

    let pkg = package(
        "ViewEvalErrorSucc",
        VIEW_EVAL_ERROR_SUCC,
        VIEW_EVAL_ERROR_SUCC_CFG,
    );
    let model = cuda::model(&pkg).unwrap();
    assert!(model.meta().view && !model.meta().view_init_error);
    let kernels = compile(&device(), compiler, &model, Program::Search, None).unwrap();
    let searched = search::verdict(Admitted::check(&kernels).unwrap(), &options(&model)).unwrap();
    let (stop, distinct) = stopped(&searched);
    assert_eq!((stop.err, distinct), (search::ERR_ENCODING, 4));

    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        dir.path(),
        "ViewEvalErrorSucc",
        VIEW_EVAL_ERROR_SUCC,
        VIEW_EVAL_ERROR_SUCC_CFG,
    );
    // --gpu and the default backend (tier 0 off, so the GPU goes first) both settle on TLC's
    // exit 75, counts and trace
    let mut auto = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    auto.arg("check")
        .arg(&spec)
        .args(["--json", "--cache-dir"])
        .arg(dir.path())
        .env("WARPSPEC_TIER0", "off")
        .env_remove("WARPSPEC_NO_GPU")
        .env_remove("WARPSPEC_ARCH")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env("WARPSPEC_CUDA_BACKEND", backend);
    for cmd in [&mut cli(&spec, dir.path(), Some(backend)), &mut auto] {
        let v = settled_on_cpu(cmd, 75, "unsupported_construct");
        assert_eq!(v["result"], "error", "{v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{v}");
        assert_eq!(v["error"]["action"], "Next", "{v}");
        assert_eq!(counts(&v), json!([5, 4, 4, 0]), "{v}");
        let trace: Vec<Value> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["vars"].clone())
            .collect();
        assert_eq!(
            trace,
            [
                json!({"steps": 0, "x": 0}),
                json!({"steps": 1, "x": 1}),
                json!({"steps": 2, "x": 2}),
                json!({"steps": 3, "x": 3}),
            ],
            "{v}"
        );
    }
}

/// Two counters stepping from 0 to 255. TLC generates 130,561 states, 65,536 distinct, to depth
/// 511, and under [`GRID_FAILS`] stops at the 21st state of a behavior
const GRID: &str = "---- MODULE Grid ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < 255 /\\ x' = x + 1 /\\ y' = y
        \\/ y < 255 /\\ y' = y + 1 /\\ x' = x
Inv == x + y < 20
====
";
const GRID_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
const GRID_FAILS: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";

/// Each option that sizes a GPU search keeps TLC's counts and shows in the report
fn sized_searches(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(dir.path(), "Grid", GRID, GRID_CFG);
    let spill = dir.path().join("runs");
    fs::create_dir(&spill).unwrap();
    let passes = |flags: &[&str]| {
        let v = report(cli(&spec, dir.path(), Some(backend)).args(flags), 0);
        assert_eq!(
            counts(&v),
            json!([130_561, 65_536, 511, 0]),
            "{flags:?}: {v}"
        );
        v["runner"]["extra"].clone()
    };

    assert!(passes(&[])["dense"].is_object());
    assert!(passes(&["--no-dense-bitmap"])["dense"].is_null());

    let fixed = passes(&["--slots", "2^18", "--frontier", "2^12"]);
    assert!(fixed["dense"].is_null(), "{fixed}");
    assert_eq!(fixed["slots"], 1 << 18, "{fixed}");
    assert_eq!(fixed["frontier"], 1 << 12, "{fixed}");

    let compact = passes(&["--compact", "2^14", "--slots", "2^16", "--frontier", "2^12"]);
    assert_eq!(compact["compact"]["buckets"], 1 << 14, "{compact}");
    assert!(compact["spill"].is_null(), "{compact}");

    let tier = spill.to_str().unwrap();
    let spilled = passes(&[
        "--compact",
        "1024",
        "--slots",
        "2^16",
        "--frontier",
        "2^12",
        "--spill",
        tier,
        "--spill-ram",
        "64K",
        "--threads",
        "2",
    ]);
    assert!(
        spilled["spill"]["flushes"].as_u64().unwrap() > 4,
        "{spilled}"
    );
    assert!(
        spilled["spill"]["file_runs"].as_u64().unwrap() > 0,
        "{spilled}"
    );
    assert_eq!(fs::read_dir(&spill).unwrap().count(), 0);
}

/// A buffer an option fixes too small stops the check soon, naming the option
fn sized_searches_fill(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(dir.path(), "Grid", GRID, GRID_CFG);
    for (flags, full, sized_by) in [
        (&["--slots", "1000"][..], "table_full", "--slots"),
        (&["--frontier", "16"], "frontier_full", "--frontier"),
        (
            &["--compact", "1024", "--slots", "2^16", "--frontier", "2^12"],
            "compact_set_full",
            "--compact",
        ),
    ] {
        // the kernels are in the cache after the first check, so the time is the search's
        report(cli(&spec, dir.path(), Some(backend)).args(flags), 1);
        let start = Instant::now();
        let v = report(cli(&spec, dir.path(), Some(backend)).args(flags), 1);
        assert!(start.elapsed() < Duration::from_secs(15), "{flags:?}");
        assert_eq!(v["result"], "stopped", "{flags:?}: {v}");
        assert!(
            v["stats"].is_null() && v["trace"].is_null(),
            "{flags:?}: {v}"
        );
        let blocker = &v["gpu_ineligible"]["blockers"][0];
        assert_eq!(blocker["kind"], "capacity", "{flags:?}: {v}");
        assert_eq!(
            blocker["reason"],
            format!("GPU search reached its {full} capacity limit"),
            "{flags:?}: {v}"
        );
        assert_eq!(
            blocker["subject"],
            json!({"kind": "flag", "name": sized_by}),
            "{flags:?}: {v}"
        );
    }
}

/// A violation a compact or spilled search finds has the trace of the plain one
fn sized_searches_fail(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(dir.path(), "Grid", GRID, GRID_FAILS);
    let spill = dir.path().join("runs");
    fs::create_dir(&spill).unwrap();
    let tier = spill.to_str().unwrap();
    let fails = |flags: &[&str]| {
        let v = report(cli(&spec, dir.path(), Some(backend)).args(flags), 12);
        assert_eq!(v["violation"]["property"], "Inv", "{flags:?}: {v}");
        v
    };
    let plain = fails(&[]);
    assert_eq!(plain["trace"].as_array().map(Vec::len), Some(21), "{plain}");
    for flags in [
        &["--slots", "2^18"][..],
        &["--compact", "1024"],
        &["--compact", "1024", "--spill", tier, "--spill-ram", "64K"],
    ] {
        let v = fails(flags);
        assert_eq!(v["trace"], plain["trace"], "{flags:?}");
        assert_eq!(counts(&v), counts(&plain), "{flags:?}");
    }
    // the limit hides the trace, and the GPU still finds the failure by it
    let hidden = fails(&["--trace-limit", "1"]);
    assert!(hidden["trace"].is_null(), "{hidden}");
    assert_eq!(hidden["backend"], plain["backend"], "{hidden}");
    assert_eq!(counts(&hidden), counts(&plain), "{hidden}");
}

/// `--gpu-device` picks a GPU by number, and a number past the last one is refused by name
fn device_number(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = ring(dir.path(), CFG);
    let v = report(
        cli(&spec, dir.path(), Some(backend)).args(["--gpu-device", "0"]),
        0,
    );
    assert_eq!(counts(&v), json!([4, 3, 3, 0]), "{v}");
    let v = report(
        cli(&spec, dir.path(), Some(backend)).args(["--gpu-device", "999"]),
        1,
    );
    assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");
    let blocker = &v["gpu_ineligible"]["blockers"][0];
    assert_eq!(blocker["kind"], "device", "{v}");
    assert_eq!(
        blocker["subject"],
        json!({"kind": "flag", "name": "--gpu-device"}),
        "{v}"
    );
}

/// `--build-only` leaves the kernels in the cache for the check and for its walks
fn built_ahead(backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = ring(dir.path(), CFG);
    let kernels = || {
        let area = if backend == "ptx" {
            "v1/ptx"
        } else {
            "v1/cuda"
        };
        fs::read_dir(dir.path().join(area)).unwrap().count()
    };
    let check = |flags: &[&str], exit| {
        let out = cli(&spec, dir.path(), Some(backend))
            .args(flags)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{flags:?}: {out:?}");
    };
    let walks = ["--simulate", "--num-traces", "8", "--depth", "4"];
    check(&["--build-only"], 0);
    let searched = kernels();
    assert!(searched > 0);
    check(&[], 0);
    assert_eq!(kernels(), searched, "the check built its kernels again");
    check(&[&walks[..], &["--build-only"]].concat(), 0);
    let walked = kernels();
    assert!(walked > searched);
    check(&walks, 0);
    assert_eq!(kernels(), walked, "the walks built their kernels again");
}

macro_rules! matrix {
    ($name:ident, $backend:expr) => {
        mod $name {
            use super::*;
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn build_only_and_rebuild() {
                build_only($backend);
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn dense_compact_and_spill() {
                storage($backend);
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn fixed_table_fills() {
                full_table($backend);
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn sizing_options_keep_tlc_counts() {
                sized_searches(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn a_full_buffer_names_its_option() {
                sized_searches_fill(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn a_compact_violation_has_the_plain_trace() {
                sized_searches_fail(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn a_gpu_is_picked_by_number() {
                device_number(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn kernels_built_ahead_are_reused() {
                built_ahead(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn a_state_without_a_key_keeps_its_steps() {
                state_without_a_key($backend);
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn a_trap_beside_a_violation_keeps_their_order() {
                trap_beside_a_violation($backend);
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn initial_endpoint() {
                let result = fixture::initial(&device(), $backend).unwrap();
                assert_eq!(result["violation"]["name"], "Inv");
                assert_eq!(result["trace"], json!([{"action":"Initial predicate","pruned":true,"state":1,"tla":{"x":"1"},"vars":{"x":1}}]));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn successor_endpoint() {
                pruned_successor(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn wide_trace() {
                wide(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn temporal_properties() {
                liveness(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn finite_property_failure() {
                finite_failure(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn view_dup_init_matches_tlc() {
                view_dup_init(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn view_asym_matches_tlc() {
                view_asym(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn view_symmetry_asym_matches_tlc() {
                view_symmetry_asym(stringify!($name));
            }
            #[test]
            #[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
            fn view_successor_eval_error_matches_tlc() {
                view_successor_eval_error($backend, stringify!($name));
            }
        }
    };
}
matrix!(ptx, CudaCompiler::DirectPtx);
matrix!(nvrtc, CudaCompiler::Nvrtc);

#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
fn installed_nvrtc_supports_the_device() {
    let dev = device();
    let (major, minor) = dev.compute_capability();
    let capability = u32::try_from(major * 10 + minor).unwrap();
    assert_eq!(dev.arch(), format!("sm_{capability}"));
    let compiler = Nvrtc::for_device(&dev).expect("NVRTC with matching builtins");
    assert!(compiler.supported_archs().unwrap().contains(&capability));
    assert!(!compiler.builtins.is_empty());
}

#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
fn unset_selects_direct_ptx_and_missing_nvrtc_never_changes_a_forced_backend() {
    for backend in [None, Some("ptx"), Some("nvrtc")] {
        let dir = tempfile::tempdir().unwrap();
        let spec = ring(dir.path(), CFG);
        let mut cmd = cli(&spec, dir.path(), backend);
        cmd.env("WARPSPEC_NVRTC", dir.path().join("missing.so"));
        if backend == Some("nvrtc") {
            let v = report(&mut cmd, 1);
            assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");
            assert_eq!(v["result"], "stopped");
            assert!(v["stats"].is_null() && v["trace"].is_null());
            assert!(!dir.path().join("v1/ptx").exists());
            assert!(!dir.path().join("v1/cuda").exists());
        } else {
            let v = report(&mut cmd, 0);
            assert_eq!(counts(&v), json!([4, 3, 3, 0]));
            assert!(v["trace"].is_null());
            assert!(dir.path().join("v1/ptx").is_dir());
            assert!(!dir.path().join("v1/cuda").exists());
        }
    }
}

#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
fn invalid_compilers_are_usage_errors() {
    let dir = tempfile::tempdir().unwrap();
    for bad in ["unknown", "pt x", "nvr\ttc"] {
        let v = report(&mut cli(&ring(dir.path(), CFG), dir.path(), Some(bad)), 1);
        assert_eq!(v["error"]["kind"], "usage");
        assert!(v["backend"].is_null() && v["stats"].is_null());
    }
}
