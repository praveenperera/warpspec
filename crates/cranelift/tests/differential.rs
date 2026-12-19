//! The Cranelift build of a model against rustc's build of the same file, entry point by entry
//! point, on reachable states and on those states with random bits flipped (which break
//! invariants and encodings, so every path of `invariants_hold` and `successors` runs)

#[path = "support/source.rs"]
pub mod source;

use std::panic::{AssertUnwindSafe, catch_unwind};

use warpspec_cranelift::{CompiledModel, CompiledProbe, StateBuf};

#[rustfmt::skip]
#[path = "../../../model/gen/ewd998_n3.rs"]
mod ewd998_n3;
#[rustfmt::skip]
#[path = "../../../model/gen/kvs_medium.rs"]
mod kvs_medium;
#[rustfmt::skip]
#[path = "../../../model/gen/kvs_small.rs"]
mod kvs_small;
#[rustfmt::skip]
#[path = "../../../model/gen/lm_c8.rs"]
mod lm_c8;
#[rustfmt::skip]
#[path = "../../../model/gen/pc_a4.rs"]
mod pc_a4;
#[rustfmt::skip]
#[path = "../../../model/gen/trace_wideseq.rs"]
mod trace_wideseq;
#[rustfmt::skip]
#[path = "../../../model/gen/voting.rs"]
mod voting;

/// What a state gives under one build: fingerprint, its second hash, invariant code,
/// successors generated, the sink's count and overflow flag, and the emitted states
type Outcome = (u64, u64, u32, u32, u64, bool, Vec<u64>);

macro_rules! rustc_build {
    ($m:ident) => {
        |s: &[u64]| -> Option<Outcome> {
            let st: $m::State = s.try_into().expect("a state");
            catch_unwind(AssertUnwindSafe(|| {
                struct K(StateBuf);
                impl $m::Sink for K {
                    fn generated(&mut self) {
                        self.0.generated();
                    }
                    fn emit(&mut self, s: &$m::State) {
                        self.0.push(s);
                    }
                    fn overflow(&mut self) {
                        self.0.overflow();
                    }
                    // the JIT build has no pruned event, as a model library has none, so the rustc
                    // build it is compared with skips those checks too
                    const PRUNED: bool = false;
                    fn pruned(&mut self, _: u32) {}
                }
                let mut k = K(StateBuf::new($m::W));
                let n = $m::successors(&st, &$m::Params, &mut k);
                (
                    $m::fingerprint(&st),
                    $m::fingerprint_hi(&st),
                    $m::invariants_hold(&st, &$m::Params),
                    n,
                    k.0.generated_count(),
                    k.0.overflowed(),
                    k.0.words().to_vec(),
                )
            }))
            .ok()
        }
    };
}

/// A small deterministic generator, so a failure reproduces
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn jit_outcome(m: &CompiledProbe, s: &[u64]) -> Outcome {
    let mut out = StateBuf::new(m.words());
    let n = m.successors(s, &mut out);
    (
        m.fingerprint(s),
        m.fingerprint_hi(s)
            .expect("a generated model's build exports fingerprint_hi"),
        m.invariants_hold(s),
        n,
        out.generated_count(),
        out.overflowed(),
        out.words().to_vec(),
    )
}

/// The first `limit` reachable states in BFS order
fn reachable(m: &CompiledProbe, limit: usize) -> Vec<Vec<u64>> {
    let mut seen = std::collections::HashSet::new();
    let mut all: Vec<Vec<u64>> = Vec::new();
    for s in m.meta().init.chunks_exact(m.words()) {
        if seen.insert(s.to_vec()) {
            all.push(s.to_vec());
        }
    }
    let mut i = 0;
    let mut out = StateBuf::new(m.words());
    while i < all.len() && all.len() < limit {
        out.clear();
        m.successors(&all[i].clone(), &mut out);
        for t in out.states() {
            if all.len() < limit && seen.insert(t.to_vec()) {
                all.push(t.to_vec());
            }
        }
        i += 1;
    }
    all
}

fn compare(name: &str, rustc: impl Fn(&[u64]) -> Option<Outcome>) {
    let m = CompiledProbe::compile(&source::probe(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let states = reachable(&m, 3000);
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let (mut checked, mut failing, mut skipped) = (0u32, 0u32, 0u32);
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    for s in &states {
        for flips in 0..4 {
            let mut t = s.clone();
            for _ in 0..flips {
                let bit = rng.next() as usize % (64 * t.len());
                t[bit / 64] ^= 1 << (bit % 64);
            }
            // rustc's debug build panics where release wraps, and on an index a broken
            // state sends out of bounds; those states are left out
            let Some(want) = rustc(&t) else {
                skipped += 1;
                continue;
            };
            let got = jit_outcome(&m, &t);
            if got != want {
                std::panic::set_hook(prev);
                panic!("{name}: state {t:x?}: cranelift {got:?}, rustc {want:?}");
            }
            checked += 1;
            failing += u32::from(want.2 != 0);
        }
    }
    std::panic::set_hook(prev);
    eprintln!("{name}: {checked} states agree ({failing} break an invariant), {skipped} skipped");
    assert!(failing > 0, "{name}: no state broke an invariant");
    assert!(checked > 1000, "{name}: too few states compared");
}

#[test]
fn ewd998_n3_agrees_with_rustc() {
    compare("ewd998_n3", rustc_build!(ewd998_n3));
}

#[test]
fn kvs_small_agrees_with_rustc() {
    compare("kvs_small", rustc_build!(kvs_small));
}

#[test]
fn kvs_medium_agrees_with_rustc() {
    compare("kvs_medium", rustc_build!(kvs_medium));
}

/// A sequence held in four words, `[u64; 4]`, through the helpers the model defines
#[test]
fn trace_wideseq_agrees_with_rustc() {
    compare("trace_wideseq", rustc_build!(trace_wideseq));
}

#[test]
fn lm_c8_agrees_with_rustc() {
    compare("lm_c8", rustc_build!(lm_c8));
}

#[test]
fn pc_a4_agrees_with_rustc() {
    compare("pc_a4", rustc_build!(pc_a4));
}

#[test]
fn voting_agrees_with_rustc() {
    compare("voting", rustc_build!(voting));
}

#[path = "../../ptx/fixtures/calls/outlined.rs"]
mod outlined;
#[path = "differential/walk.rs"]
mod walk;

use std::{fs, path::Path, process::Command};
use warpspec_cranelift::{FirstFailure, Hosts, LiveModel, TracedModel};
use warpspec_lir::{VerifiedModule, verify_probe};

fn jit_graph(module: &VerifiedModule) -> String {
    let hosts = Hosts::new(module, None);
    let jit = CompiledModel::compile_in(module, &hosts).unwrap();
    let trace = TracedModel::compile_with(module, &hosts).unwrap();
    let live = LiveModel::compile_with(module, &hosts).unwrap();
    let init = jit
        .meta()
        .init
        .chunks_exact(jit.words())
        .map(<[u64]>::to_vec)
        .collect();
    walk::walk(init, jit.meta().init_generated, |s, init| {
        let mut out = StateBuf::new(jit.words());
        let mut row = walk::Row {
            hash: jit.fingerprint(s),
            invariant: jit.invariants_hold(s),
            count: jit.successors(s, &mut out),
            generated: out.generated_count(),
            states: out.states().map(<[u64]>::to_vec).collect(),
            overflows: out.overflow_count(),
            pruned: out.pruned().iter().map(|p| p.code).collect(),
            ..walk::Row::default()
        };
        trace.traced_successors(s, &mut |k, t| row.trace.push((k, t.to_vec())));
        row.fault = trace.first_failure(s, None).map(|f| match f {
            FirstFailure::Overflow {
                slot,
                fault,
                site,
                it,
            } => (slot, fault.to_code(), site, it),
            FirstFailure::Pruned { .. } => unreachable!("no pruned code requested"),
        });
        if let Some(live) = &live {
            let mut bits = vec![0; live.state_words()];
            row.atoms.push((live.live_state(s, init, &mut bits), bits));
            for t in &row.states {
                let mut bits = vec![0; live.step_words()];
                row.atoms
                    .push((live.live_step(s, t, true, &mut bits), bits));
            }
        }
        row
    })
}

fn run(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn feature(stem: &str, int_bits: Option<u32>, handles: &[&str]) {
    use warpspec_gen::pipeline::CompileOptions;
    use warpspec_lir::rust_emit::{RunnerSource, emit_runner};

    let dir = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let package = source::compile(
        stem,
        None,
        source::VERDICT,
        CompileOptions {
            int_bits,
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| panic!("{stem}: {e}"));
    let module = package.lir().expect("verdict");
    // packed graphs need the shared trace walks but not the runner's variable decoders
    let (rust, reference) =
        if module.intern.is_some() || !matches!(module.live, warpspec_lir::ir::Liveness::Off) {
            (
                emit_runner(
                    module,
                    &RunnerSource {
                        header: &[],
                        layout: &package.layout().unwrap(),
                    },
                )
                .unwrap()
                .code,
                "differential/reference.rs",
            )
        } else {
            use warpspec_lir::rust_emit::{RustOptions, emit_rust_with};
            let options = RustOptions {
                emit_pruned_trace: false,
                ..Default::default()
            };
            (
                emit_rust_with(module, &options).unwrap().code,
                "support/packed.rs",
            )
        };
    let rustc = || {
        let mut cmd = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
        cmd.current_dir(dir.path())
            .args(["--edition=2024", "-C", "overflow-checks=off"]);
        cmd
    };
    let mut build = rustc();
    if reference == "support/packed.rs"
        && warpspec_lir::traced::SlotShape::of(module).is_ok_and(|s| s.family)
    {
        build.args(["--cfg", "family"]);
    }
    if module.intern.is_some() {
        // the arena's crate and the value core it builds on, as the runner's tree holds them
        run(rustc()
            .args(["--crate-type=rlib", "--crate-name=warpspec_value"])
            .arg(root.join("crates/value/src/lib.rs")));
        run(rustc()
            .args(["--crate-type=rlib", "--crate-name=warpspec_intern"])
            .args(["--extern", "warpspec_value=libwarpspec_value.rlib"])
            .arg(root.join("crates/intern/src/lib.rs")));
        build.args([
            "--extern",
            "warpspec_intern=libwarpspec_intern.rlib",
            "-L",
            ".",
        ]);
    }
    assert!(handles.is_empty() || module.intern.is_some());
    fs::write(dir.path().join("model.rs"), rust).unwrap();
    let tests = root.join("crates/cranelift/tests");
    fs::copy(tests.join(reference), dir.path().join("reference.rs")).unwrap();
    fs::copy(
        tests.join("differential/walk.rs"),
        dir.path().join("walk.rs"),
    )
    .unwrap();
    let exe = dir
        .path()
        .join(format!("reference{}", std::env::consts::EXE_SUFFIX));
    run(build.arg("reference.rs").arg("-o").arg(&exe));
    let want = run(&mut Command::new(exe));
    assert_eq!(jit_graph(module), want, "{stem}");
}

#[test]
fn packed_trace_faults() {
    for stem in [
        "specs/regress/TraceOverflow",
        "specs/regress/TraceConstraintFault",
        "crates/ptx/fixtures/PruningFault",
    ] {
        feature(stem, None, &[]);
    }
}

#[test]
fn packed_scalar_graph() {
    feature("specs/regress/InvBoundKept", None, &[]);
}

#[test]
fn interned_symmetry() {
    feature("specs/regress/SymQueueGrow", None, &["q"]);
}

#[test]
fn constraint_order() {
    feature("tests/specs/ConstraintOrder", None, &[]);
}

#[test]
fn action_constraint_and_fault_codes() {
    feature("crates/ptx/fixtures/AbiFaults", Some(4), &[]);
}

#[test]
fn fallible_view() {
    feature("specs/regress/ViewEvalError", None, &[]);
}

#[test]
fn family_cursor() {
    feature("specs/regress/FamilyCut", None, &[]);
}

#[test]
fn packed_quantifiers() {
    feature("tests/specs/QuantPacked", None, &[]);
}

#[test]
fn pruned_invariant() {
    feature("specs/regress/TracePruned", None, &[]);
}

#[test]
fn variant_record_domain() {
    feature("tests/specs/PacketFields", None, &[]);
}

#[test]
fn empty_tuple() {
    feature("tests/specs/EmptyLogs", None, &[]);
}

#[test]
fn liveness_atoms() {
    feature("specs/regress/LiveCounter", None, &[]);
}

#[test]
fn outlined_helpers() {
    let mut builder = warpspec_lir::build::ModuleBuilder::new();
    outlined::build(&mut builder).unwrap();
    let code = warpspec_cranelift::compile_functions(
        &verify_probe(builder.finish().unwrap()).unwrap(),
        &["outlined"],
    )
    .unwrap();
    // safety: outlined takes and returns a u64, and code owns its address until the last call
    let call = unsafe {
        std::mem::transmute::<*const u8, extern "C" fn(u64) -> u64>(code.ptr("outlined").unwrap())
    };
    let mut seed = 1u64;
    for shift in [3, 5, 7, 9] {
        seed = seed.wrapping_add(seed << shift) ^ (seed >> (shift - 1));
    }
    for x in [0, 1, 42, u64::MAX] {
        assert_eq!(call(x), (x ^ seed).wrapping_mul(27).wrapping_add(6) ^ seed);
    }
}
