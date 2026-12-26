//! The Cranelift build of a model against rustc's build of the Rust emitted from the same
//! verified module, entry point by entry point: on every state of small graphs, and on the
//! first reachable states of larger ones and those states with random bits flipped (which
//! break invariants and encodings, so every path of `invariants_hold` and `successors` runs)

#[path = "../../ptx/fixtures/calls/outlined.rs"]
mod outlined;
#[path = "support/source.rs"]
pub mod source;
#[path = "differential/walk.rs"]
mod walk;

use std::{fs, path::Path, process::Command};

use walk::{At, FLIPPED, LEFT_OUT, Reach, Start, Walked};
use warpspec_cranelift::{
    CompiledModel, FirstFailure, Hosts, LiveModel, StateBuf, TracedModel, bfs,
};
use warpspec_gen::pipeline::{CompileOptions, CompiledPackage};
use warpspec_lir::rust_emit::{RunnerSource, RustOptions, emit_runner, emit_rust_with};
use warpspec_lir::{VerifiedModule, verify_probe};

/// Walks the JIT's own graph. `want` is the reference's walk: a flipped state it gives no row
/// for sends an index out of bounds, which the JIT traps on, so it is left out here too
fn jit_graph(module: &VerifiedModule, reach: Reach, want: &str) -> Walked {
    let hosts = Hosts::new(module, None);
    let jit = CompiledModel::compile_in(module, &hosts).unwrap();
    let trace = TracedModel::compile_with(module, &hosts).unwrap();
    let live = LiveModel::compile_with(module, &hosts).unwrap();
    let meta = jit.meta();
    let start = Start {
        states: meta
            .init
            .chunks_exact(jit.words())
            .map(<[u64]>::to_vec)
            .collect(),
        generated: meta.init_generated,
        pruned: meta.init_pruned.clone(),
        places: meta.init_at.clone(),
    };
    let mut flipped = want
        .split_once(FLIPPED)
        .map_or("", |(_, rows)| rows)
        .lines();
    walk::walk(start, reach, |s, at| {
        if at == At::Flipped {
            let row = flipped.next().expect("both builds walk the same graph");
            if row == LEFT_OUT {
                return None;
            }
        }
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
        if at == At::Flipped {
            return Some(row);
        }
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
            row.atoms
                .push((live.live_state(s, at == At::Init, &mut bits), bits));
            for t in &row.states {
                let mut bits = vec![0; live.step_words()];
                row.atoms
                    .push((live.live_step(s, t, true, &mut bits), bits));
            }
        }
        Some(row)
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

/// Compares the two builds of the spec `stem` with the configuration `cfg`, or its own, on
/// its whole graph
fn feature(stem: &str, cfg: Option<&str>, options: CompileOptions) {
    let package = source::compile(stem, cfg, source::VERDICT, options)
        .unwrap_or_else(|e| panic!("{stem}: {e}"));
    agree(stem, &package, Reach::Whole);
}

/// Compares the two builds of the catalog model `name` on its first states and on those
/// states with bits flipped
fn flipped(name: &str) {
    let package = source::package(name, source::VERDICT).unwrap_or_else(|e| panic!("{name}: {e}"));
    let walked = agree(name, &package, Reach::Flipped(1000));
    assert!(walked.broken > 0, "{name}: no state broke an invariant");
    assert!(walked.flipped > 1000, "{name}: too few states compared");
}

/// Compares the two builds of the catalog model `name` on its first states, flipped or not
fn first_states(name: &str) {
    let package = source::package(name, source::VERDICT).unwrap_or_else(|e| panic!("{name}: {e}"));
    agree(name, &package, Reach::Flipped(1000));
}

fn agree(name: &str, package: &CompiledPackage, reach: Reach) -> Walked {
    let dir = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let module = package.lir().expect("verdict");
    // packed graphs need the shared trace walks but not the runner's variable decoders
    let (rust, reference) =
        if module.intern.is_some() || !matches!(module.live, warpspec_lir::ir::Liveness::Off) {
            (
                emit_runner(
                    module,
                    &RunnerSource {
                        header: &[],
                        layout: package.layout(),
                    },
                )
                .unwrap()
                .code,
                "differential/reference.rs",
            )
        } else {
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
    let want = run(Command::new(exe).arg(reach.arg()));
    let got = jit_graph(module, reach, &want);
    if let Some((got, want)) = got.log.lines().zip(want.lines()).find(|(g, w)| g != w) {
        panic!("{name}:\ncranelift {got}\n    rustc {want}");
    }
    assert_eq!(got.log.lines().count(), want.lines().count(), "{name}");
    got
}

#[test]
fn ewd998_n3_agrees_with_rustc() {
    flipped("ewd998_n3");
}

#[test]
fn kvs_small_agrees_with_rustc() {
    flipped("kvs_small");
}

#[test]
fn kvs_medium_agrees_with_rustc() {
    flipped("kvs_medium");
}

/// A sequence held in four words
#[test]
fn trace_wideseq_agrees_with_rustc() {
    flipped("trace_wideseq");
}

#[test]
fn lm_c8_agrees_with_rustc() {
    flipped("lm_c8");
}

#[test]
fn pc_a4_agrees_with_rustc() {
    flipped("pc_a4");
}

#[test]
fn voting_agrees_with_rustc() {
    let package = source::package("voting", source::VERDICT).expect("compile voting");
    let walked = agree("voting", &package, Reach::Flipped(1000));
    let (reachable, _) = walked.log.split_once(FLIPPED).expect("flipped walk");
    // TLC finds 77 distinct states, generates 451 states, and reaches depth 11.
    assert_eq!(reachable.lines().last(), Some("77 451 11"));
    assert_eq!(walked.flipped, 3 * 77, "compare every flipped probe");
    assert!(walked.broken > 0, "no flipped state broke an invariant");
}

/// Trace slots without a family cursor
#[test]
fn trace_hanoi_agrees_with_rustc() {
    // Hanoi's compiler specialization needs a larger stack in debug builds.
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| first_states("trace_hanoi"))
        .expect("spawn Hanoi differential test")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
}

/// Trace slots with a family cursor
#[test]
fn trace_missionaries_agrees_with_rustc() {
    first_states("trace_missionaries");
}

#[test]
fn packed_trace_faults() {
    for stem in [
        "specs/regress/TraceOverflow",
        "specs/regress/TraceConstraintFault",
        "crates/ptx/fixtures/PruningFault",
    ] {
        feature(stem, None, CompileOptions::default());
    }
}

#[test]
fn packed_scalar_graph() {
    feature(
        "specs/regress/InvBoundKept",
        None,
        CompileOptions::default(),
    );
}

#[test]
fn interned_symmetry() {
    feature(
        "specs/regress/SymQueueGrow",
        None,
        CompileOptions::default(),
    );
}

#[test]
fn constraint_order() {
    feature(
        "tests/specs/ConstraintOrder",
        None,
        CompileOptions::default(),
    );
}

#[test]
fn action_constraint_and_fault_codes() {
    let options = CompileOptions {
        int_bits: Some(4),
        ..Default::default()
    };
    feature("crates/ptx/fixtures/AbiFaults", None, options);
}

#[test]
fn fallible_view() {
    feature(
        "specs/regress/ViewEvalError",
        None,
        CompileOptions::default(),
    );
}

#[test]
fn family_cursor() {
    feature("specs/regress/FamilyCut", None, CompileOptions::default());
}

#[test]
fn packed_quantifiers() {
    feature("tests/specs/QuantPacked", None, CompileOptions::default());
}

/// The checks TLC makes on the states a constraint prunes
#[test]
fn pruned_invariant() {
    for (stem, cfg) in [
        ("specs/regress/TracePruned", None),
        ("specs/regress/PrunedStart", Some("PrunedStartInv")),
    ] {
        feature(stem, cfg, CompileOptions::default());
    }
}

/// CONSTRAINT prunes Init's only state, x = 1, and TLC still finds Inv violated on it, so
/// neither build has a state to walk and both must record the failure
#[test]
fn pruned_invariant_with_no_state_kept() {
    let stem = "specs/regress/SpillAllPruned";
    let package = source::compile(stem, None, source::VERDICT, CompileOptions::default())
        .unwrap_or_else(|e| panic!("{stem}: {e}"));
    let walked = agree(stem, &package, Reach::Whole);
    assert_eq!(walked.log, "generated=1 pruned=[1] places=[0]\n0 1 0\n");

    let module = package.lir().expect("verdict");
    let jit = CompiledModel::compile_in(module, &Hosts::new(module, None)).unwrap();
    assert_eq!(jit.meta().invariant_names, ["Inv"]);
    assert_eq!(bfs::search(&jit).stop, Some(bfs::Stop::Pruned(1)));
}

/// The checks TLC makes on pruned states whose sequence outgrows its encoding
#[test]
fn pruned_invariant_on_a_sequence() {
    for (stem, cfg) in [
        ("specs/regress/PrunedSeqProp", None),
        ("specs/regress/PrunedSeqGuard", Some("PrunedSeqGuardElem")),
    ] {
        feature(stem, cfg, CompileOptions::default());
    }
}

#[test]
fn variant_record_domain() {
    feature("tests/specs/PacketFields", None, CompileOptions::default());
}

#[test]
fn empty_tuple() {
    feature("tests/specs/EmptyLogs", None, CompileOptions::default());
}

#[test]
fn liveness_atoms() {
    feature("specs/regress/LiveCounter", None, CompileOptions::default());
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
