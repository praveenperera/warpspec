//! `.wscode` files: a model's compiled code written to bytes, read back and loaded searches
//! exactly as the code compiled in-process does, and a file for another CPU target, of another
//! key, a cut-short one or a corrupted one is refused rather than run

use std::path::{Path, PathBuf};

use warpspec_cranelift::bfs::{self, Counts};
use warpspec_cranelift::wscode::Artifact;
use warpspec_cranelift::{LiveImage, ModelImage, StateBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn module(name: &str) -> warpspec_lir::ir::Module {
    let src = std::fs::read_to_string(root().join(format!("model/gen/{name}.rs")))
        .expect("read the model");
    warpspec_lir::rust::lower_checking_pruned(&src).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// `bytes` read back under `key`
fn decode(bytes: &[u8], key: &[u8]) -> Result<Artifact, String> {
    // SAFETY: every file these tests read is one this build just wrote, or a damaged copy that
    // the checks refuse
    unsafe { Artifact::decode(bytes, key) }
}

/// The model compiled, written out and read back
fn round_trip(name: &str) -> (Artifact, Artifact) {
    let m = module(name);
    let built = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: LiveImage::compile(&m).expect("compile the liveness atoms"),
    };
    let bytes = built.encode(b"key").expect("encode");
    let read = decode(&bytes, b"key").expect("read back");
    (built, read)
}

#[test]
fn a_loaded_file_searches_as_the_compiled_model() {
    let (built, read) = round_trip("ewd998big_n2");
    assert_eq!(built, read);
    let fresh = built.model.load(None).expect("load");
    let loaded = read.model.load(None).expect("load the file");
    let want = Counts {
        distinct: 16_354,
        generated: 83_308,
        depth: 35,
        stop: None,
    };
    assert_eq!(bfs::search(&fresh), want);
    assert_eq!(bfs::search(&loaded), want);
    // the same entry points on the same state
    let init = &loaded.meta().init[..loaded.words()];
    let (mut a, mut b) = (StateBuf::new(loaded.words()), StateBuf::new(loaded.words()));
    assert_eq!(
        fresh.successors(init, &mut a),
        loaded.successors(init, &mut b)
    );
    assert_eq!(a.words(), b.words());
    assert_eq!(fresh.fingerprint(init), loaded.fingerprint(init));
}

#[test]
fn liveness_atoms_survive_the_file() {
    let (built, read) = round_trip("live_counter");
    let (Some(b), Some(r)) = (built.live, read.live) else {
        panic!("live_counter has a liveness pass");
    };
    let (b, r) = (b.load().expect("load"), r.load().expect("load the file"));
    assert_eq!(
        (b.state_words(), b.step_words()),
        (r.state_words(), r.step_words())
    );
    let model = read.model.load(None).expect("load");
    let words = model.words();
    let s = &model.meta().init[..words];
    let (mut x, mut y) = (vec![0; b.state_words()], vec![0; r.state_words()]);
    assert_eq!(b.live_state(s, true, &mut x), r.live_state(s, true, &mut y));
    assert_eq!(x, y);
    let mut out = StateBuf::new(words);
    model.successors(s, &mut out);
    let t = out.states().next().expect("a successor");
    let (mut x, mut y) = (vec![0; b.step_words()], vec![0; r.step_words()]);
    assert_eq!(
        b.live_step(s, t, true, &mut x),
        r.live_step(s, t, true, &mut y)
    );
    assert_eq!(x, y);
}

#[test]
fn another_key_a_short_file_and_a_flipped_bit_are_refused() {
    let m = module("trace_diehard");
    let a = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: None,
    };
    let bytes = a.encode(b"key").expect("encode");
    assert!(decode(&bytes, b"other").is_err());
    assert!(decode(&bytes[..bytes.len() - 1], b"key").is_err());
    for at in [12, bytes.len() / 2, bytes.len() - 1] {
        let mut bad = bytes.clone();
        bad[at] ^= 0x10;
        assert!(decode(&bad, b"key").is_err(), "a flip at {at}");
    }
    assert_eq!(decode(&bytes, b"key").expect("intact"), a);
}

#[test]
fn a_file_compiled_for_another_cpu_target_is_refused() {
    let m = module("trace_diehard");
    let a = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: None,
    };
    let ours = warpspec_cranelift::target_id().expect("a host target");
    // another architecture's triple in this host's target's place, of the same length, where
    // the checksum, over the body only, does not reach
    let theirs = format!("X{}", &ours[1..]);
    let bytes = a.encode(b"key").expect("encode");
    let at = bytes
        .windows(ours.len())
        .position(|w| w == ours.as_bytes())
        .expect("the target in the header");
    let mut other = bytes.clone();
    other[at..at + ours.len()].copy_from_slice(theirs.as_bytes());
    let err = decode(&other, b"key").expect_err("another target's file");
    assert!(err.contains("not this host's"), "{err}");
    assert_eq!(decode(&bytes, b"key").expect("intact"), a);
}

#[test]
fn private_recursion_keeps_the_arena_and_sink_after_loading() {
    let src = r"
pub const W: usize = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INIT_GENERATED: u64 = 1;
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub type State = [u64; W];
static ARENA: () = ();

fn visit<S: Sink>(n: u64, sink: &mut S) -> u32 {
    if n == 0 { return 0; }
    let b = gm::boolean(arena(), n % 2 == 0);
    let bit = gm::get_bool(arena(), b);
    sink.generated();
    sink.emit(&[n * 2 + bit.0 as u64]);
    1 + visit(n - 1, sink)
}
pub fn successors<S: Sink>(s: &State, sink: &mut S) -> u32 { visit(s[0], sink) }
pub fn invariants_hold(s: &State) -> u32 { 0 }
pub fn fingerprint(s: &State) -> u64 { s[0] }
";
    let m = warpspec_lir::lower(src).expect("lower");
    let a = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: None,
    };
    let bytes = a.encode(b"calls").unwrap();
    let loaded = decode(&bytes, b"calls").unwrap().model.load(None).unwrap();
    let mut out = StateBuf::new(1);
    assert_eq!(loaded.successors(&[3], &mut out), 3);
    assert_eq!(out.generated_count(), 3);
    assert_eq!(out.words(), &[6, 5, 2]);
}

/// `name` compiled on `threads` code generation threads and written out under one key
fn encoded_on(m: &warpspec_lir::ir::Module, threads: usize) -> Vec<u8> {
    let threads = std::num::NonZeroUsize::new(threads).expect("a thread");
    let a = Artifact {
        model: ModelImage::compile_on(m, false, threads).expect("compile"),
        live: None,
    };
    a.encode(b"key").expect("encode")
}

#[test]
fn the_file_is_the_same_whatever_threads_generate_the_code() {
    // models large enough to generate on several threads, one with private callees
    for name in ["pc_r3", "lm_c6", "ewd998big_n2"] {
        let m = module(name);
        let one = encoded_on(&m, 1);
        for threads in [2, 3, 8, 32] {
            assert!(
                encoded_on(&m, threads) == one,
                "{name} on {threads} threads differs from one thread's"
            );
        }
    }
    // and it searches as the one-thread image does
    let m = module("ewd998big_n2");
    let model = decode(&encoded_on(&m, 8), b"key")
        .expect("read back")
        .model
        .load(None)
        .expect("load");
    assert_eq!(
        bfs::search(&model),
        Counts {
            distinct: 16_354,
            generated: 83_308,
            depth: 35,
            stop: None,
        }
    );
}

/// Compile times on one thread and on every CPU, for the largest checked-in models:
/// `cargo test --release -p warpspec-cranelift --test wscode compile_times -- --ignored --nocapture`
#[test]
#[ignore = "a timing report, not a check"]
fn compile_times() {
    let all = std::thread::available_parallelism().map_or(1, |n| n.get());
    for name in [
        "ewd998big_n4",
        "pc_r3",
        "pc_a4",
        "lm_c10",
        "lm_n4c5",
        "trace_hanoi",
    ] {
        let m = module(name);
        let time = |threads: usize| {
            let threads = std::num::NonZeroUsize::new(threads).expect("a thread");
            (0..3)
                .map(|_| {
                    let t = std::time::Instant::now();
                    ModelImage::compile_on(&m, false, threads).expect("compile");
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        let (one, many) = (time(1), time(all));
        println!("{name}: {one:.1} ms on 1 thread, {many:.1} ms on {all}");
    }
}

/// Production compile phases for the lowered models in `WARPSPEC_TIME_MODELS` (`dir` holding
/// `model.lir` and `model.rs`, colon separated)
#[test]
#[ignore = "a timing report, not a check"]
fn production_compile_times() {
    let Ok(dirs) = std::env::var("WARPSPEC_TIME_MODELS") else {
        return;
    };
    let all = std::thread::available_parallelism().expect("threads");
    for d in dirs.split(':') {
        let d = Path::new(d);
        let lir = std::fs::read_to_string(d.join("model.lir")).expect("lir");
        let rs = std::fs::read_to_string(d.join("../../model.rs")).expect("rs");
        let best = |f: &dyn Fn()| {
            (0..3)
                .map(|_| {
                    let t = std::time::Instant::now();
                    f();
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        let parse = best(&|| {
            warpspec_lir::wire::from_str(&lir, &rs).expect("parse");
        });
        let m = warpspec_lir::wire::from_str(&lir, &rs).expect("parse");
        let one = best(&|| {
            ModelImage::compile_on(&m, m.meta.runtime, std::num::NonZeroUsize::MIN)
                .expect("compile");
        });
        let many = best(&|| {
            ModelImage::compile_on(&m, m.meta.runtime, all).expect("compile");
        });
        let live = best(&|| {
            LiveImage::compile(&m).expect("live");
        });
        println!(
            "{}: parse {parse:.1} ms, model {one:.1} ms on 1 thread / {many:.1} ms on {all}, live {live:.1} ms",
            d.display()
        );
    }
}
