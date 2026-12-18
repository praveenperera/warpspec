//! `.wscode` files: a model's compiled code written to bytes, read back and loaded searches
//! exactly as the code compiled in-process does, and a file for another CPU target, of another
//! key, a cut-short one or a corrupted one is refused rather than run. A probe's file loads
//! back only as a probe, and a verdict reader refuses it, as a probe reader refuses a verdict
//! model's

use warpspec_gen::fixtures::{module, probe};

use warpspec_cranelift::bfs::{self, Counts, ProbeCounts, ProbeEnd};
use warpspec_cranelift::wscode::{Artifact, ProbeArtifact};
use warpspec_cranelift::{LiveImage, ModelImage, ProbeImage, StateBuf};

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
    for at in [8, 12, bytes.len() / 2, bytes.len() - 1] {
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
    use warpspec_lir::{
        build::{ModuleBuilder, StagedArg as A, StagedVal as V},
        ir::{ArenaFn, Int, Pass, Ty},
    };
    let mut m = ModuleBuilder::new();
    m.set_init(1, vec![0], 1).set_intern(Default::default());
    let word = Ty::Int(Int::U64);
    let count = Ty::Int(Int::U32);
    m.func("visit", count.clone(), true, |f| {
        let n = f.param("n", word.clone(), Pass::Value)?;
        let mut b = f.body();
        b.if_then(n.get().eq(V::u64(0))?, |b| b.ret(V::u32(0)))?;
        let even = n.get().rem_trunc(V::u64(2))?.eq(V::u64(0))?;
        let handle = b.let_val("handle", V::arena(ArenaFn::Boolean, vec![even])?)?;
        let bit = b.let_val("bit", V::arena(ArenaFn::GetBool, vec![handle.get()])?)?;
        b.sink_generated()?;
        let w = n
            .get()
            .wrapping_mul(V::u64(2))?
            .wrapping_add(bit.get().field(0)?.cast(Int::U64)?)?;
        b.sink_emit(V::array(word.clone(), vec![w])?)?;
        b.ret(
            V::u32(1)
                .wrapping_add(b.call("visit", vec![A::value(n.get().wrapping_sub(V::u64(1))?)])?)?,
        )
    })
    .unwrap();
    for (name, ret) in [
        ("successors", count.clone()),
        ("invariants_hold", count),
        ("fingerprint", word.clone()),
    ] {
        m.func(name, ret, name == "successors", |f| {
            let s = f.param("s", Ty::Array(Box::new(word.clone()), 1), Pass::Ref)?;
            let mut b = f.body();
            let x = s.get().index(V::u64(0))?;
            b.ret(match name {
                "successors" => b.call("visit", vec![A::value(x)])?,
                "fingerprint" => x,
                _ => V::u32(0),
            })
        })
        .unwrap();
    }
    let m = warpspec_lir::verify(m.finish().unwrap()).expect("a well-formed module");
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

/// `bytes` read back as a probe under `key`
fn decode_probe(bytes: &[u8], key: &[u8]) -> Result<ProbeArtifact, String> {
    // SAFETY: as `decode`'s
    unsafe { ProbeArtifact::decode(bytes, key) }
}

/// Where a file's purpose byte sits: after the magic, format, import hash, target and key
fn purpose_at(key: &[u8]) -> usize {
    let target = warpspec_cranelift::target_id().expect("a host target");
    8 + 4 + 8 + 4 + target.len() + 4 + key.len()
}

#[test]
fn a_probe_file_loads_back_only_as_a_probe_that_counts() {
    let p = probe("ewd998big_n2");
    let built = ProbeArtifact {
        probe: ProbeImage::compile(&p).expect("compile the probe"),
    };
    let bytes = built.encode(b"key").expect("encode");
    assert_eq!(
        bytes[purpose_at(b"key")],
        2,
        "the probe purpose in the header"
    );
    let read = decode_probe(&bytes, b"key").expect("read back");
    assert_eq!(read, built);
    let want = ProbeCounts {
        distinct: 16_354,
        generated: 83_308,
        depth: 35,
        end: ProbeEnd::Exhausted,
    };
    assert_eq!(
        bfs::count(&built.probe.load().expect("load")),
        want,
        "the compiled probe"
    );
    assert_eq!(
        bfs::count(&read.probe.load().expect("load the file")),
        want,
        "the reloaded probe"
    );
    // the verdict reader refuses the probe's file, whatever its key
    let err = decode(&bytes, b"key").expect_err("a probe is no verdict model");
    assert_eq!(err, "a .wscode file of a probe, not a verdict model");
}

#[test]
fn a_verdict_file_is_refused_as_a_probe_and_a_changed_purpose_is_refused() {
    let m = module("trace_diehard");
    let a = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: None,
    };
    let bytes = a.encode(b"key").expect("encode");
    let at = purpose_at(b"key");
    assert_eq!(bytes[at], 1, "the verdict purpose in the header");
    let err = decode_probe(&bytes, b"key").expect_err("a verdict model is no probe");
    assert_eq!(err, "a .wscode file of a verdict model, not a probe");
    // the purpose byte rewritten to a probe's: the verdict reader refuses it, and the probe
    // reader, which then reads the verdict body, refuses its trailing liveness flag
    let mut relabelled = bytes.clone();
    relabelled[at] = 2;
    let err = decode(&relabelled, b"key").expect_err("relabelled as a probe");
    assert_eq!(err, "a .wscode file of a probe, not a verdict model");
    assert!(decode_probe(&relabelled, b"key").is_err());
    for tag in [0, 3, 0xff] {
        let mut unknown = bytes.clone();
        unknown[at] = tag;
        let err = decode(&unknown, b"key").expect_err("an unknown purpose");
        assert_eq!(err, format!("a .wscode file of unknown purpose {tag}"));
    }
    assert_eq!(decode(&bytes, b"key").expect("intact"), a);
}

#[test]
fn a_probe_module_that_calls_the_checkers_runtime_is_not_compiled() {
    let mut m = probe("ewd998big_n2").into_module();
    m.meta.runtime = true;
    let effects = warpspec_lir::verify_probe(m).expect("verify");
    let err = ProbeImage::compile(&effects).expect_err("a probe performs no effect");
    assert_eq!(
        err.to_string(),
        "module: a probe performs no effect, and the model calls the checker's runtime"
    );
}
