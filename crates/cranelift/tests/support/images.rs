use warpspec_cranelift::bfs::{self, Counts, ProbeCounts};
use warpspec_cranelift::wscode::{Artifact, ProbeArtifact};
use warpspec_cranelift::{LiveImage, ModelImage, ProbeImage, StateBuf};

/// `bytes` read back under `key`
pub fn decode(bytes: &[u8], key: &[u8]) -> Result<Artifact, String> {
    // SAFETY: every file these tests read is one this build just wrote, or a damaged copy that
    // the checks refuse
    unsafe { Artifact::decode(bytes, key) }
}

/// The model compiled, written out and read back
pub fn round_trip(m: warpspec_lir::VerifiedModule) -> (Artifact, Artifact) {
    let built = Artifact {
        model: ModelImage::compile(&m, false).expect("compile"),
        live: LiveImage::compile(&m).expect("compile the liveness atoms"),
    };
    let bytes = built.encode(b"key").expect("encode");
    let read = decode(&bytes, b"key").expect("read back");
    (built, read)
}

/// Check the search and entry points before and after loading a verdict image
pub fn verdict(m: warpspec_lir::VerifiedModule, want: Counts) {
    let (built, read) = round_trip(m);
    assert_eq!(built, read);
    let fresh = built.model.load(None).expect("load");
    let loaded = read.model.load(None).expect("load the file");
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
/// `bytes` read back as a probe under `key`
pub fn decode_probe(bytes: &[u8], key: &[u8]) -> Result<ProbeArtifact, String> {
    // SAFETY: as `decode`'s
    unsafe { ProbeArtifact::decode(bytes, key) }
}

/// Where a file's purpose byte sits: after the magic, format, import hash, target and key
pub fn purpose_at(key: &[u8]) -> usize {
    let target = warpspec_cranelift::target_id().expect("a host target");
    8 + 4 + 8 + 4 + target.len() + 4 + key.len()
}

/// Check counts and purpose before and after loading a probe image
pub fn probe(p: warpspec_lir::ProbeModule, want: ProbeCounts) {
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
