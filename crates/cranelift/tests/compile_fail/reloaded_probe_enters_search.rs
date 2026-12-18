// a probe read back from its `.wscode` file loads only as a probe, which the verdict search
// does not take
use warpspec_cranelift::bfs;
use warpspec_cranelift::wscode::ProbeArtifact;

fn verdict(bytes: &[u8]) -> bfs::Counts {
    let a = unsafe { ProbeArtifact::decode(bytes, b"key") }.unwrap();
    let p = a.probe.load().unwrap();
    bfs::search(&p)
}

fn main() {}
