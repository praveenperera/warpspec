// a verdict `.wscode` file holds a verdict image, never a probe's
use warpspec_cranelift::ProbeImage;
use warpspec_cranelift::wscode::Artifact;

fn relabel(image: ProbeImage) -> Artifact {
    Artifact {
        model: image,
        live: None,
    }
}

fn main() {}
