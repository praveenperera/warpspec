use warpspec_metal::Model;
use warpspec_metal::compact::{Options, run};

fn launch(model: &Model, opts: &Options) {
    let _ = run(model, opts);
}

fn main() {}
