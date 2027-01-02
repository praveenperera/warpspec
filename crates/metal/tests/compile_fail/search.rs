use warpspec_metal::Model;
use warpspec_metal::bfs::{Options, run, search};

fn launch(model: &Model, opts: &Options) {
    let _ = run(model, opts);
    let _ = search(model, opts);
}

fn main() {}
