// a compiled probe has no `bfs::Model`, so the verdict search does not take it
use warpspec_cranelift::{CompiledProbe, bfs};

fn verdict(p: &CompiledProbe) -> bfs::Counts {
    bfs::search(p)
}

fn main() {}
