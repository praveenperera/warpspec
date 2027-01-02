//! A lowering cannot build a module, or its metadata, without saying which checks it holds

use warpspec_lir::build::ModuleBuilder;
use warpspec_lir::ir::Meta;

fn main() {
    let _ = ModuleBuilder::new();
    let _ = Meta::default();
}
