use warpspec_lir::admission::{Admitted, Search};
use warpspec_lir::meta::ModelMeta;

fn forge(meta: &ModelMeta) -> Admitted<'_, Search> {
    Admitted {
        program: meta,
        meta,
        pruned: None,
        tables: (),
    }
}

fn main() {}
