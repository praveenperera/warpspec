use warpspec_lir::{Lowered, ModelMeta};

fn swap_code(mut low: Lowered, code: String) {
    low.code = code;
}

fn swap_meta(mut low: Lowered, meta: ModelMeta) {
    low.meta = meta;
}

fn main() {}
