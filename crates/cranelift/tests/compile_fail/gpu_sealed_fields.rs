use warpspec_lir::{Dialect, GpuModule, Lowered, ModelMeta, RunnableGpu, VerdictReady};

fn swap_code(mut low: Lowered, code: String) {
    low.code = code;
}

fn swap_meta(mut low: Lowered, meta: ModelMeta) {
    low.meta = meta;
}

fn swap_module(mut low: Lowered, module: GpuModule<VerdictReady>) {
    low.module = module;
}

fn swap_dialect(mut low: Lowered, dialect: Dialect) {
    low.dialect = dialect;
}

fn forge_runnable(low: Lowered) -> RunnableGpu {
    RunnableGpu(low)
}

fn main() {}
