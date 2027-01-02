//! What a kernel program starts with: the state's words and the constants kernels share with
//! the host

use std::fmt::Write;

use warpspec_abi::kernel::{self, KernelConst, KernelValue};

use super::Dialect;

/// The definitions every program of a model of `words`-word states begins with: `WS_W`, and
/// each constant of `warpspec_abi::kernel` the dialect's kernels read, as `WS_<name>`
pub fn program_head(words: usize, d: Dialect) -> String {
    format!("#define WS_W {words}\n{}", kernel_constants(d))
}

/// The definitions of the constants the kernels of `d` read. Every cache of compiled kernels
/// has them in its key, so no kernel meets a host that reads other values
pub fn kernel_constants(d: Dialect) -> String {
    let own = match d {
        Dialect::Msl => kernel::metal::CONSTANTS,
        Dialect::Cuda => kernel::cuda::CONSTANTS,
    };
    define_constants(kernel::SHARED.iter().chain(own), d)
}

/// The definitions of `constants` in `d`. Metal's words are 32 bits wide, so there a 64-bit
/// constant that fits one is a `uint`
pub fn define_constants<'a>(
    constants: impl IntoIterator<Item = &'a KernelConst>,
    d: Dialect,
) -> String {
    let mut out = String::new();
    for KernelConst { name, value } in constants {
        match (d, *value) {
            (_, KernelValue::U32(v)) => writeln!(out, "#define WS_{name} {v}u"),
            (Dialect::Cuda, KernelValue::U64(v)) => writeln!(out, "#define WS_{name} {v}ull"),
            (Dialect::Msl, KernelValue::U64(v)) => match u32::try_from(v) {
                Ok(v) => writeln!(out, "#define WS_{name} {v}u"),
                Err(_) => writeln!(out, "#define WS_{name} {v}ul"),
            },
        }
        .expect("a String takes any text");
    }
    out
}
