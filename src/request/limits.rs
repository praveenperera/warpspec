//! Resolve layout room and generation limits before the compiler sees a model, for every command
//! that compiles one

use clap::Args;
use std::num::NonZeroU64;
use warpspec_gen::pipeline::CompileOptions;
use warpspec_gen::pipeline::types::GenerationLimit;
use warpspec_interp::MemoryLimit;

const MAX_CODE_MB: u64 = u64::MAX >> 20;

#[derive(Args, Default)]
pub(crate) struct Limits {
    /// Bits for an integer with an open bound, 1 to 32
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=32))]
    int_bits: Option<u32>,
    /// Use TLC’s signed 32-bit literals, arithmetic and open bounds
    #[arg(long, conflicts_with = "int_bits")]
    pub(crate) tlc_ints: bool,
    /// 64-bit words reserved per unbounded sequence, 1 to 16
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=16))]
    seq_words: Option<u32>,
    /// Reserve one extra element in sequences capped by a constraint
    #[arg(long)]
    seq_cap_room: bool,
    /// Member capacity for unbounded sparse sets, 1 to 64 (default 16)
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=64))]
    set_cap: Option<u32>,
    /// Keep open sequences of handles in fixed slots (proven bounds keep their own room)
    #[arg(long)]
    no_auto_widen: bool,
    /// Maximum generated Rust size in MiB (0 removes the limit)
    #[arg(long, value_name = "MB", value_parser = clap::value_parser!(u64).range(..=MAX_CODE_MB))]
    max_code_mb: Option<u64>,
    /// Stop above N temporaries (default: fall back above 4,000,000; 0 removes the limit)
    #[arg(long, value_name = "N")]
    max_temps: Option<u64>,
}

/// The members the compiler may list of one value under an address-space limit of `bytes`, where an
/// allocation that fails ends the process. A member takes up to 100 bytes in each of the few forms
/// a value has while it is compiled, and a limit never leaves less than gets code of its own
fn max_listed(bytes: Option<u64>) -> Option<u32> {
    let room = bytes? / 1024;
    Some(u32::try_from(room).unwrap_or(u32::MAX).max(4096))
}

pub(crate) fn tlc_options(
    max_code_mb: Option<u64>,
    max_temps: Option<u64>,
) -> Result<CompileOptions, String> {
    if max_code_mb.is_some_and(|mb| mb > MAX_CODE_MB) {
        return Err(format!("--max-code-mb must not exceed {MAX_CODE_MB}"));
    }
    Ok(Limits {
        tlc_ints: true,
        max_code_mb,
        max_temps,
        ..Default::default()
    }
    .into())
}

impl From<Limits> for CompileOptions {
    fn from(l: Limits) -> Self {
        Self {
            int_bits: l.int_bits,
            seq_words: l.seq_words,
            seq_cap_room: l.seq_cap_room,
            set_cap: l.set_cap,
            no_auto_widen: l.no_auto_widen,
            max_code_bytes: l.max_code_mb.and_then(|n| NonZeroU64::new(n << 20)),
            max_temps: match l.max_temps {
                None => Some(GenerationLimit::Automatic(
                    NonZeroU64::new(4_000_000).unwrap(),
                )),
                Some(n) => NonZeroU64::new(n).map(GenerationLimit::Requested),
            },
            max_listed: max_listed(MemoryLimit::process().address_space),
            wider: Default::default(),
        }
    }
}
