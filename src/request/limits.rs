//! Resolve layout room and generation limits before the compiler sees a model

use clap::Args;
use std::num::NonZeroU64;
use warpspec_gen::pipeline::CompileOptions;
use warpspec_gen::pipeline::types::GenerationLimit;

#[derive(Args)]
pub(super) struct Limits {
    /// Bits for an integer with an open bound, 1 to 32
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=32))]
    int_bits: Option<u32>,
    /// Extend open integer bounds to TLC's 32-bit limits
    #[arg(long, conflicts_with = "int_bits")]
    tlc_ints: bool,
    /// 64-bit words reserved per unbounded sequence, 1 to 16
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=16))]
    seq_words: Option<u32>,
    /// Reserve one extra element in sequences capped by a constraint
    #[arg(long)]
    seq_cap_room: bool,
    /// Member capacity for unbounded sparse sets, 1 to 64 (default 16)
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=64))]
    set_cap: Option<u32>,
    /// Stop if the proven layout needs more integer or sequence room
    #[arg(long)]
    no_auto_widen: bool,
    /// Maximum generated Rust size in MiB (0 removes the limit)
    #[arg(long, value_name = "MB", value_parser = clap::value_parser!(u64).range(..= { u64::MAX >> 20 }))]
    max_code_mb: Option<u64>,
    /// Stop above N temporaries (default: fall back above 4,000,000; 0 removes the limit)
    #[arg(long, value_name = "N")]
    max_temps: Option<u64>,
}

impl From<Limits> for CompileOptions {
    fn from(l: Limits) -> Self {
        Self {
            tlc_ints: l.tlc_ints,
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
        }
    }
}
