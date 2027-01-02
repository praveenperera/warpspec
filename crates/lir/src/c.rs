//! The C-family emitter: the IR as MSL for Metal or as CUDA C++ for NVRTC
//!
//! MSL and CUDA are C++ underneath, so they share this emitter and differ only in spellings:
//! type names, address-space qualifiers, how a constant and a function are
//! declared, literal suffixes. The output defines `successors`, `invariants_hold`,
//! `fingerprint` and `CHECK_DEADLOCK` over `State` for the backend's BFS kernels, which also
//! supply the prelude of `ws_*` helpers: metal/msl/prelude.metal for MSL, the CUDA backend's
//! prelude for CUDA. Executable models also supply both trace walks. Only probes may
//! export lowered liveness atoms while temporal verdicts require the CPU
//!
//! C++ leaves undefined or spells differently what Rust defines, so: signed `+ - *` and
//! negation wrap through helpers, a shift by an amount not known to be in range goes through
//! a helper that masks it, every binary expression is parenthesized (Rust ranks `&` above
//! `==`, C++ below), and an 8- or 16-bit result is cast back to its type, since C++ promotes
//! those operands to int. Labeled and expression blocks are hoisted into structured C/MSL
//! control flow (`do { ... } while (false);` plus an exit flag when an exit leaves a nested
//! loop or switch) with no lambdas, GNU statement expressions, or `goto`, so both CUDA/NVRTC
//! and Apple Metal MSL compile them identically
//!
//! What traps in the other backends (an index out of range, a zero divisor, `MIN / -1`, code
//! that cannot be reached) is undefined in C++, so it goes through a checked helper
//! (`c/guard.rs`) unless a literal operand rules it out. MSL has no trap, and CUDA's would
//! end the launch with everything the search found before it, so every function takes the flag
//! `ws_trap`, which a failed check sets. From then on no loop goes round again and nothing
//! reaches the sink, and the exported functions return codes no host takes for an answer:
//! `successors` reports an encoding overflow, the trace walks a saturated count,
//! `invariants_hold` a code that names no check, the liveness atoms [`LIVE_TRAPPED`](crate::meta::LIVE_TRAPPED).
//! `fingerprint` has no key to spare for a code, so it returns whether it has one and writes it
//! through a reference, and every kernel stops on a state without a key before looking one up

#![deny(clippy::struct_excessive_bools)]

mod dialect;
mod exits;
mod expr;
mod function;
mod guard;
mod head;
mod module;

pub use dialect::Dialect;
pub use head::{define_constants, kernel_constants, program_head};

use crate::gpu::{self, Blocker, Capabilities, IntegerLimit, PrunedCoverage, Reducer};
use crate::meta::{CheckCoverage, MissingChecks, ModelMeta, PrunedChecks};
use crate::verify::{GpuModule, Purpose};
use module::{FINGERPRINT, emit_text, entry_points};

type R<T> = Result<T, String>;

/// Emit a C-family model or library after admitting its checks and compiler limits
pub fn emit<P: Purpose>(m: &GpuModule<P>, d: Dialect) -> Result<String, Blocker> {
    emit_model(m, "model", d, d.integer_limit()).map(|(code, _, _)| code)
}

pub(crate) fn emit_model<P: Purpose>(
    m: &GpuModule<P>,
    name: &str,
    d: Dialect,
    requested: IntegerLimit,
) -> Result<(String, ModelMeta, Capabilities), Blocker> {
    let meta = gpu::metadata(m, name, d)?;
    let limit = d.integer_limit().min(requested);
    if P::VERDICT {
        gpu::check_search_limits(&meta, limit)?;
    } else {
        gpu::check_widths(&meta, limit)?;
    }
    let entries = entry_points(m).map_err(|why| Blocker::construct(d.backend(), why))?;
    let (code, emits_pruned) =
        emit_text(m, d, &entries).map_err(|why| Blocker::construct(d.backend(), why))?;
    let compiled = m.shape().is_some_and(|s| s.pruned);
    let pruned = match &meta.checks {
        // initialization can prune states even when every successor is kept
        CheckCoverage::Complete(PrunedChecks::Lowered(_)) if compiled => PrunedCoverage::Checked,
        CheckCoverage::Complete(PrunedChecks::NotNeeded) if !compiled && !emits_pruned => {
            PrunedCoverage::NotRequired
        }
        CheckCoverage::Incomplete(MissingChecks::Pruned) if !compiled && !emits_pruned => {
            PrunedCoverage::Skipped
        }
        CheckCoverage::Complete(PrunedChecks::NotNeeded | PrunedChecks::Lowered(_))
        | CheckCoverage::Incomplete(
            MissingChecks::Pruned
            | MissingChecks::Configured(_)
            | MissingChecks::ConfiguredAndPruned,
        ) => return Err(Blocker::pruned_checks(d.backend())),
    };
    let capabilities = Capabilities {
        entries,
        limit,
        integer_bits: meta.int_bits,
        key_bits: FINGERPRINT.bits(),
        reducer: Reducer::of(&meta),
        pruned,
    };
    Ok((code, meta, capabilities))
}
