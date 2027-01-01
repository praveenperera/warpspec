//! Why a model got no kernels

use std::fmt;

use warpspec_gpu::ChecksRefusal;
use warpspec_lir::gpu::{Blocker, IntegerLimit};

use crate::driver::DriverError;
use crate::nvrtc::NvrtcError;

/// Why a model's kernels could not be had
#[derive(Debug)]
pub enum CompileError {
    /// This NVRTC does not compile for the target, as a toolkit newer than an old GPU does not
    UnsupportedArch {
        arch: String,
        /// NVRTC's version, as `major.minor`
        nvrtc: String,
        /// The compute capabilities it does compile for, such as 120 for sm_120, in order
        supported: Vec<u32>,
    },
    /// The program did not compile; NVRTC's log says why
    Compile { log: String },
    /// No NVRTC, or an NVRTC call failed outside compilation
    Nvrtc(NvrtcError),
    /// The driver could not assemble direct PTX for the device
    Driver(DriverError),
    /// The direct PTX emitter does not translate the model
    Direct(Blocker),
    /// The GPU is older than the direct PTX emitter's oldest target ([`warpspec_ptx::MIN_SM`]);
    /// the caller says what compiles for it, as only it knows which compilers a check may use
    ArchTooOld { arch: String },
    /// The model holds integers wider than NVRTC compiles on this platform
    /// ([`warpspec_lir::Dialect::integer_limit`])
    WideInteger { bits: u32, limit: IntegerLimit },
    /// The model left out a check TLC makes (skipped pruned-state checks, dropped checks,
    /// unavailable or incompatible liveness checks, or malformed initial-state evidence)
    IncompleteChecks(ChecksRefusal),
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedArch {
                arch,
                nvrtc,
                supported,
            } => {
                write!(f, "NVRTC {nvrtc} does not compile for {arch}")?;
                match (supported.first(), supported.last()) {
                    (Some(lo), Some(hi)) => write!(f, "; it supports sm_{lo} to sm_{hi}"),
                    _ => Ok(()),
                }
            }
            Self::Compile { log } => write!(f, "NVRTC could not compile the model:\n{log}"),
            Self::Nvrtc(e) => write!(f, "{e}"),
            Self::Driver(e) => write!(f, "{e}"),
            Self::Direct(b) => write!(f, "{b}"),
            Self::ArchTooOld { arch } => write!(
                f,
                "the {} backend targets sm_{} and newer, not {arch}",
                warpspec_ptx::BACKEND,
                warpspec_ptx::MIN_SM
            ),
            Self::WideInteger { bits, limit } => write!(
                f,
                "the model holds {bits}-bit integers, and NVRTC's on this platform hold at most {} bits",
                limit.bits()
            ),
            Self::IncompleteChecks(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for CompileError {}
