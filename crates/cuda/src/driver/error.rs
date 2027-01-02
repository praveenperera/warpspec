//! What a driver call fails with

use std::fmt;

use crate::driver::api::CuResult;

const CUDA_ERROR_OUT_OF_MEMORY: CuResult = 2;
const CUDA_ERROR_NO_DEVICE: CuResult = 100;

/// Why the CUDA driver could not be loaded or a call to it failed
#[derive(Clone, Debug)]
pub enum DriverError {
    /// No driver library loaded; each candidate tried and why it failed
    Missing(Vec<String>),
    /// The driver library lacks an entry point, so it predates what warpspec needs
    Symbol {
        /// The entry point
        name: &'static str,
        /// The library it is missing from
        path: String,
    },
    /// A driver call returned an error
    Call {
        /// The entry point that failed
        call: &'static str,
        /// The `CUresult` it returned
        code: i32,
        /// The driver's name for the code, such as `CUDA_ERROR_OUT_OF_MEMORY`
        name: String,
        /// The driver's description of the code
        text: String,
    },
    /// The device ordinal is not below the number of devices
    NoDevice {
        /// The ordinal asked for
        ordinal: usize,
        /// How many devices the driver sees
        count: usize,
    },
    /// The arguments to a wrapper were wrong before the driver was asked
    Invalid {
        /// The wrapper or entry point refused
        call: &'static str,
        /// What was wrong
        why: String,
    },
}

impl fmt::Display for DriverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing(tried) => {
                write!(
                    f,
                    "could not load the CUDA driver library, which --gpu needs to run on an NVIDIA \
                     GPU; install the NVIDIA driver or set WARPSPEC_LIBCUDA to the library's path"
                )?;
                if tried.is_empty() {
                    write!(f, " (this platform has no CUDA driver)")
                } else {
                    write!(f, ". Tried:\n  {}", tried.join("\n  "))
                }
            }
            Self::Symbol { name, path } => write!(
                f,
                "the CUDA driver library {path} has no {name}; update the NVIDIA driver"
            ),
            Self::Call {
                call,
                code,
                name,
                text,
            } => write!(f, "{call} failed: {name} ({text}, code {code})"),
            Self::NoDevice { ordinal, count } => write!(
                f,
                "no CUDA device {ordinal}: the driver sees {count} device{}",
                if *count == 1 { "" } else { "s" }
            ),
            Self::Invalid { call, why } => write!(f, "{call}: {why}"),
        }
    }
}

impl std::error::Error for DriverError {}

impl DriverError {
    /// Whether the machine has no CUDA driver or one that sees no GPU, rather than a driver
    /// that fails
    pub fn is_no_device(&self) -> bool {
        match self {
            Self::Missing(_) | Self::NoDevice { .. } => true,
            Self::Call { code, .. } => *code == CUDA_ERROR_NO_DEVICE,
            Self::Symbol { .. } | Self::Invalid { .. } => false,
        }
    }

    /// Whether the driver ran out of device memory, which a caller can answer with a
    /// smaller search rather than a failure
    pub fn is_out_of_memory(&self) -> bool {
        matches!(
            self,
            Self::Call {
                code: CUDA_ERROR_OUT_OF_MEMORY,
                ..
            }
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_machine_without_a_gpu_has_no_device() {
        let call = |code| DriverError::Call {
            call: "cuInit",
            code,
            name: String::new(),
            text: String::new(),
        };
        let missing = DriverError::NoDevice {
            ordinal: 0,
            count: 0,
        };
        for none in [DriverError::Missing(vec![]), missing, call(100)] {
            assert!(none.is_no_device(), "{none}");
        }
        // 803 is a library that does not match the kernel module
        let symbol = DriverError::Symbol {
            name: "cuInit",
            path: String::new(),
        };
        for broken in [call(803), symbol] {
            assert!(!broken.is_no_device(), "{broken}");
        }
    }
}
