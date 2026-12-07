//! What runs a CPU check: the tier-0 interpreter in process, or the model compiled by
//! Cranelift in process or by rustc. `--cpu-backend` picks one, else
//! `WARPSPEC_CPU_BACKEND`, else `auto`

use std::fmt;

/// The CPU backend a check asks for
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum CpuBackendChoice {
    /// The interpreter first on a cold check, up to its limits, then Cranelift, with the
    /// interpreter again for a model Cranelift cannot run; never cargo or rustc
    Auto,
    /// Cranelift only: refuses a model it cannot compile
    #[value(alias = "cranelift")]
    Jit,
    /// The tier-0 interpreter only, with no state or time limit: refuses a spec it does not
    /// evaluate, and stops short of the memory it may hold
    Interp,
    /// The rustc runner, as every check ran before the zero-rustc backend
    Rustc,
}

/// The variable that picks the CPU backend when `--cpu-backend` does not
pub const ENV: &str = "WARPSPEC_CPU_BACKEND";

impl CpuBackendChoice {
    /// The flag's choice, else the variable's, else `Auto`; a variable naming no backend is
    /// an error rather than silently `Auto`
    pub fn resolve(flag: Option<Self>, env: Option<&str>) -> Result<Self, String> {
        if let Some(c) = flag {
            return Ok(c);
        }
        match env.map(|v| v.trim().to_ascii_lowercase()) {
            None => Ok(Self::Auto),
            Some(v) if v.is_empty() => Ok(Self::Auto),
            Some(v) => match v.as_str() {
                "auto" => Ok(Self::Auto),
                "jit" | "cranelift" => Ok(Self::Jit),
                "interp" | "interpreter" | "tier0" => Ok(Self::Interp),
                "rustc" | "rust" => Ok(Self::Rustc),
                _ => Err(format!(
                    "{ENV}={v} names no CPU backend; use auto, jit, interp or rustc"
                )),
            },
        }
    }

    /// Whether the check lowers the model for a zero-rustc backend
    pub fn wants_lowering(self) -> bool {
        self != Self::Rustc
    }
}

/// The CPU backend a check ran on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CpuBackend {
    Jit,
    /// The tier-0 interpreter, in process
    Interp,
    Rustc,
}

impl CpuBackend {
    /// The report's name for it
    pub fn name(self) -> &'static str {
        match self {
            Self::Jit => "jit",
            Self::Interp => "interp",
            Self::Rustc => "rustc",
        }
    }
}

impl fmt::Display for CpuBackend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Jit => "Cranelift JIT",
            Self::Interp => "tier-0 interpreter",
            Self::Rustc => "rustc runner",
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_flag_beats_the_variable_and_a_bad_variable_is_refused() {
        use CpuBackendChoice as C;
        assert_eq!(C::resolve(Some(C::Rustc), Some("jit")), Ok(C::Rustc));
        assert_eq!(C::resolve(None, Some(" JIT ")), Ok(C::Jit));
        // the C model library backend is gone, so its name is refused rather than ignored
        let e = C::resolve(None, Some("c")).unwrap_err();
        assert!(e.contains("use auto, jit, interp or rustc"), "{e}");
        assert_eq!(C::resolve(None, Some("Interp")), Ok(C::Interp));
        assert_eq!(C::resolve(None, Some("tier0")), Ok(C::Interp));
        assert_eq!(C::resolve(None, Some("")), Ok(C::Auto));
        assert_eq!(C::resolve(None, None), Ok(C::Auto));
        let e = C::resolve(None, Some("llvm")).unwrap_err();
        assert!(e.contains("WARPSPEC_CPU_BACKEND=llvm"), "{e}");
    }
}
