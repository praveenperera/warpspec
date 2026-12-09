//! `cargo xtask verify sanitizers`: the host's unit tests and its chaos-sizing and forced-spill
//! suites under AddressSanitizer and ThreadSanitizer, on the CPU. The suites spawn the host
//! binary, which builds with the same flags, so the fingerprint table, the compact set, the
//! spill tier and the worker threads all run instrumented, and a report fails the run that
//! printed it
//!
//! Sanitizers need a nightly toolchain with `rust-src`: std is rebuilt instrumented
//! (`-Zbuild-std`), since ThreadSanitizer cannot see the synchronization inside a prebuilt std,
//! and nightly refuses to mix sanitized crates with an unsanitized one

use std::fmt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;

use color_eyre::eyre::{Context, Result, bail, eyre};

use crate::util::{self, say};
use crate::verify::stress::{self, Step, ThreadList};

/// The exit code of a run a sanitizer reported on; the host's own are 0, 1 and 101 (a panic)
pub const REPORT_EXIT: i32 = 86;

/// A CPU sanitizer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sanitizer {
    /// AddressSanitizer: out-of-bounds and use-after-free accesses, and leaks
    Address,
    /// ThreadSanitizer: data races between the worker threads
    Thread,
}

impl Sanitizer {
    /// The name `-Zsanitizer=` takes
    pub fn name(self) -> &'static str {
        match self {
            Self::Address => "address",
            Self::Thread => "thread",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Address => "host tests under AddressSanitizer",
            Self::Thread => "host tests under ThreadSanitizer",
        }
    }
}

/// The sanitizers to run, from a comma-separated list of `address` and `thread`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sanitizers(Vec<Sanitizer>);

impl FromStr for Sanitizers {
    type Err = color_eyre::Report;

    fn from_str(s: &str) -> Result<Self> {
        let mut list = Vec::new();
        for name in s.split(',').map(str::trim).filter(|n| !n.is_empty()) {
            let san = match name {
                "address" | "asan" => Sanitizer::Address,
                "thread" | "tsan" => Sanitizer::Thread,
                other => bail!("unknown sanitizer {other:?}; sanitizers are address,thread"),
            };
            if !list.contains(&san) {
                list.push(san);
            }
        }

        if list.is_empty() {
            bail!("name at least one sanitizer: address,thread");
        }

        Ok(Self(list))
    }
}

impl fmt::Display for Sanitizers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<&str> = self.0.iter().map(|s| s.name()).collect();
        f.write_str(&names.join(","))
    }
}

impl Default for Sanitizers {
    /// Both
    fn default() -> Self {
        Self(vec![Sanitizer::Address, Sanitizer::Thread])
    }
}

/// One `cargo xtask verify sanitizers` run
#[derive(Clone, Debug)]
pub struct SanitizerOpts {
    /// The nightly toolchain, as `cargo +<toolchain>` takes it
    pub toolchain: String,
    /// The sanitizers, run in this order
    pub sanitizers: Sanitizers,
    /// The directory each sanitizer's build goes under, as `sanitize-<name>`
    pub target_base: PathBuf,
    /// The thread counts the chaos suite's runs take
    pub threads: ThreadList,
}

/// The toolchain facts a sanitizer build needs, found by probing it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Toolchain {
    /// The host target triple; `--target` keeps build scripts and proc macros
    /// uninstrumented
    pub host: String,
}

/// Probes `toolchain`: it must be installed and carry `rust-src`, or the error says how to
/// get there
pub fn probe(toolchain: &str) -> Result<Toolchain> {
    let missing = || {
        eyre!(
            "no {toolchain} toolchain, which the sanitizers need; install it with\n  \
             rustup toolchain install {toolchain} --component rust-src"
        )
    };
    let out = Command::new("rustup")
        .args(["run", toolchain, "rustc", "-vV"])
        .output()
        .map_err(|_| missing())?;
    if !out.status.success() {
        return Err(missing());
    }

    let version = String::from_utf8_lossy(&out.stdout);
    let host = version
        .lines()
        .find_map(|l| l.strip_prefix("host: "))
        .ok_or_else(|| eyre!("rustc -vV on {toolchain} names no host:\n{version}"))?
        .to_string();
    if !version.contains("-nightly") && !version.contains("-dev") {
        bail!(
            "{toolchain} is not a nightly toolchain ({}); -Zsanitizer needs one",
            version.lines().next().unwrap_or_default()
        );
    }

    let sysroot = Command::new("rustup")
        .args(["run", toolchain, "rustc", "--print", "sysroot"])
        .output()
        .wrap_err("rustc --print sysroot")?;
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot.stdout).trim());
    if !sysroot.join("lib/rustlib/src/rust/library").is_dir() {
        bail!(
            "the {toolchain} toolchain has no rust-src, which -Zbuild-std needs; add it with\n  \
             rustup component add rust-src --toolchain {toolchain}"
        );
    }

    Ok(Toolchain { host })
}

/// The cargo test run for each sanitizer
pub fn plan(root: &Path, opts: &SanitizerOpts, tc: &Toolchain) -> Vec<Step> {
    opts.sanitizers
        .0
        .iter()
        .map(|&san| {
            let mut cmd = util::cargo();
            cmd.arg(format!("+{}", opts.toolchain))
                .args(["test", "-Zbuild-std", "--release", "--target", &tc.host])
                .arg("--manifest-path")
                .arg(root.join("crates/host/Cargo.toml"))
                .args(["--lib", "--bins", "--test", "chaos", "--test", "spill"])
                .current_dir(root)
                // cargo prefers the encoded form, which would drop the sanitizer flag
                .env_remove("CARGO_ENCODED_RUSTFLAGS")
                .env("RUSTFLAGS", format!("-Zsanitizer={}", san.name()))
                .env(
                    "CARGO_TARGET_DIR",
                    opts.target_base.join(format!("sanitize-{}", san.name())),
                )
                .env("WARPSPEC_STRESS_THREADS", opts.threads.to_string())
                // a report exits 86, which the host never does, so a leak or race found
                // after the checker printed its verdict cannot pass as that verdict; the first
                // race stops the binary that hit it, with the report in its test's output
                .env(
                    "TSAN_OPTIONS",
                    format!("halt_on_error=1:exitcode={REPORT_EXIT}"),
                )
                .env(
                    "ASAN_OPTIONS",
                    format!("detect_leaks=1:exitcode={REPORT_EXIT}"),
                )
                .env("LSAN_OPTIONS", format!("exitcode={REPORT_EXIT}"));
            Step {
                label: san.label(),
                cmd,
            }
        })
        .collect()
}

/// Probes the toolchain, then runs every sanitizer's tests; whether all passed
pub fn sanitizers(root: &Path, opts: &SanitizerOpts) -> Result<bool> {
    let tc = probe(&opts.toolchain)?;
    say(&format!(
        "sanitizers: {} on {} ({}), threads {}",
        opts.sanitizers, opts.toolchain, tc.host, opts.threads
    ));
    stress::run_steps("sanitizers", plan(root, opts, &tc))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitizer_lists_parse_dedupe_and_refuse_unknown_names() {
        let s: Sanitizers = "tsan, address,thread".parse().unwrap();
        assert_eq!(s.to_string(), "thread,address");
        assert!("memory".parse::<Sanitizers>().is_err());
        assert!(",".parse::<Sanitizers>().is_err());
    }

    #[test]
    fn each_sanitizer_builds_std_and_the_host_in_its_own_target_dir() {
        let opts = SanitizerOpts {
            toolchain: "nightly".into(),
            sanitizers: Sanitizers::default(),
            target_base: PathBuf::from("/t"),
            threads: "1,4,8".parse().unwrap(),
        };
        let tc = Toolchain {
            host: "x86_64-unknown-linux-gnu".into(),
        };
        let steps = plan(Path::new("/repo"), &opts, &tc);
        assert_eq!(steps.len(), 2);
        for (step, san) in steps.iter().zip(["address", "thread"]) {
            let args: Vec<String> = step
                .cmd
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            assert_eq!(
                args,
                [
                    "+nightly",
                    "test",
                    "-Zbuild-std",
                    "--release",
                    "--target",
                    "x86_64-unknown-linux-gnu",
                    "--manifest-path",
                    "/repo/crates/host/Cargo.toml",
                    "--lib",
                    "--bins",
                    "--test",
                    "chaos",
                    "--test",
                    "spill"
                ]
            );
            let env = |k: &str| {
                step.cmd
                    .get_envs()
                    .find(|(key, _)| *key == k)
                    .and_then(|(_, v)| v.map(|v| v.to_string_lossy().into_owned()))
            };
            assert_eq!(env("RUSTFLAGS"), Some(format!("-Zsanitizer={san}")));
            assert_eq!(env("CARGO_TARGET_DIR"), Some(format!("/t/sanitize-{san}")));
            assert_eq!(env("WARPSPEC_STRESS_THREADS").as_deref(), Some("1,4,8"));
            for var in ["ASAN_OPTIONS", "TSAN_OPTIONS", "LSAN_OPTIONS"] {
                let opts = env(var).unwrap_or_default();
                assert!(opts.contains("exitcode=86"), "{var}={opts}");
            }
        }
    }
}
