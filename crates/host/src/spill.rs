//! The spill files' command-line flags (`--spill` and `--spill-ram`) and their settings

use std::path::PathBuf;

use color_eyre::eyre::{Result, eyre};
use warpspec_store::spill::Config;

/// `--spill` and `--spill-ram`, as the command line gives them
#[derive(clap::Args, Clone, Debug, Default)]
pub struct SpillArgs {
    /// With --compact: once the visited set or the frontier outgrows the compact set and its
    /// buffers, keep the rest in host memory and then in files under this directory (put it on
    /// a fast disk). Exact, and off by default
    #[arg(long, value_name = "DIR")]
    pub spill: Option<PathBuf>,
    /// Host memory the spilled fingerprints and frontier chunks may take before they go to
    /// files, in bytes with an optional K, M, G or T suffix [default: half the memory
    /// available when the run starts]
    #[arg(long, value_name = "BYTES", requires = "spill", value_parser = parse_bytes)]
    pub spill_ram: Option<u64>,
}

impl SpillArgs {
    /// The tier's settings, or None without `--spill`
    pub fn config(&self) -> Result<Option<Config>> {
        let Some(dir) = &self.spill else { return Ok(None) };
        let ram = match self.spill_ram {
            Some(r) => r,
            None => crate::memory::MemorySnapshot::capture().half().ok_or_else(|| eyre!("cannot read the memory available on this system; pass --spill-ram"))?,
        };
        Ok(Some(Config { dir: dir.clone(), ram }))
    }
}

/// A byte count such as `0`, `4096`, `512M`, `64G` or `1TiB`
pub fn parse_bytes(s: &str) -> Result<u64, String> {
    let t = s.trim();
    let t = t.strip_suffix("iB").or_else(|| t.strip_suffix('B')).unwrap_or(t);
    let (num, shift) = match t.chars().last() {
        Some('K' | 'k') => (&t[..t.len() - 1], 10),
        Some('M' | 'm') => (&t[..t.len() - 1], 20),
        Some('G' | 'g') => (&t[..t.len() - 1], 30),
        Some('T' | 't') => (&t[..t.len() - 1], 40),
        _ => (t, 0),
    };
    num.replace('_', "").parse::<u64>().ok().and_then(|n| n.checked_mul(1 << shift)).ok_or_else(|| format!("expected a byte count such as 512M or 64G, not {s:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_counts_parse_with_suffixes() {
        assert_eq!(parse_bytes("0"), Ok(0));
        assert_eq!(parse_bytes("4096"), Ok(4096));
        assert_eq!(parse_bytes("512M"), Ok(512 << 20));
        assert_eq!(parse_bytes("64G"), Ok(64 << 30));
        assert_eq!(parse_bytes("64GiB"), Ok(64 << 30));
        assert_eq!(parse_bytes("2T"), Ok(2 << 40));
        assert_eq!(parse_bytes("1_000k"), Ok(1000 << 10));
        assert!(parse_bytes("lots").is_err());
        assert!(parse_bytes("20000000000T").is_err());
    }
}
