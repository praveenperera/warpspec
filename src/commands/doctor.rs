use crate::cache;
use color_eyre::eyre::{Result, ensure};
use serde_json::json;
use std::path::PathBuf;
use warpspec_cranelift::wscode::{Artifact, Compatibility};

#[derive(clap::Args)]
pub(crate) struct Doctor {
    /// Output JSON
    #[arg(long)]
    json: bool,
    /// Cache directory to check
    #[arg(long)]
    cache_dir: Option<PathBuf>,
}
pub(crate) fn run(args: Doctor) -> Result<()> {
    let root = cache::root(args.cache_dir)?;
    cache::Limits::environment()?;
    let mut corrupt = vec![];
    let mut other_target = vec![];
    for entry in cache::eviction::scan(&root)? {
        if !entry.old
            && let Some(key) = entry.key
        {
            match cache::read(&root, &key).and_then(|bytes| {
                Artifact::inspect(&bytes, key.bytes()).map_err(|e| color_eyre::eyre::eyre!(e))
            }) {
                Ok(Compatibility::Native) => {}
                Ok(Compatibility::OtherTarget) => other_target.push(entry.path),
                Err(_) => corrupt.push(entry.path),
            }
        }
    }
    let jit = warpspec_cranelift::target_id();
    let ok = jit.is_ok() && corrupt.is_empty();
    if args.json {
        println!(
            "{}",
            json!({
                "ok":ok,
                "jit":{"available":jit.is_ok(),"error":jit.err().map(|e|e.to_string())},
                "cache":{"cache_dir":root,"corrupt":corrupt,"other_target":other_target}
            })
        );
    } else {
        println!("CPU JIT: {}", jit.unwrap_or_else(|e| e.to_string()));
        println!("Cache: {}", root.display());
        for path in other_target {
            println!("Skipped other target: {}", path.display());
        }
        for path in corrupt {
            println!("Corrupt image: {}", path.display());
        }
    }
    ensure!(ok, "doctor found a problem");
    Ok(())
}
