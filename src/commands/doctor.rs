use crate::{cache, runner::runtime::Tree};
use color_eyre::eyre::{Result, ensure};
use serde_json::json;
use std::{path::PathBuf, process::Command};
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
fn version(tool: &str) -> Option<String> {
    let output = Command::new(tool).arg("--version").output().ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().to_string())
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
    let cargo = version("cargo");
    let rustc = version("rustc");
    let jit = warpspec_cranelift::target_id();
    let ok = jit.is_ok() && corrupt.is_empty();
    if args.json {
        println!(
            "{}",
            json!({
                "ok":ok,
                "jit":{"available":jit.is_ok(),"error":jit.err().map(|e|e.to_string())},
                "runtime":{"hash":Tree::hash(),"available":Tree::embedded()},
                "rust":{"cargo":cargo,"rustc":rustc,"optional":true,"available":cargo.is_some() && rustc.is_some() && Tree::embedded()},
                "cache":{"cache_dir":root,"corrupt":corrupt,"other_target":other_target}
            })
        );
    } else {
        println!("CPU JIT: {}", jit.unwrap_or_else(|e| e.to_string()));
        println!("Optional --cpu-backend rustc:");
        println!(
            "Runtime: {}",
            if Tree::embedded() {
                Tree::hash()
            } else {
                "not embedded"
            }
        );
        println!("Cargo: {}", cargo.as_deref().unwrap_or("not found"));
        println!("Rust: {}", rustc.as_deref().unwrap_or("not found"));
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
