use crate::{cache, runner::runtime::Tree};
use color_eyre::eyre::{Result, ensure};
use serde_json::json;
use std::{path::PathBuf, process::Command};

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
    for variable in ["WARPSPEC_CACHE_MAX", "WARPSPEC_CODE_CACHE_MAX"] {
        crate::request::env_cache_limit(&|k| std::env::var_os(k), variable)
            .map_err(|e| color_eyre::eyre::eyre!(e))?;
    }
    let _lock = cache::lock(&root, false)?;
    let mut corrupt = vec![];
    for entry in cache::eviction::scan(&root)? {
        if !entry.old
            && let Some(key) = entry.key
            && cache::read(&root, &key).is_err()
        {
            corrupt.push(entry.path)
        }
    }
    let cargo = version("cargo");
    let rustc = version("rustc");
    let runtime = Tree::extract(&root.join("runner"));
    let ok = runtime.is_ok() && cargo.is_some() && rustc.is_some() && corrupt.is_empty();
    if args.json {
        println!(
            "{}",
            json!({
                "ok":ok,
                "runtime":{"hash":Tree::hash(),"available":runtime.is_ok(),"error":runtime.err().map(|e|e.to_string())},
                "rust":{"cargo":cargo,"rustc":rustc},
                "cache":{"cache_dir":root,"corrupt":corrupt}
            })
        );
    } else {
        println!(
            "Runtime: {}",
            match runtime {
                Ok(_) => Tree::hash().to_owned(),
                Err(e) => e.to_string(),
            }
        );
        println!("Cargo: {}", cargo.as_deref().unwrap_or("not found"));
        println!("Rust: {}", rustc.as_deref().unwrap_or("not found"));
        println!("Cache: {}", root.display());
        for path in corrupt {
            println!("Corrupt image: {}", path.display());
        }
    }
    ensure!(ok, "doctor found a problem");
    Ok(())
}
