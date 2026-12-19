//! Host resources are not part of a model's semantic request

pub use warpspec_host::{Storage, StorageTable as Table};

use super::jit::{JitError, JitRun};
use warpspec_host::HostExit;

/// Search the installed entry table with the same policy as the generated child
pub fn search(run: &JitRun, storage: &Storage) -> Result<HostExit, JitError> {
    run.search_with(storage)
}

/// Memory limit for the visited index, with a separate choice of spill directory
pub enum Memory {
    /// Keep the visited index in memory without a fixed byte limit
    Automatic,
    /// Spill under the system temporary directory at this byte limit
    AutoRam(u64),
    /// Spill in the requested directory, using the host limit if omitted
    Spill {
        /// Directory for per-search files
        dir: std::path::PathBuf,
        /// Resident bytes before switching to disk
        ram: Option<u64>,
    },
}

/// Resolve memory options once before choosing the JIT or generated runner
pub fn policy(mut storage: Storage, memory: Memory) -> color_eyre::Result<Storage> {
    use color_eyre::eyre::ensure;
    ensure!(storage.spill.is_none(), "duplicate spill policy");
    storage.spill = match memory {
        Memory::Automatic => None,
        Memory::AutoRam(bytes) => {
            ensure!(
                storage.slots.is_none() && !matches!(storage.table, Table::Compact(_)),
                "automatic memory requires a growing table"
            );
            Some((std::env::temp_dir(), bytes))
        }
        Memory::Spill { dir, ram } => {
            let bytes = match ram {
                Some(bytes) => bytes,
                None => warpspec_host::generated::AutoArgs::default().config()?.ram,
            };
            Some((dir, bytes))
        }
    };
    Ok(storage)
}
