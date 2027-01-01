//! Host resources are not part of a model's semantic request

pub use warpspec_host::Storage;
pub type Table = warpspec_host::StorageTable;

use super::jit::{JitError, JitRun};
use warpspec_host::HostExit;

/// Search the installed entry table with the same policy as the generated child
pub fn search(run: &JitRun, storage: &Storage) -> Result<HostExit, JitError> {
    run.search_with(storage)
}

pub use warpspec_store::memory::Memory;

pub fn policy(storage: Storage, memory: Memory) -> color_eyre::Result<Storage> {
    storage.with_memory(memory)
}
