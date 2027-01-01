//! What the crate asks of an operating system. Each module defines every name listed here, so a
//! missing one fails to compile on its own platform

#[cfg(unix)]
mod unix;
#[cfg(windows)]
mod windows;

#[cfg(unix)]
pub(crate) use unix::{
    Destination, create_dir, ensure_dir, keep_permissions, open_existing_lock, open_or_create_lock,
    open_regular, probe_dir, remove_regular, verify_dir,
};
#[cfg(windows)]
pub(crate) use windows::{
    Destination, create_dir, ensure_dir, keep_permissions, open_existing_lock, open_or_create_lock,
    open_regular, probe_dir, remove_regular, verify_dir,
};
