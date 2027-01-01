//! What an upgrade asks of an operating system. Each module defines every name listed here, so a
//! missing one fails to compile on its own platform

#[cfg(unix)]
mod unix;
#[cfg(not(unix))]
mod windows;

#[cfg(unix)]
pub(super) use unix::{
    command_files, create_private_file, is_executable, make_executable, private_dir_builder, swap,
};
#[cfg(not(unix))]
pub(super) use windows::{
    command_files, create_private_file, is_executable, make_executable, private_dir_builder, swap,
};
