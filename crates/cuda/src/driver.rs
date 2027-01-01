//! The CUDA driver API, loaded from the NVIDIA driver's own library when first needed, with
//! the few safe wrappers a BFS host loop needs: a device and its primary context, modules,
//! u64-word buffers and kernel launches
//!
//! Nothing here links CUDA, so the crate builds where no driver is installed. Loading the
//! library and resolving its entry points calls none of them; the first call is `cuInit`,
//! made once by [`Driver::device`] or [`Driver::device_count`]
//!
//! Every call runs on the legacy default stream, so a copy waits for the kernels launched
//! before it and a download sees their writes without an explicit synchronize. A [`Device`]
//! and what it hands out are tied to the thread that made them (none is `Send`), because a
//! context is current per thread; each call makes its device's context current first, so
//! several devices can share a thread

mod api;
mod buffer;
mod device;
mod error;
mod launch;
mod module;

pub use api::Driver;
pub use buffer::Buffer;
pub use device::{Device, DeviceInfo};
pub use error::DriverError;
pub use launch::Arg;
pub use module::{Function, Image, Module};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::module::{ELF_MAGIC, check_elf};

    #[test]
    fn elf_checks_refuse_truncated_images() {
        assert!(check_elf(b"\x7fELF").is_err());
        let mut h = vec![0u8; 64];
        h[..4].copy_from_slice(&ELF_MAGIC);
        h[4] = 2;
        h[5] = 1;
        assert_eq!(check_elf(&h), Ok(()));
        // one 64-byte section header at offset 64 that is not there
        h[0x28..0x30].copy_from_slice(&64u64.to_le_bytes());
        h[0x3a..0x3c].copy_from_slice(&64u16.to_le_bytes());
        h[0x3c..0x3e].copy_from_slice(&1u16.to_le_bytes());
        assert!(check_elf(&h).unwrap_err().contains("section header table"));
        // the header present, its section 1000 bytes past the end
        h.resize(128, 0);
        h[64 + 4] = 1;
        h[64 + 0x18..64 + 0x20].copy_from_slice(&100u64.to_le_bytes());
        h[64 + 0x20..64 + 0x28].copy_from_slice(&1000u64.to_le_bytes());
        assert!(check_elf(&h).unwrap_err().contains("section 0"));
        // a NOBITS section takes no file space
        h[64 + 4] = 8;
        assert_eq!(check_elf(&h), Ok(()));
        assert!(Image::cubin(&h).is_ok());
        assert!(Image::ptx("a\0b").is_err());
    }

    /// Loads the driver library and resolves every entry point, calling none of them
    #[test]
    fn driver_resolves_every_entry_point() {
        match Driver::load() {
            Ok(d) => assert!(!d.path().is_empty()),
            Err(DriverError::Missing(tried)) => {
                eprintln!("skipped: no CUDA driver; tried {tried:?}")
            }
            Err(e) => panic!("{e}"),
        }
    }
}
