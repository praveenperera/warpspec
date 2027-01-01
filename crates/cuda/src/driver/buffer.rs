//! Device memory, freed when its buffer drops

use std::fmt;
use std::rc::Rc;

use crate::driver::api::CuDevicePtr;
use crate::driver::device::{Device, DeviceCtx};
use crate::driver::error::DriverError;

/// Device memory of u64 words, freed on drop
pub struct Buffer {
    pub(super) ctx: Rc<DeviceCtx>,
    // 0 for an empty buffer, which the driver refuses to allocate
    pub(super) ptr: CuDevicePtr,
    pub(super) words: usize,
}

impl fmt::Debug for Buffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Buffer({} words)", self.words)
    }
}

impl Drop for Buffer {
    fn drop(&mut self) {
        if self.ptr != 0 && self.ctx.bind().is_ok() {
            // SAFETY: ptr came from cuMemAlloc_v2 and is freed once
            unsafe { (self.ctx.api.mem_free)(self.ptr) };
        }
    }
}

impl Buffer {
    /// The buffer's length in u64 words
    pub fn len(&self) -> usize {
        self.words
    }

    /// Whether the buffer holds no words
    pub fn is_empty(&self) -> bool {
        self.words == 0
    }

    fn range(&self, call: &'static str, offset: usize, n: usize) -> Result<(), DriverError> {
        match offset.checked_add(n) {
            Some(end) if end <= self.words => Ok(()),
            _ => Err(DriverError::Invalid {
                call,
                why: format!(
                    "{n} words at word {offset} overrun a buffer of {} words",
                    self.words
                ),
            }),
        }
    }

    /// Copies `data` to the start of the buffer
    pub fn upload(&mut self, data: &[u64]) -> Result<(), DriverError> {
        self.upload_at(0, data)
    }

    /// Copies `data` into the buffer from word `offset`
    pub fn upload_at(&mut self, offset: usize, data: &[u64]) -> Result<(), DriverError> {
        self.range("Buffer::upload_at", offset, data.len())?;
        if data.is_empty() {
            return Ok(());
        }
        self.ctx.bind()?;
        // SAFETY: the range check keeps the copy inside the allocation, and data is valid for
        // its length in bytes
        self.ctx.call("cuMemcpyHtoD_v2", unsafe {
            (self.ctx.api.memcpy_htod)(
                self.ptr + (offset * 8) as u64,
                data.as_ptr().cast(),
                std::mem::size_of_val(data),
            )
        })
    }

    /// Fills `out` from the start of the buffer
    pub fn download(&self, out: &mut [u64]) -> Result<(), DriverError> {
        self.download_at(0, out)
    }

    /// Fills `out` from the buffer's words starting at word `offset`
    pub fn download_at(&self, offset: usize, out: &mut [u64]) -> Result<(), DriverError> {
        self.range("Buffer::download_at", offset, out.len())?;
        if out.is_empty() {
            return Ok(());
        }
        self.ctx.bind()?;
        // SAFETY: the range check keeps the copy inside the allocation, and out is valid for
        // writes of its length in bytes
        self.ctx.call("cuMemcpyDtoH_v2", unsafe {
            (self.ctx.api.memcpy_dtoh)(
                out.as_mut_ptr().cast(),
                self.ptr + (offset * 8) as u64,
                std::mem::size_of_val(out),
            )
        })
    }

    /// The buffer's first `n` words
    pub fn download_prefix(&self, n: usize) -> Result<Vec<u64>, DriverError> {
        self.range("Buffer::download_prefix", 0, n)?;
        let mut out = vec![0u64; n];
        self.download(&mut out)?;
        Ok(out)
    }

    /// Copies `src`'s first `words` words to the start of this buffer, on the device and in
    /// stream order with the kernels around it
    pub fn copy_from(&mut self, src: &Buffer, words: usize) -> Result<(), DriverError> {
        src.range("Buffer::copy_from", 0, words)?;
        self.range("Buffer::copy_from", 0, words)?;
        if !Rc::ptr_eq(&src.ctx, &self.ctx) {
            return Err(DriverError::Invalid {
                call: "Buffer::copy_from",
                why: "the source is a buffer of another device handle".into(),
            });
        }
        if words == 0 {
            return Ok(());
        }
        self.ctx.bind()?;
        // SAFETY: both ranges lie inside their allocations, in this context
        self.ctx.call("cuMemcpyDtoD_v2", unsafe {
            (self.ctx.api.memcpy_dtod)(self.ptr, src.ptr, words * 8)
        })
    }

    /// Sets every word to zero
    pub fn zero(&mut self) -> Result<(), DriverError> {
        if self.words == 0 {
            return Ok(());
        }
        self.ctx.bind()?;
        // SAFETY: the allocation holds words * 8 bytes
        self.ctx.call("cuMemsetD8_v2", unsafe {
            (self.ctx.api.memset_d8)(self.ptr, 0, self.words * 8)
        })
    }
}

impl Device {
    /// A zero-length buffer allocates nothing and has device address 0
    pub fn alloc(&self, words: usize) -> Result<Buffer, DriverError> {
        let bytes = words.checked_mul(8).ok_or_else(|| DriverError::Invalid {
            call: "cuMemAlloc_v2",
            why: format!("{words} words overflow a byte count"),
        })?;
        let mut ptr: CuDevicePtr = 0;
        if bytes > 0 {
            self.ctx.bind()?;
            // SAFETY: ptr is a valid out pointer; Buffer frees it on drop
            self.ctx.call("cuMemAlloc_v2", unsafe {
                (self.ctx.api.mem_alloc)(&mut ptr, bytes)
            })?;
        }
        Ok(Buffer {
            ctx: self.ctx.clone(),
            ptr,
            words,
        })
    }
}
