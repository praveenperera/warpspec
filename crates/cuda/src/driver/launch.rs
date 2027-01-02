//! Kernel launches and their arguments

use std::ffi::c_void;
use std::rc::Rc;

use crate::driver::buffer::Buffer;
use crate::driver::device::Device;
use crate::driver::error::DriverError;
use crate::driver::module::Function;

/// A kernel argument: a u64 value or a buffer's device address, each passed as 8 bytes
#[derive(Clone, Copy, Debug)]
pub enum Arg<'a> {
    /// A `ws_u64` parameter
    U64(u64),
    /// A `ws_u64*` parameter
    Buf(&'a Buffer),
}

impl Device {
    /// Launches `f` on `grid` blocks of `block` threads on the default stream, without
    /// waiting for it
    ///
    /// # Safety
    ///
    /// `args` must match the kernel's parameters in number and order, each 8 bytes (a
    /// `ws_u64` or a pointer), since the driver reads one parameter pointer per declared
    /// parameter; and every buffer must be large enough for what the kernel reads and
    /// writes through it given the other arguments
    pub(crate) unsafe fn launch(
        &self,
        f: &Function,
        grid: u32,
        block: u32,
        args: &[Arg<'_>],
    ) -> Result<(), DriverError> {
        if !f.loaded_in(&self.ctx) {
            return Err(DriverError::Invalid {
                call: "cuLaunchKernel",
                why: format!("kernel {} belongs to another device handle", f.name),
            });
        }
        let mut values = Vec::with_capacity(args.len());
        for a in args {
            values.push(match a {
                Arg::U64(v) => *v,
                Arg::Buf(b) => {
                    if !Rc::ptr_eq(&b.ctx, &self.ctx) {
                        return Err(DriverError::Invalid {
                            call: "cuLaunchKernel",
                            why: format!(
                                "an argument to {} is a buffer of another device handle",
                                f.name
                            ),
                        });
                    }
                    b.ptr
                }
            });
        }
        // one pointer per parameter, each at the u64 holding its value; values is not
        // touched again until the launch returns, so the pointers stay valid
        let mut params: Vec<*mut c_void> =
            values.iter_mut().map(|v| (v as *mut u64).cast()).collect();
        self.ctx.bind()?;
        // SAFETY: f is loaded in this context; params points at args.len() live u64s, which
        // the caller guarantees match the kernel's parameters
        self.ctx.call("cuLaunchKernel", unsafe {
            (self.ctx.api.launch_kernel)(
                f.raw,
                grid,
                1,
                1,
                block,
                1,
                1,
                0,
                std::ptr::null_mut(),
                params.as_mut_ptr(),
                std::ptr::null_mut(),
            )
        })
    }

    /// Waits for everything launched on this device, reporting a kernel's fault
    pub fn synchronize(&self) -> Result<(), DriverError> {
        self.ctx.bind()?;
        // SAFETY: no arguments, with this device's context current
        self.ctx.call("cuCtxSynchronize", unsafe {
            (self.ctx.api.ctx_synchronize)()
        })
    }
}
