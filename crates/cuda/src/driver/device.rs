//! Devices and the context each one owns, which every object made on the device keeps alive

use std::ffi::{CStr, CString, c_char, c_int};
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;

use crate::driver::api::{Api, CuContext, CuDevice, CuResult, Driver};
use crate::driver::error::DriverError;

// CUdevice_attribute values from cuda.h
const ATTR_MULTIPROCESSOR_COUNT: c_int = 16;

const ATTR_COMPUTE_CAPABILITY_MAJOR: c_int = 75;

const ATTR_COMPUTE_CAPABILITY_MINOR: c_int = 76;

impl Driver {
    /// The CUDA version the driver supports, major and minor, such as (13, 2)
    pub fn version(&self) -> Result<(i32, i32), DriverError> {
        let mut v = 0;
        // SAFETY: v is a valid out pointer; this call needs no cuInit
        self.api.check("cuDriverGetVersion", unsafe {
            (self.api.driver_get_version)(&mut v)
        })?;
        Ok((v / 1000, v % 1000 / 10))
    }

    /// How many CUDA devices the driver sees
    pub fn device_count(&self) -> Result<usize, DriverError> {
        self.api.ensure_init()?;
        let mut n = 0;
        // SAFETY: n is a valid out pointer, after cuInit
        self.api.check("cuDeviceGetCount", unsafe {
            (self.api.device_get_count)(&mut n)
        })?;
        Ok(usize::try_from(n).unwrap_or(0))
    }

    /// What the driver reports of device `ordinal`, which CUDA_VISIBLE_DEVICES and
    /// CUDA_DEVICE_ORDER number, without creating a context on it
    pub fn info(&self, ordinal: usize) -> Result<DeviceInfo, DriverError> {
        self.info_of(ordinal).map(|(info, _)| info)
    }

    /// [`Driver::info`] for every device the driver sees, in ordinal order
    pub fn devices(&self) -> Result<Vec<DeviceInfo>, DriverError> {
        (0..self.device_count()?).map(|i| self.info(i)).collect()
    }

    fn info_of(&self, ordinal: usize) -> Result<(DeviceInfo, CuDevice), DriverError> {
        let count = self.device_count()?;
        if ordinal >= count {
            return Err(DriverError::NoDevice { ordinal, count });
        }
        let api = &self.api;
        let mut dev: CuDevice = 0;
        // SAFETY: dev is a valid out pointer and ordinal is below the device count
        api.check("cuDeviceGet", unsafe {
            (api.device_get)(&mut dev, ordinal as c_int)
        })?;

        let mut name = [0 as c_char; 256];
        // SAFETY: name holds the 256 bytes passed as its length
        api.check("cuDeviceGetName", unsafe {
            (api.device_get_name)(name.as_mut_ptr(), name.len() as c_int, dev)
        })?;
        // SAFETY: the driver NUL-terminates the name within the buffer
        let name = unsafe { CStr::from_ptr(name.as_ptr()) }
            .to_string_lossy()
            .into_owned();
        let attr = |a: c_int| -> Result<i32, DriverError> {
            let mut v = 0;
            // SAFETY: v is a valid out pointer and dev a device the driver returned
            api.check("cuDeviceGetAttribute", unsafe {
                (api.device_get_attribute)(&mut v, a, dev)
            })?;
            Ok(v)
        };
        let cc = (
            attr(ATTR_COMPUTE_CAPABILITY_MAJOR)?,
            attr(ATTR_COMPUTE_CAPABILITY_MINOR)?,
        );
        let multiprocessors = attr(ATTR_MULTIPROCESSOR_COUNT)?;
        let mut total_mem = 0usize;
        // SAFETY: total_mem is a valid out pointer
        api.check("cuDeviceTotalMem_v2", unsafe {
            (api.device_total_mem)(&mut total_mem, dev)
        })?;
        let info = DeviceInfo {
            ordinal,
            name,
            cc,
            multiprocessors,
            total_mem,
        };
        Ok((info, dev))
    }

    /// Device `ordinal` with its primary context retained and current on this thread
    pub fn device(&self, ordinal: usize) -> Result<Device, DriverError> {
        let (info, dev) = self.info_of(ordinal)?;
        let api = &self.api;
        let mut ctx: CuContext = std::ptr::null_mut();
        // SAFETY: ctx is a valid out pointer; the retain is released when DeviceCtx drops
        api.check("cuDevicePrimaryCtxRetain", unsafe {
            (api.primary_ctx_retain)(&mut ctx, dev)
        })?;
        let ctx = Rc::new(DeviceCtx {
            api: self.api.clone(),
            dev,
            ctx,
        });
        ctx.bind()?;
        Ok(Device { ctx, info })
    }
}

/// A device as the driver describes it, read with no context on it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeviceInfo {
    /// The ordinal the driver numbers it by, after CUDA_VISIBLE_DEVICES
    pub ordinal: usize,
    /// The marketing name, such as `NVIDIA GeForce RTX 5090`
    pub name: String,
    /// The compute capability, major and minor
    pub cc: (i32, i32),
    /// Streaming multiprocessors
    pub multiprocessors: i32,
    /// Device memory in bytes
    pub total_mem: usize,
}

impl DeviceInfo {
    /// The real architecture of the compute capability, such as `sm_120`
    pub fn arch(&self) -> String {
        format!("sm_{}{}", self.cc.0, self.cc.1)
    }
}

/// A retained primary context, released when the last handle drops
pub(super) struct DeviceCtx {
    pub(super) api: Arc<Api>,
    dev: CuDevice,
    pub(super) ctx: CuContext,
}

impl DeviceCtx {
    /// Makes the context current on this thread, which is cheap and needed only when this
    /// thread last used another device
    pub(super) fn bind(&self) -> Result<(), DriverError> {
        // SAFETY: ctx is a retained primary context
        self.api.check("cuCtxSetCurrent", unsafe {
            (self.api.ctx_set_current)(self.ctx)
        })
    }

    pub(super) fn call(&self, call: &'static str, code: CuResult) -> Result<(), DriverError> {
        self.api.check(call, code)
    }
}

impl Drop for DeviceCtx {
    fn drop(&mut self) {
        // SAFETY: balances the retain in Driver::device; modules and buffers hold this
        // context alive, so none is left on it
        unsafe { (self.api.primary_ctx_release)(self.dev) };
    }
}

/// A CUDA device with its primary context
pub struct Device {
    pub(super) ctx: Rc<DeviceCtx>,
    info: DeviceInfo,
}

impl fmt::Debug for Device {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Device")
            .field("ordinal", &self.info.ordinal)
            .field("name", &self.info.name)
            .field("arch", &self.arch())
            .finish()
    }
}

impl Device {
    pub(crate) fn compiler_version(&self) -> Result<(i32, i32), DriverError> {
        Driver {
            api: self.ctx.api.clone(),
        }
        .version()
    }

    /// Assemble PTX for this context's real SM without loading or launching a kernel
    pub(crate) fn assemble(&self, ptx: &str) -> Result<Vec<u8>, DriverError> {
        use std::ptr::null_mut;
        const CU_JIT_INPUT_PTX: c_int = 1;
        let mut input = CString::new(ptx)
            .map_err(|_| DriverError::Invalid {
                call: "cuLinkAddData",
                why: "the PTX contains a NUL byte".into(),
            })?
            .into_bytes_with_nul();
        self.ctx.bind()?;
        let api = &self.ctx.api;
        let mut state = null_mut();
        // SAFETY: zero options selects the current context's architecture
        api.check("cuLinkCreate", unsafe {
            (api.link_create)(0, null_mut(), null_mut(), &mut state)
        })?;
        let mut link = || {
            // SAFETY: input is writable, NUL-terminated and live for the call
            api.check("cuLinkAddData", unsafe {
                (api.link_add_data)(
                    state,
                    CU_JIT_INPUT_PTX,
                    input.as_mut_ptr().cast(),
                    input.len(),
                    c"model.ptx".as_ptr(),
                    0,
                    null_mut(),
                    null_mut(),
                )
            })?;
            let mut image = null_mut();
            let mut len = 0;
            // SAFETY: both outputs are live and state owns the image until cuLinkDestroy
            api.check("cuLinkComplete", unsafe {
                (api.link_complete)(state, &mut image, &mut len)
            })?;
            if image.is_null() || len == 0 || len > isize::MAX as usize {
                return Err(DriverError::Invalid {
                    call: "cuLinkComplete",
                    why: "invalid CUBIN size or address".into(),
                });
            }
            // SAFETY: copy the driver's len bytes before releasing the link state
            Ok(unsafe { std::slice::from_raw_parts(image.cast::<u8>(), len) }.to_vec())
        };
        let result = link();
        // SAFETY: release the successfully created state once, including on link errors
        unsafe { (api.link_destroy)(state) };
        result
    }

    /// The ordinal the device was opened with
    pub fn ordinal(&self) -> usize {
        self.info.ordinal
    }

    /// The device's marketing name, such as `NVIDIA GeForce RTX 5090`
    pub fn name(&self) -> &str {
        &self.info.name
    }

    /// The compute capability, major and minor
    pub fn compute_capability(&self) -> (i32, i32) {
        self.info.cc
    }

    /// The real architecture NVRTC targets for this device, such as `sm_120`
    pub fn arch(&self) -> String {
        self.info.arch()
    }

    /// The number of streaming multiprocessors
    pub fn multiprocessors(&self) -> i32 {
        self.info.multiprocessors
    }

    /// The device's memory in bytes
    pub fn total_mem(&self) -> usize {
        self.info.total_mem
    }

    /// The free and total device memory in bytes now
    pub fn mem_info(&self) -> Result<(usize, usize), DriverError> {
        self.ctx.bind()?;
        let (mut free, mut total) = (0usize, 0usize);
        // SAFETY: two valid out pointers, with this device's context current
        self.ctx.call("cuMemGetInfo_v2", unsafe {
            (self.ctx.api.mem_get_info)(&mut free, &mut total)
        })?;
        Ok((free, total))
    }
}
