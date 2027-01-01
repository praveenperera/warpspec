//! The CUDA driver library: where it is, and the functions loaded from it

use std::ffi::{CStr, c_char, c_int, c_uint, c_void};
use std::fmt;
use std::path::PathBuf;
use std::sync::{Arc, OnceLock};

use libloading::Library;

use crate::driver::error::DriverError;

pub(super) type CuResult = c_int;

pub(super) type CuDevice = c_int;

pub(super) type CuContext = *mut c_void;

pub(super) type CuModule = *mut c_void;

pub(super) type CuFunction = *mut c_void;

pub(super) type CuStream = *mut c_void;

pub(super) type CuDevicePtr = u64;

const CUDA_SUCCESS: CuResult = 0;

/// The library names to try: an explicit WARPSPEC_LIBCUDA alone, else the driver's names on
/// this platform for the loader to search
fn candidates() -> Vec<PathBuf> {
    if let Some(p) = std::env::var_os("WARPSPEC_LIBCUDA").filter(|p| !p.is_empty()) {
        return vec![PathBuf::from(p)];
    }
    let names: &[&str] = if cfg!(windows) {
        &["nvcuda.dll"]
    } else if cfg!(target_os = "macos") {
        // NVIDIA has shipped no CUDA driver for macOS since 10.13
        &[]
    } else {
        // the unversioned name exists only with the development package, so the soname first
        &["libcuda.so.1", "libcuda.so"]
    };
    names.iter().map(PathBuf::from).collect()
}

pub(super) type LinkState = *mut c_void;

type ErrorTextFn = unsafe extern "system" fn(CuResult, *mut *const c_char) -> CuResult;

// Keep each cuda.h signature beside the exact symbol (including its ABI version).
macro_rules! driver_api {
    ($($field:ident: $name:literal($($arg:ty),*)),* $(,)?) => {
        pub(super) struct Api {
            $(pub(super) $field: unsafe extern "system" fn($($arg),*) -> CuResult,)*
            init_result: OnceLock<Result<(), DriverError>>,
            path: String,
            // Keep the library loaded until all its entry points are unreachable.
            _lib: Library,
        }

        impl Api {
            fn load(lib: Library, path: String) -> Result<Self, DriverError> {
                Ok(Self {
                    // SAFETY: each field has its cuda.h signature and the library
                    // outlives the copied function pointers.
                    $($field: *unsafe { lib.get(concat!($name, "\0").as_bytes()) }
                        .map_err(|_| DriverError::Symbol {name: $name, path: path.clone()})?,)*
                    init_result: OnceLock::new(),
                    path,
                    _lib: lib,
                })
            }
        }
    };
}

driver_api! {
    init: "cuInit"(c_uint),
    driver_get_version: "cuDriverGetVersion"(*mut c_int),
    device_get_count: "cuDeviceGetCount"(*mut c_int),
    device_get: "cuDeviceGet"(*mut CuDevice, c_int),
    device_get_name: "cuDeviceGetName"(*mut c_char, c_int, CuDevice),
    device_get_attribute: "cuDeviceGetAttribute"(*mut c_int, c_int, CuDevice),
    device_total_mem: "cuDeviceTotalMem_v2"(*mut usize, CuDevice),
    primary_ctx_retain: "cuDevicePrimaryCtxRetain"(*mut CuContext, CuDevice),
    primary_ctx_release: "cuDevicePrimaryCtxRelease_v2"(CuDevice),
    ctx_set_current: "cuCtxSetCurrent"(CuContext),
    ctx_synchronize: "cuCtxSynchronize"(),
    mem_get_info: "cuMemGetInfo_v2"(*mut usize, *mut usize),
    module_load_data: "cuModuleLoadData"(*mut CuModule, *const c_void),
    link_create: "cuLinkCreate_v2"(c_uint, *mut c_int, *mut *mut c_void, *mut LinkState),
    link_add_data: "cuLinkAddData_v2"(
        LinkState, c_int, *mut c_void, usize,
        *const c_char, c_uint, *mut c_int, *mut *mut c_void
    ),
    link_complete: "cuLinkComplete"(LinkState, *mut *mut c_void, *mut usize),
    link_destroy: "cuLinkDestroy"(LinkState),
    module_unload: "cuModuleUnload"(CuModule),
    module_get_function: "cuModuleGetFunction"(*mut CuFunction, CuModule, *const c_char),
    mem_alloc: "cuMemAlloc_v2"(*mut CuDevicePtr, usize),
    mem_free: "cuMemFree_v2"(CuDevicePtr),
    memcpy_htod: "cuMemcpyHtoD_v2"(CuDevicePtr, *const c_void, usize),
    memcpy_dtoh: "cuMemcpyDtoH_v2"(*mut c_void, CuDevicePtr, usize),
    memcpy_dtod: "cuMemcpyDtoD_v2"(CuDevicePtr, CuDevicePtr, usize),
    memset_d8: "cuMemsetD8_v2"(CuDevicePtr, u8, usize),
    launch_kernel: "cuLaunchKernel"(
        CuFunction, c_uint, c_uint, c_uint,
        c_uint, c_uint, c_uint, c_uint, CuStream, *mut *mut c_void, *mut *mut c_void
    ),
    get_error_name: "cuGetErrorName"(CuResult, *mut *const c_char),
    get_error_string: "cuGetErrorString"(CuResult, *mut *const c_char),
}

impl Api {
    /// The driver's text for `code` from `f`, or None when it has none
    fn error_text(f: ErrorTextFn, code: CuResult) -> Option<String> {
        let mut p: *const c_char = std::ptr::null();
        // SAFETY: p is a valid out pointer; the driver stores a static string or nothing
        let r = unsafe { f(code, &mut p) };
        if r != CUDA_SUCCESS || p.is_null() {
            return None;
        }
        // SAFETY: the driver's error strings are static and NUL-terminated
        Some(unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned())
    }

    pub(super) fn check(&self, call: &'static str, code: CuResult) -> Result<(), DriverError> {
        if code == CUDA_SUCCESS {
            return Ok(());
        }
        Err(DriverError::Call {
            call,
            code,
            name: Self::error_text(self.get_error_name, code)
                .unwrap_or_else(|| "CUDA_ERROR_UNKNOWN".into()),
            text: Self::error_text(self.get_error_string, code)
                .unwrap_or_else(|| "no description".into()),
        })
    }

    pub(super) fn ensure_init(&self) -> Result<(), DriverError> {
        self.init_result
            .get_or_init(|| {
                // SAFETY: cuInit takes only flags, which must be 0
                self.check("cuInit", unsafe { (self.init)(0) })
            })
            .clone()
    }
}

/// A loaded CUDA driver library; cheap to clone, and usable from any thread
#[derive(Clone)]
pub struct Driver {
    pub(super) api: Arc<Api>,
}

impl fmt::Debug for Driver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Driver")
            .field("path", &self.api.path)
            .finish()
    }
}

impl Driver {
    /// The first driver library that loads with every entry point warpspec uses; calls
    /// nothing in it
    pub fn load() -> Result<Self, DriverError> {
        let mut tried = Vec::new();
        for path in candidates() {
            // SAFETY: loading the driver runs only its own initializers
            match unsafe { Library::new(&path) } {
                Ok(lib) => {
                    let api = Api::load(lib, path.display().to_string())?;
                    return Ok(Self { api: Arc::new(api) });
                }
                Err(e) => tried.push(format!("{}: {e}", path.display())),
            }
        }
        Err(DriverError::Missing(tried))
    }

    /// The library's file, for reports
    pub fn path(&self) -> &str {
        &self.api.path
    }
}
