//! Kernel images and the modules and functions loaded from them

use std::ffi::{CString, c_void};
use std::fmt;
use std::rc::Rc;

use crate::driver::api::{CuFunction, CuModule};
use crate::driver::device::{Device, DeviceCtx};
use crate::driver::error::DriverError;

/// A kernel image for [`Device::load_module`]: PTX text, or a CUBIN the driver loads as is
pub struct Image {
    kind: ImageKind,
}

enum ImageKind {
    Ptx(CString),
    // in u64 words, since the driver reads the ELF's headers in place and an aligned copy
    // spares it any unaligned access; the length in bytes rides alongside
    Cubin(Vec<u64>, usize),
}

pub(super) const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];

impl Image {
    /// PTX text, which the driver JIT-compiles for the device
    pub fn ptx(text: &str) -> Result<Self, DriverError> {
        let text = CString::new(text).map_err(|_| DriverError::Invalid {
            call: "Image::ptx",
            why: "the PTX contains a NUL byte".into(),
        })?;
        Ok(Self {
            kind: ImageKind::Ptx(text),
        })
    }

    /// A CUBIN, as NVRTC returns for a real architecture; refused unless it is a 64-bit ELF
    /// whose header tables and sections lie inside `bytes`, since the driver trusts the
    /// header's sizes and would read past a truncated image
    pub fn cubin(bytes: &[u8]) -> Result<Self, DriverError> {
        check_elf(bytes).map_err(|why| DriverError::Invalid {
            call: "Image::cubin",
            why: format!("not a CUBIN: {why}"),
        })?;
        let mut words = vec![0u64; bytes.len().div_ceil(8)];
        for (w, chunk) in words.iter_mut().zip(bytes.chunks(8)) {
            let mut b = [0u8; 8];
            b[..chunk.len()].copy_from_slice(chunk);
            *w = u64::from_ne_bytes(b);
        }
        Ok(Self {
            kind: ImageKind::Cubin(words, bytes.len()),
        })
    }

    pub(super) fn as_ptr(&self) -> *const c_void {
        match &self.kind {
            ImageKind::Ptx(text) => text.as_ptr().cast(),
            ImageKind::Cubin(words, _) => words.as_ptr().cast(),
        }
    }
}

impl fmt::Debug for Image {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            ImageKind::Ptx(text) => write!(f, "Image::Ptx({} bytes)", text.as_bytes().len()),
            ImageKind::Cubin(_, len) => write!(f, "Image::Cubin({len} bytes)"),
        }
    }
}

/// Checks that `b` is a little-endian ELF64 whose program and section header tables, and
/// every section with file contents, lie inside it
pub(super) fn check_elf(b: &[u8]) -> Result<(), String> {
    let u16_at = |o: usize| {
        b.get(o..o + 2)
            .map(|s| u16::from_le_bytes([s[0], s[1]]) as u64)
    };
    let u32_at = |o: usize| {
        b.get(o..o + 4)
            .map(|s| u32::from_le_bytes(s.try_into().unwrap()) as u64)
    };
    let u64_at = |o: usize| {
        b.get(o..o + 8)
            .map(|s| u64::from_le_bytes(s.try_into().unwrap()))
    };
    let len = b.len() as u64;
    if b.len() < 64 || b[..4] != ELF_MAGIC {
        return Err("no ELF header".into());
    }
    // class 2 is 64-bit, data 1 little-endian
    if b[4] != 2 || b[5] != 1 {
        return Err("not a little-endian 64-bit ELF".into());
    }
    let short = || "truncated ELF header".to_string();
    let table = |off: u64, entsize: u64, num: u64, what: &str| -> Result<(), String> {
        let end = entsize
            .checked_mul(num)
            .and_then(|n| n.checked_add(off))
            .ok_or_else(|| format!("{what} size overflows"))?;
        if num > 0 && end > len {
            return Err(format!(
                "{what} ends at {end}, past the image's {len} bytes"
            ));
        }
        Ok(())
    };
    let (phoff, shoff) = (
        u64_at(0x20).ok_or_else(short)?,
        u64_at(0x28).ok_or_else(short)?,
    );
    let (phentsize, phnum) = (
        u16_at(0x36).ok_or_else(short)?,
        u16_at(0x38).ok_or_else(short)?,
    );
    let (shentsize, shnum) = (
        u16_at(0x3a).ok_or_else(short)?,
        u16_at(0x3c).ok_or_else(short)?,
    );
    table(phoff, phentsize, phnum, "the program header table")?;
    table(shoff, shentsize, shnum, "the section header table")?;
    if shnum > 0 && shentsize < 64 {
        return Err("section headers too small".into());
    }
    for i in 0..shnum {
        let h = (shoff + i * shentsize) as usize;
        let kind = u32_at(h + 4).ok_or_else(short)?;
        let (off, size) = (
            u64_at(h + 0x18).ok_or_else(short)?,
            u64_at(h + 0x20).ok_or_else(short)?,
        );
        // SHT_NOBITS (8) occupies no file space
        if kind != 8 && off.checked_add(size).is_none_or(|end| end > len) {
            return Err(format!("section {i} lies past the image's {len} bytes"));
        }
    }
    Ok(())
}

/// A loaded module, unloaded when it and every [`Function`] from it drop
pub struct Module {
    inner: Rc<ModuleInner>,
}

struct ModuleInner {
    ctx: Rc<DeviceCtx>,
    raw: CuModule,
}

impl Drop for ModuleInner {
    fn drop(&mut self) {
        if self.ctx.bind().is_ok() {
            // SAFETY: raw came from cuModuleLoadData and no Function outlives this
            unsafe { (self.ctx.api.module_unload)(self.raw) };
        }
    }
}

/// A kernel in a loaded module
pub struct Function {
    module: Rc<ModuleInner>,
    pub(super) raw: CuFunction,
    pub(super) name: String,
}

impl fmt::Debug for Function {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Function({})", self.name)
    }
}

impl Function {
    /// Whether its module was loaded in `ctx`, the only context that can launch it
    pub(super) fn loaded_in(&self, ctx: &Rc<DeviceCtx>) -> bool {
        Rc::ptr_eq(&self.module.ctx, ctx)
    }

    /// The kernel's name in its module
    pub fn name(&self) -> &str {
        &self.name
    }
}

impl Module {
    /// The `extern "C"` kernel `name`
    pub fn function(&self, name: &str) -> Result<Function, DriverError> {
        let c = CString::new(name).map_err(|_| DriverError::Invalid {
            call: "cuModuleGetFunction",
            why: format!("the kernel name {name:?} contains a NUL byte"),
        })?;
        let ctx = &self.inner.ctx;
        ctx.bind()?;
        let mut raw: CuFunction = std::ptr::null_mut();
        // SAFETY: raw is a valid out pointer, the module is loaded and c NUL-terminated
        ctx.call("cuModuleGetFunction", unsafe {
            (ctx.api.module_get_function)(&mut raw, self.inner.raw, c.as_ptr())
        })
        .map_err(|e| match e {
            DriverError::Call {
                call,
                code,
                name: err,
                text,
            } => DriverError::Call {
                call,
                code,
                name: err,
                text: format!("{text}, looking up kernel {name}"),
            },
            other => other,
        })?;
        Ok(Function {
            module: self.inner.clone(),
            raw,
            name: name.to_string(),
        })
    }
}

impl Device {
    /// Loads `image` into this device's context
    pub(crate) fn load_module(&self, image: Image) -> Result<Module, DriverError> {
        self.ctx.bind()?;
        let mut raw: CuModule = std::ptr::null_mut();
        // SAFETY: the image is NUL-terminated PTX or a CUBIN whose ELF tables lie inside it
        self.ctx.call("cuModuleLoadData", unsafe {
            (self.ctx.api.module_load_data)(&mut raw, image.as_ptr())
        })?;
        Ok(Module {
            inner: Rc::new(ModuleInner {
                ctx: self.ctx.clone(),
                raw,
            }),
        })
    }

    /// Loads a kernel that holds no model, so that no admission covers it
    #[cfg(feature = "planted")]
    pub(crate) fn load_planted(
        &self,
        kernel: crate::planted::Planted,
    ) -> Result<Module, DriverError> {
        self.load_module(Image::ptx(&kernel.ptx())?)
    }
}
