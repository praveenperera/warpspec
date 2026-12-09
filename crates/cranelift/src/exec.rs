//! Executable memory for a loaded [`crate::image::Image`]: one mapping, written while it is
//! writable and then made read-only and executable, so no page is ever writable and executable
//! at once
//!
//! - Apple Silicon maps the image with `MAP_JIT`, writes it with the calling thread's write
//!   protection lifted (`pthread_jit_write_protect_np`) and invalidates the instruction cache
//!   (`sys_icache_invalidate`); a process the system refuses `MAP_JIT` (a hardened runtime
//!   without the JIT entitlement) falls back to the path below
//! - other Unix hosts map the image read-write and `mprotect` it read-execute, flushing the
//!   instruction cache on aarch64
//! - Windows reserves it read-write with `VirtualAlloc` and `VirtualProtect`s it
//!   execute-read, then `FlushInstructionCache`s it

use std::io;

/// A read-only, executable copy of an image, unmapped when dropped
pub(crate) struct ExecMem {
    ptr: *mut u8,
    /// The mapping's length, whole pages
    len: usize,
}

// SAFETY: the mapping is immutable once `ExecMem::new` returns, and only unmapped on drop
unsafe impl Send for ExecMem {}
unsafe impl Sync for ExecMem {}

impl ExecMem {
    /// Maps `bytes` executable, letting `patch` fix up the writable copy first; the mapping is
    /// page-aligned, which the image's page-relative addressing relies on
    pub(crate) fn new(bytes: &[u8], patch: impl FnOnce(&mut [u8])) -> io::Result<Self> {
        let len = bytes.len().max(1).next_multiple_of(page_size());
        let mem = sys::map(bytes, len, patch)?;
        Ok(ExecMem { ptr: mem, len })
    }

    /// The first byte of the image
    pub(crate) fn base(&self) -> *const u8 {
        self.ptr
    }
}

/// Whether this process may map code executable, which a sandbox or a hardened system can
/// refuse: one page mapped as an image is, once per process
pub fn probe() -> Result<(), String> {
    static OK: std::sync::OnceLock<Result<(), String>> = std::sync::OnceLock::new();
    OK.get_or_init(|| {
        ExecMem::new(&[0u8; 16], |_| {})
            .map(drop)
            .map_err(|e| e.to_string())
    })
    .clone()
}

impl Drop for ExecMem {
    fn drop(&mut self) {
        // SAFETY: `ptr` and `len` are the mapping `new` made, which nothing reaches once its
        // owner drops
        unsafe { sys::unmap(self.ptr, self.len) };
    }
}

/// Unmaps a fresh mapping if `sys::map` returns an error or unwinds before handing it off
#[cfg(any(unix, windows))]
struct UnmapGuard {
    ptr: *mut u8,
    len: usize,
}

#[cfg(all(test, any(unix, windows)))]
thread_local! {
    static UNMAP_GUARD_DROPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static UNMAP_GUARD_LAST: std::cell::Cell<(*mut u8, usize)> =
        const { std::cell::Cell::new((std::ptr::null_mut(), 0)) };
}

#[cfg(any(unix, windows))]
impl UnmapGuard {
    fn into_raw(self) -> *mut u8 {
        let ptr = self.ptr;
        std::mem::forget(self);
        ptr
    }
}

#[cfg(any(unix, windows))]
impl Drop for UnmapGuard {
    fn drop(&mut self) {
        // SAFETY: `ptr` and `len` are the fresh mapping `sys::map` owns until `into_raw`
        unsafe { sys::unmap(self.ptr, self.len) };
        #[cfg(test)]
        {
            UNMAP_GUARD_DROPS.with(|count| count.set(count.get().saturating_add(1)));
            UNMAP_GUARD_LAST.with(|last| last.set((self.ptr, self.len)));
        }
    }
}

fn page_size() -> usize {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static PAGE: AtomicUsize = AtomicUsize::new(0);
    match PAGE.load(Ordering::Relaxed) {
        0 => {
            let p = sys::page_size().max(4096);
            PAGE.store(p, Ordering::Relaxed);
            p
        }
        p => p,
    }
}

#[cfg(unix)]
mod sys {
    use std::io;

    pub(super) fn page_size() -> usize {
        // SAFETY: sysconf has no preconditions
        let p = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        usize::try_from(p).unwrap_or(4096)
    }

    pub(super) fn map(
        bytes: &[u8],
        len: usize,
        patch: impl FnOnce(&mut [u8]),
    ) -> io::Result<*mut u8> {
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        if let Some(p) = apple::map_jit(len) {
            let guard = super::UnmapGuard { ptr: p, len };
            {
                let _wp = apple::JitWriteGuard::unlock();
                // SAFETY: `p` is a fresh writable-executable mapping of `len >= bytes.len()` bytes,
                // which this thread may write until `_wp` drops and restores the protection
                let dst = unsafe { std::slice::from_raw_parts_mut(p, bytes.len()) };
                dst.copy_from_slice(bytes);
                patch(dst);
            }
            flush_icache(p, len);
            return Ok(guard.into_raw());
        }
        // SAFETY: an anonymous private mapping has no preconditions
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANON,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return Err(io::Error::last_os_error());
        }
        let guard = super::UnmapGuard {
            ptr: p.cast::<u8>(),
            len,
        };
        // SAFETY: `guard.ptr` is a fresh writable mapping of `len >= bytes.len()` bytes
        let dst = unsafe { std::slice::from_raw_parts_mut(guard.ptr, bytes.len()) };
        dst.copy_from_slice(bytes);
        patch(dst);
        // SAFETY: `guard.ptr` and `len` are the mapping above
        if unsafe { libc::mprotect(guard.ptr.cast(), len, libc::PROT_READ | libc::PROT_EXEC) } != 0
        {
            let e = io::Error::last_os_error();
            return Err(e);
        }
        flush_icache(guard.ptr, len);
        Ok(guard.into_raw())
    }

    /// Makes the instruction side see what was written at `p`
    fn flush_icache(p: *mut u8, len: usize) {
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        // SAFETY: `p` and `len` are a mapping of this process
        unsafe {
            apple::sys_icache_invalidate(p.cast(), len)
        };
        #[cfg(all(target_arch = "aarch64", not(target_os = "macos")))]
        super::aarch64::flush_icache(p as usize, p as usize + len);
        // x86_64 keeps its caches coherent
        #[cfg(not(target_arch = "aarch64"))]
        let _ = (p, len);
    }

    /// # Safety
    /// `p` and `len` are a mapping `map` made, which nothing uses any more
    pub(super) unsafe fn unmap(p: *mut u8, len: usize) {
        // SAFETY: the caller's contract
        unsafe { libc::munmap(p.cast(), len) };
    }

    #[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]
    pub(super) fn jit_write_depth() -> usize {
        apple::write_depth()
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    mod apple {
        use std::cell::Cell;
        use std::marker::PhantomData;

        unsafe extern "C" {
            pub(super) fn sys_icache_invalidate(start: *mut std::ffi::c_void, len: usize);
        }

        thread_local! {
            static JIT_WRITE_DEPTH: Cell<usize> = const { Cell::new(0) };
        }

        /// Restores this thread's Apple Silicon JIT write protection on return or unwind,
        /// tracking nesting depth so an inner `ExecMem::new` inside `patch` cannot re-enable
        /// write protection while an outer `patch` still holds a writable mapping
        pub(super) struct JitWriteGuard(PhantomData<*mut ()>);

        impl JitWriteGuard {
            pub(super) fn unlock() -> Self {
                let prev = JIT_WRITE_DEPTH.with(|depth| {
                    let cur = depth.get();
                    let next = cur
                        .checked_add(1)
                        .expect("nested JIT write-protect depth overflow");
                    depth.set(next);
                    cur
                });
                if prev == 0 {
                    // SAFETY: lifts JIT write protection for this thread until the outermost guard drops
                    unsafe { libc::pthread_jit_write_protect_np(0) };
                }
                Self(PhantomData)
            }
        }

        impl Drop for JitWriteGuard {
            fn drop(&mut self) {
                let remaining = JIT_WRITE_DEPTH.with(|depth| {
                    let cur = depth.get();
                    debug_assert!(cur > 0, "JitWriteGuard dropped with zero nesting depth");
                    let next = cur.saturating_sub(1);
                    depth.set(next);
                    next
                });
                if remaining == 0 {
                    // SAFETY: restores JIT write protection for this thread
                    unsafe { libc::pthread_jit_write_protect_np(1) };
                }
            }
        }

        #[cfg(test)]
        pub(super) fn write_depth() -> usize {
            JIT_WRITE_DEPTH.with(Cell::get)
        }

        /// A writable-executable `MAP_JIT` mapping, or None where the system refuses one
        pub(super) fn map_jit(len: usize) -> Option<*mut u8> {
            // SAFETY: an anonymous private mapping has no preconditions
            let p = unsafe {
                libc::mmap(
                    std::ptr::null_mut(),
                    len,
                    libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                    libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_JIT,
                    -1,
                    0,
                )
            };
            (p != libc::MAP_FAILED).then_some(p.cast())
        }

        #[cfg(test)]
        mod tests {
            use super::{JIT_WRITE_DEPTH, JitWriteGuard, write_depth};

            #[test]
            fn jit_write_guard_tracks_nesting_and_rejects_overflow() {
                assert_eq!(write_depth(), 0);
                {
                    let _outer = JitWriteGuard::unlock();
                    assert_eq!(write_depth(), 1);
                    {
                        let _inner = JitWriteGuard::unlock();
                        assert_eq!(write_depth(), 2);
                    }
                    assert_eq!(write_depth(), 1);
                }
                assert_eq!(write_depth(), 0);

                // Overflowing the depth counter must panic without corrupting the stored depth
                // or leaving write protection unlocked
                JIT_WRITE_DEPTH.with(|depth| depth.set(usize::MAX));
                let panicked = std::panic::catch_unwind(|| {
                    let _guard = JitWriteGuard::unlock();
                });
                let depth_after = write_depth();
                JIT_WRITE_DEPTH.with(|depth| depth.set(0));
                assert!(panicked.is_err());
                assert_eq!(depth_after, usize::MAX);
            }
        }
    }
}

#[cfg(windows)]
mod sys {
    use std::io;

    use windows_sys::Win32::System::Diagnostics::Debug::FlushInstructionCache;
    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RELEASE, MEM_RESERVE, PAGE_EXECUTE_READ, PAGE_READWRITE, VirtualAlloc,
        VirtualFree, VirtualProtect,
    };
    use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};
    use windows_sys::Win32::System::Threading::GetCurrentProcess;

    pub(super) fn page_size() -> usize {
        // SAFETY: GetSystemInfo only writes the struct it is given
        let info = unsafe {
            let mut info: SYSTEM_INFO = std::mem::zeroed();
            GetSystemInfo(&mut info);
            info
        };
        info.dwPageSize as usize
    }

    pub(super) fn map(
        bytes: &[u8],
        len: usize,
        patch: impl FnOnce(&mut [u8]),
    ) -> io::Result<*mut u8> {
        // SAFETY: a fresh allocation has no preconditions
        let p = unsafe {
            VirtualAlloc(
                std::ptr::null(),
                len,
                MEM_COMMIT | MEM_RESERVE,
                PAGE_READWRITE,
            )
        };
        if p.is_null() {
            return Err(io::Error::last_os_error());
        }
        let guard = super::UnmapGuard {
            ptr: p.cast::<u8>(),
            len,
        };
        // SAFETY: `guard.ptr` is a fresh writable allocation of `len >= bytes.len()` bytes
        let dst = unsafe { std::slice::from_raw_parts_mut(guard.ptr, bytes.len()) };
        dst.copy_from_slice(bytes);
        patch(dst);
        let mut old = 0;
        // SAFETY: `guard.ptr` and `len` are the allocation above
        let ok = unsafe { VirtualProtect(guard.ptr.cast(), len, PAGE_EXECUTE_READ, &mut old) };
        if ok == 0 {
            let e = io::Error::last_os_error();
            return Err(e);
        }
        // SAFETY: the range is this process's own allocation
        unsafe { FlushInstructionCache(GetCurrentProcess(), guard.ptr.cast(), len) };
        Ok(guard.into_raw())
    }

    /// # Safety
    /// `p` is an allocation `map` made, which nothing uses any more
    pub(super) unsafe fn unmap(p: *mut u8, _len: usize) {
        // SAFETY: the caller's contract
        unsafe { VirtualFree(p.cast(), 0, MEM_RELEASE) };
    }
}

#[cfg(not(any(unix, windows)))]
mod sys {
    use std::io;

    pub(super) fn page_size() -> usize {
        4096
    }

    pub(super) fn map(_: &[u8], _: usize, _: impl FnOnce(&mut [u8])) -> io::Result<*mut u8> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "this platform maps no executable memory",
        ))
    }

    pub(super) unsafe fn unmap(_: *mut u8, _: usize) {}
}

/// The instruction cache maintenance aarch64 needs after writing code through the data side,
/// where the system offers no call for it
#[cfg(all(unix, target_arch = "aarch64", not(target_os = "macos")))]
mod aarch64 {
    use std::arch::asm;
    use std::sync::atomic::{AtomicU64, Ordering};

    /// Cleans `start..end` to the point of unification and invalidates the instruction cache
    /// over it, then has every core of the process discard instructions it fetched early
    pub(super) fn flush_icache(start: usize, end: usize) {
        static CTR: AtomicU64 = AtomicU64::new(0);
        let mut ctr = CTR.load(Ordering::Relaxed);
        if ctr == 0 {
            // SAFETY: CTR_EL0 is readable from user space on every aarch64 Unix
            unsafe {
                asm!("mrs {}, ctr_el0", out(reg) ctr, options(nomem, nostack, preserves_flags))
            };
            CTR.store(ctr, Ordering::Relaxed);
        }
        let (start, end) = (start as u64, end as u64);
        // IDC and DIC: the hardware keeps the caches coherent itself
        let (idc, dic) = (ctr & (1 << 28) != 0, ctr & (1 << 29) != 0);
        let dline = 4u64 << ((ctr >> 16) & 15);
        let iline = 4u64 << (ctr & 15);
        if !idc {
            for a in (start - start % dline..end).step_by(dline as usize) {
                // SAFETY: a cache maintenance operation on mapped memory
                unsafe { asm!("dc cvau, {}", in(reg) a, options(nostack, preserves_flags)) };
            }
        }
        // SAFETY: a barrier
        unsafe { asm!("dsb ish", options(nostack, preserves_flags)) };
        if !dic {
            for a in (start - start % iline..end).step_by(iline as usize) {
                // SAFETY: as above
                unsafe { asm!("ic ivau, {}", in(reg) a, options(nostack, preserves_flags)) };
            }
            // SAFETY: a barrier
            unsafe { asm!("dsb ish", options(nostack, preserves_flags)) };
        }
        // SAFETY: a barrier
        unsafe { asm!("isb", options(nostack, preserves_flags)) };
        #[cfg(any(target_os = "linux", target_os = "android"))]
        sync_cores();
    }

    /// Makes every thread of the process serialize its instruction stream, as one that already
    /// runs may call into the new code; best effort, as a kernel without the command leaves
    /// threads that have not run the mapping, the only ones there are when it is fresh, as they
    /// are
    #[cfg(any(target_os = "linux", target_os = "android"))]
    fn sync_cores() {
        const PRIVATE_EXPEDITED_SYNC_CORE: libc::c_long = 32;
        const REGISTER_PRIVATE_EXPEDITED_SYNC_CORE: libc::c_long = 64;
        let call = |cmd: libc::c_long| {
            // SAFETY: membarrier takes no pointers
            unsafe { libc::syscall(libc::SYS_membarrier, cmd, 0 as libc::c_long) == 0 }
        };
        if !call(PRIVATE_EXPEDITED_SYNC_CORE) {
            let _ = call(REGISTER_PRIVATE_EXPEDITED_SYNC_CORE) && call(PRIVATE_EXPEDITED_SYNC_CORE);
        }
    }
}

#[cfg(test)]
mod tests {
    #[cfg(all(
        any(unix, windows),
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    use super::{ExecMem, UNMAP_GUARD_DROPS, UNMAP_GUARD_LAST};

    #[cfg(all(any(unix, windows), target_arch = "aarch64"))]
    fn ret_const(val: u16) -> [u8; 8] {
        // `mov w0, #val; ret`
        let mov = (0x5280_0000u32 | (u32::from(val) << 5)).to_le_bytes();
        let ret = 0xd65f_03c0u32.to_le_bytes();
        [
            mov[0], mov[1], mov[2], mov[3], ret[0], ret[1], ret[2], ret[3],
        ]
    }

    #[cfg(all(any(unix, windows), target_arch = "x86_64"))]
    fn ret_const(val: u16) -> [u8; 6] {
        // `mov eax, val; ret`
        let imm = u32::from(val).to_le_bytes();
        [0xb8, imm[0], imm[1], imm[2], imm[3], 0xc3]
    }

    #[cfg(all(
        any(unix, windows),
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    fn call_ret_u32(mem: &ExecMem) -> u32 {
        // SAFETY: callers only pass mappings containing `ret_const(...)`, a self-contained
        // `extern "C" fn() -> u32`
        let f: extern "C" fn() -> u32 = unsafe { std::mem::transmute(mem.base()) };
        f()
    }

    #[cfg(all(
        any(unix, windows),
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    fn unmap_guard_drops() -> usize {
        UNMAP_GUARD_DROPS.with(std::cell::Cell::get)
    }

    #[cfg(all(
        any(unix, windows),
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    fn last_unmapped_guard() -> (*mut u8, usize) {
        UNMAP_GUARD_LAST.with(std::cell::Cell::get)
    }

    #[test]
    #[cfg(all(
        any(unix, windows),
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    fn patch_panic_restores_executable_mode_and_unmaps() {
        let code = ret_const(42);
        let before = unmap_guard_drops();
        let good = ExecMem::new(&code, |_| {}).expect("map executable memory");
        assert_eq!(unmap_guard_drops(), before);
        assert_eq!(call_ret_u32(&good), 42);

        let mut failed_ptr = std::ptr::null();
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = ExecMem::new(&code, |dst| {
                failed_ptr = dst.as_ptr();
                panic!("patch failed");
            });
        }));
        assert!(panicked.is_err());
        assert!(!failed_ptr.is_null());
        assert_eq!(unmap_guard_drops(), before + 1);
        let (unmapped_ptr, unmapped_len) = last_unmapped_guard();
        assert_eq!(unmapped_ptr.cast_const(), failed_ptr);
        assert!(unmapped_len >= code.len());

        // On Apple Silicon, failing to restore `pthread_jit_write_protect_np(1)` leaves
        // MAP_JIT pages writable and non-executable, faulting this call with SIGBUS
        assert_eq!(call_ret_u32(&good), 42);

        // Mapping and executing another image on the same thread must keep working
        let after = ExecMem::new(&code, |_| {}).expect("map executable memory after unwind");
        assert_eq!(unmap_guard_drops(), before + 1);
        assert_eq!(call_ret_u32(&after), 42);
    }

    #[test]
    #[cfg(all(
        any(unix, windows),
        any(target_arch = "aarch64", target_arch = "x86_64")
    ))]
    fn nested_exec_mem_in_patch_keeps_write_and_exec_modes() {
        let base = ExecMem::new(&ret_const(42), |_| {}).expect("map baseline image");
        assert_eq!(call_ret_u32(&base), 42);

        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        assert_eq!(super::sys::jit_write_depth(), 0);

        let before = unmap_guard_drops();
        let mut inner_ok = None;
        let outer = ExecMem::new(&ret_const(1), |outer_dst| {
            #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
            let using_map_jit = super::sys::jit_write_depth() == 1;

            let inner = ExecMem::new(&ret_const(2), |inner_dst| {
                #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
                if using_map_jit {
                    assert_eq!(super::sys::jit_write_depth(), 2);
                }
                inner_dst.copy_from_slice(&ret_const(17));
            })
            .expect("nested ExecMem::new should succeed");
            inner_ok = Some(inner);
            assert_eq!(unmap_guard_drops(), before);

            #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
            if using_map_jit {
                assert_eq!(super::sys::jit_write_depth(), 1);
            }
            // Must remain writable after the nested guard dropped
            outer_dst.copy_from_slice(&ret_const(33));

            let mut inner_failed_ptr = std::ptr::null();
            let inner_panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = ExecMem::new(&ret_const(3), |dst| {
                    inner_failed_ptr = dst.as_ptr();
                    panic!("inner patch failed");
                });
            }));
            assert!(inner_panic.is_err());
            assert_eq!(unmap_guard_drops(), before + 1);
            assert_eq!(last_unmapped_guard().0.cast_const(), inner_failed_ptr);

            #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
            if using_map_jit {
                assert_eq!(super::sys::jit_write_depth(), 1);
            }
            // Must remain writable after the nested panicking guard unwound
            outer_dst.copy_from_slice(&ret_const(99));
        })
        .expect("outer ExecMem::new should succeed");

        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        assert_eq!(super::sys::jit_write_depth(), 0);
        assert_eq!(unmap_guard_drops(), before + 1);
        assert_eq!(call_ret_u32(&base), 42);
        assert_eq!(call_ret_u32(inner_ok.as_ref().expect("inner image")), 17);
        assert_eq!(call_ret_u32(&outer), 99);

        // Outer panic after nested normal and panicking mappings must unmap both failed
        // mappings and restore executable mode for surviving images
        let before_outer_panic = unmap_guard_drops();
        let mut survivor = None;
        let mut outer_failed_ptr = std::ptr::null();
        let outer_panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = ExecMem::new(&ret_const(4), |outer_dst| {
                outer_failed_ptr = outer_dst.as_ptr();
                survivor = Some(
                    ExecMem::new(&ret_const(5), |inner_dst| {
                        inner_dst.copy_from_slice(&ret_const(55));
                    })
                    .expect("nested ExecMem::new before outer panic"),
                );
                outer_dst.copy_from_slice(&ret_const(66));

                let mut inner_failed_ptr = std::ptr::null();
                let inner_panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let _ = ExecMem::new(&ret_const(6), |dst| {
                        inner_failed_ptr = dst.as_ptr();
                        panic!("inner panic before outer");
                    });
                }));
                assert!(inner_panic.is_err());
                assert_eq!(unmap_guard_drops(), before_outer_panic + 1);
                assert_eq!(last_unmapped_guard().0.cast_const(), inner_failed_ptr);

                outer_dst.copy_from_slice(&ret_const(77));
                panic!("outer patch failed");
            });
        }));
        assert!(outer_panic.is_err());
        assert!(!outer_failed_ptr.is_null());
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        assert_eq!(super::sys::jit_write_depth(), 0);
        assert_eq!(unmap_guard_drops(), before_outer_panic + 2);
        assert_eq!(last_unmapped_guard().0.cast_const(), outer_failed_ptr);

        assert_eq!(call_ret_u32(&base), 42);
        assert_eq!(call_ret_u32(&outer), 99);
        assert_eq!(call_ret_u32(survivor.as_ref().expect("inner survivor")), 55);

        let after = ExecMem::new(&ret_const(123), |_| {}).expect("map after nested panic");
        assert_eq!(unmap_guard_drops(), before_outer_panic + 2);
        assert_eq!(call_ret_u32(&after), 123);
    }
}
