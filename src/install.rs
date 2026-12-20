//! The installed `warpspec` a check or generation runs as, pinned against `warpspec upgrade`
//!
//! [`Pinned::acquire`] takes a shared hold on the install directory's upgrade lock, which
//! `warpspec upgrade` takes exclusively, then confirms the file at this executable's path is
//! still the one this process runs. An upgrade that finished first is found and stops the
//! run; one that starts later waits until the run ends. The cache is written only under a pin
//! ([`crate::cache::Store::for_check`], [`crate::cache::image`])

use std::fs::File;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

/// The lock file `warpspec upgrade` holds exclusively in an install directory while it
/// replaces the binaries there, and a running check holds shared
pub(crate) const UPGRADE_LOCK: &str = ".warpspec-upgrade.lock";

/// This process's executable, confirmed to be the file installed at its path, with a shared
/// hold on that directory's upgrade lock until dropped
pub(crate) struct Pinned {
    /// None where the directory has no lock file and this run cannot create one, as in a
    /// read-only install, which no `warpspec upgrade` can replace either
    _hold: Option<File>,
}

/// Why a run could not pin its executable
#[derive(Debug)]
pub(crate) enum PinError {
    /// The operating system did not say where this executable is
    Locate(String),
    /// The file at `path` is no longer the binary this process runs
    Replaced(PathBuf),
    /// The install directory's upgrade lock exists or can be made but could not be held, so
    /// nothing keeps an upgrade from replacing this warpspec while the run writes
    Lock { path: PathBuf, why: String },
    /// This platform has no way to tell whether the file at its path is the binary this
    /// process runs, so no run can rule out a replaced one
    Unverifiable,
}

impl PinError {
    /// What stopped the run
    pub(crate) fn message(&self) -> String {
        match self {
            Self::Locate(why) => format!("locate the running warpspec executable: {why}"),
            Self::Replaced(path) => format!(
                "{} was replaced before this check acquired the upgrade lock, so this warpspec no longer matches the installed binary",
                path.display()
            ),
            Self::Lock { path, why } => format!(
                "hold the upgrade lock {} shared: {why}",
                path.display()
            ),
            Self::Unverifiable => "this platform cannot confirm the running warpspec is the installed binary, so it cannot run checks safely beside `warpspec upgrade`".into(),
        }
    }

    /// What the user can do about it
    pub(crate) fn hint(&self) -> Option<&'static str> {
        match self {
            Self::Locate(_) | Self::Lock { .. } | Self::Unverifiable => None,
            Self::Replaced(_) => Some("run the check again with the installed warpspec"),
        }
    }
}

impl std::fmt::Display for PinError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message())?;
        if let Some(hint) = self.hint() {
            write!(f, "; {hint}")?;
        }
        Ok(())
    }
}

impl std::error::Error for PinError {}

impl Pinned {
    /// Pins this executable for the rest of the run, waiting for an upgrade of its install
    /// directory to finish first
    pub(crate) fn acquire() -> Result<Self, PinError> {
        if !VERIFIES_RUNNING_EXE {
            return Err(PinError::Unverifiable);
        }
        let exe = std::env::current_exe().map_err(|e| PinError::Locate(e.to_string()))?;
        Self::at(&exe)
    }

    /// Pins the executable this process was started as through `exe`, a path that may pass
    /// through symlinks
    fn at(exe: &Path) -> Result<Self, PinError> {
        // `warpspec upgrade` replaces and locks the file the links lead to, so the pin holds
        // that file's directory, as `upgrade`'s install does; a path that no longer resolves,
        // as Linux reports a deleted executable, was replaced
        let path = std::fs::canonicalize(exe).map_err(|e| match e.kind() {
            std::io::ErrorKind::NotFound => PinError::Replaced(exe.to_owned()),
            _ => PinError::Locate(format!("{}: {e}", exe.display())),
        })?;
        let before = Identity::of(&path);
        // taken before the file is checked, so an upgrade either finished first and is found
        // below or waits until this run drops the hold
        let hold = match path.parent() {
            Some(dir) => hold_shared(dir)?,
            None => None,
        };
        let unchanged = before.is_some() && Identity::of(&path) == before;
        if unchanged && matches_running_exe(&path) {
            Ok(Self { _hold: hold })
        } else {
            Err(PinError::Replaced(path))
        }
    }
}

/// What tells a file apart from one written over it in place or renamed onto its path: its
/// size and modification time, and on Unix its device, inode and change time, which no tool
/// sets back
#[derive(Debug, PartialEq, Eq)]
struct Identity {
    len: u64,
    modified: SystemTime,
    #[cfg(unix)]
    node: (u64, u64, i64, i64),
}

impl Identity {
    fn of(path: &Path) -> Option<Self> {
        let meta = std::fs::metadata(path).ok()?;
        Some(Self {
            len: meta.len(),
            modified: meta.modified().ok()?,
            #[cfg(unix)]
            node: {
                use std::os::unix::fs::MetadataExt;
                (meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec())
            },
        })
    }
}

/// A shared lock on `dir`'s upgrade lock file, created if missing; none only in a read-only
/// install, where the file cannot be created and does not exist, so no `warpspec upgrade` can
/// lock it either. Any other failure to open or lock it is an error, so a run never goes on
/// unpinned beside an upgrade that can still lock the directory
fn hold_shared(dir: &Path) -> Result<Option<File>, PinError> {
    use std::io::ErrorKind;
    let path = dir.join(UPGRADE_LOCK);
    let failed = |e: std::io::Error| PinError::Lock {
        path: path.clone(),
        why: e.to_string(),
    };
    let file = match std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
    {
        Ok(file) => file,
        Err(e)
            if matches!(
                e.kind(),
                ErrorKind::PermissionDenied | ErrorKind::ReadOnlyFilesystem
            ) =>
        {
            match File::open(&path) {
                Ok(file) => file,
                Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(failed(e)),
            }
        }
        Err(e) => return Err(failed(e)),
    };
    file.lock_shared().map_err(failed)?;
    Ok(Some(file))
}

/// Whether [`matches_running_exe`] can tell anything on this platform
const VERIFIES_RUNNING_EXE: bool = cfg!(any(target_os = "linux", target_os = "macos", windows));

/// Whether `exe` on disk still names the binary mapped into this running process:
/// - Linux compares `(dev, ino)` against `/proc/self/exe`
/// - macOS queries `PROC_PIDREGIONPATHINFO` for this executable's mapped text vnode `(dev, ino)`
/// - Windows opens the mapped section's live NT path (`K32GetMappedFileNameW` via
///   `\\?\GLOBALROOT`) and `exe`, comparing `(dwVolumeSerialNumber, nFileIndexHigh,
///   nFileIndexLow)` via `GetFileInformationByHandle`
/// - Other platforms fail closed rather than trust an unverified path ([`VERIFIES_RUNNING_EXE`])
fn matches_running_exe(exe: &Path) -> bool {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt;
        match (std::fs::metadata("/proc/self/exe"), std::fs::metadata(exe)) {
            (Ok(running), Ok(installed)) => {
                running.dev() == installed.dev() && running.ino() == installed.ino()
            }
            _ => false,
        }
    }
    #[cfg(target_os = "macos")]
    {
        use std::ffi::{c_int, c_void};
        use std::os::unix::fs::MetadataExt;

        // mirrors `struct proc_regioninfo` and `struct proc_regionwithpathinfo` in <sys/proc_info.h>
        const PROC_PIDREGIONPATHINFO: c_int = 8;
        #[repr(C)]
        struct ProcRegionInfo {
            _pri_protection: u32,
            _pri_max_protection: u32,
            _pri_inheritance: u32,
            _pri_flags: u32,
            _pri_offset: u64,
            _pri_behavior: u32,
            _pri_user_wired_count: u32,
            _pri_user_tag: u32,
            _pri_pages_resident: u32,
            _pri_pages_shared_now_private: u32,
            _pri_pages_swapped_out: u32,
            _pri_pages_dirtied: u32,
            _pri_ref_count: u32,
            _pri_shadow_depth: u32,
            _pri_share_mode: u32,
            _pri_private_pages_resident: u32,
            _pri_shared_pages_resident: u32,
            _pri_obj_id: u32,
            _pri_depth: u32,
            pri_address: u64,
            pri_size: u64,
        }
        #[repr(C)]
        struct ProcRegionWithPathInfo {
            prp_prinfo: ProcRegionInfo,
            prp_vip: libc::vnode_info_path,
        }
        const _: () = assert!(std::mem::size_of::<ProcRegionInfo>() == 96);

        let Ok(installed) = std::fs::metadata(exe) else {
            return false;
        };
        let addr = matches_running_exe as *const () as usize as u64;
        let mut info = std::mem::MaybeUninit::<ProcRegionWithPathInfo>::zeroed();
        let size = std::mem::size_of::<ProcRegionWithPathInfo>() as c_int;
        // SAFETY: info is a zeroed buffer of size `size` matching PROC_PIDREGIONPATHINFO
        let n = unsafe {
            libc::proc_pidinfo(
                libc::getpid(),
                PROC_PIDREGIONPATHINFO,
                addr,
                info.as_mut_ptr().cast::<c_void>(),
                size,
            )
        };
        if n < size {
            return false;
        }
        // SAFETY: proc_pidinfo populated the full ProcRegionWithPathInfo struct
        let info = unsafe { info.assume_init() };
        let start = info.prp_prinfo.pri_address;
        let end = start.saturating_add(info.prp_prinfo.pri_size);
        if addr < start || addr >= end {
            return false;
        }
        let stat = info.prp_vip.vip_vi.vi_stat;
        stat.vst_ino != 0
            && stat.vst_dev == installed.dev() as u32
            && stat.vst_ino == installed.ino()
    }
    #[cfg(windows)]
    {
        use std::ffi::c_void;
        use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};

        use windows_sys::Win32::Foundation::{HANDLE, INVALID_HANDLE_VALUE};
        use windows_sys::Win32::Storage::FileSystem::{
            BY_HANDLE_FILE_INFORMATION, CreateFileW, FILE_ATTRIBUTE_NORMAL, FILE_SHARE_DELETE,
            FILE_SHARE_READ, FILE_SHARE_WRITE, GetFileInformationByHandle, OPEN_EXISTING,
        };
        use windows_sys::Win32::System::ProcessStatus::K32GetMappedFileNameW;
        use windows_sys::Win32::System::Threading::GetCurrentProcess;

        fn file_id(handle: HANDLE) -> Option<(u32, u32, u32)> {
            let mut info = BY_HANDLE_FILE_INFORMATION::default();
            // SAFETY: handle is open and info points to valid storage
            let ok = unsafe { GetFileInformationByHandle(handle, &raw mut info) };
            if ok == 0 || (info.nFileIndexHigh == 0 && info.nFileIndexLow == 0) {
                return None;
            }
            Some((
                info.dwVolumeSerialNumber,
                info.nFileIndexHigh,
                info.nFileIndexLow,
            ))
        }

        let mapped = {
            let mut cap = 512usize;
            let addr = matches_running_exe as *const () as *const c_void;
            loop {
                let mut buf = vec![0u16; cap];
                // SAFETY: GetCurrentProcess returns the current-process pseudo-handle, addr points
                // into this executable's mapped text section, and buf holds cap UTF-16 code units
                let len = unsafe {
                    K32GetMappedFileNameW(
                        GetCurrentProcess(),
                        addr,
                        buf.as_mut_ptr(),
                        buf.len() as u32,
                    )
                } as usize;
                if len == 0 {
                    return false;
                }
                if len < buf.len() - 1 {
                    buf.truncate(len);
                    break buf;
                }
                if cap >= 32_768 {
                    return false;
                }
                cap *= 2;
            }
        };

        // K32GetMappedFileNameW returns an NT device path (`\Device\HarddiskVolumeX\...`), which
        // Win32 CreateFileW opens through `\\?\GLOBALROOT`
        let mut globalroot: Vec<u16> = r"\\?\GLOBALROOT".encode_utf16().collect();
        globalroot.extend_from_slice(&mapped);
        globalroot.push(0);

        let share = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
        // SAFETY: globalroot is NUL-terminated UTF-16; access 0 queries metadata without blocking
        let raw_running = unsafe {
            CreateFileW(
                globalroot.as_ptr(),
                0,
                share,
                std::ptr::null(),
                OPEN_EXISTING,
                FILE_ATTRIBUTE_NORMAL,
                std::ptr::null_mut(),
            )
        };
        if raw_running.is_null() || raw_running == INVALID_HANDLE_VALUE {
            return false;
        }
        // SAFETY: raw_running is a valid handle newly opened by CreateFileW
        let running_handle = unsafe { OwnedHandle::from_raw_handle(raw_running) };

        let Ok(installed_file) = std::fs::File::open(exe) else {
            return false;
        };

        let Some(running_id) = file_id(running_handle.as_raw_handle() as HANDLE) else {
            return false;
        };
        let Some(installed_id) = file_id(installed_file.as_raw_handle() as HANDLE) else {
            return false;
        };
        running_id == installed_id
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        let _ = exe;
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Held by each test that pins the test binary, since they all lock its directory and
    /// assert who else holds that lock
    static BINARY_DIR: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[test]
    fn the_test_binary_pins_itself_and_holds_the_lock_shared() {
        let _serial = BINARY_DIR.lock().unwrap_or_else(|e| e.into_inner());
        let pinned = Pinned::acquire().expect("the running test binary is the file at its path");
        let dir = std::env::current_exe().unwrap();
        let lock = File::open(dir.parent().unwrap().join(UPGRADE_LOCK)).unwrap();
        // an upgrade's exclusive lock waits while the pin holds it shared
        assert!(matches!(
            lock.try_lock(),
            Err(std::fs::TryLockError::WouldBlock)
        ));
        // another check's shared hold does not
        lock.try_lock_shared().unwrap();
        lock.unlock().unwrap();
        drop(pinned);
        lock.try_lock().unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_symlinked_executable_holds_the_lock_upgrade_takes() {
        let _serial = BINARY_DIR.lock().unwrap_or_else(|e| e.into_inner());
        let exe = std::fs::canonicalize(std::env::current_exe().unwrap()).unwrap();
        let links = tempfile::tempdir().unwrap();
        let link = links.path().join("warpspec");
        std::os::unix::fs::symlink(&exe, &link).unwrap();
        let pinned = Pinned::at(&link).expect("the link leads to the running test binary");
        // `warpspec upgrade` locks the directory of the file the link leads to
        assert!(!links.path().join(UPGRADE_LOCK).exists());
        let lock = File::open(exe.parent().unwrap().join(UPGRADE_LOCK)).unwrap();
        assert!(matches!(
            lock.try_lock(),
            Err(std::fs::TryLockError::WouldBlock)
        ));
        drop(pinned);
        lock.try_lock().unwrap();
    }

    #[test]
    fn a_missing_executable_was_replaced() {
        let dir = tempfile::tempdir().unwrap();
        let gone = dir.path().join("warpspec (deleted)");
        assert!(matches!(
            Pinned::at(&gone),
            Err(PinError::Replaced(path)) if path == gone
        ));
    }

    #[test]
    fn an_upgrade_lock_that_cannot_be_held_fails_closed() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join(UPGRADE_LOCK)).unwrap();
        assert!(matches!(
            hold_shared(dir.path()),
            Err(PinError::Lock { path, .. }) if path == dir.path().join(UPGRADE_LOCK)
        ));
        let writable = tempfile::tempdir().unwrap();
        assert!(hold_shared(writable.path()).unwrap().is_some());
        assert!(writable.path().join(UPGRADE_LOCK).is_file());
    }

    #[test]
    fn another_file_at_the_path_is_not_the_running_binary() {
        let dir = tempfile::tempdir().unwrap();
        let other = dir.path().join("warpspec");
        std::fs::write(&other, b"not this process").unwrap();
        assert!(!matches_running_exe(&other));
        assert!(!matches_running_exe(&dir.path().join("missing")));
        assert!(matches_running_exe(&std::env::current_exe().unwrap()));
    }
}
