//! Windows file identity and directory access without opening file contents

use std::fs::{File, Metadata};
use std::os::windows::fs::OpenOptionsExt;
use std::os::windows::io::{AsRawHandle, RawHandle};
use std::path::Path;

const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
const FILE_ADD_FILE: u32 = 2;
const FILE_ADD_SUBDIRECTORY: u32 = 4;

// BY_HANDLE_FILE_INFORMATION uses two DWORDs per FILETIME, aligned to four bytes
#[repr(C)]
#[derive(Default)]
struct FileInformation {
    attributes: u32,
    times: [[u32; 2]; 3],
    volume: u32,
    size: [u32; 2],
    links: u32,
    index_high: u32,
    index_low: u32,
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn GetFileInformationByHandle(handle: RawHandle, info: *mut FileInformation) -> i32;
    fn GetFileInformationByHandleEx(
        handle: RawHandle,
        class: i32,
        info: *mut u32,
        size: u32,
    ) -> i32;
}

fn open(path: &Path, access: u32) -> Option<File> {
    // backup semantics permits directory handles, and zero access needs no data read
    File::options()
        .access_mode(access)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(path)
        .ok()
}

pub(super) fn file_id(path: &Path, _: &Metadata) -> Option<(u64, u64)> {
    let file = open(path, 0)?;
    let mut info = FileInformation::default();
    // SAFETY: the handle is live and the output has the Win32 layout
    if unsafe { GetFileInformationByHandle(file.as_raw_handle(), &mut info) } == 0 {
        return None;
    }
    let index = (u64::from(info.index_high) << 32) | u64::from(info.index_low);
    (index != 0).then_some((u64::from(info.volume), index))
}

pub(super) fn case_sensitive(dir: &Path) -> Option<bool> {
    const FILE_CASE_SENSITIVE_INFO: i32 = 23;
    const FILE_CS_FLAG_CASE_SENSITIVE_DIR: u32 = 1;
    let file = open(dir, 0)?;
    let mut flags = 0u32;
    // SAFETY: FILE_CASE_SENSITIVE_INFO contains one DWORD and the handle stays live
    let ok = unsafe {
        GetFileInformationByHandleEx(
            file.as_raw_handle(),
            FILE_CASE_SENSITIVE_INFO,
            &mut flags,
            size_of::<u32>() as u32,
        )
    };
    (ok != 0).then_some(flags & FILE_CS_FLAG_CASE_SENSITIVE_DIR != 0)
}

pub(super) fn can_create(dir: &Path, subdirectory: bool) -> bool {
    let access = if subdirectory {
        FILE_ADD_SUBDIRECTORY
    } else {
        FILE_ADD_FILE
    };
    open(dir, access).is_some()
}
