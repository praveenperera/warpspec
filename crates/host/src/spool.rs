//! The frontier's spool (`packed::Spool`): one unlinked file under the run's spill directory,
//! which the plain search writes a level's packed blocks to once the frontier would take memory
//! the visited set needs. Workers read a block back as they take it to expand, from any thread
//! at once, and on Linux the file then gives that block's disk space back, so the file holds
//! only the blocks still waiting.

use std::fs::{File, OpenOptions};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::{Result, WrapErr};

use warpspec_store::packed::Spool;

pub(crate) struct FileSpool {
    file: File,
    /// The file's path, when it could not be unlinked while open
    path: Option<PathBuf>,
    /// Where the next block goes
    end: Mutex<u64>,
    /// Bytes written and not yet read back, and the most there were
    held: AtomicU64,
    peak: AtomicU64,
    /// Bytes written in all
    pub(crate) written: AtomicU64,
    #[cfg(not(unix))]
    io: Mutex<()>,
}

impl FileSpool {
    pub(crate) fn create(dir: &Path) -> Result<Self> {
        std::fs::create_dir_all(dir).wrap_err_with(|| format!("create the spill directory {}", dir.display()))?;
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let path = dir.join(format!("warpspec-frontier-{}-{nanos}", std::process::id()));
        let file = OpenOptions::new().read(true).write(true).create_new(true).open(&path).wrap_err_with(|| format!("create the frontier's spool file {}", path.display()))?;
        // unlinked, the file goes when the run ends, however it ends
        let path = std::fs::remove_file(&path).err().map(|_| path);
        Ok(Self {
            file,
            path,
            end: Mutex::new(0),
            held: AtomicU64::new(0),
            peak: AtomicU64::new(0),
            written: AtomicU64::new(0),
            #[cfg(not(unix))]
            io: Mutex::new(()),
        })
    }

    /// The most bytes the file held at once
    pub(crate) fn peak(&self) -> u64 {
        self.peak.load(Ordering::Relaxed)
    }

    #[cfg(unix)]
    fn write_at(&self, data: &[u8], at: u64) -> std::io::Result<()> {
        std::os::unix::fs::FileExt::write_all_at(&self.file, data, at)
    }

    #[cfg(unix)]
    fn read_at(&self, buf: &mut [u8], at: u64) -> std::io::Result<()> {
        std::os::unix::fs::FileExt::read_exact_at(&self.file, buf, at)
    }

    #[cfg(not(unix))]
    fn write_at(&self, data: &[u8], at: u64) -> std::io::Result<()> {
        use std::io::{Seek, SeekFrom, Write};
        let _g = self.io.lock().unwrap_or_else(|e| e.into_inner());
        let mut f = &self.file;
        f.seek(SeekFrom::Start(at))?;
        f.write_all(data)
    }

    #[cfg(not(unix))]
    fn read_at(&self, buf: &mut [u8], at: u64) -> std::io::Result<()> {
        use std::io::{Read, Seek, SeekFrom};
        let _g = self.io.lock().unwrap_or_else(|e| e.into_inner());
        let mut f = &self.file;
        f.seek(SeekFrom::Start(at))?;
        f.read_exact(buf)
    }

    /// Gives back the disk space of `len` bytes at `at`, read and not needed again
    fn punch(&self, at: u64, len: usize) {
        #[cfg(target_os = "linux")]
        {
            use std::os::fd::AsRawFd;
            // SAFETY: fallocate on our own open file; punching a hole only turns the range into
            // zeros, and no block is read twice. A filesystem that cannot punch holes keeps the
            // space until the file closes, which costs disk and nothing else
            unsafe { libc::fallocate(self.file.as_raw_fd(), libc::FALLOC_FL_PUNCH_HOLE | libc::FALLOC_FL_KEEP_SIZE, at as libc::off_t, len as libc::off_t) };
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (at, len);
    }
}

/// Bytes free to an unprivileged writer on the filesystem holding `dir`, where the system says
pub(crate) fn free_bytes(dir: &Path) -> Option<u64> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let c = std::ffi::CString::new(dir.as_os_str().as_bytes()).ok()?;
        let mut st: libc::statvfs = unsafe { std::mem::zeroed() };
        // SAFETY: a NUL-terminated path and a statvfs the call fills
        if unsafe { libc::statvfs(c.as_ptr(), &mut st) } != 0 {
            return None;
        }
        Some(st.f_bavail as u64 * st.f_frsize as u64)
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        None
    }
}

impl Spool for FileSpool {
    fn put(&self, data: &[u8]) -> std::io::Result<u64> {
        let mut end = self.end.lock().unwrap_or_else(|e| e.into_inner());
        let at = *end;
        self.write_at(data, at)?;
        *end += data.len() as u64;
        let len = data.len() as u64;
        self.written.fetch_add(len, Ordering::Relaxed);
        let held = self.held.fetch_add(len, Ordering::Relaxed) + len;
        self.peak.fetch_max(held, Ordering::Relaxed);
        Ok(at)
    }

    fn get(&self, at: u64, len: usize) -> std::io::Result<Vec<u8>> {
        let mut buf = vec![0u8; len];
        self.read_at(&mut buf, at)?;
        Ok(buf)
    }

    fn release(&self, at: u64, len: usize) {
        self.punch(at, len);
        self.held.fetch_sub(len as u64, Ordering::Relaxed);
    }
}

impl Drop for FileSpool {
    fn drop(&mut self) {
        if let Some(p) = &self.path {
            let _ = std::fs::remove_file(p);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn free_bytes_reads_the_disk() {
        let free = free_bytes(&std::env::temp_dir());
        if cfg!(unix) {
            assert!(free.is_some_and(|f| f > 0), "{free:?}");
        }
        assert_eq!(free_bytes(Path::new("/no/such/dir/here")), None);
    }

    #[test]
    fn blocks_come_back_from_any_thread_and_the_file_gives_back_their_space() {
        let dir = std::env::temp_dir().join(format!("warpspec-spool-test-{}", std::process::id()));
        let sp = FileSpool::create(&dir).unwrap();
        // the file is unlinked as soon as it is open
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0);
        let blocks: Vec<Vec<u8>> = (0..64u32).map(|i| (0..(5000 + i * 37)).map(|j| (i ^ j) as u8).collect()).collect();
        let at: Vec<u64> = blocks.iter().map(|b| sp.put(b).unwrap()).collect();
        let total: u64 = blocks.iter().map(|b| b.len() as u64).sum();
        assert_eq!(sp.peak(), total);
        std::thread::scope(|sc| {
            for t in 0..4 {
                let (sp, blocks, at) = (&sp, &blocks, &at);
                sc.spawn(move || {
                    for i in (t..blocks.len()).step_by(4) {
                        assert_eq!(&sp.get(at[i], blocks[i].len()).unwrap(), &blocks[i]);
                        sp.release(at[i], blocks[i].len());
                    }
                });
            }
        });
        assert_eq!(sp.held.load(Ordering::Relaxed), 0);
        assert_eq!(sp.written.load(Ordering::Relaxed), total);
        drop(sp);
        std::fs::remove_dir(&dir).unwrap();
    }
}
