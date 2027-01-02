//! An append-only array of fixed-width records which keeps its newest pages in memory and,
//! past a memory limit, its oldest in a file, until they are released

use std::cell::RefCell;
use std::collections::VecDeque;
use std::fs::File;
use std::path::PathBuf;

use eyre::{Result, ensure, eyre};

use super::pio::FileExt;
use super::{Config, SpillDir, as_bytes, as_bytes_mut};

/// Most words a page holds: 512 KiB, which a growing array never copies again
const PAGE: u64 = 1 << 16;
/// Pages read back from the file that stay in memory
const CACHED: usize = 4;

/// The file of the pages that left memory
struct PageFile {
    // dropped before its directory is removed
    file: File,
    _dir: SpillDir,
}

struct Filed {
    root: PathBuf,
    /// Made when the first page leaves memory, so an array that never outgrows its share needs
    /// no directory
    pages: Option<PageFile>,
    /// Pages written to the file, each at its number's offset
    written: usize,
    /// Pages memory may hold besides the cached ones
    resident: usize,
    /// The pages read last, the most recent first
    cache: RefCell<Vec<(usize, Vec<u64>)>>,
}

impl Filed {
    fn file(&mut self) -> Result<&File> {
        let pages = match self.pages.take() {
            Some(pages) => pages,
            None => {
                let dir = SpillDir::new(&self.root)?;
                PageFile { file: dir.file()?, _dir: dir }
            }
        };
        Ok(&self.pages.insert(pages).file)
    }
}

/// Records of `width` words each, numbered in the order they were pushed
pub struct Pages {
    width: usize,
    /// log2 of the records a page holds
    shift: u32,
    /// The pages in memory, the newest ones
    pages: VecDeque<Vec<u64>>,
    /// The number of the first page in memory: a page before it is released or in the file
    first: usize,
    /// The number of the first page not released
    released: usize,
    /// The buffer of a page that left memory, which the next new page takes
    spare: Option<Vec<u64>>,
    len: u64,
    filed: Option<Filed>,
}

impl Pages {
    /// An empty array of records of `width` words, a nonzero number of them. With `spill` its
    /// pages take at most about `spill.ram` bytes of memory
    pub fn new(width: usize, spill: Option<&Config>) -> Result<Self> {
        ensure!(width > 0, "a record of no words");
        let most = spill.map_or(PAGE, |cfg| (cfg.ram / 8 / 64).clamp(512, PAGE));
        let shift = (most / width as u64).max(1).ilog2();
        let bytes = (width as u64).checked_mul(8 << shift).ok_or_else(|| eyre!("spill page size overflow"))?;
        let filed = match spill {
            None => None,
            Some(cfg) => {
                let resident = usize::try_from(cfg.ram / bytes).unwrap_or(usize::MAX);
                Some(Filed {
                    root: cfg.dir.clone(),
                    pages: None,
                    written: 0,
                    resident: resident.saturating_sub(CACHED).max(1),
                    cache: RefCell::default(),
                })
            }
        };
        Ok(Self { width, shift, pages: VecDeque::new(), first: 0, released: 0, spare: None, len: 0, filed })
    }

    /// Records pushed
    pub fn len(&self) -> u64 {
        self.len
    }

    /// Whether no record was pushed
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Bytes of its pages the array moved to its file
    pub fn filed_bytes(&self) -> u64 {
        self.filed.as_ref().map_or(0, |f| f.written as u64 * self.page_bytes())
    }

    fn page_bytes(&self) -> u64 {
        (self.width as u64 * 8) << self.shift
    }

    /// Append `record`, of the array's width
    pub fn push(&mut self, record: &[u64]) -> Result<()> {
        ensure!(record.len() == self.width, "a record of another width");
        if self.len & ((1 << self.shift) - 1) == 0 {
            self.file_oldest()?;
            let mut page = self.spare.take().unwrap_or_default();
            page.try_reserve_exact(self.width << self.shift)?;
            self.pages.push_back(page);
        }
        let page = self.pages.back_mut().ok_or_else(|| eyre!("missing page"))?;
        page.extend_from_slice(record);
        self.len += 1;
        Ok(())
    }

    /// Every page in memory is full here, so the file holds whole pages
    fn file_oldest(&mut self) -> Result<()> {
        let bytes = self.page_bytes();
        while let Some(filed) = &mut self.filed
            && self.pages.len() >= filed.resident
            && let Some(page) = self.pages.front()
        {
            let offset = (self.first as u64)
                .checked_mul(bytes)
                .ok_or_else(|| eyre!("page file offset overflow"))?;
            filed.file()?.write_all_at(as_bytes(page), offset)?;
            filed.written += 1;
            self.evict_oldest();
        }
        Ok(())
    }

    /// Takes the oldest page out of memory and keeps its buffer for the next one
    fn evict_oldest(&mut self) {
        if let Some(mut page) = self.pages.pop_front() {
            page.clear();
            self.spare = Some(page);
            self.first += 1;
        }
    }

    /// Frees the memory of every page whose records are all numbered before `id`, which are
    /// not read again. A released page is never written to the file, and the records left keep
    /// their numbers
    pub fn release_before(&mut self, id: u64) -> Result<()> {
        let page = usize::try_from(id.min(self.len) >> self.shift)?;
        if page <= self.released {
            return Ok(());
        }
        self.released = page;
        while self.first < page {
            self.evict_oldest();
        }
        if let Some(filed) = &mut self.filed {
            filed.cache.get_mut().retain(|(n, _)| *n >= page);
        }
        Ok(())
    }

    /// Call `f` with the words of record `id`
    pub fn with<T>(&self, id: u64, f: impl FnOnce(&[u64]) -> T) -> Result<T> {
        ensure!(id < self.len, "record {id} of {}", self.len);
        let page = usize::try_from(id >> self.shift)?;
        ensure!(page >= self.released, "record {id} was released");
        let at = (id & ((1 << self.shift) - 1)) as usize * self.width;
        let words = at..at + self.width;
        if let Some(resident) = page.checked_sub(self.first) {
            return Ok(f(&self.pages[resident][words]));
        }
        let filed = self.filed.as_ref().ok_or_else(|| eyre!("page {page} left memory with no file"))?;
        let mut cache = filed.cache.borrow_mut();
        match cache.iter().position(|(n, _)| *n == page) {
            Some(0) => {}
            Some(i) => cache[..=i].rotate_right(1),
            None => {
                let mut buffer = if cache.len() < CACHED { Vec::new() } else { cache.pop().map_or_else(Vec::new, |(_, b)| b) };
                let words = self.width << self.shift;
                buffer.try_reserve_exact(words.saturating_sub(buffer.len()))?;
                buffer.resize(words, 0);
                let pages = filed.pages.as_ref().ok_or_else(|| eyre!("page {page} left memory with no file"))?;
                pages.file.read_exact_at(as_bytes_mut(&mut buffer), page as u64 * self.page_bytes())?;
                cache.insert(0, (page, buffer));
            }
        }
        Ok(f(&cache[0].1[words]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dir(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("warpspec-pages-{name}-{}", std::process::id()))
    }

    #[test]
    fn records_read_back_from_memory_and_the_file() {
        let record = |id: u64| [id, id.wrapping_mul(0x9e37_79b9_7f4a_7c15), !id];
        for ram in [None, Some(0), Some(1 << 16), Some(1 << 30)] {
            let cfg = ram.map(|ram| Config { dir: dir(&format!("{ram}")), ram });
            let mut pages = Pages::new(3, cfg.as_ref()).unwrap();
            for id in 0..20_000 {
                pages.push(&record(id)).unwrap();
                // a search reads the oldest unexpanded state as it appends new ones
                assert!(pages.with(id / 3, |w| w == record(id / 3)).unwrap());
            }
            assert_eq!(pages.len(), 20_000);
            let held: usize = pages.pages.iter().map(|p| p.capacity() * 8).sum();
            match ram {
                None | Some(0x4000_0000) => assert_eq!(pages.filed_bytes(), 0),
                Some(ram) => {
                    assert!(pages.filed_bytes() > 0);
                    assert!(held as u64 <= ram.max(8 << 10), "{held} bytes held of {ram}");
                }
            }
            for id in (0..20_000).rev().step_by(7).chain(0..20_000) {
                assert!(pages.with(id, |w| w == record(id)).unwrap(), "record {id} at {ram:?}");
            }
            assert!(pages.with(20_000, |_| ()).is_err());
            drop(pages);
            match cfg {
                Some(cfg) if cfg.ram < 1 << 30 => {
                    assert_eq!(cfg.dir.read_dir().unwrap().count(), 0);
                    std::fs::remove_dir(cfg.dir).unwrap();
                }
                Some(cfg) => assert!(!cfg.dir.exists(), "a directory no page needed"),
                None => {}
            }
        }
    }

    #[test]
    fn released_pages_leave_memory_and_are_never_filed() {
        let record = |id: u64| [id, !id];
        for ram in [None, Some(0), Some(6 * 4096), Some(1 << 30)] {
            let cfg = ram.map(|ram| Config { dir: dir(&format!("release-{ram}")), ram });
            let mut pages = Pages::new(2, cfg.as_ref()).unwrap();
            let per_page = 1u64 << pages.shift;
            let window = 3 * per_page;
            for id in 0..40 * per_page {
                pages.push(&record(id)).unwrap();
                let live = id.saturating_sub(window);
                pages.release_before(live).unwrap();
                // the window's four pages, the cached ones and one spare buffer
                let cached = pages.filed.as_ref().map_or(0, |f| f.cache.borrow().len());
                assert!(pages.pages.len() + cached <= 4 + CACHED, "{} pages at {id}", pages.pages.len());
                assert!(pages.with(live, |w| w == record(live)).unwrap());
                assert!(pages.with(id, |w| w == record(id)).unwrap());
            }
            let live = 40 * per_page - 1 - window;
            let filed = pages.filed_bytes();
            match ram {
                // every page is released before the memory limit would file it
                None | Some(0x4000_0000) => assert_eq!(filed, 0),
                Some(_) => assert!(filed > 0),
            }
            for id in live..40 * per_page {
                assert!(pages.with(id, |w| w == record(id)).unwrap(), "record {id} at {ram:?}");
            }
            assert!(pages.with(0, |_| ()).is_err());

            // a whole array released still numbers what comes next
            pages.release_before(u64::MAX).unwrap();
            assert!(pages.pages.is_empty());
            assert!(pages.with(40 * per_page - 1, |_| ()).is_err());
            let next = 40 * per_page;
            pages.push(&record(next)).unwrap();
            assert!(pages.with(next, |w| w == record(next)).unwrap());
            drop(pages);
            if let Some(cfg) = cfg
                && filed > 0
            {
                std::fs::remove_dir(cfg.dir).unwrap();
            }
        }
    }

    #[test]
    fn failed_spill_write_preserves_resident_pages() {
        let record = |id: u64| [id, !id];
        let root = dir("write-failure");
        let _ = std::fs::remove_dir_all(&root);
        // width 2 gives 256 records (4096 bytes) per page; ram = 6 pages leaves resident = 2
        let cfg = Config { dir: root.clone(), ram: 6 * 4096 };
        let mut pages = Pages::new(2, Some(&cfg)).unwrap();
        let per_page = 1u64 << pages.shift;
        assert_eq!(pages.filed.as_ref().unwrap().resident, 2);

        // fill three pages so page 0 is on disk and pages 1 and 2 stay resident
        let initial = 3 * per_page;
        for id in 0..initial {
            pages.push(&record(id)).unwrap();
        }
        assert_eq!(pages.filed.as_ref().unwrap().written, 1);
        assert_eq!(pages.pages.len(), 2);

        // swap in a read-only handle so the next spill write fails deterministically
        let ro_path = root.join("readonly.bin");
        File::create(&ro_path).unwrap();
        let ro = File::open(&ro_path).unwrap();
        let file = |pages: &mut Pages, f| std::mem::replace(&mut pages.filed.as_mut().unwrap().pages.as_mut().unwrap().file, f);
        let saved = file(&mut pages, ro);

        assert!(pages.push(&record(initial)).is_err());
        assert_eq!(pages.len(), initial);
        assert_eq!(pages.filed.as_ref().unwrap().written, 1);
        assert_eq!(pages.pages.len(), 2);
        for id in per_page..initial {
            assert_eq!(pages.with(id, |w| [w[0], w[1]]).unwrap(), record(id), "resident record {id}");
        }

        // restoring the writable file leaves earlier spilled pages intact and allows retry
        drop(file(&mut pages, saved));
        pages.push(&record(initial)).unwrap();
        assert_eq!(pages.len(), initial + 1);
        assert_eq!(pages.filed.as_ref().unwrap().written, 2);
        for id in 0..=initial {
            assert_eq!(pages.with(id, |w| [w[0], w[1]]).unwrap(), record(id), "record {id}");
        }

        drop(pages);
        std::fs::remove_file(&ro_path).unwrap();
        assert_eq!(root.read_dir().unwrap().count(), 0);
        std::fs::remove_dir(&root).unwrap();
    }
}
