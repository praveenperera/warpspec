use std::fs::{File, OpenOptions};
use std::io::{self, BufWriter, Read, Seek, Write};
use std::path::Path;

const MAGIC: &[u8; 8] = b"WSRANKED";
const VERSION: u32 = 1;
const HEADER: u64 = 16;
const FOOTER: u64 = 16;
const ROOT: u64 = u64::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamError {
    Io(io::ErrorKind),
    Manifest,
    Truncated,
    Checksum,
    Offset,
    Depth,
    Rank,
    Overflow,
}

impl From<io::Error> for StreamError {
    fn from(error: io::Error) -> Self {
        if error.kind() == io::ErrorKind::UnexpectedEof { Self::Truncated } else { Self::Io(error.kind()) }
    }
}

const TABLE: [u64; 256] = {
    let mut table = [0; 256];
    let mut i = 0;
    while i < 256 {
        let mut crc = (i as u64) << 56;
        let mut bit = 0;
        while bit < 8 {
            crc = if crc >> 63 == 0 { crc << 1 } else { (crc << 1) ^ 0x42f0_e1eb_a9ea_3693 };
            bit += 1;
        }
        table[i] = crc;
        i += 1;
    }
    table
};

fn crc64(mut crc: u64, bytes: &[u8]) -> u64 {
    for &byte in bytes {
        crc = (crc << 8) ^ TABLE[usize::from((crc >> 56) as u8 ^ byte)];
    }
    crc
}

fn record_crc(bytes: &[u8]) -> u64 {
    crc64(crc64(0, &bytes[..48]), &bytes[56..])
}

fn header<const W: usize>() -> Result<[u8; 16], StreamError> {
    let words = u32::try_from(W).map_err(|_| StreamError::Overflow)?;
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(MAGIC);
    bytes[8..12].copy_from_slice(&VERSION.to_le_bytes());
    bytes[12..].copy_from_slice(&words.to_le_bytes());
    Ok(bytes)
}

fn stride<const W: usize>() -> u64 {
    56 + 8 * W as u64
}

fn offset<const W: usize>(id: u64) -> Result<u64, StreamError> {
    id.checked_mul(stride::<W>()).and_then(|n| HEADER.checked_add(n)).ok_or(StreamError::Overflow)
}

fn index<const W: usize>(at: u64, count: u64) -> Result<u64, StreamError> {
    let delta = at.checked_sub(HEADER).ok_or(StreamError::Offset)?;
    let id = delta / stride::<W>();
    if id >= count || !delta.is_multiple_of(stride::<W>()) {
        return Err(StreamError::Offset);
    }
    Ok(id)
}

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

pub(super) struct Writer<const W: usize> {
    out: BufWriter<File>,
    count: u64,
    digest: u64,
    record: Vec<u8>,
}

impl<const W: usize> Writer<W> {
    pub(super) fn create(path: &Path) -> Result<Self, StreamError> {
        let header = header::<W>()?;
        let file = OpenOptions::new().create_new(true).read(true).append(true).open(path)?;
        let mut out = BufWriter::new(file);
        out.write_all(&header)?;
        let size = usize::try_from(stride::<W>()).map_err(|_| StreamError::Overflow)?;
        Ok(Self { out, count: 0, digest: crc64(0, &header), record: Vec::with_capacity(size) })
    }

    pub(super) fn append(
        &mut self,
        depth: u32,
        parent: Option<u64>,
        ordinal: u64,
        rank: i64,
        state: &[u64; W],
    ) -> Result<u64, StreamError> {
        let at = offset::<W>(self.count)?;
        let (parent_id, parent_offset) = match parent {
            None => (ROOT, ROOT),
            Some(prev) => (index::<W>(prev, self.count)?, prev),
        };
        let bytes = &mut self.record;
        bytes.clear();
        bytes.extend(depth.to_le_bytes());
        bytes.extend(u32::try_from(W).map_err(|_| StreamError::Overflow)?.to_le_bytes());
        for field in [self.count, parent_id, parent_offset, ordinal] {
            bytes.extend(field.to_le_bytes());
        }
        bytes.extend(rank.to_le_bytes());
        bytes.extend([0; 8]);
        for x in state {
            bytes.extend(x.to_le_bytes());
        }
        let crc = record_crc(bytes);
        bytes[48..56].copy_from_slice(&crc.to_le_bytes());
        self.out.write_all(bytes)?;
        self.digest = crc64(self.digest, bytes);
        self.count = self.count.checked_add(1).ok_or(StreamError::Overflow)?;
        Ok(at)
    }

    pub(super) fn flush_layer(&mut self) -> Result<(), StreamError> {
        self.out.flush()?;
        self.out.get_ref().sync_all()?;
        if self.out.get_ref().metadata()?.len() != offset::<W>(self.count)? {
            return Err(StreamError::Truncated);
        }
        Ok(())
    }

    pub(super) fn finish(mut self) -> Result<ParentStream<W>, StreamError> {
        let count = self.count.to_le_bytes();
        let digest = crc64(self.digest, &count);
        self.out.write_all(&count)?;
        self.out.write_all(&digest.to_le_bytes())?;
        self.out.flush()?;
        let file = self.out.into_inner().map_err(|e| e.into_error())?;
        file.sync_all()?;
        ParentStream::verify(file, Some(digest))
    }
}

/// A sealed log. Opening checks the cumulative digest sequentially once.
/// Recovery then reads only the requested chain, one record per stored state.
pub struct ParentStream<const W: usize> {
    file: File,
    count: u64,
    reads: u64,
}

impl<const W: usize> ParentStream<W> {
    pub fn open(path: impl AsRef<Path>) -> Result<Self, StreamError> {
        Self::verify(File::open(path)?, None)
    }

    fn verify(mut file: File, expected: Option<u64>) -> Result<Self, StreamError> {
        file.rewind()?;
        let mut bytes = [0; 16];
        file.read_exact(&mut bytes)?;
        if bytes != header::<W>()? {
            return Err(StreamError::Manifest);
        }
        let mut digest = crc64(0, &bytes);
        let mut remaining =
            file.metadata()?.len().checked_sub(HEADER + FOOTER).ok_or(StreamError::Truncated)?;
        if !remaining.is_multiple_of(stride::<W>()) {
            return Err(StreamError::Truncated);
        }
        let count = remaining / stride::<W>();
        let mut block = [0; 8192];
        while remaining != 0 {
            let n = remaining.min(block.len() as u64) as usize;
            file.read_exact(&mut block[..n])?;
            digest = crc64(digest, &block[..n]);
            remaining -= n as u64;
        }
        file.read_exact(&mut bytes)?;
        digest = crc64(digest, &bytes[..8]);
        if word(&bytes, 0) != count || word(&bytes, 8) != digest || expected.is_some_and(|d| d != digest) {
            return Err(StreamError::Manifest);
        }
        Ok(Self { file, count, reads: 0 })
    }

    pub fn len(&self) -> u64 {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub fn offset(&self, state_id: u64) -> Result<u64, StreamError> {
        if state_id >= self.count {
            return Err(StreamError::Offset);
        }
        offset::<W>(state_id)
    }

    /// Positioned record reads in the most recent recovery.
    pub fn reads(&self) -> u64 {
        self.reads
    }

    pub fn recover_path(&mut self, leaf_offset: u64) -> Result<Vec<[u64; W]>, StreamError> {
        self.reads = 0;
        let size = offset::<W>(self.count)?.checked_add(FOOTER).ok_or(StreamError::Overflow)?;
        if self.file.metadata()?.len() != size {
            return Err(StreamError::Truncated);
        }
        let mut bytes = vec![0; usize::try_from(stride::<W>()).map_err(|_| StreamError::Overflow)?];
        let mut path = Vec::new();
        let mut at = leaf_offset;
        let mut child = None;
        loop {
            let id = index::<W>(at, self.count)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::FileExt;
                self.file.read_exact_at(&mut bytes, at)?;
            }
            #[cfg(not(unix))]
            {
                self.file.seek(io::SeekFrom::Start(at))?;
                self.file.read_exact(&mut bytes)?;
            }
            self.reads += 1;
            if word(&bytes, 48) != record_crc(&bytes) {
                return Err(StreamError::Checksum);
            }
            if word(&bytes, 8) != id || word(&bytes, 0) >> 32 != W as u64 {
                return Err(StreamError::Offset);
            }
            let depth = u32::from_le_bytes(bytes[..4].try_into().unwrap());
            let rank = i64::from_le_bytes(bytes[40..48].try_into().unwrap());
            if let Some((d, r)) = child {
                if depth.checked_add(1) != Some(d) {
                    return Err(StreamError::Depth);
                }
                if rank.checked_add(1) != Some(r) {
                    return Err(StreamError::Rank);
                }
            }
            path.push(std::array::from_fn(|i| word(&bytes, 56 + i * 8)));
            let parent = word(&bytes, 16);
            at = word(&bytes, 24);
            if depth == 0 {
                if (parent, at) != (ROOT, ROOT) {
                    return Err(StreamError::Offset);
                }
                path.reverse();
                return Ok(path);
            }
            if index::<W>(at, id)? != parent {
                return Err(StreamError::Offset);
            }
            child = Some((depth, rank));
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn ecma_check_value() {
        assert_eq!(super::crc64(0, b"123456789"), 0x6c40_df5f_0b49_7347);
    }
}
