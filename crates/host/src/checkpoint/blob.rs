//! Streaming checkpoint storage. A manifest is the only publication point

use std::fs::{self, File};
use std::io::{BufWriter, Read, Write};
use std::path::{Component, Path, PathBuf};

use super::{rename, sync_dir};
use color_eyre::eyre::{Result, ensure};

/// A streaming upload that reports durability errors explicitly
pub trait Writer: Write + Send {
    /// Completes the upload and makes the object durable
    fn finish(self: Box<Self>) -> Result<()>;
}

/// Checkpoint object namespace with atomic publication of one manifest
pub trait BlobStore: Send + Sync {
    /// Starts a streaming write to an uncommitted key
    fn put(&self, key: &str) -> Result<Box<dyn Writer>>;
    /// Opens a committed object
    fn get(&self, key: &str) -> Result<Box<dyn Read + Send>>;
    /// Deletes one object
    fn delete(&self, key: &str) -> Result<()>;
    /// Deletes all objects under a generation directory
    fn delete_prefix(&self, prefix: &str) -> Result<()>;
    /// Atomically replaces the manifest after all referenced uploads have finished
    fn commit_manifest(&self, key: &str, bytes: &[u8]) -> Result<()>;
}

/// Local filesystem namespace with POSIX or Windows durable rename
pub struct Local(pub PathBuf);

impl Local {
    fn path(&self, key: &str) -> Result<PathBuf> {
        ensure!(
            !key.is_empty() && Path::new(key).components().all(|c| matches!(c, Component::Normal(_))),
            "invalid checkpoint key"
        );
        Ok(self.0.join(key))
    }
}

struct LocalWriter {
    file: BufWriter<File>,
    dir: PathBuf,
}

impl Write for LocalWriter {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.file.write(bytes)
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.file.flush()
    }
}

impl Writer for LocalWriter {
    fn finish(mut self: Box<Self>) -> Result<()> {
        self.flush()?;
        self.file.get_ref().sync_all()?;
        sync_dir(&self.dir)
    }
}

impl BlobStore for Local {
    fn put(&self, key: &str) -> Result<Box<dyn Writer>> {
        let path = self.path(key)?;
        let dir = path.parent().expect("object has a parent").to_owned();
        fs::create_dir_all(&dir)?;
        let file = BufWriter::with_capacity(1 << 20, File::create(path)?);
        Ok(Box::new(LocalWriter { file, dir }))
    }
    fn get(&self, key: &str) -> Result<Box<dyn Read + Send>> {
        Ok(Box::new(File::open(self.path(key)?)?))
    }
    fn delete(&self, key: &str) -> Result<()> {
        Ok(fs::remove_file(self.path(key)?)?)
    }
    fn delete_prefix(&self, key: &str) -> Result<()> {
        Ok(fs::remove_dir_all(self.path(key)?)?)
    }
    fn commit_manifest(&self, key: &str, bytes: &[u8]) -> Result<()> {
        let tmp = format!("{key}.tmp");
        let mut w = self.put(&tmp)?;
        w.write_all(bytes)?;
        w.finish()?;
        let path = self.path(key)?;
        rename(&self.path(&tmp)?, &path, path.parent().expect("manifest has a parent"))
    }
}
