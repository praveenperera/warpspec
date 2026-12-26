use super::{CudaCompiler, kernel_dir, key::Key};
use std::{
    collections::HashMap,
    fs,
    io::{self, Read},
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};
use warpspec_cachefile::{CacheDir, ExistingDir, probe_real_dir_under};
use warpspec_cuda::compile::{KERNEL_HEAD, is_kernel_head};

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Area {
    Models,
    Code,
    Target,
    Nvrtc,
}

pub(crate) struct Entry {
    pub path: PathBuf,
    pub area: Area,
    pub old: bool,
    pub size: u64,
    pub used: SystemTime,
    /// Only a native image can be inspected by the JIT or charged to its separate limit
    pub key: Option<Key>,
    /// Key of warm JIT metadata paired with a `.wscode` image under `v1/meta`
    pub meta_key: Option<Key>,
    /// Key of the `.wscode` image paired with a pre-startup warm entry under `v1/warm`
    pub warm_key: Option<Key>,
}

fn owned_jit_meta(dir: &CacheDir, name: &str) -> Option<Key> {
    let key = name.strip_suffix(".wsmeta").and_then(Key::parse)?;
    let mut head = Vec::new();
    let valid = dir
        .open_regular(name)
        .and_then(|file| {
            file.take(super::META_MAGIC.len() as u64)
                .read_to_end(&mut head)
        })
        .is_ok()
        && head == super::META_MAGIC;
    valid.then_some(key)
}

fn owned_warm_startup(dir: &CacheDir, name: &str) -> Option<Key> {
    name.strip_suffix(".wswarm").and_then(Key::parse)?;
    let mut head = Vec::new();
    dir.open_regular(name)
        .and_then(|file| {
            file.take(super::WARM_HEADER_LEN as u64)
                .read_to_end(&mut head)
        })
        .ok()?;
    if head.len() < super::WARM_HEADER_LEN || &head[..8] != super::WARM_MAGIC {
        return None;
    }
    let code_hex = std::str::from_utf8(&head[72..136]).ok()?;
    Key::parse(code_hex)
}

fn owned_kernel(dir: &CacheDir, name: &str) -> bool {
    let Some((key, extension)) = name.rsplit_once('.') else {
        return false;
    };
    let cubin = match extension {
        "cubin" => true,
        "ptx" => false,
        _ => return false,
    };
    // accept 64-digit keys and 20-digit legacy or liveness keys; ownership still requires the header
    if !matches!(key.len(), 20 | 64) || !key.bytes().all(|b| b.is_ascii_hexdigit()) {
        return false;
    }
    let mut head = Vec::new();
    dir.open_regular(name)
        .and_then(|file| file.take(KERNEL_HEAD).read_to_end(&mut head))
        .is_ok()
        && is_kernel_head(cubin, &head, false)
}

fn measure(path: &Path) -> io::Result<(u64, SystemTime)> {
    let meta = fs::symlink_metadata(path)?;
    if meta.is_symlink() {
        return Ok((0, SystemTime::UNIX_EPOCH));
    }
    if meta.is_file() {
        return Ok((meta.len(), meta.modified()?));
    }
    let mut total = 0u64;
    let mut used = SystemTime::UNIX_EPOCH;
    for entry in fs::read_dir(path)? {
        let (bytes, time) = measure(&entry?.path())?;
        total = total.saturating_add(bytes);
        used = used.max(time);
    }
    Ok((
        total,
        if used == SystemTime::UNIX_EPOCH {
            meta.modified()?
        } else {
            used
        },
    ))
}

/// The old standalone build had no ownership stamp, so only status may see it
pub(crate) fn legacy_runner(root: &Path) -> io::Result<Option<(PathBuf, u64)>> {
    if !matches!(
        probe_real_dir_under(root, Path::new("runner"))?,
        ExistingDir::Real
    ) {
        return Ok(None);
    }
    let path = root.join("runner");
    let (size, _) = measure(&path)?;
    Ok(Some((path, size)))
}

pub(crate) fn scan(root: &Path) -> io::Result<Vec<Entry>> {
    let mut entries = vec![];
    if root.try_exists()? && !root.is_dir() {
        return Err(io::Error::other("cache root is not a directory"));
    }
    if !root.try_exists()? {
        return Ok(entries);
    }
    for (dir, area) in [
        ("models", Area::Models),
        ("code", Area::Code),
        ("targets", Area::Target),
        ("target", Area::Target),
        ("nvrtc", Area::Nvrtc),
    ] {
        for legacy in [false, true] {
            if legacy && area == Area::Nvrtc {
                continue;
            }
            let rel = if legacy || area == Area::Nvrtc {
                PathBuf::from(dir)
            } else {
                Path::new("v1").join(dir)
            };
            if !matches!(probe_real_dir_under(root, &rel)?, ExistingDir::Real) {
                continue;
            }
            for item in fs::read_dir(root.join(rel))? {
                let item = item?;
                let path = item.path();
                let name = item.file_name();
                let Some(name) = name.to_str() else { continue };
                let kind = item.file_type()?;
                let key = name.strip_suffix(".wscode").and_then(Key::parse);
                let owned = match area {
                    Area::Code => kind.is_file() && key.is_some(),
                    Area::Models | Area::Target => {
                        kind.is_dir()
                            && stamped(&path, area, name)
                            && matches!(name.len(), 16 | 20 | 64)
                            && name.bytes().all(|b| b.is_ascii_hexdigit())
                    }
                    Area::Nvrtc => {
                        kind.is_dir()
                            && stamped(&path, area, name)
                            && name.split_once('-').is_some_and(|(v, p)| {
                                v.split('.').count() == 3
                                    && v.split('.').all(|n| n.parse::<u32>().is_ok())
                                    && !p.is_empty()
                            })
                    }
                };
                if !owned {
                    continue;
                }
                let (size, used) = measure(&path)?;
                entries.push(Entry {
                    path,
                    area,
                    old: legacy,
                    size,
                    used,
                    key,
                    meta_key: None,
                    warm_key: None,
                });
            }
        }
    }
    for (compiler, legacy_rel) in [
        (CudaCompiler::DirectPtx, "ptx"),
        (CudaCompiler::Nvrtc, "cuda"),
    ] {
        for (dir, old) in [
            (kernel_dir(root, compiler), false),
            (CacheDir::under(root, legacy_rel), true),
        ] {
            if !matches!(probe_real_dir_under(root, dir.rel())?, ExistingDir::Real) {
                continue;
            }
            for item in fs::read_dir(dir.path())? {
                let item = item?;
                if !item.file_type()?.is_file()
                    || !item
                        .file_name()
                        .to_str()
                        .is_some_and(|name| owned_kernel(&dir, name))
                {
                    continue;
                }
                let path = item.path();
                let (size, used) = measure(&path)?;
                entries.push(Entry {
                    path,
                    area: Area::Code,
                    old,
                    size,
                    used,
                    key: None,
                    meta_key: None,
                    warm_key: None,
                });
            }
        }
    }
    let meta_dir = CacheDir::under(root, "v1/meta");
    if matches!(
        probe_real_dir_under(root, meta_dir.rel())?,
        ExistingDir::Real
    ) {
        for item in fs::read_dir(meta_dir.path())? {
            let item = item?;
            if !item.file_type()?.is_file() {
                continue;
            }
            let Some(meta_key) = item
                .file_name()
                .to_str()
                .and_then(|name| owned_jit_meta(&meta_dir, name))
            else {
                continue;
            };
            let path = item.path();
            let (size, used) = measure(&path)?;
            entries.push(Entry {
                path,
                area: Area::Code,
                old: false,
                size,
                used,
                key: None,
                meta_key: Some(meta_key),
                warm_key: None,
            });
        }
    }
    let warm_dir = CacheDir::under(root, "v1/warm");
    if matches!(
        probe_real_dir_under(root, warm_dir.rel())?,
        ExistingDir::Real
    ) {
        for item in fs::read_dir(warm_dir.path())? {
            let item = item?;
            if !item.file_type()?.is_file() {
                continue;
            }
            let Some(warm_key) = item
                .file_name()
                .to_str()
                .and_then(|name| owned_warm_startup(&warm_dir, name))
            else {
                continue;
            };
            let path = item.path();
            let (size, used) = measure(&path)?;
            entries.push(Entry {
                path,
                area: Area::Code,
                old: false,
                size,
                used,
                key: None,
                meta_key: None,
                warm_key: Some(warm_key),
            });
        }
    }
    entries.sort_by(|a, b| (a.used, &a.path).cmp(&(b.used, &b.path)));
    Ok(entries)
}

pub(crate) enum Limit {
    Age(Duration),
    Bytes(u64),
    Clean,
}

pub(crate) fn trim(mut entries: Vec<Entry>, limit: Limit, dry: bool) -> io::Result<(usize, u64)> {
    let live_code_used: HashMap<String, SystemTime> = entries
        .iter()
        .filter_map(|e| e.key.as_ref().map(|k| (k.to_string(), e.used)))
        .collect();
    // two-tier eviction order:
    // - tier 0: orphaned `.wswarm`/`.wsmeta` files (no matching live `.wscode`), oldest first
    // - tier 1: all live entries in LRU order, keying each live `.wswarm` (rank 0) and `.wsmeta`
    //   (rank 1) at `min(used, paired_code.used)` right before its own `.wscode` (rank 2) so
    //   tight budgets drop optional `.wswarm` and `.wsmeta` before `.wscode` while stale older
    //   models and runners are always evicted ahead of fresh `.wscode`/`.wsmeta`/`.wswarm`
    let sort_key = |e: &Entry| -> (u8, SystemTime, u8) {
        if let Some(k) = &e.warm_key {
            return match live_code_used.get(&k.to_string()) {
                None => (0, e.used, 0),
                Some(&code_used) => (1, e.used.min(code_used), 0),
            };
        }
        if let Some(k) = &e.meta_key {
            return match live_code_used.get(&k.to_string()) {
                None => (0, e.used, 1),
                Some(&code_used) => (1, e.used.min(code_used), 1),
            };
        }
        (1, e.used, 2)
    };
    entries.sort_by(|a, b| {
        sort_key(a)
            .cmp(&sort_key(b))
            .then_with(|| a.path.cmp(&b.path))
    });
    let mut paired_by_code: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, e) in entries.iter().enumerate() {
        if let Some(k) = e.meta_key.as_ref().or(e.warm_key.as_ref()) {
            paired_by_code.entry(k.to_string()).or_default().push(i);
        }
    }
    let mut removed = vec![false; entries.len()];
    let mut left = entries.iter().fold(0u64, |n, e| n.saturating_add(e.size));
    let mut count = 0;
    let mut bytes = 0u64;
    let evict = |idx: usize,
                 entries: &[Entry],
                 removed: &mut [bool],
                 left: &mut u64,
                 count: &mut usize,
                 bytes: &mut u64|
     -> io::Result<()> {
        if removed[idx] {
            return Ok(());
        }
        let entry = &entries[idx];
        if !dry {
            match entry.area {
                Area::Code => fs::remove_file(&entry.path)?,
                Area::Models | Area::Target | Area::Nvrtc => fs::remove_dir_all(&entry.path)?,
            }
        }
        removed[idx] = true;
        *count += 1;
        *bytes = bytes.saturating_add(entry.size);
        *left = left.saturating_sub(entry.size);
        Ok(())
    };
    for i in 0..entries.len() {
        if removed[i] {
            continue;
        }
        match limit {
            Limit::Bytes(cap) if left <= cap => break,
            Limit::Age(age) if entries[i].used.elapsed().unwrap_or_default() <= age => continue,
            _ => {}
        }
        let paired = entries[i]
            .key
            .as_ref()
            .and_then(|k| paired_by_code.get(&k.to_string()));
        evict(i, &entries, &mut removed, &mut left, &mut count, &mut bytes)?;
        // evict paired `.wsmeta` and `.wswarm` alongside their `.wscode` so tight limits leave no orphans
        if let Some(indices) = paired {
            for &paired_idx in indices {
                evict(
                    paired_idx,
                    &entries,
                    &mut removed,
                    &mut left,
                    &mut count,
                    &mut bytes,
                )?;
            }
        }
    }
    Ok((count, bytes))
}

pub(super) fn target_stamp(name: &str) -> (&'static str, String) {
    (
        ".warpspec-target",
        format!("warpspec-host-target\n{name}\n"),
    )
}

fn stamped(path: &Path, area: Area, name: &str) -> bool {
    let (marker, expected) = match area {
        Area::Models => (".warpspec-model", format!("warpspec-model\n{name}\n")),
        Area::Target => target_stamp(name),
        Area::Nvrtc => (
            ".warpspec-nvrtc",
            format!("warpspec-tree-v1\nnvrtc {name}\n"),
        ),
        Area::Code => return false,
    };
    let marker = path.join(marker);
    if !fs::symlink_metadata(&marker).is_ok_and(|m| m.is_file()) {
        return false;
    }
    let Ok(text) = fs::read_to_string(marker) else {
        return false;
    };
    if area == Area::Nvrtc {
        text.starts_with(&expected)
    } else {
        text == expected
    }
}
