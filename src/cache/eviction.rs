use super::key::Key;
use std::{
    fs, io,
    path::{Path, PathBuf},
    time::{Duration, SystemTime},
};
use warpspec_cachefile::{ExistingDir, probe_real_dir_under};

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
    pub key: Option<Key>,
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
                });
            }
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

pub(crate) fn trim(entries: Vec<Entry>, limit: Limit, dry: bool) -> io::Result<(usize, u64)> {
    let mut left = entries.iter().fold(0u64, |n, e| n.saturating_add(e.size));
    let mut count = 0;
    let mut bytes = 0u64;
    for entry in entries {
        match limit {
            Limit::Bytes(cap) if left <= cap => break,
            Limit::Age(age) if entry.used.elapsed().unwrap_or_default() <= age => continue,
            _ => {}
        }
        if !dry {
            if entry.key.is_some() {
                fs::remove_file(entry.path)?
            } else {
                fs::remove_dir_all(entry.path)?
            }
        }
        count += 1;
        bytes = bytes.saturating_add(entry.size);
        left = left.saturating_sub(entry.size);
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
