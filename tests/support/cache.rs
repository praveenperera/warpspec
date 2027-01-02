//! Cache entries as warpspec and its older releases write them, and the `warpspec cache` and
//! `warpspec doctor` commands over them. Each test crate uses only part of it
#![allow(dead_code)]

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, SystemTime},
};
use warpspec_cuda::compile::{CUBIN_CACHE_MAGIC, PTX_CACHE_HEADER};

/// The hash of an older release's runtime sources, which no build of this one has
pub const OTHER_BUILD: &str = "0123456789abcdef";
/// The runner a build directory of warpspec's holds
pub const RUNNER: &str = "warpspec-host";
pub const NVRTC: &str = "nvrtc/12.9.86-linux-x86_64";

pub struct Cache {
    dir: tempfile::TempDir,
}

impl Cache {
    /// A path in a directory of its own, where nothing exists yet
    pub fn new() -> Self {
        Self {
            dir: tempfile::tempdir().unwrap(),
        }
    }

    pub fn root(&self) -> PathBuf {
        self.dir.path().join("cache")
    }

    /// A path beside the cache, which no command may touch
    pub fn outside(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    /// `path` under the cache, with the separators of this system as the reports write them
    pub fn at(&self, path: &str) -> PathBuf {
        self.root().join(path).components().collect()
    }

    /// Writes `bytes` at `path` under the cache, with the directories it needs
    pub fn put(&self, path: &str, bytes: impl AsRef<[u8]>) -> PathBuf {
        let path = self.at(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        path
    }

    /// An empty marked directory at `dir` for a model or a build, to put files in
    pub fn marked(&self, dir: &str) -> PathBuf {
        let (area, name) = dir.rsplit_once('/').unwrap();
        let (file, kind) = match area.rsplit_once('/').map_or(area, |(_, area)| area) {
            "models" => (".warpspec-model", "warpspec-model"),
            "targets" => (".warpspec-target", "warpspec-host-target"),
            other => panic!("no marked directories in {other}"),
        };
        self.put(&format!("{dir}/{file}"), format!("{kind}\n{name}\n"));
        self.at(dir)
    }

    /// A directory at `dir` with a manifest that lists `files`, each holding `x`
    pub fn listed(&self, dir: &str, files: &[&str]) -> PathBuf {
        let (area, name) = dir.rsplit_once('/').unwrap();
        let (file, kind) = match area.rsplit_once('/').map_or(area, |(_, area)| area) {
            "nvrtc" => (".warpspec-nvrtc", "nvrtc"),
            kind @ ("runtime" | "bundled") => (".complete", kind),
            other => panic!("no listed directories in {other}"),
        };
        let mut manifest = format!("warpspec-tree-v1\n{kind} {name}\n");
        for path in files {
            self.put(&format!("{dir}/{path}"), "x");
            manifest += &format!("{:x} 1 {path}\n", Sha256::digest("x"));
        }
        self.put(&format!("{dir}/{file}"), manifest);
        self.at(dir)
    }

    /// One whole entry of each kind this release and the last one write in the layout, and an
    /// NVRTC install, by area
    pub fn fill_layout(&self) -> Vec<(&'static str, PathBuf)> {
        let key = "a".repeat(64);
        let model = format!("v1/models/{key}");
        self.put(&format!("{model}/runner"), "program");
        let build = format!("v1/targets/{}", build_hash());
        self.put(&format!("{build}/target/release/{RUNNER}"), "program");
        vec![
            ("models", self.marked(&model)),
            ("build", self.marked(&build)),
            ("code", self.put(&format!("v1/code/{key}.wscode"), image())),
            ("kernels", self.put(&format!("v1/ptx/{key}.ptx"), ptx())),
            (
                "kernels",
                self.put(&format!("v1/cuda/{key}.cubin"), cubin()),
            ),
            ("nvrtc", self.listed(NVRTC, &["lib/libnvrtc.so.12"])),
        ]
    }

    /// One whole entry of each kind releases before the layout wrote, by area
    pub fn fill_old(&self) -> Vec<(&'static str, PathBuf)> {
        let (key, short) = ("b".repeat(64), "b".repeat(20));
        self.put(&format!("models/{short}/model.rs"), "x");
        self.put("target/CACHEDIR.TAG", "x");
        self.put(&format!("target/release/{RUNNER}"), "x");
        self.put(
            &format!("targets/{OTHER_BUILD}/release/deps/libx-1.rlib"),
            "x",
        );
        vec![
            ("models", self.marked(&format!("models/{short}"))),
            ("build", self.at("target")),
            ("build", self.marked(&format!("targets/{OTHER_BUILD}"))),
            (
                "runtime",
                self.listed(&format!("runtime/{OTHER_BUILD}"), &["host/src/lib.rs"]),
            ),
            ("code", self.put(&format!("code/{key}.wscode"), image())),
            ("kernels", self.put(&format!("ptx/{short}.ptx"), ptx())),
        ]
    }

    pub fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        command
            .args(args)
            .arg("--cache-dir")
            .arg(self.root())
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX");
        command
    }

    /// The exit code and report of `warpspec cache ARGS --json`
    pub fn run(&self, args: &[&str]) -> (Option<i32>, Value) {
        report(self.command(&["cache", "--json"]).args(args))
    }

    /// The report of a `warpspec cache` command that succeeds
    pub fn ok(&self, args: &[&str]) -> Value {
        let (code, report) = self.run(args);
        assert_eq!(code, Some(0), "{args:?}: {report}");
        report
    }

    /// The paths `warpspec cache ARGS` says it removed
    pub fn removed(&self, args: &[&str]) -> Vec<PathBuf> {
        paths(&self.ok(args)["removed"])
    }

    /// Everything under the cache and beside it: each path with its contents, link target or
    /// kind, and none of the symlinks followed
    pub fn snapshot(&self) -> Vec<(PathBuf, String)> {
        let mut found = vec![];
        let mut dirs = vec![self.dir.path().to_path_buf()];
        while let Some(dir) = dirs.pop() {
            for item in fs::read_dir(dir).unwrap() {
                let path = item.unwrap().path();
                let meta = fs::symlink_metadata(&path).unwrap();
                let held = if meta.is_dir() {
                    dirs.push(path.clone());
                    "directory".to_owned()
                } else if meta.is_symlink() {
                    format!("link to {:?}", fs::read_link(&path).unwrap())
                } else {
                    format!(
                        "{:?} {:?}",
                        meta.modified().unwrap(),
                        fs::read(&path).unwrap()
                    )
                };
                found.push((path, held));
            }
        }
        found.sort();
        found
    }
}

pub fn report(command: &mut Command) -> (Option<i32>, Value) {
    let out = command.output().unwrap();
    let report = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stderr)));
    (out.status.code(), report)
}

/// The paths a list of a report names, sorted
pub fn paths(list: &Value) -> Vec<PathBuf> {
    let list = list.as_array().unwrap_or_else(|| panic!("no list: {list}"));
    let mut paths: Vec<PathBuf> = list
        .iter()
        .map(|item| item["path"].as_str().expect("a path").into())
        .collect();
    paths.sort();
    paths
}

/// The paths of [`Cache::fill_layout`] or [`Cache::fill_old`], sorted
pub fn sorted(filled: &[(&str, PathBuf)]) -> Vec<PathBuf> {
    let mut paths: Vec<_> = filled.iter().map(|(_, path)| path.clone()).collect();
    paths.sort();
    paths
}

/// The area a `cache status` report has under `name`
pub fn area<'s>(status: &'s Value, list: &str, name: &str) -> &'s Value {
    let areas = status[list].as_array().unwrap();
    let found = areas.iter().find(|a| a["name"] == name);
    found.unwrap_or_else(|| panic!("no {name} in {list}: {status}"))
}

/// Marks everything in `path` as last changed this long ago
pub fn age(path: &Path, age: Duration) {
    if path.is_dir() {
        for child in fs::read_dir(path).unwrap() {
            self::age(&child.unwrap().path(), age);
        }
        return;
    }
    let file = fs::File::options().write(true).open(path).unwrap();
    file.set_modified(SystemTime::now() - age).unwrap();
}

/// Bytes with the header of a code image, which no check can run
pub fn image() -> Vec<u8> {
    [&warpspec_cranelift::wscode::MAGIC[..], b"damaged"].concat()
}

/// As warpspec writes the PTX of a check, without the checksum it needs to be used
pub fn ptx() -> String {
    format!("{PTX_CACHE_HEADER}.version 8.0\n.target sm_90\n")
}

pub fn cubin() -> Vec<u8> {
    [CUBIN_CACHE_MAGIC, b"\x7fELF"].concat()
}

/// The hash this build's shared cargo directory is named by
pub fn build_hash() -> String {
    let cache = Cache::new();
    let (_, doctor) = report(&mut cache.command(&["doctor", "--json"]));
    doctor["runtime"]["hash"].as_str().unwrap().to_owned()
}
