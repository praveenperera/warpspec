//! What of cargo's configuration decides the code a runner build writes: the config files and
//! the environment. v0.4.0 keyed its runners by the same files, and a key without them would
//! run an old runner after its flags changed

use std::{
    collections::BTreeMap,
    ffi::OsString,
    path::{Component, Path, PathBuf},
    process::Command,
};

/// Where cargo keeps its own config
pub fn cargo_home() -> Option<PathBuf> {
    std::env::var_os("CARGO_HOME")
        .filter(|home| !home.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::home_dir().map(|home| home.join(".cargo")))
}

/// The environment `cmd`'s child gets: this process's with the command's own changes
pub fn child_env(cmd: &Command) -> BTreeMap<OsString, OsString> {
    let mut env: BTreeMap<_, _> = std::env::vars_os().collect();
    for (key, value) in cmd.get_envs() {
        match value {
            Some(value) => env.insert(key.to_owned(), value.to_owned()),
            None => env.remove(key),
        };
    }
    env
}

/// The parts that name cargo's configuration of a build in `dir`: the variables of `env` that
/// cargo or rustc reads settings from, and the config files in `dir`, its ancestors and `home`
/// with the files they include. Each file counts whole, since cargo merges them and one may set
/// flags through another key
pub fn parts(
    dir: &Path,
    env: impl IntoIterator<Item = (OsString, OsString)>,
    home: Option<&Path>,
) -> Vec<Vec<u8>> {
    let mut vars: Vec<Vec<u8>> = env
        .into_iter()
        .filter(|(key, _)| key.to_str().is_some_and(is_setting))
        .map(|(key, value)| [key.as_encoded_bytes(), b"=", value.as_encoded_bytes()].concat())
        .collect();
    vars.sort();
    let mut todo: Vec<PathBuf> = dir
        .ancestors()
        .map(|dir| dir.join(".cargo"))
        .chain(home.map(Path::to_owned))
        .flat_map(|dir| [dir.join("config.toml"), dir.join("config")])
        .collect();
    todo.reverse();
    let mut seen: Vec<PathBuf> = Vec::new();
    while let Some(file) = todo.pop() {
        // cargo refuses a cycle of includes, so its build fails before this key matters
        if seen.contains(&file) {
            continue;
        }
        let Ok(text) = std::fs::read(&file) else {
            continue;
        };
        todo.extend(includes(&file, &text).into_iter().rev());
        vars.push(file.as_os_str().as_encoded_bytes().to_vec());
        vars.push(text);
        seen.push(file);
    }
    vars
}

/// Whether cargo or rustc reads a build setting from the variable `key`. The directories and the
/// job count change where a build writes and how long it takes, not what it writes
fn is_setting(key: &str) -> bool {
    const SETTINGS: [&str; 7] = [
        "CARGO_BUILD_",
        "CARGO_TARGET_",
        "CARGO_PROFILE_",
        "CARGO_UNSTABLE_",
        "CARGO_ENCODED_RUSTFLAGS",
        "RUSTFLAGS",
        "RUSTC",
    ];
    const ELSEWHERE: [&str; 5] = [
        "CARGO_TARGET_DIR",
        "CARGO_TARGET_TMPDIR",
        "CARGO_BUILD_TARGET_DIR",
        "CARGO_BUILD_BUILD_DIR",
        "CARGO_BUILD_JOBS",
    ];
    SETTINGS.iter().any(|prefix| key.starts_with(prefix)) && !ELSEWHERE.contains(&key)
}

/// The files the config file `file`, holding `text`, includes, each relative to its directory
/// and with `.` and `..` folded away as cargo folds them before reading, so `missing/..`
/// names the directory itself; none for text cargo cannot parse either
fn includes(file: &Path, text: &[u8]) -> Vec<PathBuf> {
    let table = std::str::from_utf8(text)
        .ok()
        .and_then(|text| text.parse::<toml::Table>().ok());
    let paths: Vec<&str> = match table.as_ref().and_then(|table| table.get("include")) {
        Some(toml::Value::String(path)) => vec![path],
        Some(toml::Value::Array(items)) => items
            .iter()
            .filter_map(|item| match item {
                toml::Value::String(path) => Some(path.as_str()),
                toml::Value::Table(table) => table.get("path")?.as_str(),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    };
    let base = file.parent().unwrap_or(Path::new(""));
    paths
        .into_iter()
        .map(|path| {
            let mut out = PathBuf::new();
            for part in base.join(path).components() {
                match part {
                    Component::CurDir => {}
                    Component::ParentDir => {
                        out.pop();
                    }
                    part => out.push(part),
                }
            }
            out
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn the_key_follows_cargo_config() {
        let root = tempfile::tempdir().unwrap();
        let (dir, home) = (root.path().join("repo/host"), root.path().join("cargo"));
        fs::create_dir_all(&dir).unwrap();
        fs::create_dir_all(&home).unwrap();
        let of = |vars: &[(&str, &str)]| {
            let env = vars.iter().map(|(k, v)| (k.into(), v.into()));
            parts(&dir, env, Some(&home))
        };
        let bare = of(&[]);
        // what names a place or a job count changes no code
        assert_eq!(
            bare,
            of(&[
                ("PATH", "/bin"),
                ("CARGO_TARGET_DIR", "/t"),
                ("CARGO_BUILD_JOBS", "2")
            ])
        );
        for key in [
            "CARGO_BUILD_RUSTFLAGS",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
            "CARGO_PROFILE_RELEASE_LTO",
            "RUSTFLAGS",
            "RUSTC_BOOTSTRAP",
        ] {
            assert_ne!(bare, of(&[(key, "1")]), "{key}");
            assert_ne!(of(&[(key, "1")]), of(&[(key, "2")]), "{key}");
        }

        let changes = |path: PathBuf, text: &str| {
            let before = of(&[]);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, text).unwrap();
            assert_ne!(before, of(&[]), "{}", path.display());
        };
        changes(
            root.path().join("repo/.cargo/config.toml"),
            "[build]\nrustflags = [\"--cfg\", \"one\"]\n",
        );
        changes(home.join("config.toml"), "[build]\njobs = 2\n");
        // an included file sets flags as its includer would, through a nested include and a
        // path cargo folds (`missing/..`) too, and a cycle ends
        changes(
            home.join("config.toml"),
            "include = [\"flags.toml\", { path = \"more/extra.toml\", optional = true }]\n",
        );
        changes(
            home.join("flags.toml"),
            "include = [\"./missing/../nested.toml\"]\n[build]\njobs = 3\n",
        );
        changes(
            home.join("nested.toml"),
            "include = \"flags.toml\"\n[build]\nrustflags = [\"-Copt-level=0\"]\n",
        );
        changes(
            home.join("more/extra.toml"),
            "[build]\nrustflags = [\"-Copt-level=1\"]\n",
        );
    }
}
