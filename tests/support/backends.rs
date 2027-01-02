//! Which backends a test runs: `rustc` only where [`TEST_RUSTC`] asks for it. The harness of the
//! command line's tests re-exports this, and the command's unit tests include it alone
#![allow(dead_code)]

/// Opt-in environment variable enabling per-spec `--cpu-backend rustc` subprocess runs inside
/// differential backend loops (enabled on nightly/release runs, off in default per-PR loops)
pub const TEST_RUSTC: &str = "WARPSPEC_TEST_RUSTC";

/// Whether per-spec `--cpu-backend rustc` checks are enabled in differential backend loops
pub fn test_rustc_enabled() -> bool {
    std::env::var(TEST_RUSTC).is_ok_and(|v| v == "1")
}

/// What a test that has nothing left to run panics with, so that it is not listed as passed
const ONLY_RUSTC: &str = "this test only runs rustc: set WARPSPEC_TEST_RUSTC=1 to run it, or leave \
                          such tests out with `cargo test -- --skip _on_rustc`";

/// The rows that run, those of the `rustc` backend only where `rustc` is set
///
/// # Panics
///
/// When that leaves none of the rows it was given
pub fn rows_to_run<R>(
    rows: impl IntoIterator<Item = R>,
    backend: impl for<'r> Fn(&'r R) -> &'r str,
    rustc: bool,
) -> Vec<R> {
    let mut given = false;
    let kept: Vec<R> = rows
        .into_iter()
        .inspect(|_| given = true)
        .filter(|row| rustc || backend(row) != "rustc")
        .collect();
    assert!(!given || !kept.is_empty(), "{ONLY_RUSTC}");
    kept
}

/// Filters `"rustc"` out of a slice of CPU backend names unless [`TEST_RUSTC`] is `"1"`, and
/// panics as [`rows_to_run`] does
pub fn active_backends<'a>(backends: &[&'a str]) -> Vec<&'a str> {
    active_rows(backends.iter().copied(), |backend| backend)
}

/// The rows of a test's table whose backend, which `backend` names, [`active_backends`] keeps
pub fn active_rows<R>(
    rows: impl IntoIterator<Item = R>,
    backend: impl for<'r> Fn(&'r R) -> &'r str,
) -> Vec<R> {
    rows_to_run(rows, backend, test_rustc_enabled())
}

/// The backend a row of command line flags selects last, or none
pub fn selected<'a>(flags: &[&'a str]) -> &'a str {
    flags.last().copied().unwrap_or_default()
}

/// The rustc runner, or the JIT where [`TEST_RUSTC`] leaves the runner out: for a check that
/// needs one more compiled engine to hand its work to
pub fn rustc_or_jit() -> &'static str {
    if test_rustc_enabled() { "rustc" } else { "jit" }
}

/// Static CPU backend pair whose active slice omits `"rustc"` unless [`TEST_RUSTC`] is `"1"`
#[derive(Clone, Copy)]
pub struct BackendList {
    pub all: &'static [&'static str],
    pub fast: &'static [&'static str],
}

impl BackendList {
    /// The backends that run
    ///
    /// # Panics
    ///
    /// When `all` names some and [`TEST_RUSTC`] leaves none
    pub fn as_slice(self) -> &'static [&'static str] {
        self.to_run(test_rustc_enabled())
    }

    /// [`BackendList::as_slice`] with `rustc` runs on or off
    pub fn to_run(self, rustc: bool) -> &'static [&'static str] {
        let run = if rustc { self.all } else { self.fast };
        assert!(!run.is_empty() || self.all.is_empty(), "{ONLY_RUSTC}");
        run
    }

    pub fn iter(self) -> std::slice::Iter<'static, &'static str> {
        self.as_slice().iter()
    }

    pub fn len(self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(self) -> bool {
        self.as_slice().is_empty()
    }
}

impl IntoIterator for BackendList {
    type Item = &'static str;
    type IntoIter = std::iter::Copied<std::slice::Iter<'static, &'static str>>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter().copied()
    }
}
