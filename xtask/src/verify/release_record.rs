//! Release records: one JSON file that binds a release candidate's version and commit to the
//! evidence that it may ship. That evidence is the release archives' bytes, the GitHub Actions
//! runs on that commit, every soundness-audit shard, the comparison suites against TLC and the
//! queued hardware checks
//!
//! `cargo xtask verify release-record generate` assembles a record from an evidence file and the
//! archives on disk, hashing their bytes; `cargo xtask verify release-record verify` parses a
//! record and checks it against the commit and version being released. Parsing rejects any
//! record that cannot describe a real release (a malformed SHA, an unknown or missing field, a
//! duplicate or out-of-range shard, a duplicate key). Verification then collects every policy
//! violation (a stale or failed run, a missing shard, a mismatch against TLC, an archive whose
//! bytes changed) and fails when there is any

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::{self, File};
use std::io;
use std::marker::PhantomData;
use std::num::{NonZeroU32, NonZeroU64};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{SystemTime, UNIX_EPOCH};

use color_eyre::eyre::{Context, Result, bail};
use serde::de::{self, Deserializer, MapAccess, Visitor};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::verify::conformance::Engine;

/// The only record layout this module reads and writes
pub const SCHEMA_VERSION: u32 = 4;

/// The release asset listing every archive's SHA-256, as `warpspec upgrade` reads it
pub const SUMS_FILE: &str = "SHA256SUMS.txt";

/// The suffix of the per-archive checksum file the release uploads beside each archive
pub const SIDECAR_SUFFIX: &str = ".sha256";

// scripts/ci_tests.py partitions the release audit into exactly 18 jobs
pub(crate) const AUDIT_SHARDS: u32 = 18;
#[derive(Serialize, Deserialize)]
struct TestInventory {
    cross_product: Vec<String>,
    audits: PlatformAudits,
}

#[derive(Serialize, Deserialize)]
struct PlatformAudits {
    macos: Audit,
    linux: Audit,
}

/// The tests of each audit shard
type Audit = [AuditTests; AUDIT_SHARDS as usize];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Platform {
    Macos,
    Linux,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
struct AuditTests {
    passed: u64,
    tests_sha256: Sha256Digest,
}

// serde's derived structs also accept positional arrays; require a map before
// forwarding to the derived reader, preserving duplicate keys for it to reject
macro_rules! json_objects {
    ($($ty:ident),+ $(,)?) => {$(
        impl Serialize for $ty {
            fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                $ty::serialize(self, s)
            }
        }

        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                struct Object;
                impl<'de> Visitor<'de> for Object {
                    type Value = $ty;
                    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.write_str(concat!("a JSON object for ", stringify!($ty)))
                    }
                    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<$ty, A::Error> {
                        $ty::deserialize(de::value::MapAccessDeserializer::new(map))
                    }
                }
                d.deserialize_map(Object)
            }
        }
    )+};
}

json_objects!(
    ArchiveRecord,
    WorkflowRun,
    ShardResult,
    RawShardInventory,
    HardwareCheck,
    GpuCheck,
    SmokeCheck,
    PerfCheck,
    HardwareChecks,
    ReleaseEvidence,
    ReleaseRecord
);

/// The workflows a release candidate's commit must have passed unless the caller requires more
pub const DEFAULT_REQUIRED_WORKFLOWS: [&str; 3] = ["CI", "Soundness audit", "FuzzTLA stock matrix"];

macro_rules! parsed_string {
    ($(#[$meta:meta])* $name:ident, $parse:ident) => {
        $(#[$meta])*
        #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        #[serde(try_from = "String", into = "String")]
        pub struct $name(String);

        impl $name {
            /// The text it was parsed from
            pub fn as_str(&self) -> &str {
                &self.0
            }
        }

        impl FromStr for $name {
            type Err = String;

            fn from_str(text: &str) -> Result<Self, String> {
                $parse(text)?;
                Ok(Self(text.to_owned()))
            }
        }

        impl TryFrom<String> for $name {
            type Error = String;

            fn try_from(text: String) -> Result<Self, String> {
                $parse(&text)?;
                Ok(Self(text))
            }
        }

        impl From<$name> for String {
            fn from(value: $name) -> String {
                value.0
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(&self.0)
            }
        }
    };
}

fn lower_hex(text: &str, len: usize, what: &str) -> Result<(), String> {
    if text.len() == len && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        Ok(())
    } else {
        Err(format!(
            "{what} must be {len} lowercase hex digits, not {text:?}"
        ))
    }
}

fn parse_commit(text: &str) -> Result<(), String> {
    lower_hex(text, 40, "a commit SHA")
}

fn parse_digest(text: &str) -> Result<(), String> {
    lower_hex(text, 64, "a SHA-256 digest")
}

fn parse_version(text: &str) -> Result<(), String> {
    let bad = || {
        format!("a version must be MAJOR.MINOR.PATCH[-PRERELEASE] with no leading v, not {text:?}")
    };
    let (core, pre) = match text.split_once('-') {
        Some((core, pre)) => (core, Some(pre)),
        None => (text, None),
    };
    let parts: Vec<&str> = core.split('.').collect();
    let numeric = |p: &&str| {
        p.bytes().all(|b| b.is_ascii_digit())
            && (*p == "0" || !p.starts_with('0'))
            && p.parse::<u64>().is_ok()
    };
    if parts.len() != 3 || !parts.iter().all(numeric) {
        return Err(bad());
    }
    if let Some(pre) = pre {
        let ident = |i: &str| {
            !i.is_empty()
                && i.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                && !(i.len() > 1 && i.starts_with('0') && i.bytes().all(|b| b.is_ascii_digit()))
        };
        if !pre.split('.').all(ident) {
            return Err(bad());
        }
    }
    Ok(())
}

fn parse_timestamp(text: &str) -> Result<(), String> {
    let bad = || format!("a timestamp must be UTC as YYYY-MM-DDTHH:MM:SSZ, not {text:?}");
    let b = text.as_bytes();
    if b.len() != 20
        || b[4] != b'-'
        || b[7] != b'-'
        || b[10] != b'T'
        || b[13] != b':'
        || b[16] != b':'
        || b[19] != b'Z'
    {
        return Err(bad());
    }
    let num = |from: usize, to: usize| -> Result<u32, String> {
        let digits = &text[from..to];
        if !digits.bytes().all(|d| d.is_ascii_digit()) {
            return Err(bad());
        }
        digits.parse().map_err(|_| bad())
    };
    let (year, month, day) = (num(0, 4)?, num(5, 7)?, num(8, 10)?);
    let (hour, minute, second) = (num(11, 13)?, num(14, 16)?, num(17, 19)?);
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return Err(bad()),
    };
    if day == 0 || day > days || hour > 23 || minute > 59 || second > 59 {
        return Err(bad());
    }
    Ok(())
}

fn parse_label(text: &str) -> Result<(), String> {
    if text.is_empty()
        || text.len() > 200
        || text.trim() != text
        || text.chars().any(char::is_control)
    {
        return Err(format!(
            "a name must be 1 to 200 characters with no surrounding space or control characters, not {text:?}"
        ));
    }
    Ok(())
}

fn parse_archive_name(text: &str) -> Result<(), String> {
    parse_label(text)?;
    if text == "." || text == ".." || text.contains(['/', '\\', '\0']) {
        return Err(format!(
            "an archive must be a plain file name, not {text:?}"
        ));
    }
    if checksum_name(text) {
        return Err(format!("{text:?} is a checksum file, not an archive"));
    }
    Ok(())
}

fn checksum_name(name: &str) -> bool {
    name == SUMS_FILE || name.ends_with(SIDECAR_SUFFIX)
}

// release.yml packages each target with its platform's extension
const RELEASE_TARGETS: [&str; 5] = [
    "x86_64-unknown-linux-gnu.tar.gz",
    "aarch64-unknown-linux-gnu.tar.gz",
    "aarch64-apple-darwin.tar.gz",
    "x86_64-apple-darwin.tar.gz",
    "x86_64-pc-windows-msvc.zip",
];

parsed_string!(
    /// A full git commit SHA: 40 lowercase hex digits
    CommitSha,
    parse_commit
);
parsed_string!(
    /// A SHA-256 digest: 64 lowercase hex digits
    Sha256Digest,
    parse_digest
);
parsed_string!(
    /// A release version, `MAJOR.MINOR.PATCH` with an optional `-PRERELEASE` and no leading `v`
    Version,
    parse_version
);
parsed_string!(
    /// A UTC time to the second, as `YYYY-MM-DDTHH:MM:SSZ`
    UtcTimestamp,
    parse_timestamp
);
parsed_string!(
    /// A non-empty name or version label with no surrounding space or control characters
    Label,
    parse_label
);
parsed_string!(
    /// A release archive's plain file name, never a path or a checksum file
    ArchiveName,
    parse_archive_name
);

impl Sha256Digest {
    pub(crate) fn from_hasher(hasher: Sha256) -> Self {
        Self::of(hasher.finalize())
    }

    fn of(digest: impl fmt::LowerHex) -> Self {
        Self(format!("{digest:x}"))
    }
}

impl UtcTimestamp {
    /// The current time, to the second
    pub fn now() -> Self {
        let secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        Self::from_unix(secs)
    }

    fn from_unix(secs: u64) -> Self {
        let days = (secs / 86_400) as i64;
        let rem = secs % 86_400;
        // civil-from-days over 400-year eras, so every day maps to its proleptic Gregorian date
        let z = days + 719_468;
        let era = z.div_euclid(146_097);
        let doe = z.rem_euclid(146_097);
        let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
        let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
        let mp = (5 * doy + 2) / 153;
        let day = doy - (153 * mp + 2) / 5 + 1;
        let month = if mp < 10 { mp + 3 } else { mp - 9 };
        let year = yoe + era * 400 + i64::from(month <= 2);
        Self(format!(
            "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z",
            rem / 3_600,
            rem % 3_600 / 60,
            rem % 60
        ))
    }
}

/// The record layout version; only [`SCHEMA_VERSION`] parses
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "u32", into = "u32")]
pub struct SchemaVersion;

impl TryFrom<u32> for SchemaVersion {
    type Error = String;

    fn try_from(n: u32) -> Result<Self, String> {
        if n == SCHEMA_VERSION {
            Ok(Self)
        } else {
            Err(format!(
                "this xtask reads release record schema {SCHEMA_VERSION}, not {n}"
            ))
        }
    }
}

impl From<SchemaVersion> for u32 {
    fn from(_: SchemaVersion) -> u32 {
        SCHEMA_VERSION
    }
}

/// Deserializes a JSON object into a map, refusing a key that appears twice, which serde_json
/// would otherwise resolve silently by keeping the last value
fn unique_map<'de, D, K, V>(deserializer: D) -> Result<BTreeMap<K, V>, D::Error>
where
    D: Deserializer<'de>,
    K: Deserialize<'de> + Ord + fmt::Display,
    V: Deserialize<'de>,
{
    struct UniqueMap<K, V>(PhantomData<(K, V)>);

    impl<'de, K, V> Visitor<'de> for UniqueMap<K, V>
    where
        K: Deserialize<'de> + Ord + fmt::Display,
        V: Deserialize<'de>,
    {
        type Value = BTreeMap<K, V>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("an object with no repeated key")
        }

        fn visit_map<A: MapAccess<'de>>(self, mut access: A) -> Result<Self::Value, A::Error> {
            let mut out = BTreeMap::new();
            while let Some((key, value)) = access.next_entry::<K, V>()? {
                match out.entry(key) {
                    Entry::Occupied(e) => {
                        return Err(de::Error::custom(format!("duplicate key {}", e.key())));
                    }
                    Entry::Vacant(e) => {
                        e.insert(value);
                    }
                }
            }
            Ok(out)
        }
    }

    deserializer.deserialize_map(UniqueMap(PhantomData))
}

/// One release archive as the record lists it
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub struct ArchiveRecord {
    pub filename: ArchiveName,
    pub sha256: Sha256Digest,
    pub size_bytes: u64,
}

/// What hashing an archive's bytes gave
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchiveFacts {
    pub sha256: Sha256Digest,
    pub size_bytes: u64,
}

/// The release archives by file name, each named once
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Vec<ArchiveRecord>", into = "Vec<ArchiveRecord>")]
pub struct Archives(BTreeMap<ArchiveName, ArchiveFacts>);

impl Archives {
    /// Each archive with what its bytes hashed to, by name
    pub fn iter(&self) -> impl Iterator<Item = (&ArchiveName, &ArchiveFacts)> {
        self.0.iter()
    }

    /// Whether the record lists no archive
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The archive named `name`
    pub fn get(&self, name: &ArchiveName) -> Option<&ArchiveFacts> {
        self.0.get(name)
    }
}

impl TryFrom<Vec<ArchiveRecord>> for Archives {
    type Error = String;

    fn try_from(list: Vec<ArchiveRecord>) -> Result<Self, String> {
        let mut out = BTreeMap::new();
        for a in list {
            let facts = ArchiveFacts {
                sha256: a.sha256,
                size_bytes: a.size_bytes,
            };
            if out.insert(a.filename.clone(), facts).is_some() {
                return Err(format!("archive {} is listed twice", a.filename));
            }
        }
        Ok(Self(out))
    }
}

impl From<Archives> for Vec<ArchiveRecord> {
    fn from(archives: Archives) -> Self {
        archives
            .0
            .into_iter()
            .map(|(filename, f)| ArchiveRecord {
                filename,
                sha256: f.sha256,
                size_bytes: f.size_bytes,
            })
            .collect()
    }
}

/// A GitHub Actions run's conclusion, as the API reports a finished run
#[derive(strum_macros::Display)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Conclusion {
    Success,
    Failure,
    Cancelled,
    Skipped,
    TimedOut,
    ActionRequired,
    Neutral,
    Stale,
    StartupFailure,
}

/// One finished GitHub Actions workflow run
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub struct WorkflowRun {
    /// The workflow's `name:`
    pub name: Label,
    pub run_id: NonZeroU64,
    pub attempt: NonZeroU32,
    /// The commit the run checked out
    pub head_sha: CommitSha,
    pub conclusion: Conclusion,
}

/// The workflow runs by workflow name, one run each
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Vec<WorkflowRun>", into = "Vec<WorkflowRun>")]
pub struct WorkflowRuns(BTreeMap<Label, WorkflowRun>);

impl WorkflowRuns {
    /// The run of the workflow named `name`
    pub fn get(&self, name: &Label) -> Option<&WorkflowRun> {
        self.0.get(name)
    }

    /// Every run, by workflow name
    pub fn iter(&self) -> impl Iterator<Item = &WorkflowRun> {
        self.0.values()
    }
}

impl TryFrom<Vec<WorkflowRun>> for WorkflowRuns {
    type Error = String;

    fn try_from(list: Vec<WorkflowRun>) -> Result<Self, String> {
        let mut out = BTreeMap::new();
        let mut ids = BTreeSet::new();
        for run in list {
            let name = run.name.clone();
            let id = run.run_id;
            if out.insert(name.clone(), run).is_some() {
                return Err(format!(
                    "workflow \"{name}\" is listed twice; record only the run that gates the release"
                ));
            }
            if !ids.insert(id) {
                return Err(format!("workflow run {id} is listed twice"));
            }
        }
        Ok(Self(out))
    }
}

impl From<WorkflowRuns> for Vec<WorkflowRun> {
    fn from(runs: WorkflowRuns) -> Self {
        runs.0.into_values().collect()
    }
}

/// How a soundness-audit shard's job ended
#[derive(strum_macros::Display)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ShardStatus {
    Passed,
    Failed,
    Skipped,
    Cancelled,
    TimedOut,
}

/// The CPU engines a run of `soundness_audit`, `cross_product` or another suite compared. A
/// record can name only the whole set, and [`SuiteEngines::require`] makes a test run cover it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Vec<Engine>", into = "Vec<Engine>")]
pub struct SuiteEngines(());

impl SuiteEngines {
    const ALL: [Engine; 3] = [Engine::Interp, Engine::Jit, Engine::Rustc];
    /// What `tests/support/backends.rs` reads before it checks a case on the rustc runner
    const TEST_RUSTC: &str = "WARPSPEC_TEST_RUSTC";

    pub(crate) const EVERY: Self = Self(());

    /// What a command says of the tests it runs without [`SuiteEngines::require`]
    pub(crate) const NOT_REQUIRED: &str = "compare with the rustc runner only if \
        WARPSPEC_TEST_RUSTC=1 is set; without it the tests of that runner alone are skipped";

    /// Whether this process's environment asks the tests to cover the rustc runner
    pub(crate) fn asks_for_rustc() -> bool {
        std::env::var(Self::TEST_RUSTC).is_ok_and(|asked| asked == "1")
    }

    /// The last arguments of a `cargo test` without [`SuiteEngines::require`]. A test of the
    /// rustc runner alone panics unless the environment asks for that runner
    pub(crate) fn without_require(rustc: bool) -> &'static [&'static str] {
        if rustc {
            &[]
        } else {
            &["--", "--skip", "_on_rustc"]
        }
    }

    /// Has the tests `cmd` runs cover these engines, whatever this process's environment
    /// says
    pub(crate) fn require(self, cmd: &mut Command) {
        cmd.env(Self::TEST_RUSTC, "1");
    }
}

impl From<SuiteEngines> for Vec<Engine> {
    fn from(_: SuiteEngines) -> Self {
        SuiteEngines::ALL.to_vec()
    }
}

impl TryFrom<Vec<Engine>> for SuiteEngines {
    type Error = String;

    fn try_from(engines: Vec<Engine>) -> Result<Self, String> {
        if engines == Self::ALL {
            Ok(Self::EVERY)
        } else {
            Err(format!(
                "a suite must run on interp, jit and rustc, not {engines:?}"
            ))
        }
    }
}

/// One shard's result, its index counting from 1 as `scripts/ci_tests.py run soundness_audit K/N`
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub struct ShardResult {
    pub(crate) platform: Platform,
    pub commit_sha: CommitSha,
    pub tests_sha256: Sha256Digest,
    pub engines: SuiteEngines,
    pub index: u32,
    pub passed: u64,
    pub failed: u64,
    pub status: ShardStatus,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct RawShardInventory {
    total_shards: u32,
    shards: Vec<ShardResult>,
}

/// The soundness-audit shards a run reported: 18 shards and at most one result
/// per index in `1..=total_shards`, none of them `passed` with a failed test
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "RawShardInventory", into = "RawShardInventory")]
pub struct ShardInventory {
    total_shards: NonZeroU32,
    shards: BTreeMap<u32, ShardResult>,
}

impl ShardInventory {
    pub(crate) fn audit(shards: Vec<ShardResult>) -> Result<Self, String> {
        RawShardInventory {
            total_shards: AUDIT_SHARDS,
            shards,
        }
        .try_into()
    }

    /// How many shards the suite was split into
    pub fn total_shards(&self) -> NonZeroU32 {
        self.total_shards
    }

    /// The result of shard `index`, if the run reported one
    pub fn shard(&self, index: u32) -> Option<&ShardResult> {
        self.shards.get(&index)
    }
}

impl TryFrom<RawShardInventory> for ShardInventory {
    type Error = String;

    fn try_from(raw: RawShardInventory) -> Result<Self, String> {
        let total_shards = NonZeroU32::new(raw.total_shards)
            .ok_or("the soundness audit needs at least one shard, not total_shards 0")?;
        if total_shards.get() != AUDIT_SHARDS {
            return Err(format!(
                "the soundness audit needs {AUDIT_SHARDS} shards, not {total_shards}"
            ));
        }
        let mut shards = BTreeMap::new();
        for shard in raw.shards {
            let index = shard.index;
            if index == 0 || index > total_shards.get() {
                return Err(format!(
                    "soundness-audit shard {index} is outside 1..={total_shards}"
                ));
            }
            if shard.status == ShardStatus::Passed && shard.failed > 0 {
                return Err(format!(
                    "soundness-audit shard {index} is marked passed with {} failed tests",
                    shard.failed
                ));
            }
            if shards.insert(index, shard).is_some() {
                return Err(format!("soundness-audit shard {index} is listed twice"));
            }
        }
        Ok(Self {
            total_shards,
            shards,
        })
    }
}

impl From<ShardInventory> for RawShardInventory {
    fn from(inv: ShardInventory) -> Self {
        Self {
            total_shards: inv.total_shards.get(),
            shards: inv.shards.into_values().collect(),
        }
    }
}

mod summaries;
use summaries::Summaries;
pub(crate) use summaries::collect;

/// A comparison suite a release must report
#[derive(strum_macros::IntoStaticStr)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ComparisonSuite {
    /// `cargo xtask verify tlc-suite`, TLC's own test models
    TlcSuite,
    /// `cargo xtask fuzz diff`, the random generator and every adversarial template
    FuzzDiff,
    /// The sharded stock FuzzTLA matrix
    Fuzztla,
    /// `cargo test --test cross_product`
    CrossProduct,
}

impl ComparisonSuite {
    /// Every suite, in record order
    pub const ALL: [Self; 4] = [
        Self::TlcSuite,
        Self::FuzzDiff,
        Self::Fuzztla,
        Self::CrossProduct,
    ];

    /// Its key in the record
    pub fn key(self) -> &'static str {
        self.into()
    }
}

impl fmt::Display for ComparisonSuite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.key())
    }
}

impl FromStr for ComparisonSuite {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, String> {
        Self::ALL
            .into_iter()
            .find(|s| s.key() == text)
            .ok_or_else(|| {
                let keys: Vec<&str> = Self::ALL.iter().map(|s| s.key()).collect();
                format!(
                    "unknown comparison suite {text:?}; expected one of {}",
                    keys.join(", ")
                )
            })
    }
}

/// A check that runs on dedicated hardware through the queue rather than in GitHub Actions
#[derive(strum_macros::Display)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HardwareCheckName {
    /// CUDA with directly emitted PTX
    DirectPtx,
    /// CUDA with runtime compilation
    Nvrtc,
    /// The Metal backend on macOS
    MetalMacos,
    /// The single release binary on a machine without cargo
    CargoLessSmoke,
    /// Performance and peak RSS against the previous release
    PerfRss,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Passed,
    Failed,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct HardwareCheck {
    job_id: Label,
    check: HardwareCheckName,
    commit_sha: CommitSha,
    status: Status,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct GpuCheck {
    run: HardwareCheck,
    table_full_error: Label,
    elapsed_ms: NonZeroU64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct SmokeCheck {
    run: HardwareCheck,
    archive_sha256: Sha256Digest,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct PerfCheck {
    run: HardwareCheck,
    previous: CommitSha,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct HardwareChecks {
    direct_ptx: GpuCheck,
    nvrtc: GpuCheck,
    metal_macos: GpuCheck,
    cargo_less_smoke: SmokeCheck,
    perf_rss: PerfCheck,
}

/// Everything a record holds besides what `generate` derives itself: the version, commit,
/// creation time and the archives, which it hashes from disk
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub struct ReleaseEvidence {
    pub tlc_version: Label,
    pub workflows: WorkflowRuns,
    pub soundness_audit: ShardInventory,
    summaries: Summaries,
    hardware_checks: HardwareChecks,
}

/// A release record, parsed: every field present, well formed and free of duplicates. Whether
/// it lets the release ship is [`verify`]'s question
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub struct ReleaseRecord {
    pub schema_version: SchemaVersion,
    pub version: Version,
    pub commit_sha: CommitSha,
    pub created_at_utc: UtcTimestamp,
    pub tlc_version: Label,
    pub archives: Archives,
    pub workflows: WorkflowRuns,
    pub soundness_audit: ShardInventory,
    summaries: Summaries,
    hardware_checks: HardwareChecks,
}

impl ReleaseRecord {
    /// Parses a record from its JSON text
    pub fn parse(text: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(text)
    }

    /// Reads and parses the record at `path`
    pub fn load(path: &Path) -> Result<Self> {
        let text = fs::read_to_string(path)
            .wrap_err_with(|| format!("reading release record {}", path.display()))?;
        Self::parse(&text).wrap_err_with(|| format!("parsing release record {}", path.display()))
    }
}

/// The release a record must describe
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expected {
    pub previous: CommitSha,
    pub commit: CommitSha,
    pub version: Version,
}

/// What a record must show beyond naming the expected release. It can only be made stricter
/// than [`Policy::release`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    required_workflows: BTreeSet<Label>,
    min_compared: BTreeMap<ComparisonSuite, NonZeroU64>,
}

impl Policy {
    /// Require every workflow and enforce the minimum for each suite
    pub fn release() -> Self {
        Self {
            required_workflows: DEFAULT_REQUIRED_WORKFLOWS
                .iter()
                .map(|n| n.parse().expect("workflow name"))
                .collect(),
            min_compared: BTreeMap::new(),
        }
    }

    /// Also requires a successful run of the workflow `name` on the commit
    pub fn require_workflow(&mut self, name: Label) {
        self.required_workflows.insert(name);
    }

    /// Requires `suite` to have compared at least `min` cases, keeping a higher bound
    pub fn raise_min_compared(&mut self, suite: ComparisonSuite, min: NonZeroU64) {
        let bound = self.min_compared.entry(suite).or_insert(min);
        *bound = (*bound).max(min);
    }

    /// The workflows a record must show a successful run of
    pub fn required_workflows(&self) -> impl Iterator<Item = &Label> {
        self.required_workflows.iter()
    }

    fn min_compared(&self, suite: ComparisonSuite) -> u64 {
        let floor = match suite {
            ComparisonSuite::TlcSuite => 324,
            ComparisonSuite::FuzzDiff => 1000,
            ComparisonSuite::Fuzztla => 100,
            ComparisonSuite::CrossProduct => 12,
        };
        self.min_compared
            .get(&suite)
            .map_or(floor, |n| floor.max(n.get()))
    }
}

/// A reason a record does not let the release ship
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
#[derive(strum_macros::Display)]
pub enum Violation {
    #[strum(to_string = "the record is for commit {found}, not {expected}")]
    CommitMismatch {
        expected: CommitSha,
        found: CommitSha,
    },
    #[strum(to_string = "the record is for version {found}, not {expected}")]
    VersionMismatch { expected: Version, found: Version },
    #[strum(to_string = "the record lists no release archive")]
    NoArchives,
    #[strum(to_string = "the record does not list {filename}")]
    ArchiveNotRecorded { filename: ArchiveName },
    #[strum(
        to_string = "archive {filename} does not match a release target for warpspec v{version}"
    )]
    ArchiveNotForVersion {
        filename: ArchiveName,
        version: Version,
    },
    #[strum(to_string = "archive {filename} is not in the archives directory")]
    ArchiveMissing { filename: ArchiveName },
    #[strum(to_string = "archive {filename} is {actual} bytes on disk, the record says {recorded}")]
    ArchiveSizeChanged {
        filename: ArchiveName,
        recorded: u64,
        actual: u64,
    },
    #[strum(
        to_string = "archive {filename} hashes to {actual} on disk, the record says {recorded}"
    )]
    ArchiveHashChanged {
        filename: ArchiveName,
        recorded: Sha256Digest,
        actual: Sha256Digest,
    },
    #[strum(to_string = "{filename} is in the archives directory but not in the record")]
    UnrecordedArchive { filename: String },
    #[strum(to_string = "{file} line {line} is not \"<sha256>  <name>\": {text:?}")]
    ChecksumLineMalformed {
        file: String,
        line: usize,
        text: String,
    },
    #[strum(to_string = "{file} lists {filename} more than once")]
    ChecksumListedTwice { file: String, filename: String },
    #[strum(to_string = "{file} lists {filename}, which the record does not")]
    ChecksumUnrecorded { file: String, filename: String },
    #[strum(to_string = "{file} does not list archive {filename}")]
    ChecksumMissing { file: String, filename: ArchiveName },
    #[strum(to_string = "{file} lists {filename} as {listed}, but its bytes hash to {actual}")]
    ChecksumMismatch {
        file: String,
        filename: ArchiveName,
        listed: Sha256Digest,
        actual: Sha256Digest,
    },
    #[strum(to_string = "no run of the required workflow \"{name}\" is recorded")]
    WorkflowMissing { name: Label },
    #[strum(
        to_string = "workflow \"{name}\" run {run_id} ran on {head_sha}, not the release commit {expected}"
    )]
    WorkflowStale {
        name: Label,
        run_id: NonZeroU64,
        head_sha: CommitSha,
        expected: CommitSha,
    },
    #[strum(
        to_string = "workflow \"{name}\" run {run_id} attempt {attempt} concluded {conclusion}, not success"
    )]
    WorkflowNotSuccessful {
        name: Label,
        run_id: NonZeroU64,
        attempt: NonZeroU32,
        conclusion: Conclusion,
    },
    #[strum(to_string = "soundness-audit shard {index}/{total_shards} has no recorded result")]
    ShardMissing {
        index: u32,
        total_shards: NonZeroU32,
    },
    #[strum(to_string = "soundness-audit shard {index} is {status} with {failed} failed tests")]
    ShardNotPassed {
        index: u32,
        status: ShardStatus,
        failed: u64,
    },
    #[strum(to_string = "unexpected test inventory or commit for soundness-audit shard {index}")]
    ShardUnderCovered { index: u32 },
    #[strum(to_string = "{detail}")]
    InvalidSummary { detail: String },
    #[strum(
        to_string = "{suite} compared {compared} cases with TLC, fewer than the {min_compared} required"
    )]
    ComparisonTooFew {
        suite: ComparisonSuite,
        compared: u64,
        min_compared: u64,
    },
    #[strum(
        to_string = "the hardware check {check} ran on {commit_sha}, not the release commit {expected}"
    )]
    HardwareStale {
        check: HardwareCheckName,
        commit_sha: CommitSha,
        expected: CommitSha,
    },
    #[strum(to_string = "the hardware check {check} failed")]
    HardwareFailed { check: HardwareCheckName },
}

/// A record that failed verification, with every reason; never empty
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rejection(Vec<Violation>);

impl Rejection {
    /// Every reason the record was rejected
    pub fn violations(&self) -> &[Violation] {
        &self.0
    }
}

/// Whether a record lets its release ship
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Accepted,
    Rejected(Rejection),
}

impl Verdict {
    fn of(violations: Vec<Violation>) -> Self {
        if violations.is_empty() {
            Self::Accepted
        } else {
            Self::Rejected(Rejection(violations))
        }
    }

    /// Every violation, empty for an accepted record
    pub fn violations(&self) -> &[Violation] {
        match self {
            Self::Accepted => &[],
            Self::Rejected(r) => r.violations(),
        }
    }
}

/// Checks `record` against the release it must describe and `policy`, and when
/// `archives_dir` is given, against the archive bytes there. Returns an error for unreadable
/// files or an expected version that cannot form a valid archive name
pub fn verify(
    record: &ReleaseRecord,
    expected: &Expected,
    policy: &Policy,
    archives_dir: Option<&Path>,
) -> Result<Verdict> {
    let mut out = Vec::new();
    check_policy(record, expected, policy, &mut out)?;
    if let Some(dir) = archives_dir {
        check_archives(&record.archives, dir, &mut out)?;
    }
    Ok(Verdict::of(out))
}

fn check_policy(
    record: &ReleaseRecord,
    expected: &Expected,
    policy: &Policy,
    out: &mut Vec<Violation>,
) -> Result<()> {
    if record.commit_sha != expected.commit {
        out.push(Violation::CommitMismatch {
            expected: expected.commit.clone(),
            found: record.commit_sha.clone(),
        });
    }
    if record.version != expected.version {
        out.push(Violation::VersionMismatch {
            expected: expected.version.clone(),
            found: record.version.clone(),
        });
    }

    if record.archives.is_empty() {
        out.push(Violation::NoArchives);
    } else {
        let mut required: BTreeSet<ArchiveName> = RELEASE_TARGETS
            .into_iter()
            .map(|target| ArchiveName::try_from(format!("warpspec-v{}-{target}", expected.version)))
            .collect::<Result<_, _>>()
            .map_err(color_eyre::eyre::Report::msg)?;
        for (name, _) in record.archives.iter() {
            if !required.remove(name) {
                out.push(Violation::ArchiveNotForVersion {
                    filename: name.clone(),
                    version: expected.version.clone(),
                });
            }
        }
        out.extend(
            required
                .into_iter()
                .map(|filename| Violation::ArchiveNotRecorded { filename }),
        );
    }

    for name in policy.required_workflows() {
        if record.workflows.get(name).is_none() {
            out.push(Violation::WorkflowMissing { name: name.clone() });
        }
    }
    // a recorded run that is not required still has to pass: it is evidence about this commit
    for run in record.workflows.iter() {
        if run.head_sha != expected.commit {
            out.push(Violation::WorkflowStale {
                name: run.name.clone(),
                run_id: run.run_id,
                head_sha: run.head_sha.clone(),
                expected: expected.commit.clone(),
            });
        }
        if run.conclusion != Conclusion::Success {
            out.push(Violation::WorkflowNotSuccessful {
                name: run.name.clone(),
                run_id: run.run_id,
                attempt: run.attempt,
                conclusion: run.conclusion,
            });
        }
    }

    let inventory: TestInventory =
        serde_json::from_str(include_str!("../../../results/release-inventory.json"))?;
    let audit = &record.soundness_audit;
    let mut platform = None;
    for index in 1..=audit.total_shards().get() {
        match audit.shard(index) {
            None => out.push(Violation::ShardMissing {
                index,
                total_shards: audit.total_shards(),
            }),
            Some(s) if s.status != ShardStatus::Passed => out.push(Violation::ShardNotPassed {
                index,
                status: s.status,
                failed: s.failed,
            }),
            Some(s) => {
                let tests = &match s.platform {
                    Platform::Macos => &inventory.audits.macos,
                    Platform::Linux => &inventory.audits.linux,
                }[index as usize - 1];
                if s.commit_sha != record.summaries.candidate
                    || *platform.get_or_insert(s.platform) != s.platform
                    || tests.passed != s.passed
                    || tests.tests_sha256 != s.tests_sha256
                {
                    out.push(Violation::ShardUnderCovered { index });
                }
            }
        }
    }

    record
        .summaries
        .check(expected, policy, &record.workflows, &inventory, out)?;
    use HardwareCheckName::*;
    let h = &record.hardware_checks;
    for (check, gpu) in [
        (DirectPtx, &h.direct_ptx),
        (Nvrtc, &h.nvrtc),
        (MetalMacos, &h.metal_macos),
    ] {
        if gpu.table_full_error.as_str() != "ERR_TABLE_FULL" || gpu.elapsed_ms.get() >= 15_000 {
            out.push(Violation::HardwareFailed { check });
        }
    }
    if !record.archives.is_empty()
        && !record
            .archives
            .iter()
            .any(|(_, facts)| facts.sha256 == h.cargo_less_smoke.archive_sha256)
    {
        out.push(Violation::HardwareFailed {
            check: CargoLessSmoke,
        });
    }
    if h.perf_rss.previous != expected.previous {
        out.push(Violation::HardwareFailed { check: PerfRss });
    }
    let mut jobs = BTreeSet::new();
    for (check, run) in [
        (DirectPtx, &h.direct_ptx.run),
        (Nvrtc, &h.nvrtc.run),
        (MetalMacos, &h.metal_macos.run),
        (CargoLessSmoke, &h.cargo_less_smoke.run),
        (PerfRss, &h.perf_rss.run),
    ] {
        if run.commit_sha != expected.commit {
            out.push(Violation::HardwareStale {
                check,
                commit_sha: run.commit_sha.clone(),
                expected: expected.commit.clone(),
            });
        }
        if run.check != check || run.status != Status::Passed || !jobs.insert(&run.job_id) {
            out.push(Violation::HardwareFailed { check });
        }
    }
    Ok(())
}

/// SHA-256 and length of the file at `path`, from one read of its bytes
fn hash_file(path: &Path) -> Result<ArchiveFacts> {
    let mut file = File::open(path).wrap_err_with(|| format!("opening {}", path.display()))?;
    let mut hasher = Sha256::new();
    let size_bytes =
        io::copy(&mut file, &mut hasher).wrap_err_with(|| format!("reading {}", path.display()))?;
    Ok(ArchiveFacts {
        sha256: Sha256Digest::of(hasher.finalize()),
        size_bytes,
    })
}

/// The archives in a directory of release assets: every regular file that is not a checksum
/// file
struct AssetDir {
    archives: BTreeSet<String>,
}

fn scan_assets(dir: &Path) -> Result<AssetDir> {
    let mut archives = BTreeSet::new();
    for entry in fs::read_dir(dir).wrap_err_with(|| format!("listing {}", dir.display()))? {
        let entry = entry.wrap_err_with(|| format!("listing {}", dir.display()))?;
        let path = entry.path();
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            bail!("{} has a file name that is not UTF-8", path.display());
        };
        let meta = fs::metadata(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
        if !meta.is_file() {
            bail!(
                "{} is not a regular file; the archives directory holds only release assets",
                path.display()
            );
        }
        if checksum_name(&name) {
            continue;
        }
        archives.insert(name);
    }
    Ok(AssetDir { archives })
}

/// The SHA-256 of every archive in `dir`, by name, from their bytes. Fails on a file whose name
/// cannot be an archive and on an empty directory
pub fn hash_archives(dir: &Path) -> Result<Archives> {
    let assets = scan_assets(dir)?;
    if assets.archives.is_empty() {
        bail!("{} holds no release archive", dir.display());
    }
    let mut out = BTreeMap::new();
    for name in assets.archives {
        let parsed: ArchiveName = name
            .parse()
            .map_err(|e: String| color_eyre::eyre::eyre!("{}: {e}", dir.display()))?;
        out.insert(parsed, hash_file(&dir.join(&name))?);
    }
    Ok(Archives(out))
}

/// The entries of a `sha256sum`-style file as `(name, digest)`, reporting each malformed line
fn read_checksums(file: &str, text: &str, out: &mut Vec<Violation>) -> Vec<(String, Sha256Digest)> {
    let mut entries = Vec::new();
    for (i, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let parsed = line
            .split_once(char::is_whitespace)
            .and_then(|(hash, rest)| {
                let digest: Sha256Digest = hash.parse().ok()?;
                let rest = rest.trim_start();
                let name = rest.strip_prefix('*').unwrap_or(rest);
                (!name.is_empty() && name.trim_end() == name).then(|| (name.to_owned(), digest))
            });
        match parsed {
            Some(entry) => entries.push(entry),
            None => out.push(Violation::ChecksumLineMalformed {
                file: file.to_owned(),
                line: i + 1,
                text: line.to_owned(),
            }),
        }
    }
    entries
}

fn check_archives(archives: &Archives, dir: &Path, out: &mut Vec<Violation>) -> Result<()> {
    let assets = scan_assets(dir)?;
    let mut actual: BTreeMap<&ArchiveName, ArchiveFacts> = BTreeMap::new();
    for (name, recorded) in archives.iter() {
        let path = dir.join(name.as_str());
        if !path.is_file() {
            out.push(Violation::ArchiveMissing {
                filename: name.clone(),
            });
            continue;
        }
        let facts = hash_file(&path)?;
        if facts.size_bytes != recorded.size_bytes {
            out.push(Violation::ArchiveSizeChanged {
                filename: name.clone(),
                recorded: recorded.size_bytes,
                actual: facts.size_bytes,
            });
        }
        if facts.sha256 != recorded.sha256 {
            out.push(Violation::ArchiveHashChanged {
                filename: name.clone(),
                recorded: recorded.sha256.clone(),
                actual: facts.sha256.clone(),
            });
        }
        actual.insert(name, facts);
    }
    for name in &assets.archives {
        let recorded = name
            .parse::<ArchiveName>()
            .is_ok_and(|n| archives.get(&n).is_some());
        if !recorded {
            out.push(Violation::UnrecordedArchive {
                filename: name.clone(),
            });
        }
    }

    // each archive's own .sha256 must list it alone, with the hash of its bytes
    for name in actual.keys() {
        let filename = name.as_str();
        let stem = filename
            .strip_suffix(".tar.gz")
            .or_else(|| filename.strip_suffix(".zip"));
        // installers use the stem; also check a checksum named after the full archive
        for base in stem.into_iter().chain([filename]) {
            let sidecar_name = format!("{base}{SIDECAR_SUFFIX}");
            let sidecar = dir.join(&sidecar_name);
            if !sidecar.is_file() {
                continue;
            }
            let text = fs::read_to_string(&sidecar)
                .wrap_err_with(|| format!("reading {}", sidecar.display()))?;
            let entries = read_checksums(&sidecar_name, &text, out);
            compare_checksums(
                &sidecar_name,
                &entries,
                archives,
                &actual,
                |n| n == name.as_str(),
                out,
            );
        }
    }

    let sums = dir.join(SUMS_FILE);
    if sums.is_file() {
        let text =
            fs::read_to_string(&sums).wrap_err_with(|| format!("reading {}", sums.display()))?;
        let entries = read_checksums(SUMS_FILE, &text, out);
        compare_checksums(SUMS_FILE, &entries, archives, &actual, |_| true, out);
    }
    Ok(())
}

/// Checks the `entries` of checksum file `file` against the archives' bytes: each archive
/// `expected_here` accepts listed exactly once with its actual hash, and nothing else listed
fn compare_checksums(
    file: &str,
    entries: &[(String, Sha256Digest)],
    archives: &Archives,
    actual: &BTreeMap<&ArchiveName, ArchiveFacts>,
    expected_here: impl Fn(&str) -> bool,
    out: &mut Vec<Violation>,
) {
    let mut seen = BTreeSet::new();
    for (name, listed) in entries {
        if !seen.insert(name.as_str()) {
            out.push(Violation::ChecksumListedTwice {
                file: file.to_owned(),
                filename: name.clone(),
            });
            continue;
        }
        let archive = name
            .parse::<ArchiveName>()
            .ok()
            .filter(|n| archives.get(n).is_some() && expected_here(n.as_str()));
        let Some(archive) = archive else {
            out.push(Violation::ChecksumUnrecorded {
                file: file.to_owned(),
                filename: name.clone(),
            });
            continue;
        };
        if let Some(facts) = actual.get(&archive)
            && facts.sha256 != *listed
        {
            out.push(Violation::ChecksumMismatch {
                file: file.to_owned(),
                filename: archive,
                listed: listed.clone(),
                actual: facts.sha256.clone(),
            });
        }
    }
    for (name, _) in archives.iter() {
        if expected_here(name.as_str()) && !seen.contains(name.as_str()) {
            out.push(Violation::ChecksumMissing {
                file: file.to_owned(),
                filename: name.clone(),
            });
        }
    }
}

/// Builds the record for `expected` from `evidence` and the archives in `archives_dir`,
/// hashing their bytes
pub fn assemble(
    expected: &Expected,
    created_at_utc: UtcTimestamp,
    evidence: ReleaseEvidence,
    archives_dir: &Path,
) -> Result<ReleaseRecord> {
    Ok(ReleaseRecord {
        schema_version: SchemaVersion,
        version: expected.version.clone(),
        commit_sha: expected.commit.clone(),
        created_at_utc,
        tlc_version: evidence.tlc_version,
        archives: hash_archives(archives_dir)?,
        workflows: evidence.workflows,
        soundness_audit: evidence.soundness_audit,
        summaries: evidence.summaries,
        hardware_checks: evidence.hardware_checks,
    })
}

/// `cargo xtask verify release-record generate`
#[derive(Clone, Debug)]
pub struct GenerateOpts {
    pub expected: Expected,
    /// The evidence JSON: every record field but the version, commit, time and archives
    pub evidence: PathBuf,
    pub archives_dir: PathBuf,
    pub out: PathBuf,
    /// The creation time to record instead of now
    pub created_at: Option<UtcTimestamp>,
    pub policy: Policy,
    pub report: Option<PathBuf>,
}

/// `cargo xtask verify release-record verify`
#[derive(Clone, Debug)]
pub struct VerifyOpts {
    pub record: PathBuf,
    pub expected: Expected,
    /// Where to re-hash the archives from; without it their bytes are not checked
    pub archives_dir: Option<PathBuf>,
    pub policy: Policy,
    pub report: Option<PathBuf>,
}

struct OutputFile {
    path: PathBuf,
    replace: bool,
}

impl OutputFile {
    fn new(path: &Path, input: &Path, assets: Option<&Path>) -> Result<Self> {
        let Some(name) = path.file_name() else {
            bail!("expected an output file: {}", path.display());
        };
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."))
            .canonicalize()?;
        let (dest, replace) = match path.symlink_metadata() {
            Ok(meta) => {
                if !meta.is_file() {
                    bail!("not a regular output file: {}", path.display());
                }
                #[cfg(unix)]
                if std::os::unix::fs::MetadataExt::nlink(&meta) > 1 {
                    bail!("output has multiple hard links: {}", path.display());
                }
                (path.canonicalize()?, true)
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => (parent.join(name), false),
            Err(e) => return Err(e.into()),
        };
        if dest == input.canonicalize()? || name.to_str().is_some_and(checksum_name) {
            bail!("would overwrite a release input: {}", path.display());
        }
        if let Some(dir) = assets {
            // even a new file here becomes an unrecorded archive on the next check
            if parent == dir.canonicalize()? {
                bail!("output must be outside the archives directory");
            }
            // an asset can itself be a symlink to an output outside the directory
            for entry in fs::read_dir(dir)? {
                if entry?.path().canonicalize()? == dest {
                    bail!("would overwrite a release asset: {}", path.display());
                }
            }
        }
        Ok(Self {
            path: dest,
            replace,
        })
    }

    fn write(&self, value: &impl Serialize) -> Result<()> {
        use std::io::Write;
        let mut file =
            tempfile::NamedTempFile::new_in(self.path.parent().expect("absolute output path"))?;
        serde_json::to_writer_pretty(&mut file, value)?;
        writeln!(file)?;
        if self.replace {
            file.persist(&self.path)
        } else {
            // two new output names can alias on a case-insensitive filesystem
            file.persist_noclobber(&self.path)
        }
        .wrap_err_with(|| format!("writing {}", self.path.display()))?;
        Ok(())
    }
}

#[derive(Serialize)]
struct Report<'a> {
    record: &'a Path,
    commit_sha: &'a CommitSha,
    version: &'a Version,
    archives_checked: bool,
    accepted: bool,
    violations: &'a [Violation],
}

fn announce(
    record: &Path,
    expected: &Expected,
    archives_checked: bool,
    verdict: &Verdict,
    report: Option<OutputFile>,
) -> Result<bool> {
    if let Some(path) = report {
        let body = Report {
            record,
            commit_sha: &expected.commit,
            version: &expected.version,
            archives_checked,
            accepted: matches!(verdict, Verdict::Accepted),
            violations: verdict.violations(),
        };
        path.write(&body)?;
    }
    match verdict {
        Verdict::Accepted => {
            println!(
                "release record {}: accepted for warpspec {} at {}",
                record.display(),
                expected.version,
                expected.commit
            );
            if !archives_checked {
                println!("archive bytes were not re-hashed; pass --archives-dir to check them");
            }
            Ok(true)
        }
        Verdict::Rejected(rejection) => {
            eprintln!(
                "release record {}: rejected for warpspec {} at {} ({} violations)",
                record.display(),
                expected.version,
                expected.commit,
                rejection.violations().len()
            );
            for v in rejection.violations() {
                let kind = serde_json::to_value(v)
                    .ok()
                    .and_then(|j| j.get("kind").and_then(|k| k.as_str()).map(str::to_owned))
                    .unwrap_or_default();
                eprintln!("  {kind}: {v}");
            }
            Ok(false)
        }
    }
}

/// Writes the record `opts` describes, then verifies it against the same archives; returns
/// whether it was accepted
pub fn generate(opts: &GenerateOpts) -> Result<bool> {
    let text = fs::read_to_string(&opts.evidence)
        .wrap_err_with(|| format!("reading evidence {}", opts.evidence.display()))?;
    let evidence: ReleaseEvidence = serde_json::from_str(&text)
        .wrap_err_with(|| format!("parsing evidence {}", opts.evidence.display()))?;
    let created = opts.created_at.clone().unwrap_or_else(UtcTimestamp::now);
    let record = assemble(&opts.expected, created, evidence, &opts.archives_dir)?;
    let output = OutputFile::new(&opts.out, &opts.evidence, Some(&opts.archives_dir))
        .wrap_err("invalid --out")?;
    let report = opts
        .report
        .as_deref()
        .map(|path| OutputFile::new(path, &opts.evidence, Some(&opts.archives_dir)))
        .transpose()
        .wrap_err("invalid --report")?;
    if report.as_ref().is_some_and(|r| r.path == output.path) {
        bail!("--report cannot replace --out");
    }
    output.write(&record)?;
    let verdict = verify(
        &record,
        &opts.expected,
        &opts.policy,
        Some(&opts.archives_dir),
    )?;
    announce(&opts.out, &opts.expected, true, &verdict, report)
}

/// Parses and verifies the record `opts` names; returns whether it was accepted
pub fn verify_file(opts: &VerifyOpts) -> Result<bool> {
    let record = ReleaseRecord::load(&opts.record)?;
    let verdict = verify(
        &record,
        &opts.expected,
        &opts.policy,
        opts.archives_dir.as_deref(),
    )?;
    announce(
        &opts.record,
        &opts.expected,
        opts.archives_dir.is_some(),
        &verdict,
        opts.report
            .as_deref()
            .map(|path| OutputFile::new(path, &opts.record, opts.archives_dir.as_deref()))
            .transpose()
            .wrap_err("invalid --report")?,
    )
}

#[cfg(test)]
mod tests {
    mod fixture {
        use crate as xtask;
        include!("../../tests/fixtures/release.rs");
    }
    use super::*;

    use serde_json::{Value, json};

    const COMMIT: &str = "0123456789abcdef0123456789abcdef01234567";
    const OTHER: &str = "fedcba9876543210fedcba9876543210fedcba98";
    const ARCHIVE_A: &str = "warpspec-v0.5.0-x86_64-unknown-linux-gnu.tar.gz";
    const ARCHIVE_B: &str = "warpspec-v0.5.0-x86_64-pc-windows-msvc.zip";
    const ASSETS: [(&str, &[u8]); 5] = [
        (ARCHIVE_A, b"linux bytes"),
        (ARCHIVE_B, b"windows bytes"),
        (
            "warpspec-v0.5.0-aarch64-unknown-linux-gnu.tar.gz",
            b"linux arm",
        ),
        ("warpspec-v0.5.0-x86_64-apple-darwin.tar.gz", b"mac intel"),
        ("warpspec-v0.5.0-aarch64-apple-darwin.tar.gz", b"mac arm"),
    ];

    fn expected() -> Expected {
        Expected {
            previous: fixture::PREVIOUS.parse().unwrap(),
            commit: COMMIT.parse().unwrap(),
            version: "0.5.0".parse().unwrap(),
        }
    }

    fn evidence() -> Value {
        fixture::evidence(COMMIT, fixture::shards(COMMIT), ASSETS[0].1)
    }

    /// A good record's JSON, with archives hashed from the given bytes
    fn record_json(archives: &[(&str, &[u8])]) -> Value {
        let mut v = evidence();
        let obj = v.as_object_mut().unwrap();
        obj.insert("schema_version".into(), json!(SCHEMA_VERSION));
        obj.insert("version".into(), json!("0.5.0"));
        obj.insert("commit_sha".into(), json!(COMMIT));
        obj.insert("created_at_utc".into(), json!("2026-12-12T18:30:00Z"));
        let list: Vec<Value> = archives
            .iter()
            .map(|(name, bytes)| {
                json!({
                    "filename": name,
                    "sha256": format!("{:x}", Sha256::digest(bytes)),
                    "size_bytes": bytes.len()
                })
            })
            .collect();
        obj.insert("archives".into(), Value::Array(list));
        v
    }

    fn good() -> Value {
        record_json(&ASSETS)
    }

    fn parse(v: &Value) -> Result<ReleaseRecord, String> {
        ReleaseRecord::parse(&v.to_string()).map_err(|e| e.to_string())
    }

    fn violations(v: &Value) -> Vec<Violation> {
        let record = parse(v).expect("the record parses");
        verify(&record, &expected(), &Policy::release(), None)
            .unwrap()
            .violations()
            .to_vec()
    }

    fn set(v: &mut Value, pointer: &str, new: Value) {
        *v.pointer_mut(pointer)
            .unwrap_or_else(|| panic!("no {pointer}")) = new;
    }

    fn label(s: &str) -> Label {
        s.parse().unwrap()
    }

    #[test]
    fn a_complete_record_is_accepted_and_round_trips() {
        let v = good();
        let record = parse(&v).unwrap();
        assert_eq!(
            verify(&record, &expected(), &Policy::release(), None).unwrap(),
            Verdict::Accepted
        );
        let again = ReleaseRecord::parse(&serde_json::to_string(&record).unwrap()).unwrap();
        assert_eq!(again, record);
        assert_eq!(record.schema_version, SchemaVersion);
    }

    #[test]
    fn a_record_for_another_commit_or_version_is_rejected() {
        let mut v = good();
        set(&mut v, "/commit_sha", json!(OTHER));
        set(&mut v, "/version", json!("0.4.1"));
        assert_eq!(
            violations(&v),
            [
                Violation::CommitMismatch {
                    expected: COMMIT.parse().unwrap(),
                    found: OTHER.parse().unwrap()
                },
                Violation::VersionMismatch {
                    expected: "0.5.0".parse().unwrap(),
                    found: "0.4.1".parse().unwrap()
                },
            ]
        );
    }

    #[test]
    fn release_versions_follow_cargo_numeric_bounds_and_prerelease_rules() {
        for bad in [
            "0.5.0-01",
            "0.5.0-rc.01",
            "0.5.0+build",
            "0.5.0-rc+build",
            "18446744073709551616.0.0",
            "0.18446744073709551616.0",
            "0.5.18446744073709551616",
        ] {
            assert!(bad.parse::<Version>().is_err(), "{bad}");
        }
        for valid in [
            "0.5.0",
            "0.5.0-rc.1",
            "0.5.0-0a",
            "0.5.0-0",
            "18446744073709551615.0.0",
        ] {
            assert_eq!(valid.parse::<Version>().unwrap().as_str(), valid);
        }
    }

    #[test]
    fn final_releases_require_the_platform_immediately_after_the_version() {
        for name in [
            "warpspec-v0.5.0-rc1-linux-x86_64.tar.gz",
            "warpspec-v0.5.0-rc1-x86_64-unknown-linux-gnu.tar.gz",
        ] {
            let mut assets = ASSETS.to_vec();
            assets.push((name, b"candidate"));
            assert_eq!(
                violations(&record_json(&assets)),
                [Violation::ArchiveNotForVersion {
                    filename: name.parse().unwrap(),
                    version: expected().version,
                }]
            );
        }
        assert_eq!(violations(&good()), []);
    }

    #[test]
    fn a_missing_platform_fails_even_when_all_local_checksums_match() {
        let tmp = tempfile::tempdir().unwrap();
        let partial = &ASSETS[..4];
        write_assets(tmp.path(), partial);
        let v = record_json(partial);
        let want = [Violation::ArchiveNotRecorded {
            filename: ASSETS[4].0.parse().unwrap(),
        }];
        assert_eq!(violations(&v), want);
        assert_eq!(disk_violations(&parse(&v).unwrap(), tmp.path()), want);
    }

    #[test]
    fn an_archive_of_another_version_is_rejected() {
        let mut assets = ASSETS.to_vec();
        assets.push(("warpspec-v0.4.0-aarch64-apple-darwin.tar.gz", b"old"));
        let v = record_json(&assets);
        assert_eq!(
            violations(&v),
            [Violation::ArchiveNotForVersion {
                filename: "warpspec-v0.4.0-aarch64-apple-darwin.tar.gz"
                    .parse()
                    .unwrap(),
                version: "0.5.0".parse().unwrap()
            }]
        );
        assert_eq!(violations(&record_json(&[])), [Violation::NoArchives]);
    }

    /// The record is refused when the run at `place` names no engines or too few
    fn must_name_every_engine(place: &str) {
        let refusal = |change: &dyn Fn(&mut Value)| {
            let mut v = good();
            change(v.pointer_mut(place).unwrap());
            parse(&v).unwrap_err()
        };
        let err = refusal(&|run| {
            run.as_object_mut().unwrap().remove("engines").unwrap();
        });
        assert!(err.contains("missing field `engines`"), "{err}");
        for engines in [
            json!([]),
            json!(["interp", "jit"]),
            json!(["jit", "jit", "rustc"]),
        ] {
            let err = refusal(&|run| run["engines"] = engines.clone());
            assert!(err.contains("must run on interp, jit and rustc"), "{err}");
        }
    }

    #[test]
    fn a_cross_product_must_name_every_engine() {
        must_name_every_engine("/summaries/cross_product");
    }

    #[test]
    fn an_audit_shard_must_name_every_engine() {
        must_name_every_engine("/soundness_audit/shards/4");

        // the tests' gate reads the variable the collectors set
        let gate = include_str!("../../../tests/support/backends.rs");
        let name = format!("const TEST_RUSTC: &str = {:?};", SuiteEngines::TEST_RUSTC);
        assert!(gate.contains(&name), "{name}");
    }

    #[test]
    fn audit_requires_one_complete_platform() {
        let mut v = good();
        let reference: Value =
            serde_json::from_str(include_str!("../../../results/release-inventory.json")).unwrap();
        let shards = v["soundness_audit"]["shards"].as_array_mut().unwrap();
        for (i, shard) in shards.iter_mut().enumerate() {
            let linux = &reference["audits"]["linux"][i];
            shard["platform"] = json!("linux");
            shard["tests_sha256"] = linux["tests_sha256"].clone();
            shard["passed"] = linux["passed"].clone();
        }
        assert_eq!(violations(&v), []);
        v["soundness_audit"]["shards"][1] = good()["soundness_audit"]["shards"][1].clone();
        assert_eq!(violations(&v), [Violation::ShardUnderCovered { index: 2 }]);
    }

    #[test]
    fn missing_skipped_and_failed_shards_are_rejected() {
        let mut v = good();
        let shards = v["soundness_audit"]["shards"].as_array_mut().unwrap();
        shards[2]["status"] = json!("skipped");
        shards.remove(1);
        assert_eq!(
            violations(&v),
            [
                Violation::ShardMissing {
                    index: 2,
                    total_shards: NonZeroU32::new(AUDIT_SHARDS).unwrap()
                },
                Violation::ShardNotPassed {
                    index: 3,
                    status: ShardStatus::Skipped,
                    failed: 0
                },
            ]
        );

        let mut v = good();
        let shards = &mut v["soundness_audit"]["shards"];
        shards[0]["failed"] = json!(2);
        shards[0]["status"] = json!("failed");
        shards[1]["passed"] = json!(0);
        shards[2]["status"] = json!("cancelled");
        assert_eq!(
            violations(&v),
            [
                Violation::ShardNotPassed {
                    index: 1,
                    status: ShardStatus::Failed,
                    failed: 2
                },
                Violation::ShardUnderCovered { index: 2 },
                Violation::ShardNotPassed {
                    index: 3,
                    status: ShardStatus::Cancelled,
                    failed: 0
                },
            ]
        );
    }

    #[test]
    fn duplicate_out_of_range_and_contradictory_shards_do_not_parse() {
        let shard = |index: u32| json!({"platform":"macos","commit_sha":COMMIT,"tests_sha256":"a".repeat(64),"engines":["interp","jit","rustc"],"index": index, "passed": 1, "failed": 0, "status": "passed"});
        let cases = [
            (
                json!([shard(1), shard(1), shard(2)]),
                "shard 1 is listed twice",
            ),
            (
                json!([shard(0), shard(1), shard(2)]),
                "shard 0 is outside 1..=18",
            ),
            (
                json!([shard(1), shard(2), shard(19)]),
                "shard 19 is outside 1..=18",
            ),
            (
                json!([{"platform":"macos","commit_sha":COMMIT,"tests_sha256":"a".repeat(64),"engines":["interp","jit","rustc"],"index": 1, "passed": 1, "failed": 3, "status": "passed"}]),
                "marked passed with 3 failed",
            ),
            (
                json!([{"platform":"macos","commit_sha":COMMIT,"tests_sha256":"a".repeat(64),"engines":["interp","jit","rustc"],"index": 1, "passed": 1, "failed": 0, "status": "flaky"}]),
                "unknown variant `flaky`",
            ),
        ];
        for (shards, want) in cases {
            let mut v = good();
            set(&mut v, "/soundness_audit/shards", shards);
            let err = parse(&v).unwrap_err();
            assert!(err.contains(want), "{err}");
        }
        let mut v = good();
        set(
            &mut v,
            "/soundness_audit",
            json!({"total_shards": 0, "shards": []}),
        );
        let err = parse(&v).unwrap_err();
        assert!(err.contains("not total_shards 0"), "{err}");
        v["soundness_audit"] = json!({"total_shards":1, "shards":[shard(1)]});
        assert!(parse(&v).unwrap_err().contains("needs 18 shards, not 1"));
    }

    #[test]
    fn cancelled_skipped_stale_and_missing_workflows_are_rejected() {
        let mut v = good();
        set(&mut v, "/workflows/0/conclusion", json!("cancelled"));
        set(&mut v, "/workflows/1/head_sha", json!(OTHER));
        set(&mut v, "/workflows/2/conclusion", json!("skipped"));
        assert_eq!(
            violations(&v),
            [
                Violation::WorkflowNotSuccessful {
                    name: label("CI"),
                    run_id: NonZeroU64::new(11).unwrap(),
                    attempt: NonZeroU32::new(1).unwrap(),
                    conclusion: Conclusion::Cancelled
                },
                Violation::WorkflowNotSuccessful {
                    name: label("FuzzTLA stock matrix"),
                    run_id: NonZeroU64::new(13).unwrap(),
                    attempt: NonZeroU32::new(1).unwrap(),
                    conclusion: Conclusion::Skipped
                },
                Violation::WorkflowStale {
                    name: label("Soundness audit"),
                    run_id: NonZeroU64::new(12).unwrap(),
                    head_sha: OTHER.parse().unwrap(),
                    expected: COMMIT.parse().unwrap()
                },
            ]
        );

        let mut v = good();
        v["workflows"].as_array_mut().unwrap().remove(1);
        assert_eq!(
            violations(&v),
            [Violation::WorkflowMissing {
                name: label("Soundness audit")
            }]
        );

        // a stricter policy requires more, and a failed extra run still counts against it
        let mut v = good();
        v["workflows"].as_array_mut().unwrap().push(json!(
            {"name": "Release", "run_id": 14, "attempt": 1, "head_sha": COMMIT, "conclusion": "failure"}
        ));
        let record = parse(&v).unwrap();
        let mut policy = Policy::release();
        policy.require_workflow(label("FuzzTLA nightly"));
        let found = verify(&record, &expected(), &policy, None).unwrap();
        assert_eq!(
            found.violations(),
            [
                Violation::WorkflowMissing {
                    name: label("FuzzTLA nightly")
                },
                Violation::WorkflowNotSuccessful {
                    name: label("Release"),
                    run_id: NonZeroU64::new(14).unwrap(),
                    attempt: NonZeroU32::new(1).unwrap(),
                    conclusion: Conclusion::Failure
                },
            ]
        );
    }

    #[test]
    fn unfinished_or_duplicate_workflow_runs_do_not_parse() {
        let mut v = good();
        set(&mut v, "/workflows/0/conclusion", Value::Null);
        assert!(parse(&v).is_err());
        let mut v = good();
        set(&mut v, "/workflows/0/run_id", json!(0));
        assert!(parse(&v).is_err());
        let mut v = good();
        set(&mut v, "/workflows/1/name", json!("CI"));
        let err = parse(&v).unwrap_err();
        assert!(err.contains("\"CI\" is listed twice"), "{err}");
        let mut v = good();
        set(&mut v, "/workflows/1/run_id", json!(11));
        assert!(
            parse(&v)
                .unwrap_err()
                .contains("workflow run 11 is listed twice")
        );
    }

    #[test]
    fn positional_arrays_cannot_replace_named_evidence() {
        for (pointer, array) in [
            ("/summaries/tlc_suite", json!([300, 0, 0, 0, 0])),
            ("/workflows/0", json!(["CI", 11, 1, COMMIT, "success"])),
            ("/hardware_checks/metal_macos", json!([COMMIT, true])),
            ("/soundness_audit/shards/0", json!([1, 40, 0, "passed"])),
        ] {
            let mut v = good();
            set(&mut v, pointer, array);
            let err = parse(&v).unwrap_err();
            assert!(err.contains("JSON object"), "{pointer}: {err}");
        }
    }

    #[test]
    fn incomplete_or_contradictory_summaries_fail() {
        for (path, bad) in [
            (
                "/hardware_checks/cargo_less_smoke/archive_sha256",
                json!("a".repeat(64)),
            ),
            ("/hardware_checks/perf_rss/previous", json!(OTHER)),
            ("/hardware_checks/nvrtc/run/job_id", json!("job-direct_ptx")),
            ("/soundness_audit/shards/0/platform", json!("linux")),
            ("/summaries/candidate", json!(OTHER)),
            ("/summaries/tlc_suite/revision", json!(OTHER)),
            ("/summaries/corpus/examples", json!(OTHER)),
            ("/summaries/corpus/previous", json!(OTHER)),
            ("/summaries/corpus/jit/rows", json!({})),
            ("/summaries/corpus/cpu/requested/cpu", json!(false)),
            (
                "/summaries/corpus/cpu_jit/requested/cpu_backend",
                json!("auto"),
            ),
            ("/summaries/fuzz_diff/0/specs", json!(1)),
            (
                "/summaries/fuzz_diff/0/per_check/jit/actual_backend",
                json!({"rustc":100}),
            ),
            (
                "/summaries/fuzz_diff/0/per_check/cold_auto/cache",
                json!({"reused":100}),
            ),
            ("/summaries/fuzztla/shards/0/seed", json!(2)),
            ("/summaries/fuzztla/total_fault", json!(1)),
            ("/summaries/cross_product/tests", json!(["packed_on_jit"])),
            ("/summaries/cross_product/commit_sha", json!(OTHER)),
            ("/summaries/fuzz_diff/0/commit_sha", json!(OTHER)),
            ("/summaries/tlc_suite/commit_sha", json!(OTHER)),
            ("/summaries/matrix_run_id", json!(11)),
            ("/soundness_audit/shards/0/commit_sha", json!(OTHER)),
            (
                "/soundness_audit/shards/0/tests_sha256",
                json!("f".repeat(64)),
            ),
            ("/soundness_audit/shards/0/passed", json!(1)),
        ] {
            let mut v = good();
            set(&mut v, path, bad);
            assert!(!violations(&v).is_empty(), "{path}");
        }
        for key in ["jit", "interp", "cold_auto", "bfs"] {
            let mut v = good();
            v["summaries"]["fuzz_diff"][0]["per_check"]
                .as_object_mut()
                .unwrap()
                .remove(key)
                .unwrap();
            assert!(!violations(&v).is_empty(), "{key}");
        }
        let mut v = good();
        v["summaries"]["fuzz_diff"]
            .as_array_mut()
            .unwrap()
            .retain(|c| c["template"] != "temporal");
        assert!(!violations(&v).is_empty());
        let mut v = good();
        v["summaries"]["fuzz_diff"][0]["comparisons"]
            .as_object_mut()
            .unwrap()
            .remove("mismatched");
        assert!(parse(&v).is_err());
    }

    #[test]
    fn stock_totals_cannot_hide_an_inconsistent_shard() {
        let mut v = good();
        let stock = &mut v["summaries"]["fuzztla"];
        stock["shards"][0]["timeout"] = json!(1);
        stock["total_timeout"] = json!(1);
        assert!(matches!(
            violations(&v).as_slice(),
            [Violation::InvalidSummary { .. }]
        ));
    }

    const PAXOS: &str = "specifications/transaction_commit/PaxosCommit.cfg";

    /// The checked-in TLC-suite baseline
    fn tlc_baseline() -> crate::verify::tlc_suite::BaselineFile {
        crate::verify::tlc_suite::parse_baseline(include_str!(
            "../../../results/tlc-suite/baseline.tsv"
        ))
        .unwrap()
    }

    /// The run of `config` on corpus model `cfg` by the `side` release
    fn corpus_run<'v>(v: &'v mut Value, config: &str, cfg: &str, side: &str) -> &'v mut Value {
        &mut v["summaries"]["corpus"][config]["rows"][cfg][side]
    }

    /// Exactly one invalid summary
    fn one_invalid(v: &Value) -> bool {
        matches!(violations(v).as_slice(), [Violation::InvalidSummary { .. }])
    }

    /// A corpus model the Examples oracle records no TLC success for
    fn unjudged_model() -> &'static str {
        summaries::oracles()
            .unwrap()
            .into_iter()
            .find_map(|(cfg, row)| row.success().is_none().then_some(cfg))
            .unwrap()
    }

    #[test]
    fn baseline_matches_cannot_be_replaced_by_other_matches() {
        use crate::verify::tlc_suite::Recorded;
        let mut v = good();
        let baseline = tlc_baseline();
        let models = v["summaries"]["tlc_suite"]["models"]
            .as_object_mut()
            .unwrap();
        let matched = fixture::tlc_suite_result(&Recorded::Match);
        let mut lost = None;
        for (name, b) in &baseline.models {
            match b.class {
                Recorded::Match if lost.is_none() => lost = Some(name),
                Recorded::TlcBug(_) | Recorded::Match => {}
                // every refusal, timeout and mismatch now matching TLC is an improvement
                _ => models[name.as_str()] = matched.clone(),
            }
        }
        models[lost.unwrap().as_str()] = json!({"class":"timeout","tlc":null,"warpspec":null});
        assert!(one_invalid(&v));
        for (field, bad) in [
            ("generated", json!(6)),
            ("prints_sha256", json!("c".repeat(64))),
            ("failure_sha256", json!("c".repeat(64))),
            ("verdict", json!("deadlock")),
        ] {
            let mut v = good();
            let answer = &mut corpus_run(&mut v, "default", PAXOS, "candidate")["answer"];
            if field == "generated" {
                answer["totals"]["counts"][field] = bad;
            } else {
                answer[field] = bad;
            }
            assert!(!violations(&v).is_empty(), "{field}");
        }
    }

    #[test]
    fn the_tlc_suite_fails_every_known_wrong_tlc_answer() {
        use crate::verify::tlc_suite::{Class, ModelResult, Recorded};
        let baseline = tlc_baseline();
        let mut bugs = 0;
        for (name, b) in &baseline.models {
            let Recorded::TlcBug(c) = &b.class else {
                continue;
            };
            bugs += 1;
            let wrong = c.known_wrong_tlc().clone();
            let sound = c.expected_sound().clone();
            let other = crate::verify::tlc_suite::SuiteAnswer::parse("exit=75").unwrap();
            let stopped =
                crate::verify::tlc_suite::SuiteAnswer::parse("exit=1 stop=generation").unwrap();
            for (class, ws, ok) in [
                // copying TLC is a match by comparison, and still fails
                (Class::Match, Some(wrong.clone()), false),
                (Class::Mismatch, Some(sound), true),
                (Class::Mismatch, Some(other), false),
                (Class::ExpectedUnsupported, Some(stopped), false),
                (Class::Timeout, None, false),
            ] {
                let mut v = good();
                v["summaries"]["tlc_suite"]["models"][name.as_str()] =
                    json!(ModelResult::new(class, Some(wrong.clone()), ws.clone()).unwrap());
                assert_eq!(violations(&v).is_empty(), ok, "{name}: {class:?} {ws:?}");
            }
        }
        assert_eq!(bugs, 10);
    }

    #[test]
    fn a_tlc_suite_result_its_answers_contradict_is_no_record() {
        use crate::verify::tlc_suite::Recorded;
        let baseline = tlc_baseline();
        let named = |want: &Recorded| {
            baseline
                .models
                .iter()
                .find(|(_, b)| &b.class == want)
                .map(|(n, _)| n.clone())
                .unwrap()
        };
        let (matched, refused) = (
            named(&Recorded::Match),
            named(&Recorded::ExpectedUnsupported),
        );
        let tlc = json!({"exit": 0, "distinct": 10, "generated": 20, "depth": 5});
        for (model, class, ws) in [
            (&matched, "match", json!({"exit": 12})),
            (
                &matched,
                "match",
                json!({"exit": 0, "distinct": 9, "generated": 20, "depth": 5}),
            ),
            (
                &matched,
                "match",
                json!({"exit": 1, "stop": "runner:fault"}),
            ),
            (
                &refused,
                "expected_unsupported",
                json!({"exit": 1, "stop": "runner:fault"}),
            ),
            (
                &refused,
                "expected_unsupported",
                json!({"exit": 12, "stop": "generation"}),
            ),
            (
                &refused,
                "expected_unsupported",
                json!({"exit": 1, "stop": "build"}),
            ),
        ] {
            let mut v = good();
            v["summaries"]["tlc_suite"]["models"][model.as_str()] =
                json!({"class": class, "tlc": tlc, "warpspec": ws});
            // the record cannot even be read, so no contradictory entry counts as verified
            assert!(parse(&v).is_err(), "{model}: {class} {ws}");
        }
        // the same entries with answers that fit their classes are read and pass
        for (model, class, ws) in [
            (&matched, "match", tlc.clone()),
            (
                &refused,
                "expected_unsupported",
                json!({"exit": 1, "stop": "generation"}),
            ),
        ] {
            let mut v = good();
            v["summaries"]["tlc_suite"]["models"][model.as_str()] =
                json!({"class": class, "tlc": tlc, "warpspec": ws});
            assert_eq!(violations(&v), [], "{model}: {class} {ws}");
        }
    }

    #[test]
    fn only_verified_tlc_suite_answers_count_as_compared() {
        use crate::verify::tlc_suite::Recorded;
        let baseline = tlc_baseline();
        // TLC's matches and the documented bugs' sound answers; never a recorded mismatch
        // repeated, a refusal or a timeout
        let verified = baseline
            .models
            .values()
            .filter(|b| matches!(b.class, Recorded::Match | Recorded::TlcBug(_)))
            .count() as u64;
        let record = parse(&good()).unwrap();
        let check = |min: u64| {
            let mut policy = Policy::release();
            policy.raise_min_compared(ComparisonSuite::TlcSuite, NonZeroU64::new(min).unwrap());
            verify(&record, &expected(), &policy, None)
                .unwrap()
                .violations()
                .to_vec()
        };
        assert_eq!(check(verified), []);
        assert_eq!(
            check(verified + 1),
            [Violation::ComparisonTooFew {
                suite: ComparisonSuite::TlcSuite,
                compared: verified,
                min_compared: verified + 1,
            }]
        );
    }

    #[test]
    fn a_corrected_answer_needs_tlcs_counts() {
        let mut v = good();
        let depth = |v: &mut Value, side, n: u64| {
            corpus_run(v, "jit", PAXOS, side)["answer"]["totals"]["counts"]["depth"] = json!(n);
        };
        // the previous release's wrong answer corrected
        depth(&mut v, "baseline", 29);
        assert_eq!(violations(&v), []);
        // the wrong answer kept is a regression even though it is unchanged
        depth(&mut v, "candidate", 29);
        assert!(one_invalid(&v));
        *corpus_run(&mut v, "jit", PAXOS, "candidate") = json!("timeout");
        assert!(one_invalid(&v));
        let mut v = good();
        *corpus_run(&mut v, "jit", PAXOS, "candidate") =
            json!({"stopped":{"stop":"generation","exit_code":1,"backend":"jit"}});
        assert!(one_invalid(&v));
    }

    #[test]
    fn new_answers_must_match_the_known_tlc_success() {
        for baseline in [
            json!("timeout"),
            json!({"stopped":{"stop":"generation","exit_code":1,"backend":null}}),
        ] {
            let mut v = good();
            *corpus_run(&mut v, "default", PAXOS, "baseline") = baseline.clone();
            assert_eq!(violations(&v), []);
            corpus_run(&mut v, "default", PAXOS, "candidate")["answer"]["totals"]["counts"]["generated"] =
                json!(1);
            assert!(one_invalid(&v));
            *corpus_run(&mut v, "default", PAXOS, "candidate") = json!("timeout");
            assert_eq!(violations(&v), []);
        }
    }

    #[test]
    fn a_stop_where_the_previous_release_reached_a_limit_fails_the_record() {
        for (limit, name) in [("timeout", "time"), ("memory", "memory")] {
            let mut v = good();
            *corpus_run(&mut v, "jit", PAXOS, "baseline") = json!(limit);
            assert_eq!(violations(&v), []);
            *corpus_run(&mut v, "jit", PAXOS, "candidate") =
                json!({"stopped":{"stop":"generation","exit_code":1,"backend":"jit"}});
            let found = violations(&v);
            let [Violation::InvalidSummary { detail }] = found.as_slice() else {
                panic!("one violation, not {found:?}")
            };
            assert_eq!(
                *detail,
                format!(
                    "jit corpus run of {PAXOS}: the candidate stopped (generation) where the \
                     baseline reached the {name} limit, and no accepted stop covers it"
                )
            );
        }
    }

    #[test]
    fn repeatable_answers_with_variable_tlc_counts_are_unjudged() {
        use summaries::{CorpusConfig, OracleResult, Pair, judge_pair};
        let rows = summaries::oracles().unwrap();
        let mut v = good();
        for (cfg, distinct, generated, depth) in [
            (
                "specifications/SpanningTree/SpanTreeRandom.cfg",
                66078,
                1065839,
                6,
            ),
            ("specifications/ewd998/EWD998ChanTrace.cfg", 659, 11169, 655),
        ] {
            assert!(matches!(rows[cfg], OracleResult::VariableSuccess));
            for side in ["baseline", "candidate"] {
                corpus_run(&mut v, "jit", cfg, side)["answer"]["totals"]["counts"] =
                    json!({"distinct":distinct, "generated":generated, "depth":depth});
            }
            let pair: Pair =
                serde_json::from_value(v["summaries"]["corpus"]["jit"]["rows"][cfg].clone())
                    .unwrap();
            assert_eq!(
                judge_pair(cfg, CorpusConfig::Jit, &pair, rows[cfg].success()),
                Ok(summaries::PairResult::NoEvidence)
            );
        }
        assert_eq!(violations(&v), []);
    }

    #[test]
    fn unjudged_corpus_answers_may_only_repeat_and_never_count() {
        let cfg = unjudged_model();
        let mut v = good();
        corpus_run(&mut v, "cpu", cfg, "candidate")["answer"]["totals"]["counts"]["distinct"] =
            json!(4);
        assert!(one_invalid(&v));
        // with every oracle model stopped, the unjudged answers alone are too few
        let mut v = good();
        let rows = v["summaries"]["corpus"]["cpu"]["rows"]
            .as_object_mut()
            .unwrap();
        let oracle = summaries::oracles().unwrap();
        for (name, pair) in rows.iter_mut() {
            if oracle[name.as_str()].success().is_some() {
                pair["baseline"] = json!("timeout");
                pair["candidate"] = json!("timeout");
            }
        }
        let found = violations(&v);
        assert!(
            matches!(found.as_slice(), [Violation::InvalidSummary { detail }] if detail.contains("cpu verified only 0")),
            "{found:?}"
        );
    }

    #[test]
    fn a_different_valid_witness_with_the_same_prints_passes() {
        let cfg = unjudged_model();
        let violation = |sha: &str, check: &str| {
            json!({"answer":{
                "verdict":"violation","exit_code":12,"backend":"jit","origin":"check",
                "totals":{"counts":{"distinct":3,"generated":5,"depth":2}},
                "failure_sha256":"a".repeat(64),
                "witness":{"trace":{"sha256":sha.repeat(64),"check":check}},
                "prints_sha256":"b".repeat(64),
            }})
        };
        let run = |baseline: Value, candidate: Value| {
            let mut v = good();
            *corpus_run(&mut v, "cpu_jit", cfg, "baseline") = baseline;
            *corpus_run(&mut v, "cpu_jit", cfg, "candidate") = candidate;
            v
        };
        let confirmed = violation("c", "confirmed");
        assert_eq!(violations(&run(confirmed.clone(), confirmed.clone())), []);
        assert_eq!(
            violations(&run(confirmed.clone(), violation("d", "confirmed"))),
            []
        );
        // the same trace needs no replay to be the same witness
        assert_eq!(
            violations(&run(
                violation("c", "unavailable"),
                violation("c", "unavailable")
            )),
            []
        );
        for bad in [
            violation("d", "unavailable"),
            violation("d", "refuted"),
            violation("c", "refuted"),
        ] {
            assert!(one_invalid(&run(confirmed.clone(), bad.clone())), "{bad}");
        }
        let mut prints = violation("d", "confirmed");
        prints["answer"]["prints_sha256"] = json!("e".repeat(64));
        assert!(one_invalid(&run(confirmed.clone(), prints)));
        let mut failure = violation("d", "confirmed");
        failure["answer"]["failure_sha256"] = json!("e".repeat(64));
        assert!(one_invalid(&run(confirmed.clone(), failure.clone())));
        // a counterexample TLC refuted may give way to one it confirms, and only that changes
        let refuted = violation("c", "refuted");
        let stop = json!({"stopped":{"stop":"capacity","backend":null,"exit_code":1}});
        let pair = serde_json::from_value(json!({"baseline":refuted,"candidate":stop})).unwrap();
        assert_eq!(
            summaries::judge_pair(cfg, summaries::CorpusConfig::CpuJit, &pair, None),
            Ok(summaries::PairResult::NoEvidence)
        );
        assert!(one_invalid(&run(confirmed.clone(), stop)));
        assert!(one_invalid(&run(refuted.clone(), json!("timeout"))));
        for fixed in [violation("c", "confirmed"), violation("d", "confirmed")] {
            assert_eq!(
                violations(&run(refuted.clone(), fixed.clone())),
                [],
                "{fixed}"
            );
        }
        assert!(one_invalid(&run(refuted.clone(), failure)));
        assert!(one_invalid(&run(
            refuted.clone(),
            violation("d", "unavailable")
        )));
        assert!(one_invalid(&run(refuted, violation("d", "refuted"))));
    }

    #[test]
    fn only_old_baselines_can_record_legacy_gpu_and_stop_reports() {
        use summaries::{CorpusConfig, Pair, PairResult, judge_pair};
        let judge = |baseline: &Value, candidate: &Value| {
            let pair: Pair =
                serde_json::from_value(json!({"baseline":baseline,"candidate":candidate})).unwrap();
            judge_pair(unjudged_model(), CorpusConfig::Jit, &pair, None)
        };
        let violation = |backend| {
            json!({"answer":{
                "verdict":"violation","exit_code":12,"backend":backend,"origin":"check",
                "totals":"unreported","failure_sha256":"a".repeat(64),
                "witness":"none","prints_sha256":"b".repeat(64),
            }})
        };
        let legacy_violation = violation("cuda");
        let candidate_violation = violation("jit");
        let legacy_stop =
            json!({"stopped":{"stop":"encoding_overflow","backend":"cuda","exit_code":1}});
        let candidate_stop =
            json!({"stopped":{"stop":"encoding_overflow","backend":"jit","exit_code":1}});
        for (key, mut baseline, candidate, engine) in [
            (
                "answer",
                legacy_violation.clone(),
                &candidate_violation,
                Some("jit"),
            ),
            ("stopped", legacy_stop.clone(), &candidate_stop, Some("jit")),
            (
                "stopped",
                json!({"stopped":{"stop":"usage","exit_code":1}}),
                &candidate_stop,
                None,
            ),
            (
                "stopped",
                json!({"stopped":{"stop":"runner","exit_code":1}}),
                &candidate_stop,
                None,
            ),
        ] {
            baseline[key]["legacy"] = json!({"version":"0.4.0","cpu_backend":engine});
            assert_eq!(judge(&baseline, candidate), Ok(PairResult::NoEvidence));
            assert!(judge(candidate, &baseline).is_err());
            baseline[key]["legacy"]["version"] = json!("0.5.0");
            assert!(judge(&baseline, candidate).is_err());
            assert!(judge(candidate, &baseline).is_err());
        }
        // a current candidate answering or stopping on a GPU is never valid JIT evidence
        let mut old_base = legacy_violation.clone();
        old_base["answer"]["legacy"] = json!({"version":"0.4.0","cpu_backend":"jit"});
        assert!(judge(&old_base, &legacy_violation).is_err());
        let mut old_stop = legacy_stop.clone();
        old_stop["stopped"]["legacy"] = json!({"version":"0.4.0","cpu_backend":"jit"});
        assert!(judge(&old_stop, &legacy_stop).is_err());
        for (kind, exit) in [
            ("usage", 2),
            ("runner", 2),
            ("runner:fault", 1),
            ("build", 1),
            ("spec", 1),
            ("config", 1),
        ] {
            let invalid =
                json!({"stopped":{"legacy":{"version":"0.4.0"},"stop":kind,"exit_code":exit}});
            assert!(judge(&invalid, &candidate_stop).is_err(), "{kind}");
        }
    }

    #[test]
    fn a_narrow_stop_may_replace_a_wrong_answer_but_never_counts() {
        use summaries::{CorpusConfig, Limit, Pair, PairResult, Totals, judge_pair};
        let mut v = good();
        let right = corpus_run(&mut v, "jit", PAXOS, "baseline").clone();
        let tlc: Totals = serde_json::from_value(right["answer"]["totals"].clone()).unwrap();
        let judge = |baseline: &Value, candidate: &Value| {
            let pair: Pair =
                serde_json::from_value(json!({"baseline": baseline, "candidate": candidate}))
                    .unwrap();
            judge_pair(PAXOS, CorpusConfig::Jit, &pair, Some(&tlc))
        };
        let mut wrong = right.clone();
        wrong["answer"]["totals"]["counts"]["depth"] = json!(29);
        let stop = json!({"stopped":{"stop":"generation","exit_code":1,"backend":"jit"}});
        for baseline in [&wrong, &stop, &json!("timeout")] {
            for (kind, exit) in [
                ("build", 1),
                ("usage", 1),
                ("runner", 1),
                ("runner:fault", 1),
                ("spec", 150),
                ("config", 151),
                ("generation", 150),
            ] {
                let candidate = json!({"stopped":{"backend":null,"stop":kind,"exit_code":exit}});
                assert!(judge(baseline, &candidate).is_err(), "{kind}");
            }
            for kind in [
                "generation",
                "capacity",
                "encoding_overflow",
                "recount_limit",
                "init_encoding",
                "runner:unsupported",
                "runner:unsettled",
            ] {
                let candidate = json!({"stopped":{"backend":null,"stop":kind,"exit_code":1}});
                let expected = if baseline == &json!("timeout") {
                    // nobody knows what the baseline would have answered
                    PairResult::StoppedAtLimit {
                        limit: Limit::Time,
                        stop: serde_json::from_value(json!(kind)).unwrap(),
                    }
                } else {
                    PairResult::NoEvidence
                };
                assert_eq!(judge(baseline, &candidate), Ok(expected), "{kind}");
            }
        }
        assert_eq!(judge(&wrong, &right), Ok(PairResult::Verified));
        assert!(judge(&wrong, &wrong).is_err());
        assert!(judge(&wrong, &json!("timeout")).is_err());
        // TLC's answer, once given, may not give way to a stop
        assert!(judge(&right, &stop).is_err());
        *corpus_run(&mut v, "jit", PAXOS, "baseline") = wrong;
        *corpus_run(&mut v, "jit", PAXOS, "candidate") = stop;
        assert_eq!(violations(&v), []);
    }

    #[test]
    fn only_startup_errors_without_totals_can_omit_the_backend() {
        use summaries::{CorpusConfig, Outcome};
        let mut v = good();
        let mut run = corpus_run(&mut v, "jit", PAXOS, "candidate").clone();
        run["answer"]["verdict"] = json!("error");
        run["answer"]["exit_code"] = json!(75);
        run["answer"]["backend"] = Value::Null;
        for origin in ["startup", "check", "init_fault"] {
            run["answer"]["origin"] = json!(origin);
            let with_counts: Outcome = serde_json::from_value(run.clone()).unwrap();
            let mut without = run.clone();
            without["answer"]["totals"] = json!("unreported");
            let without: Outcome = serde_json::from_value(without).unwrap();
            for config in CorpusConfig::ALL {
                assert!(
                    with_counts
                        .inconsistency(config, summaries::Side::Candidate)
                        .is_some()
                );
                assert_eq!(
                    without
                        .inconsistency(config, summaries::Side::Candidate)
                        .is_none(),
                    origin == "startup"
                );
            }
        }
    }

    #[test]
    fn different_prints_pass_only_when_tlc_prints_the_candidates() {
        // one model whose success TLC's oracle records and one it has no answer for
        for cfg in [PAXOS, unjudged_model()] {
            let (old, new, other) = ("b".repeat(64), "c".repeat(64), "d".repeat(64));
            let run = |tlc: Option<Value>| {
                let mut v = good();
                corpus_run(&mut v, "jit", cfg, "candidate")["answer"]["prints_sha256"] = json!(new);
                if let Some(tlc) = tlc {
                    *corpus_run(&mut v, "jit", cfg, "tlc_prints") = tlc;
                }
                v
            };
            let printed = |sha: &str| json!({"printed": {"sha256": sha}});
            assert_eq!(violations(&run(Some(printed(&new)))), [], "{cfg}");
            for bad in [
                None,
                Some(json!("unavailable")),
                Some(printed(&old)),
                Some(printed(&other)),
            ] {
                assert!(one_invalid(&run(bad.clone())), "{cfg} {bad:?}");
            }
            // TLC's prints excuse no other difference
            for (field, bad) in [
                ("failure_sha256", json!(other)),
                (
                    "totals",
                    json!({"counts":{"distinct":1,"generated":1,"depth":1}}),
                ),
                (
                    "witness",
                    json!({"trace":{"sha256":other,"check":"confirmed"}}),
                ),
            ] {
                let mut v = run(Some(printed(&new)));
                corpus_run(&mut v, "jit", cfg, "candidate")["answer"][field] = bad;
                assert!(one_invalid(&v), "{cfg} {field}");
            }
            // evidence nothing asked for is no evidence
            let mut v = good();
            *corpus_run(&mut v, "jit", cfg, "tlc_prints") = printed(&old);
            assert!(one_invalid(&v), "{cfg}");
            for malformed in [json!("confirmed"), json!({"printed": {}}), printed("c")] {
                assert!(parse(&run(Some(malformed.clone()))).is_err(), "{malformed}");
            }
        }
    }

    #[test]
    fn only_a_pass_without_states_can_omit_the_backend() {
        const STONES: &str = "specifications/Stones/Stones.cfg";
        let no_states = |v: &mut Value, config: &str, cfg: &str| {
            let answer = &mut corpus_run(v, config, cfg, "candidate")["answer"];
            answer["backend"] = Value::Null;
            answer["origin"] = json!("no_states");
        };
        for config in ["default", "jit", "cpu", "cpu_jit"] {
            let mut v = good();
            no_states(&mut v, config, STONES);
            assert_eq!(violations(&v), [], "{config}");
            // as an ordinary check, even one without states, it must name its engine
            corpus_run(&mut v, config, STONES, "candidate")["answer"]["origin"] = json!("check");
            assert!(one_invalid(&v), "{config}");
            // a model with states cannot claim to have had none to search
            let mut v = good();
            no_states(&mut v, config, PAXOS);
            assert!(one_invalid(&v), "{config}");
            corpus_run(&mut v, config, PAXOS, "candidate")["answer"]["totals"]["counts"] =
                json!({"distinct":0,"generated":0,"depth":0});
            assert!(one_invalid(&v), "{config}");
            for (field, bad) in [
                ("backend", json!("jit")),
                ("totals", json!("unreported")),
                ("verdict", json!("error")),
                (
                    "totals",
                    json!({"counts":{"distinct":0,"generated":1,"depth":0}}),
                ),
                (
                    "witness",
                    json!({"trace":{"sha256":"c".repeat(64),"check":"confirmed"}}),
                ),
            ] {
                let mut v = good();
                no_states(&mut v, config, STONES);
                corpus_run(&mut v, config, STONES, "candidate")["answer"][field] = bad.clone();
                assert!(one_invalid(&v), "{config} {field} {bad}");
            }
        }
    }

    #[test]
    fn every_corpus_config_records_its_requested_and_actual_backend() {
        for (config, backend, ok) in [
            ("default", "metal", true),
            ("default", "rustc", true),
            ("jit", "jit", true),
            ("jit", "metal", false),
            ("jit", "cuda", false),
            ("jit", "interp", false),
            ("cpu", "rustc", true),
            ("cpu", "cuda", false),
            ("cpu_jit", "jit", true),
            ("cpu_jit", "interp", false),
            ("cpu_jit", "metal", false),
            ("cpu_jit", "cuda", false),
        ] {
            let mut v = good();
            corpus_run(&mut v, config, PAXOS, "candidate")["answer"]["backend"] = json!(backend);
            assert_eq!(violations(&v).is_empty(), ok, "{config} on {backend}");
            // the interpreter runs a model the compiler declines for Init's fault, and may stop
            // there under any configuration
            let mut v = good();
            *corpus_run(&mut v, config, PAXOS, "baseline") =
                json!({"stopped":{"stop":"generation","exit_code":1,"backend":backend}});
            assert_eq!(
                violations(&v).is_empty(),
                ok || backend == "interp",
                "{config} stopped on {backend}"
            );
        }
        // pre-0.5 baselines could still run on a GPU under --cpu-backend jit, never under --cpu
        for (backend, cpu_backend) in [("metal", None), ("cuda", Some("jit"))] {
            let legacy = match cpu_backend {
                Some(cpu) => json!({"version": "0.4.0", "cpu_backend": cpu}),
                None => json!({"version": "0.4.0"}),
            };
            let mut v = good();
            let base = corpus_run(&mut v, "jit", PAXOS, "baseline");
            base["answer"]["backend"] = json!(backend);
            base["answer"]["legacy"] = legacy.clone();
            assert!(
                violations(&v).is_empty(),
                "legacy baseline jit on {backend}"
            );
            let mut v = good();
            let base = corpus_run(&mut v, "cpu_jit", PAXOS, "baseline");
            base["answer"]["backend"] = json!(backend);
            base["answer"]["legacy"] = legacy;
            assert!(one_invalid(&v), "legacy baseline cpu_jit on {backend}");
        }
        let mut v = good();
        corpus_run(&mut v, "cpu", PAXOS, "candidate")["answer"]["backend"] = Value::Null;
        assert!(one_invalid(&v));
        // only startup settles a check before any backend runs, and only with an error; under
        // a compiled backend the interpreter answers only with Init's own fault
        let cfg = unjudged_model();
        for (verdict, exit, backend, origin, ok) in [
            ("error", 75, Value::Null, "check", false),
            ("error", 75, json!("interp"), "init_fault", true),
            ("violation", 12, Value::Null, "check", false),
            ("deadlock", 11, Value::Null, "check", false),
            ("error", 75, json!("interp"), "check", false),
            ("violation", 12, json!("interp"), "init_fault", false),
            ("error", 75, json!("jit"), "init_fault", false),
        ] {
            let mut v = good();
            for side in ["baseline", "candidate"] {
                let answer = &mut corpus_run(&mut v, "cpu_jit", cfg, side)["answer"];
                answer["verdict"] = json!(verdict);
                answer["exit_code"] = json!(exit);
                answer["backend"] = backend.clone();
                answer["origin"] = json!(origin);
            }
            assert_eq!(
                violations(&v).is_empty(),
                ok,
                "{verdict} on {backend} from {origin}"
            );
        }
        // an automatic CPU backend may answer anything on the interpreter
        let mut v = good();
        for side in ["baseline", "candidate"] {
            let answer = &mut corpus_run(&mut v, "cpu", cfg, side)["answer"];
            answer["verdict"] = json!("error");
            answer["exit_code"] = json!(75);
            answer["backend"] = json!("interp");
        }
        assert_eq!(violations(&v), []);
        let mut v = good();
        v["summaries"]["corpus"]
            .as_object_mut()
            .unwrap()
            .remove("cpu_jit");
        assert!(parse(&v).is_err());
    }

    #[test]
    fn every_corpus_regression_is_reported() {
        let mut v = good();
        for config in ["default", "jit", "cpu", "cpu_jit"] {
            corpus_run(&mut v, config, PAXOS, "candidate")["answer"]["exit_code"] = json!(12);
        }
        assert_eq!(violations(&v).len(), 4);
    }

    #[test]
    fn a_recorded_mismatch_cannot_hide_a_new_one() {
        use crate::verify::tlc_suite::Recorded;
        let baseline = tlc_baseline();
        assert_eq!(
            baseline
                .models
                .values()
                .filter(|b| matches!(b.class, Recorded::Mismatch(_)))
                .count(),
            13
        );
        assert_eq!(
            baseline.models["AS/AS"].class,
            Recorded::ExpectedUnsupported
        );
        let mut v = good();
        v["summaries"]["tlc_suite"]["models"]["AS/AS"] = json!({
            "class":"mismatch","tlc":{"exit":0,"distinct":1},"warpspec":{"exit":12}
        });
        assert!(one_invalid(&v));
        // a recorded mismatch giving another wrong answer fails too
        let mut v = good();
        v["summaries"]["tlc_suite"]["models"]["AliasSafetyProp"]["warpspec"] =
            json!({"exit":13,"distinct":4,"generated":5,"depth":4});
        assert!(one_invalid(&v));
    }

    #[test]
    fn one_real_comparison_among_refusals_is_not_coverage() {
        use crate::fuzz::diff::coverage::{Tally, Terminal};
        let mut v = good();
        let campaign = &mut v["summaries"]["fuzz_diff"][0];
        let row = &mut campaign["per_check"]["jit"];
        let outcomes: Tally = std::iter::once(Terminal::Matched)
            .chain(std::iter::repeat_n(Terminal::Refused, 99))
            .collect();
        row["outcomes"] = json!(outcomes);
        row["matched_backend"] = json!({"jit":1});
        row["threshold"] = json!({"min_compared":1,"min_coverage_pct":0});
        let mut total = Tally::default();
        for entry in campaign["per_check"].as_object().unwrap().values() {
            total.merge(&serde_json::from_value(entry["outcomes"].clone()).unwrap());
        }
        campaign["comparisons"] = json!(total);
        assert!(matches!(
            violations(&v).as_slice(),
            [Violation::InvalidSummary { .. }]
        ));
    }

    #[test]
    fn higher_bounds_cannot_be_lowered() {
        let record = parse(&good()).unwrap();
        let mut policy = Policy::release();
        for n in [2000, 1] {
            policy.raise_min_compared(ComparisonSuite::Fuzztla, NonZeroU64::new(n).unwrap());
        }
        assert_eq!(
            verify(&record, &expected(), &policy, None)
                .unwrap()
                .violations(),
            [Violation::ComparisonTooFew {
                suite: ComparisonSuite::Fuzztla,
                compared: 1600,
                min_compared: 2000
            }]
        );
    }

    #[test]
    fn hardware_requires_independent_current_bounded_runs() {
        for key in ["direct_ptx", "nvrtc", "metal_macos"] {
            let mut v = good();
            v["hardware_checks"].as_object_mut().unwrap().remove(key);
            assert!(parse(&v).is_err());
            for (path, bad) in [
                ("run/check", json!("perf_rss")),
                ("run/commit_sha", json!(OTHER)),
                ("run/status", json!("failed")),
                ("table_full_error", json!("OTHER")),
                ("elapsed_ms", json!(15000)),
            ] {
                let mut v = good();
                set(&mut v, &format!("/hardware_checks/{key}/{path}"), bad);
                assert!(!violations(&v).is_empty(), "{key}/{path}");
            }
        }
        let mut v = good();
        v["hardware_checks"]["rocm"] = json!({});
        assert!(parse(&v).is_err());
        let text = good()
            .to_string()
            .replace("\"nvrtc\":{", "\"nvrtc\":{},\"nvrtc\":{");
        assert!(ReleaseRecord::parse(&text).is_err());
    }

    #[test]
    fn malformed_json_and_unknown_or_missing_fields_do_not_parse() {
        assert!(ReleaseRecord::parse("{").is_err());
        assert!(ReleaseRecord::parse("").is_err());
        assert!(ReleaseRecord::parse(&format!("{} {{}}", good())).is_err());

        let mut v = good();
        v["signed_off_by"] = json!("someone");
        assert!(
            parse(&v)
                .unwrap_err()
                .contains("unknown field `signed_off_by`")
        );

        for field in [
            "schema_version",
            "version",
            "commit_sha",
            "created_at_utc",
            "tlc_version",
            "archives",
            "workflows",
            "soundness_audit",
            "summaries",
            "hardware_checks",
        ] {
            let mut v = good();
            v.as_object_mut().unwrap().remove(field);
            let err = parse(&v).unwrap_err();
            assert!(
                err.contains(&format!("missing field `{field}`")),
                "{field}: {err}"
            );
        }

        let bad = [
            ("/schema_version", json!(3), "schema 4, not 3"),
            ("/commit_sha", json!(COMMIT.to_uppercase()), "lowercase hex"),
            ("/commit_sha", json!(&COMMIT[..12]), "lowercase hex"),
            ("/version", json!("v0.5.0"), "no leading v"),
            ("/version", json!("0.5"), "MAJOR.MINOR.PATCH"),
            ("/version", json!("0.05.0"), "MAJOR.MINOR.PATCH"),
            (
                "/created_at_utc",
                json!("2026-02-30T00:00:00Z"),
                "YYYY-MM-DD",
            ),
            (
                "/created_at_utc",
                json!("2026-12-12 18:30:00"),
                "YYYY-MM-DD",
            ),
            ("/tlc_version", json!(""), "1 to 200"),
            ("/archives/0/sha256", json!("abc"), "64 lowercase hex"),
            (
                "/archives/0/filename",
                json!("../evil.tar.gz"),
                "plain file name",
            ),
            ("/archives/0/filename", json!(SUMS_FILE), "checksum file"),
            ("/archives/0/size_bytes", json!(-1), "invalid value"),
        ];
        for (pointer, value, want) in bad {
            let mut v = good();
            set(&mut v, pointer, value);
            let err = parse(&v).unwrap_err();
            assert!(err.contains(want), "{pointer}: {err}");
        }

        let mut v = good();
        let first = v["archives"][0].clone();
        v["archives"].as_array_mut().unwrap().push(first);
        assert!(parse(&v).unwrap_err().contains("is listed twice"));
    }

    fn write_assets(dir: &Path, archives: &[(&str, &[u8])]) {
        let mut sums = String::new();
        for (name, bytes) in archives {
            fs::write(dir.join(name), bytes).unwrap();
            let line = format!("{:x}  {name}\n", Sha256::digest(bytes));
            fs::write(dir.join(format!("{name}{SIDECAR_SUFFIX}")), &line).unwrap();
            sums.push_str(&line);
        }
        fs::write(dir.join(SUMS_FILE), sums).unwrap();
    }

    fn generate_into(dir: &Path) -> (ReleaseRecord, PathBuf) {
        let assets = dir.join("assets");
        fs::create_dir(&assets).unwrap();
        write_assets(&assets, &ASSETS);
        let evidence = dir.join("evidence.json");
        fs::write(&evidence, evidence_text()).unwrap();
        let out = dir.join("record.json");
        let report = dir.join("report.json");
        let ok = generate(&GenerateOpts {
            expected: expected(),
            evidence,
            archives_dir: assets.clone(),
            out: out.clone(),
            created_at: Some("2026-12-12T18:30:00Z".parse().unwrap()),
            policy: Policy::release(),
            report: Some(report.clone()),
        })
        .unwrap();
        assert!(ok);
        let report: Value = serde_json::from_str(&fs::read_to_string(report).unwrap()).unwrap();
        assert_eq!(report["accepted"], json!(true));
        (ReleaseRecord::load(&out).unwrap(), assets)
    }

    fn evidence_text() -> String {
        evidence().to_string()
    }

    fn disk_violations(record: &ReleaseRecord, assets: &Path) -> Vec<Violation> {
        verify(record, &expected(), &Policy::release(), Some(assets))
            .unwrap()
            .violations()
            .to_vec()
    }

    #[test]
    fn reports_cannot_replace_release_inputs() {
        let tmp = tempfile::tempdir().unwrap();
        let (_, assets) = generate_into(tmp.path());
        let record = tmp.path().join("record.json");
        let paths = [
            assets.join("../record.json"),
            assets.join(ARCHIVE_A),
            assets.join(SUMS_FILE),
            assets.join(format!("{ARCHIVE_B}{SIDECAR_SUFFIX}")),
        ];
        let check = |path: PathBuf| {
            let before = fs::read(&path).unwrap();
            let err = verify_file(&VerifyOpts {
                record: record.clone(),
                expected: expected(),
                archives_dir: Some(assets.clone()),
                policy: Policy::release(),
                report: Some(path.clone()),
            })
            .unwrap_err();
            assert!(err.to_string().contains("--report"), "{err}");
            assert_eq!(fs::read(&path).unwrap(), before);
        };
        for path in paths {
            check(path);
        }
        #[cfg(unix)]
        {
            let link = tmp.path().join("alias");
            fs::hard_link(&record, &link).unwrap();
            check(link);
            let link = tmp.path().join("linked");
            std::os::unix::fs::symlink(assets.join(ARCHIVE_B), &link).unwrap();
            check(link);
        }
    }

    #[test]
    fn generation_rejects_a_shared_record_and_report_before_writing() {
        let tmp = tempfile::tempdir().unwrap();
        let (_, assets) = generate_into(tmp.path());
        let out = tmp.path().join("new.json");
        let err = generate(&GenerateOpts {
            expected: expected(),
            evidence: tmp.path().join("evidence.json"),
            out: out.clone(),
            report: Some(assets.join("../new.json")),
            archives_dir: assets,
            created_at: None,
            policy: Policy::release(),
        })
        .unwrap_err();
        assert_eq!(err.to_string(), "--report cannot replace --out");
        assert!(!out.exists());
    }

    #[test]
    fn generate_hashes_the_archive_bytes_and_verifies_them() {
        let tmp = tempfile::tempdir().unwrap();
        let (record, assets) = generate_into(tmp.path());
        let a: ArchiveName = ARCHIVE_A.parse().unwrap();
        assert_eq!(
            record.archives.get(&a),
            Some(&ArchiveFacts {
                sha256: Sha256Digest::of(Sha256::digest(b"linux bytes")),
                size_bytes: 11
            })
        );
        assert_eq!(record.created_at_utc.as_str(), "2026-12-12T18:30:00Z");
        assert_eq!(disk_violations(&record, &assets), []);

        let ok = verify_file(&VerifyOpts {
            record: tmp.path().join("record.json"),
            expected: expected(),
            archives_dir: Some(assets),
            policy: Policy::release(),
            report: None,
        })
        .unwrap();
        assert!(ok);
    }

    #[test]
    fn tampered_archive_bytes_are_rejected_even_when_the_checksums_agree_with_the_record() {
        let tmp = tempfile::tempdir().unwrap();
        let (record, assets) = generate_into(tmp.path());
        // same length, different bytes: SHA256SUMS.txt, the .sha256 and the record all hold
        // the old hash
        fs::write(assets.join(ARCHIVE_A), b"LINUX bytes").unwrap();
        let old = Sha256Digest::of(Sha256::digest(b"linux bytes"));
        let new = Sha256Digest::of(Sha256::digest(b"LINUX bytes"));
        let a: ArchiveName = ARCHIVE_A.parse().unwrap();
        assert_eq!(
            disk_violations(&record, &assets),
            [
                Violation::ArchiveHashChanged {
                    filename: a.clone(),
                    recorded: old.clone(),
                    actual: new.clone()
                },
                Violation::ChecksumMismatch {
                    file: format!("{ARCHIVE_A}{SIDECAR_SUFFIX}"),
                    filename: a.clone(),
                    listed: old.clone(),
                    actual: new.clone()
                },
                Violation::ChecksumMismatch {
                    file: SUMS_FILE.into(),
                    filename: a,
                    listed: old,
                    actual: new
                },
            ]
        );
    }

    #[test]
    fn installer_checksums_must_match_the_archive_bytes() {
        let tmp = tempfile::tempdir().unwrap();
        let (record, assets) = generate_into(tmp.path());
        let file = "warpspec-v0.5.0-x86_64-pc-windows-msvc.sha256";
        let forged = "0".repeat(64);
        fs::write(assets.join(file), format!("{forged}  {ARCHIVE_B}\n")).unwrap();
        assert_eq!(
            disk_violations(&record, &assets),
            [Violation::ChecksumMismatch {
                file: file.into(),
                filename: ARCHIVE_B.parse().unwrap(),
                listed: forged.parse().unwrap(),
                actual: Sha256Digest::of(Sha256::digest(b"windows bytes")),
            }]
        );
    }

    #[test]
    fn checksum_files_that_disagree_with_the_bytes_are_rejected() {
        let tmp = tempfile::tempdir().unwrap();
        let (record, assets) = generate_into(tmp.path());
        let b_hash = format!("{:x}", Sha256::digest(b"windows bytes"));
        let rest = fs::read_to_string(assets.join(SUMS_FILE))
            .unwrap()
            .lines()
            .skip(2)
            .collect::<Vec<_>>()
            .join("\n");
        let forged = "f".repeat(64);
        fs::write(
            assets.join(SUMS_FILE),
            format!("{forged}  {ARCHIVE_A}\n{b_hash} *{ARCHIVE_B}\n{b_hash}  {ARCHIVE_B}\n{forged}  extra.tar.gz\nnot a line\n{rest}\n"),
        )
        .unwrap();
        let a: ArchiveName = ARCHIVE_A.parse().unwrap();
        assert_eq!(
            disk_violations(&record, &assets),
            [
                Violation::ChecksumLineMalformed {
                    file: SUMS_FILE.into(),
                    line: 5,
                    text: "not a line".into()
                },
                Violation::ChecksumMismatch {
                    file: SUMS_FILE.into(),
                    filename: a.clone(),
                    listed: forged.parse().unwrap(),
                    actual: Sha256Digest::of(Sha256::digest(b"linux bytes"))
                },
                Violation::ChecksumListedTwice {
                    file: SUMS_FILE.into(),
                    filename: ARCHIVE_B.into()
                },
                Violation::ChecksumUnrecorded {
                    file: SUMS_FILE.into(),
                    filename: "extra.tar.gz".into()
                },
            ]
        );

        fs::write(
            assets.join(SUMS_FILE),
            format!("{b_hash}  {ARCHIVE_B}\n{rest}\n"),
        )
        .unwrap();
        assert_eq!(
            disk_violations(&record, &assets),
            [Violation::ChecksumMissing {
                file: SUMS_FILE.into(),
                filename: a
            }]
        );
    }

    #[test]
    fn missing_resized_and_unrecorded_archives_are_rejected() {
        let tmp = tempfile::tempdir().unwrap();
        let (record, assets) = generate_into(tmp.path());
        fs::remove_file(assets.join(ARCHIVE_B)).unwrap();
        fs::write(assets.join(ARCHIVE_A), b"linux bytes, longer").unwrap();
        fs::write(assets.join("warpspec-v0.5.0-riscv.tar.gz"), b"stray").unwrap();
        let found = disk_violations(&record, &assets);
        let kinds: Vec<&str> = found
            .iter()
            .map(|v| match v {
                Violation::ArchiveSizeChanged { .. } => "size",
                Violation::ArchiveHashChanged { .. } => "hash",
                Violation::ArchiveMissing { .. } => "missing",
                Violation::UnrecordedArchive { .. } => "unrecorded",
                Violation::ChecksumMismatch { .. } => "checksum",
                _ => "other",
            })
            .collect();
        assert_eq!(
            kinds,
            [
                "missing",
                "size",
                "hash",
                "unrecorded",
                "checksum",
                "checksum"
            ],
            "{found:#?}"
        );
        assert!(found.contains(&Violation::UnrecordedArchive {
            filename: "warpspec-v0.5.0-riscv.tar.gz".into()
        }));
    }

    #[test]
    fn verify_file_fails_on_a_rejected_or_malformed_record() {
        let tmp = tempfile::tempdir().unwrap();
        let (_, assets) = generate_into(tmp.path());
        let path = tmp.path().join("record.json");
        let report = tmp.path().join("rejected.json");
        let opts = VerifyOpts {
            record: path.clone(),
            expected: Expected {
                previous: fixture::PREVIOUS.parse().unwrap(),
                commit: OTHER.parse().unwrap(),
                version: "0.5.0".parse().unwrap(),
            },
            archives_dir: Some(assets),
            policy: Policy::release(),
            report: Some(report.clone()),
        };
        assert!(!verify_file(&opts).unwrap());
        let body: Value = serde_json::from_str(&fs::read_to_string(&report).unwrap()).unwrap();
        assert_eq!(body["accepted"], json!(false));
        assert_eq!(body["violations"][0]["kind"], json!("commit_mismatch"));
        // every workflow and hardware check is also stale against the other commit
        assert_eq!(body["violations"].as_array().unwrap().len(), 1 + 3 + 1 + 5);

        fs::write(&path, "{\"schema_version\": 1").unwrap();
        let err = verify_file(&opts).unwrap_err();
        assert!(
            format!("{err:#}").contains("parsing release record"),
            "{err:#}"
        );
    }

    #[test]
    fn evidence_with_record_only_fields_does_not_parse() {
        let mut v = evidence();
        v["commit_sha"] = json!(COMMIT);
        let err = serde_json::from_value::<ReleaseEvidence>(v)
            .unwrap_err()
            .to_string();
        assert!(err.contains("unknown field `commit_sha`"), "{err}");
    }

    #[test]
    fn timestamps_render_the_civil_date() {
        assert_eq!(UtcTimestamp::from_unix(0).as_str(), "1970-01-01T00:00:00Z");
        assert_eq!(
            UtcTimestamp::from_unix(951_782_400).as_str(),
            "2000-02-29T00:00:00Z"
        );
        assert_eq!(
            UtcTimestamp::from_unix(1_797_100_245).as_str(),
            "2026-12-12T18:30:45Z"
        );
        assert!(parse_timestamp(UtcTimestamp::now().as_str()).is_ok());
    }
}
