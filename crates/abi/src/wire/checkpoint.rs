//! Checkpoint records: what a run reports of its saves, and the manifest a resume reads

use super::NonEmpty;
use super::claim::{ArtifactId, Encoding, Request, Search};
use core::fmt;
use core::num::NonZeroU64;
use serde::{Deserialize, Serialize};
use std::{string::String, vec::Vec};

/// Checkpoint information attached to a runner result
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CheckpointReport {
    /// Saved directory
    pub dir: NonEmpty,
    /// Checkpoints written
    #[serde(skip_serializing_if = "Option::is_none")]
    pub saves: Option<u64>,
    /// Time spent saving
    #[serde(skip_serializing_if = "Option::is_none")]
    pub save_s: Option<f64>,
    /// Last saved depth
    pub depth: Option<u64>,
    /// Whether `--recover` takes it, which needs the registers a model wrote with `TLCSet`
    pub resumable: bool,
    /// Storage mode
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    /// Source directory
    pub recovered_from: Option<NonEmpty>,
    /// Depth at restart
    pub recovered_depth: Option<u64>,
    /// Elapsed time including prior runs
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seconds_total: Option<f64>,
}

/// Width of the fingerprints that tell a run's states apart
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "u64", into = "u64")]
pub enum KeyWidth {
    /// One word
    Bits64,
    /// Two words, under `--fp128`
    Bits128,
}

impl KeyWidth {
    /// Words of one key
    pub const fn words(self) -> u64 {
        match self {
            Self::Bits64 => 1,
            Self::Bits128 => 2,
        }
    }
}

impl From<KeyWidth> for u64 {
    fn from(width: KeyWidth) -> Self {
        width.words() * 64
    }
}

impl TryFrom<u64> for KeyWidth {
    type Error = &'static str;
    fn try_from(bits: u64) -> Result<Self, Self::Error> {
        match bits {
            64 => Ok(Self::Bits64),
            128 => Ok(Self::Bits128),
            _ => Err("not a fingerprint width"),
        }
    }
}

/// Byte order of the words in the data files
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ByteOrder {
    Little,
    Big,
}

impl ByteOrder {
    /// This machine's
    pub const NATIVE: Self = if cfg!(target_endian = "little") {
        Self::Little
    } else {
        Self::Big
    };
}

/// Order of the states in a saved frontier, which decides the states that later stand for
/// their SYMMETRY orbits and so the trace
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FrontierOrder {
    /// As a search on one worker discovers them
    OneWorker,
}

/// What a checkpoint must share with the run that resumes it
///
/// [`CheckpointIdentity::of`] is the only constructor besides the strict parse of a manifest.
/// The artifact covers the spec, the cfg and every generator flag, and none of it depends on
/// the backend that compiled the model
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckpointIdentity {
    artifact: ArtifactId,
    model: NonEmpty,
    state_words: NonZeroU64,
    deadlock: bool,
    fingerprint_bits: KeyWidth,
    byte_order: ByteOrder,
    frontier_order: FrontierOrder,
}

/// Why a search has no checkpoint to save or resume
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckpointRefusal {
    /// A recovered search holds no states of the levels before it
    SeenStates,
    /// A recovered search holds no graph of the levels before it
    Temporal,
    /// Another search mode or an unpacked model, whose progress no checkpoint records
    Search,
}

impl fmt::Display for CheckpointRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::SeenStates => {
                "checkpoint recovery does not support specs that inspect seen states"
            }
            Self::Temporal => "temporal PROPERTIES of a checkpointed search",
            Self::Search => "checkpoint recovery requires a compiled breadth-first safety search",
        })
    }
}

impl core::error::Error for CheckpointRefusal {}

/// The first difference that keeps a run from resuming a checkpoint
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdentityMismatch {
    /// The runs tell states apart by fingerprints of different widths
    Keys { saved: KeyWidth, run: KeyWidth },
    /// The data files hold another machine's words
    ByteOrder { saved: ByteOrder, run: ByteOrder },
    /// The states continue in another order
    FrontierOrder,
    /// Another root module, state layout or verified module
    Model,
    /// One run checks deadlock and the other does not
    Deadlock { saved: bool, run: bool },
}

impl fmt::Display for IdentityMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Keys { saved, run } => {
                let how = match saved {
                    KeyWidth::Bits64 => "without",
                    KeyWidth::Bits128 => "with",
                };
                let (saved, run) = (u64::from(saved), u64::from(run));
                write!(
                    f,
                    "the checkpoint keys its visited set on {saved}-bit fingerprints and this run on {run}; resume {how} --fp128"
                )
            }
            Self::ByteOrder { saved, run } => write!(
                f,
                "the checkpoint was saved on a {saved:?}-endian machine and this one is {run:?}-endian"
            ),
            Self::FrontierOrder => f.write_str(
                "the checkpoint orders its frontier as this build does not; start a fresh check",
            ),
            Self::Model => f.write_str(
                "the checkpoint is of a different model: the spec, its cfg or a generator flag such as --int-bits differs from the run that saved it",
            ),
            Self::Deadlock { saved, run } => write!(
                f,
                "the run that saved the checkpoint had deadlock checking {saved}, and this one has it {run}; resume with --no-deadlock exactly when the saving run had it"
            ),
        }
    }
}

impl core::error::Error for IdentityMismatch {}

impl CheckpointIdentity {
    /// The identity of the search `request` asks for, with its states told apart by `keys`
    pub fn of(request: &Request, keys: KeyWidth) -> Result<Self, CheckpointRefusal> {
        if request.seen_states {
            return Err(CheckpointRefusal::SeenStates);
        }
        match request.search {
            Search::Bfs => {}
            Search::Continue | Search::Dfid { .. } | Search::Simulate(_) | Search::Generate(_) => {
                return Err(CheckpointRefusal::Search);
            }
        }
        if request.liveness {
            return Err(CheckpointRefusal::Temporal);
        }
        let artifact = match request.encoding {
            Encoding::Packed { artifact } => artifact,
            Encoding::Scalar => return Err(CheckpointRefusal::Search),
        };
        Ok(Self {
            artifact,
            model: request.model.clone(),
            state_words: request.words,
            deadlock: request.deadlock,
            fingerprint_bits: keys,
            byte_order: ByteOrder::NATIVE,
            frontier_order: FrontierOrder::OneWorker,
        })
    }

    /// Words of each saved state
    pub fn state_words(&self) -> NonZeroU64 {
        self.state_words
    }

    /// Width of each saved key
    pub fn keys(&self) -> KeyWidth {
        self.fingerprint_bits
    }

    /// Whether this run may resume what `saved` identifies
    pub fn resumes(&self, saved: &Self) -> Result<(), IdentityMismatch> {
        if self == saved {
            return Ok(());
        }
        let Self {
            artifact,
            model,
            state_words,
            deadlock,
            fingerprint_bits,
            byte_order,
            frontier_order,
        } = saved;
        // the width before the model, so a run at the other width is told how to resume, and
        // the deadlock check, which differs only between runs of one model, last
        Err(if *fingerprint_bits != self.fingerprint_bits {
            IdentityMismatch::Keys {
                saved: *fingerprint_bits,
                run: self.fingerprint_bits,
            }
        } else if *byte_order != self.byte_order {
            IdentityMismatch::ByteOrder {
                saved: *byte_order,
                run: self.byte_order,
            }
        } else if *frontier_order != self.frontier_order {
            IdentityMismatch::FrontierOrder
        } else if (artifact, model, state_words) != (&self.artifact, &self.model, &self.state_words)
        {
            IdentityMismatch::Model
        } else {
            IdentityMismatch::Deadlock {
                saved: *deadlock,
                run: self.deadlock,
            }
        })
    }
}

/// Counts saved at the end of a complete level
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckpointTotals {
    /// Distinct initial states
    pub init: u64,
    /// Generated states before constraints
    pub generated_all: u64,
    /// Generated states after constraints
    pub generated_in_model: u64,
    /// Visited states
    pub distinct: u64,
    /// Last completed depth
    pub depth: u64,
    /// Largest frontier
    pub widest_level: u64,
}

/// How a checkpoint holds the visited set, whose length the other counts give
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum SavedVisited {
    /// One fingerprint for each distinct state
    Keys { sum: u64 },
    /// The raw buckets of a compact set
    Buckets { buckets: NonZeroU64, sum: u64 },
}

/// A data file whose length no count gives
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SavedWords {
    /// Length in words
    pub words: u64,
    /// Checksum
    pub sum: u64,
}

/// The states of the level a resume expands first
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SavedFrontier {
    /// States, each of the identity's words
    pub states: NonZeroU64,
    /// Checksum
    pub sum: u64,
}

/// The interned values the saved states name by handle
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SavedArena {
    /// Length in bytes
    pub bytes: u64,
    /// Checksum
    pub sum: u64,
}

/// The lines the search printed, for a model that calls TLC's runtime operators
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SavedLines {
    /// Length in bytes, which the file pads to whole words
    pub bytes: u64,
    /// Checksum
    pub sum: u64,
}

/// One committed checkpoint
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckpointManifest {
    /// Number of the save, which names its data directory
    pub seq: u64,
    /// The run that saved it
    pub identity: CheckpointIdentity,
    /// Search counters
    pub totals: CheckpointTotals,
    /// The visited set
    pub visited: SavedVisited,
    /// The lineage log
    pub lineage: SavedWords,
    /// The next level
    pub frontier: SavedFrontier,
    /// What the search printed, for a model that calls TLC's runtime operators
    #[serde(deserialize_with = "written")]
    pub lines: Option<SavedLines>,
    /// Whole milliseconds searched, earlier runs included
    pub milliseconds: u64,
    /// The arena, for a model whose states hold handles
    #[serde(deserialize_with = "written")]
    pub intern: Option<SavedArena>,
}

/// An optional field that must still be written, as null where it is absent
fn written<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> Result<Option<T>, D::Error> {
    Option::deserialize(d)
}

const FORMAT: &str = "warpspec-checkpoint";

/// What every version of the file starts with, whatever else it holds
#[derive(Deserialize)]
struct Header {
    format: String,
    version: u64,
}

/// The manifest file
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ManifestFile<M> {
    format: String,
    version: u64,
    /// Over the compact JSON of `checkpoint`
    checksum: u64,
    checkpoint: M,
}

/// Why a file is no manifest this build reads
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ManifestError {
    /// Not JSON, or JSON cut short
    Truncated(String),
    /// Some other JSON
    Foreign,
    /// Another version of the format
    Version(u64),
    /// A field this version does not have, or one missing or of another type
    Malformed(String),
    /// Changed after it was saved
    Checksum,
}

impl fmt::Display for ManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        const FILE: &str = CheckpointManifest::FILE;
        match self {
            Self::Truncated(why) => write!(f, "{FILE} is corrupt or truncated ({why})"),
            Self::Foreign => write!(f, "{FILE} is not a warpspec checkpoint"),
            Self::Version(saved) if *saved < CheckpointManifest::VERSION => write!(
                f,
                "an older WarpSpec release saved this checkpoint (format version {saved}, this \
                 release reads {}); finish the run with that release, or start the check again",
                CheckpointManifest::VERSION
            ),
            Self::Version(saved) => write!(
                f,
                "a newer WarpSpec release saved this checkpoint (format version {saved}, this \
                 release reads {}); resume it with that release, or start the check again",
                CheckpointManifest::VERSION
            ),
            Self::Malformed(why) => write!(f, "{FILE} is corrupt: {why}"),
            Self::Checksum => write!(
                f,
                "{FILE} is corrupt: its contents do not match its checksum"
            ),
        }
    }
}

impl core::error::Error for ManifestError {}

impl CheckpointManifest {
    /// Name of the file in a checkpoint directory
    pub const FILE: &str = "manifest.json";
    /// Version of the manifest and of the data files it describes
    pub const VERSION: u64 = 3;

    fn checksum(&self) -> serde_json::Result<u64> {
        let body = serde_json::to_vec(self)?;
        Ok(crate::ConstHasher::new().write_bytes(&body).finish())
    }

    /// The text of the manifest file
    pub fn encode(&self) -> serde_json::Result<Vec<u8>> {
        serde_json::to_vec_pretty(&ManifestFile {
            format: FORMAT.into(),
            version: Self::VERSION,
            checksum: self.checksum()?,
            checkpoint: self,
        })
    }

    /// Reads the text of a manifest file
    pub fn decode(text: &[u8]) -> Result<Self, ManifestError> {
        use std::string::ToString;
        let json: serde_json::Value =
            serde_json::from_slice(text).map_err(|e| ManifestError::Truncated(e.to_string()))?;
        let header = Header::deserialize(&json).map_err(|_| ManifestError::Foreign)?;
        if header.format != FORMAT {
            return Err(ManifestError::Foreign);
        }
        if header.version != Self::VERSION {
            return Err(ManifestError::Version(header.version));
        }
        let malformed = |e: serde_json::Error| ManifestError::Malformed(e.to_string());
        // from the text, whose repeated fields a parsed value has already merged
        let file: ManifestFile<Self> = serde_json::from_slice(text).map_err(malformed)?;
        if file.checkpoint.checksum().map_err(malformed)? != file.checksum {
            return Err(ManifestError::Checksum);
        }
        Ok(file.checkpoint)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::claim::{ExecutionId, StartupId};
    use serde_json::{Value, json};
    use std::string::ToString;
    use std::{format, vec};

    fn request() -> Request {
        Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Packed {
                artifact: ArtifactId::from_hex(&"a5".repeat(32)).unwrap(),
            },
            model: "Counter".to_string().try_into().unwrap(),
            words: NonZeroU64::new(3).unwrap(),
            deadlock: true,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        }
    }

    fn manifest() -> CheckpointManifest {
        CheckpointManifest {
            seq: 2,
            identity: CheckpointIdentity::of(&request(), KeyWidth::Bits64).unwrap(),
            totals: CheckpointTotals {
                init: 1,
                generated_all: 7,
                generated_in_model: 5,
                distinct: 4,
                depth: 2,
                widest_level: 3,
            },
            visited: SavedVisited::Keys { sum: 11 },
            lineage: SavedWords { words: 9, sum: 12 },
            frontier: SavedFrontier {
                states: NonZeroU64::new(2).unwrap(),
                sum: 13,
            },
            lines: Some(SavedLines { bytes: 21, sum: 15 }),
            milliseconds: 120,
            intern: Some(SavedArena { bytes: 64, sum: 14 }),
        }
    }

    #[test]
    fn a_manifest_reads_back_as_it_was_saved() {
        let compact = CheckpointManifest {
            visited: SavedVisited::Buckets {
                buckets: NonZeroU64::new(16).unwrap(),
                sum: 1,
            },
            lines: None,
            intern: None,
            ..manifest()
        };
        for saved in [manifest(), compact] {
            assert_eq!(
                CheckpointManifest::decode(&saved.encode().unwrap()),
                Ok(saved)
            );
        }
    }

    #[test]
    fn a_resume_names_the_field_that_differs() {
        let saved = manifest().identity;
        assert_eq!(saved.resumes(&saved), Ok(()));
        let edited = |edit: fn(&mut CheckpointIdentity)| {
            let mut run = saved.clone();
            edit(&mut run);
            run.resumes(&saved)
        };
        let other = ArtifactId::from_hex(&"5a".repeat(32)).unwrap();
        for run in [
            CheckpointIdentity {
                artifact: other,
                ..saved.clone()
            },
            CheckpointIdentity {
                model: "Other".to_string().try_into().unwrap(),
                ..saved.clone()
            },
            CheckpointIdentity {
                state_words: NonZeroU64::new(4).unwrap(),
                ..saved.clone()
            },
        ] {
            assert_eq!(run.resumes(&saved), Err(IdentityMismatch::Model));
        }
        assert_eq!(
            edited(|run| run.deadlock = false),
            Err(IdentityMismatch::Deadlock {
                saved: true,
                run: false
            })
        );
        assert_eq!(
            edited(|run| run.fingerprint_bits = KeyWidth::Bits128),
            Err(IdentityMismatch::Keys {
                saved: KeyWidth::Bits64,
                run: KeyWidth::Bits128
            })
        );
        let foreign = match ByteOrder::NATIVE {
            ByteOrder::Little => ByteOrder::Big,
            ByteOrder::Big => ByteOrder::Little,
        };
        let moved = CheckpointIdentity {
            byte_order: foreign,
            ..saved.clone()
        };
        assert_eq!(
            saved.resumes(&moved),
            Err(IdentityMismatch::ByteOrder {
                saved: foreign,
                run: ByteOrder::NATIVE
            })
        );
    }

    #[test]
    fn only_a_packed_safety_search_has_an_identity() {
        let of = |edit: fn(&mut Request)| {
            let mut request = request();
            edit(&mut request);
            CheckpointIdentity::of(&request, KeyWidth::Bits64).unwrap_err()
        };
        assert_eq!(of(|r| r.seen_states = true), CheckpointRefusal::SeenStates);
        assert_eq!(of(|r| r.liveness = true), CheckpointRefusal::Temporal);
        assert_eq!(
            of(|r| r.search = Search::Continue),
            CheckpointRefusal::Search
        );
        assert_eq!(
            of(|r| r.encoding = Encoding::Scalar),
            CheckpointRefusal::Search
        );
    }

    /// Every object of `json`, by its path
    fn objects(json: &Value, at: String, out: &mut Vec<String>) {
        if let Value::Object(fields) = json {
            for (name, value) in fields {
                objects(value, format!("{at}/{name}"), out);
            }
            out.push(at);
        }
    }

    #[test]
    fn unknown_missing_and_changed_fields_are_refused() {
        let text = manifest().encode().unwrap();
        let file: Value = serde_json::from_slice(&text).unwrap();
        let read = |json: &Value| CheckpointManifest::decode(json.to_string().as_bytes());
        assert_eq!(read(&file), Ok(manifest()));

        let mut paths = vec![];
        objects(&file, String::new(), &mut paths);
        assert_eq!(paths.len(), 9);
        for path in paths {
            let mut extra = file.clone();
            extra.pointer_mut(&path).unwrap()["spare"] = json!(1);
            assert!(
                matches!(read(&extra), Err(ManifestError::Malformed(why)) if why.contains("spare")),
                "{path}"
            );

            let fields = file.pointer(&path).unwrap().as_object().unwrap();
            for (name, value) in fields {
                let mut less = file.clone();
                let object = less.pointer_mut(&path).unwrap().as_object_mut().unwrap();
                object.remove(name);
                let want = match (path.as_str(), name.as_str()) {
                    ("", "format" | "version") => ManifestError::Foreign,
                    _ => match read(&less) {
                        Err(e @ ManifestError::Malformed(_)) => e,
                        answer => panic!("without {path}/{name}: {answer:?}"),
                    },
                };
                assert_eq!(read(&less), Err(want), "without {path}/{name}");

                // a count, a sum or a flag changed to another that could have been saved
                let changed = match value {
                    Value::Number(n) if name != "version" && name != "fingerprint_bits" => {
                        json!(n.as_u64().unwrap() + 1)
                    }
                    Value::Bool(on) => json!(!on),
                    _ => continue,
                };
                let mut other = file.clone();
                other.pointer_mut(&path).unwrap()[name] = changed;
                assert_eq!(
                    read(&other),
                    Err(ManifestError::Checksum),
                    "{path}/{name} changed"
                );
            }
        }

        let twice = String::from_utf8(text.clone()).unwrap().replacen(
            "\"seq\": 2",
            "\"seq\": 2, \"seq\": 2",
            1,
        );
        assert!(matches!(
            CheckpointManifest::decode(twice.as_bytes()),
            Err(ManifestError::Malformed(_))
        ));
        for end in 0..text.len() {
            assert!(
                matches!(
                    CheckpointManifest::decode(&text[..end]),
                    Err(ManifestError::Truncated(_))
                ),
                "prefix {end}"
            );
        }
    }

    #[test]
    fn other_versions_are_refused_by_number_and_other_files_by_format() {
        for version in [1, 2, 4] {
            // an older body holds fields this one does not
            let old = json!({"format": FORMAT, "version": version, "mode": "plain"});
            assert_eq!(
                CheckpointManifest::decode(old.to_string().as_bytes()),
                Err(ManifestError::Version(version))
            );
        }
        for other in [
            json!([]),
            json!({}),
            json!({"format": "else", "version": 3}),
        ] {
            assert_eq!(
                CheckpointManifest::decode(other.to_string().as_bytes()),
                Err(ManifestError::Foreign)
            );
        }
    }
}
