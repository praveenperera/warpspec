//! Checkpoint records: the paused report, its totals, and the manifest a resume reads

use super::{NonEmpty, summary::StatusTag};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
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
impl CheckpointReport {
    /// Adds the committed checkpoint and selects the paused exit at a save boundary
    pub fn attach(self, record: &mut Value, paused: bool) {
        record["checkpoint"] = serde_json::to_value(self).expect("serializable checkpoint");
        if paused {
            record["status"] = serde_json::to_value(StatusTag::Paused).expect("checkpoint status");
        }
    }
}

/// Counts saved at the end of a complete level
#[derive(Debug, Serialize, Deserialize)]
pub struct CheckpointTotals {
    /// Older manifests omitted this count
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub init: Option<u64>,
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

fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

/// Interned state arena saved with a checkpoint
#[derive(Debug, Serialize, Deserialize)]
pub struct Arena {
    /// Arena file name
    pub name: NonEmpty,
    /// Size in bytes
    pub bytes: u64,
    /// Hexadecimal checksum
    pub fnv: NonEmpty,
}

/// Checkpoint body covered by the checksum, with storage-specific segment descriptions
#[derive(Debug, Serialize, Deserialize)]
pub struct CheckpointManifest {
    /// File format identifier
    pub format: String,
    /// Segment format version
    pub version: u64,
    /// Monotone save number
    pub seq: u64,
    /// Directory of committed data
    pub data: NonEmpty,
    /// Search storage mode
    pub mode: Option<String>,
    /// Model and search identity
    pub identity: Value,
    /// Search counters
    pub totals: CheckpointTotals,
    /// Segments parsed by the storage implementation
    pub visited: Vec<Value>,
    /// Frontier entry parsed by the storage implementation
    pub frontier: Value,
    /// Whole milliseconds for deterministic checksum comparison
    #[serde(default)]
    pub milliseconds: u64,
    /// Arena for interned states
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub intern: Option<Arena>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn record<T: serde::de::DeserializeOwned + Serialize>(value: Value, key: &str) {
        let bytes = serde_json::to_vec(&value).unwrap();
        let native: T = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(serde_json::to_value(native).unwrap(), value);
        for end in 0..bytes.len() {
            assert!(
                serde_json::from_slice::<T>(&bytes[..end]).is_err(),
                "prefix {end}"
            );
        }
        let mut damaged = value;
        damaged[key] = Value::Null;
        assert!(serde_json::from_value::<T>(damaged).is_err());
    }

    #[test]
    fn checkpoint_records_reject_truncation_and_null_evidence() {
        let totals = json!({"init":1,"generated_all":7,"generated_in_model":5,"distinct":4,"depth":2,"widest_level":3});
        let arena = json!({"name":"arena","bytes":64,"fnv":"00123456"});
        let mut manifest = json!({"format":"bfs","version":1,"seq":2,"data":"data-2","mode":"exact",
            "identity":{"spec":"Counter"},"totals":totals,"visited":[{"offset":16}],"frontier":{"width":3},
            "milliseconds":120,"intern":arena});
        record::<CheckpointTotals>(totals, "init");
        record::<Arena>(arena, "name");
        record::<CheckpointManifest>(manifest.clone(), "intern");
        record::<CheckpointReport>(
            json!({"dir":"state","depth":2,"resumable":true,"saves":1,"save_s":0.5,"mode":"exact",
            "recovered_from":"old","recovered_depth":1,"seconds_total":2.5}),
            "dir",
        );
        manifest.as_object_mut().unwrap().remove("intern");
        manifest["totals"].as_object_mut().unwrap().remove("init");
        let legacy: CheckpointManifest = serde_json::from_value(manifest.clone()).unwrap();
        assert!(legacy.intern.is_none());
        assert_eq!(legacy.totals.init, None);
        assert_eq!(serde_json::to_value(legacy).unwrap(), manifest);
        manifest["data"] = json!(" ");
        assert!(serde_json::from_value::<CheckpointManifest>(manifest).is_err());
    }
}
