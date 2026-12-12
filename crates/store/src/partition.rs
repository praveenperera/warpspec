//! Routing by a prefix of the first word in fingerprint sort order

use eyre::{Result, ensure};

use crate::cset::Geo;
use crate::fp::FpKey;

/// Zero-based participant in a level exchange
pub type ShardId = u32;

/// Fixed-layout launch parameters for the virtual bucket map
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct GpuDescriptor {
    /// Number of high bits to remove before indexing a local compact set
    pub prefix_bits: u32,
    /// Number of destinations
    pub shards: u32,
}

/// Stable ownership of each visited key for the duration of a search
pub trait Partitioner<K: FpKey>: Send + Sync {
    /// Number of participating shards
    fn shards(&self) -> u32;
    /// Unique destination for this key
    fn owner(&self, key: K) -> ShardId;
    /// Optional device launch parameters and uploadable bucket-to-shard table
    fn gpu_descriptor(&self) -> Option<(GpuDescriptor, &[ShardId])> {
        None
    }
}

/// A power-of-two number of virtual buckets assigned in proportion to shard weights
pub struct Buckets {
    descriptor: GpuDescriptor,
    owners: Vec<ShardId>,
}

impl Buckets {
    /// Assigns each positive weight at least one bucket
    pub fn weighted(weights: &[u32], prefix_bits: u32) -> Result<Self> {
        ensure!(prefix_bits <= 24, "virtual bucket table exceeds 2^24 entries");
        let n = 1usize << prefix_bits;
        ensure!(
            !weights.is_empty() && weights.len() <= n && !weights.contains(&0),
            "expected one positive weight per shard and at least one bucket per shard"
        );
        let sum: u128 = weights.iter().map(|&w| u128::from(w)).sum();
        let mut owners = Vec::with_capacity(n);
        let mut cumulative = 0u128;
        for (rank, &weight) in weights.iter().enumerate() {
            cumulative += u128::from(weight);
            let end = ((n as u128 * cumulative + sum / 2) / sum) as usize;
            owners.resize(end.clamp(owners.len() + 1, n - (weights.len() - rank - 1)), rank as u32);
        }
        Ok(Self { descriptor: GpuDescriptor { prefix_bits, shards: weights.len() as u32 }, owners })
    }

    /// Virtual bucket of a key, before mapping to its physical shard
    pub fn bucket<K: FpKey>(&self, key: K) -> u32 {
        (key.leading().checked_shr(64 - self.descriptor.prefix_bits).unwrap_or(0)) as u32
    }

    /// Compact geometry for one virtual bucket, including its fixed prefix
    pub fn geometry(&self, bucket: u32, nb: u64) -> Option<Geo> {
        Geo::partitioned(nb, bucket, self.descriptor.prefix_bits)
    }
}

impl<K: FpKey> Partitioner<K> for Buckets {
    fn shards(&self) -> u32 {
        self.descriptor.shards
    }
    fn owner(&self, key: K) -> ShardId {
        self.owners[self.bucket(key) as usize]
    }
    fn gpu_descriptor(&self) -> Option<(GpuDescriptor, &[ShardId])> {
        Some((self.descriptor, &self.owners))
    }
}
