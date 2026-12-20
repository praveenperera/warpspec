//! When a plain GPU search keeps its visited set as a dense bitmap ([`warpspec_store::dense`])
//!
//! The seed and expand kernels of CUDA (direct PTX and NVRTC) and Metal take a dense flag under
//! which a one-word state sets its own bit in the table's buffer with one atomic OR, in place
//! of hashing its fingerprint and probing. The model's fingerprint is a bijection of that word
//! (`DENSE_KEY_BITS`), so the bitmap holds exactly the states the table would: the verdict,
//! the counts and the trace, which the two-pass tracer rebuilds apart from the search's table,
//! stay as they are. A key past the bitmap sets the full-table error, which stops the search
//! with that error since a dense table never grows.

use warpspec_lir::gpu::Reducer;
use warpspec_lir::meta::ModelMeta;
pub use warpspec_store::dense::DenseKey;

/// The dense key the plain search of `meta` keeps its visited set by, or None for a fingerprint
/// table: `allowed` unless `--no-dense-bitmap` turned it off, and only where the bitmap fits in
/// `table_bytes`, the most the run's table may take. A model with a SYMMETRY or VIEW, whose
/// fingerprint is its orbit's or view's, or several words keeps the table, as does one whose
/// PROPERTIES need the liveness pass, which sizes its own table from the plain search's
pub fn plain_key(meta: &ModelMeta, allowed: bool, table_bytes: u64) -> Option<DenseKey> {
    let key = DenseKey::new(meta.dense_key_bits)?;
    let fits = key.bytes() <= table_bytes;
    let plain = meta.words == 1 && Reducer::of(meta) == Reducer::State && !meta.live();
    // every initial state is a word of the key's width, as every state the model reaches is
    let init = meta.init.iter().all(|&w| key.holds(w));
    (allowed && fits && plain && init).then_some(key)
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_lir::meta::Liveness;

    fn meta(bits: u32) -> ModelMeta {
        let mut m = crate::mock::base_meta(vec![0, 5, 7], vec!["Inv"]);
        m.dense_key_bits = bits;
        m
    }

    #[test]
    fn a_one_word_model_keeps_a_bitmap_only_where_nothing_needs_its_fingerprint() {
        let key = DenseKey::new(3).unwrap();
        assert_eq!(plain_key(&meta(3), true, 1 << 20), Some(key));
        // the user's switch, and a table budget below the bitmap's 8 bytes
        assert_eq!(plain_key(&meta(3), false, 1 << 20), None);
        assert_eq!(plain_key(&meta(3), true, 7), None);
        assert_eq!(plain_key(&meta(3), true, 8), Some(key));
        // a model with no key, or one too wide for a bitmap
        assert_eq!(plain_key(&meta(0), true, u64::MAX), None);
        assert_eq!(plain_key(&meta(29), true, u64::MAX), None);
        // an initial state past the width means the width is not the model's
        assert_eq!(plain_key(&meta(2), true, u64::MAX), None);
        for f in [
            (|m: &mut ModelMeta| m.symmetry = true) as fn(&mut ModelMeta),
            |m| m.view = true,
            |m| m.liveness = Some(Liveness::Unsupported("x".into())),
            |m| {
                m.words = 2;
                m.init = vec![0, 0];
            },
        ] {
            let mut m = meta(3);
            f(&mut m);
            assert_eq!(plain_key(&m, true, u64::MAX), None);
        }
    }
}
