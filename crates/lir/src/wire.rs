//! A lowered model as a file holds it: the generator writes the module it lowered the model
//! to for the CPU (`--emit-lir`, `model.lir`), its liveness atoms and tables and its pruned
//! states' decoders included, and the CPU JIT loads it rather than parsing the generated Rust
//! again, which took most of a small spec's check and most of a warm check of a large one
//!
//! The file names the IR it holds by [`format`], a hash of the source that defines the IR's
//! types, so a file another build of this crate wrote reads only when its IR is this one's, and
//! the generated Rust it was lowered from by that source's SHA-256, so a file beside another
//! model's Rust never stands in for it; a reader that gets an error lowers the Rust model instead.
//! A model whose values are interned carries its arena's seed ([`Intern`]) with the code, so
//! the JIT seeds the same handles without reading the Rust model's tables

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use std::collections::BTreeMap;

use crate::ir::{Const, Func, Intern, Live, Liveness, Meta, Module, PrunedTrace, Table};

/// The source the IR's types are defined in, which `format` hashes
const IR_SOURCE: &str = include_str!("ir.rs");

/// What names this build's IR: FNV-1a over the IR's source, as 16 hex digits
pub fn format() -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in IR_SOURCE.bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    format!("{h:016x}")
}

/// The SHA-256 of the generated Rust `src`, as hex
fn source_digest(src: &str) -> String {
    Sha256::digest(src.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

#[derive(Serialize)]
struct Out<'a> {
    format: String,
    source: String,
    consts: &'a [Const],
    funcs: &'a [Func],
    meta: &'a Meta,
    live: Option<LiveOut<'a>>,
    pruned_trace: Option<&'a Result<PrunedTrace, String>>,
    intern: Option<&'a Intern>,
}

/// A lowered `live` module as the file holds it: [`Live`]'s own serialization is the
/// metadata the liveness hosts read, which leaves out the atoms' code
#[derive(Serialize)]
struct LiveOut<'a> {
    state_atoms: u64,
    step_atoms: u64,
    funcs: &'a [Func],
    tables: &'a BTreeMap<String, Table>,
}

#[derive(Deserialize)]
struct In {
    format: String,
    source: String,
    consts: Vec<Const>,
    funcs: Vec<Func>,
    meta: Meta,
    live: Option<LiveIn>,
    pruned_trace: Option<Result<PrunedTrace, String>>,
    intern: Option<Intern>,
}

#[derive(Deserialize)]
struct LiveIn {
    state_atoms: u64,
    step_atoms: u64,
    funcs: Vec<Func>,
    tables: BTreeMap<String, Table>,
}

/// Deterministic SHA-256 digest of a [`Module`]'s IR contents (independent of any Rust source
/// text), for keying caches on typed IR directly.
pub fn module_digest(module: &Module) -> Result<String, String> {
    #[derive(Serialize)]
    enum LiveDigest<'a> {
        Off,
        Unsupported(&'a str),
        Lowered(LiveOut<'a>),
    }
    #[derive(Serialize)]
    struct DigestOut<'a> {
        format: String,
        consts: &'a [Const],
        funcs: &'a [Func],
        meta: &'a Meta,
        live: LiveDigest<'a>,
        pruned_trace: Option<&'a Result<PrunedTrace, String>>,
        intern: Option<&'a Intern>,
    }
    let live = match &module.live {
        Liveness::Off => LiveDigest::Off,
        Liveness::Unsupported(why) => LiveDigest::Unsupported(why),
        Liveness::Lowered(l) => LiveDigest::Lowered(LiveOut {
            state_atoms: l.state_atoms,
            step_atoms: l.step_atoms,
            funcs: &l.funcs,
            tables: &l.tables,
        }),
    };
    let out = DigestOut {
        format: format(),
        consts: &module.consts,
        funcs: &module.funcs,
        meta: &module.meta,
        live,
        pruned_trace: module.pruned_trace.as_ref(),
        intern: module.intern.as_ref(),
    };
    let bytes = serde_json::to_vec(&out).map_err(|e| format!("serialize module digest: {e}"))?;
    Ok(Sha256::digest(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect())
}

/// The file's text for `module`, lowered from the generated Rust `src`, or `None` for a module
/// whose liveness atoms did not lower, which a reader must lower again to learn why
pub fn to_string(module: &Module, src: &str) -> Option<String> {
    let live = match &module.live {
        Liveness::Off => None,
        Liveness::Lowered(l) => Some(LiveOut {
            state_atoms: l.state_atoms,
            step_atoms: l.step_atoms,
            funcs: &l.funcs,
            tables: &l.tables,
        }),
        Liveness::Unsupported(_) => return None,
    };
    let out = Out {
        format: format(),
        source: source_digest(src),
        consts: &module.consts,
        funcs: &module.funcs,
        meta: &module.meta,
        live,
        pruned_trace: module.pruned_trace.as_ref(),
        intern: module.intern.as_ref(),
    };
    serde_json::to_string(&out).ok()
}

/// The module a file's `text` holds for the generated Rust `src`, or why it cannot be read:
/// another build's IR, a lowering of other Rust, or text that is not such a file. Reading
/// recurses as deeply as the module's expressions nest, as lowering `src` does, so it needs
/// the stack lowering that model takes
pub fn from_str(text: &str, src: &str) -> Result<Module, String> {
    // a set copied member by member between two universes ORs up to 64 terms, which nest past
    // serde_json's default limit of 128 levels
    let mut de = serde_json::Deserializer::from_str(text);
    de.disable_recursion_limit();
    let wire = In::deserialize(&mut de)
        .and_then(|w| de.end().map(|()| w))
        .map_err(|e| format!("read the lowered model: {e}"))?;
    if wire.format != format() {
        return Err(format!(
            "the lowered model is of IR {}, and this build reads IR {}",
            wire.format,
            format()
        ));
    }
    if wire.source != source_digest(src) {
        return Err("the lowered model is of other generated Rust".into());
    }
    Ok(Module {
        consts: wire.consts,
        funcs: wire.funcs,
        meta: wire.meta,
        live: wire.live.map_or(Liveness::Off, |l| {
            Liveness::Lowered(Live {
                state_atoms: l.state_atoms,
                step_atoms: l.step_atoms,
                funcs: l.funcs,
                tables: l.tables,
            })
        }),
        pruned_trace: wire.pruned_trace,
        intern: wire.intern,
    })
}
