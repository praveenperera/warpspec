//! Serialized typed modules bound to the companion Rust output by SHA-256

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use std::collections::BTreeMap;

use crate::ir::{Const, Func, Intern, Live, Liveness, Meta, Module, PrunedTrace, Table};
use crate::traced;
use crate::verify::VerifiedModule;

/// Both the IR types and their serialized representation define compatibility
const IR_SOURCE: &str = concat!(
    include_str!("ir.rs"),
    include_str!("coverage.rs"),
    include_str!("wire.rs")
);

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
    funcs: Vec<&'a Func>,
    meta: &'a Meta,
    live: WireLive<LiveOut<'a>, &'a str>,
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

#[derive(Serialize, Deserialize)]
enum WireLive<T, S> {
    Off,
    Unsupported(S),
    Lowered(T),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct In {
    format: String,
    source: String,
    consts: Vec<Const>,
    funcs: Vec<Func>,
    meta: Meta,
    live: WireLive<LiveIn, String>,
    #[serde(deserialize_with = "Option::deserialize")]
    pruned_trace: Option<Result<PrunedTrace, String>>,
    #[serde(deserialize_with = "Option::deserialize")]
    intern: Option<Intern>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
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
    struct DigestOut<'a> {
        format: String,
        consts: &'a [Const],
        funcs: &'a [Func],
        meta: &'a Meta,
        live: WireLive<LiveOut<'a>, &'a str>,
        pruned_trace: Option<&'a Result<PrunedTrace, String>>,
        intern: Option<&'a Intern>,
    }
    let live = wire_live(module);
    // source expression numbers belong to one parse, not the reusable executable
    // retain which sites share an expression without changing diagnostic metadata
    let mut meta = std::borrow::Cow::Borrowed(&module.meta);
    if meta.sites.iter().any(|site| site.expr.is_some()) {
        let mut expressions = BTreeMap::new();
        for site in &mut meta.to_mut().sites {
            if let Some(expr) = &mut site.expr {
                let next = std::num::NonZeroU64::new(expressions.len() as u64 + 1)
                    .ok_or("too many source expressions")?;
                *expr = *expressions.entry(*expr).or_insert(next);
            }
        }
    }
    let out = DigestOut {
        format: format(),
        consts: &module.consts,
        funcs: &module.funcs,
        meta: &meta,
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

fn wire_live(module: &Module) -> WireLive<LiveOut<'_>, &str> {
    match &module.live {
        Liveness::Off => WireLive::Off,
        Liveness::Unsupported(why) => WireLive::Unsupported(why),
        Liveness::Lowered(l) => WireLive::Lowered(LiveOut {
            state_atoms: l.state_atoms,
            step_atoms: l.step_atoms,
            funcs: &l.funcs,
            tables: &l.tables,
        }),
    }
}

/// Serialize the typed module with its companion output identity. A verified module's trace
/// walks are left out: they are the verifier's, which writes them again as it reads the module
pub fn to_string(module: &Module, src: &str) -> Result<String, serde_json::Error> {
    let out = Out {
        format: format(),
        source: source_digest(src),
        consts: &module.consts,
        funcs: module
            .funcs
            .iter()
            .filter(|f| !traced::is_generated(&f.name))
            .collect(),
        meta: &module.meta,
        live: wire_live(module),
        pruned_trace: module.pruned_trace.as_ref(),
        intern: module.intern.as_ref(),
    };
    serde_json::to_string(&out)
}

/// Decode a module only when its format and companion output match, verified as a verdict
/// module: whatever wrote it, a reader gets one it may report a verdict on, or an error
pub fn from_str(text: &str, src: &str) -> Result<VerifiedModule, String> {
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
    let meta = wire.meta;
    crate::build::validate_meta_consts(&wire.consts, &meta)
        .map_err(|(name, _)| format!("inconsistent metadata constant {name}"))?;
    let module = Module {
        consts: wire.consts,
        funcs: wire.funcs,
        meta,
        live: match wire.live {
            WireLive::Off => Liveness::Off,
            WireLive::Unsupported(reason) => Liveness::Unsupported(reason),
            WireLive::Lowered(l) => Liveness::Lowered(Live {
                state_atoms: l.state_atoms,
                step_atoms: l.step_atoms,
                funcs: l.funcs,
                tables: l.tables,
            }),
        },
        pruned_trace: wire.pruned_trace,
        intern: wire.intern,
    };
    crate::verify::verify(module).map_err(|e| format!("verify the lowered model: {e}"))
}

/// Read the GPU module next to the companion Rust file, verified as [`from_str`] does
pub fn read_gpu(path: &std::path::Path) -> Result<VerifiedModule, String> {
    let read = |p: &std::path::Path| {
        std::fs::read_to_string(p).map_err(|e| format!("read {}: {e}", p.display()))
    };
    from_str(&read(&path.with_extension("gpu.lir"))?, &read(path)?)
}

#[cfg(test)]
mod tests {
    use super::{from_str, to_string};
    use crate::build::ModuleBuilder;
    use crate::coverage::CheckCoverage;
    use crate::ir::InitStop;

    #[test]
    fn unknown_metadata_is_rejected() {
        let module = ModuleBuilder::new(CheckCoverage::UNPRUNED)
            .finish()
            .unwrap();
        let mut value: serde_json::Value =
            serde_json::from_str(&to_string(&module, "model").unwrap()).unwrap();
        value["meta"]["droped_checks"] = true.into();
        assert!(from_str(&value.to_string(), "model").is_err());
    }

    #[test]
    fn every_metadata_field_is_required() {
        let module = ModuleBuilder::new(CheckCoverage::UNPRUNED)
            .finish()
            .unwrap();
        let value: serde_json::Value =
            serde_json::from_str(&to_string(&module, "model").unwrap()).unwrap();
        assert!(from_str(&value.to_string(), "model").is_ok());
        let fields = |v: &serde_json::Value| -> Vec<String> {
            v.as_object().unwrap().keys().cloned().collect()
        };
        for field in fields(&value["meta"]) {
            let mut without = value.clone();
            without["meta"].as_object_mut().unwrap().remove(&field);
            let why = from_str(&without.to_string(), "model").unwrap_err();
            assert!(
                why.contains(&format!("missing field `{field}`")),
                "{field}: {why}"
            );
        }
        for field in fields(&value) {
            let mut without = value.clone();
            without.as_object_mut().unwrap().remove(&field);
            let why = from_str(&without.to_string(), "model").unwrap_err();
            assert!(
                why.contains(&format!("missing field `{field}`")),
                "{field}: {why}"
            );
        }
    }

    #[test]
    fn empty_messages_cannot_hide_initial_stops() {
        assert!(InitStop::eval("").is_err());
        assert!(InitStop::constraint("").is_err());
        let module = ModuleBuilder::new(CheckCoverage::UNPRUNED)
            .finish()
            .unwrap();
        let text = to_string(&module, "model").unwrap();
        assert_eq!(from_str(&text, "model").unwrap().meta.init_stop, None);
        let mut input: serde_json::Value = serde_json::from_str(&text).unwrap();
        for kind in ["Eval", "Constraint"] {
            input["meta"]["init_stop"] = serde_json::json!({(kind): ""});
            assert!(from_str(&input.to_string(), "model").is_err());
        }
    }
}
