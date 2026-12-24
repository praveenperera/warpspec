//! What `TLCGet` gives wherever the search calls it: an error for a key TLC takes for no
//! register, a Java system property and a setting of the run. Any other key reads a register
//! or a statistic the search changes, whose order no compiled search fixes

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, Literal, Name};
use warpspec_sema::startup::CompilerInput;
use warpspec_sema::{JvmProperties, JvmPropertyError};
use warpspec_value::canon::{CanonValue, Node};

/// What `TLCGet(key)` gives for one key
pub(in crate::pipeline) enum Get {
    /// TLC's error for a key that is no string or nonnegative integer, or names no property
    Invalid,
    /// The value of a Java system property, a string
    Property(String),
    /// A property only a JVM knows the value of
    Unknown(String),
    /// A register or a statistic
    Varies,
}

/// What `TLCGet(key)` gives under the properties `jvm`
pub(in crate::pipeline) fn get(jvm: &JvmProperties, key: &CanonValue) -> Get {
    match key.node() {
        Node::Int(i) if i >= 0 => Get::Varies,
        Node::Str(name) if name.as_str().starts_with("-D") => match jvm.get_tlc(name.as_str()) {
            Ok(value) => Get::Property(value),
            Err(JvmPropertyError::EmptyKey) => Get::Invalid,
            Err(JvmPropertyError::Unsupported(why)) => Get::Unknown(why),
        },
        Node::Str(_) => Get::Varies,
        Node::Int(_)
        | Node::Bool(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => Get::Invalid,
    }
}

/// A setting of the breadth-first run `TLCGet("config")` holds
pub(in crate::pipeline) enum Setting {
    Text(&'static str),
    Bool(bool),
    Int(i32),
}

/// The setting `record.field` reads, where `record` is `TLCGet("config")` as written: its
/// mode, its deadlock check and its workers, which the command line fixes
pub(in crate::pipeline) fn setting(
    input: &CompilerInput<'_>,
    record: &Expr,
    field: Name,
) -> Option<Setting> {
    let ExprKind::Builtin(BuiltinId::TlcGet, args) = &record.kind else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    let ExprKind::Lit(Literal::Str(key)) = arg.kind else {
        return None;
    };
    let names = &input.program.names;
    if names.text(key) != "config" {
        return None;
    }
    match names.text(field) {
        "mode" => Some(Setting::Text("bfs")),
        "deadlock" => Some(Setting::Bool(input.config.check_deadlock)),
        "worker" => i32::try_from(input.config.workers).ok().map(Setting::Int),
        _ => None,
    }
}
