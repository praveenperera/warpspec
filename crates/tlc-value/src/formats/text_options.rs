//! The options of IOUtils' TXT format

use super::record_fields::{field, record_fields};
use crate::{Budget, Value};
use warpspec_value::error::{Fault, R};

/// The names Java's `StandardOpenOption` has
pub const OPEN_OPTIONS: &[&str] = &[
    "READ",
    "WRITE",
    "APPEND",
    "TRUNCATE_EXISTING",
    "CREATE",
    "CREATE_NEW",
    "DELETE_ON_CLOSE",
    "SPARSE",
    "SYNC",
    "DSYNC",
];

/// The options of IOUtils' TXT format
#[derive(Debug)]
pub struct TxtOptions {
    /// Whether the charset is an ASCII one rather than UTF-8
    pub ascii: bool,
    /// The open options Serialize names, `None` when they are not all strings
    pub open: Option<Vec<String>>,
}

impl TxtOptions {
    /// Whether `text` encodes in the charset as it is, so Java writes or reads it unchanged
    pub fn charset_holds(&self, text: &str) -> bool {
        !self.ascii || text.is_ascii()
    }
}

/// The TXT options of `opts`; `Ok(None)` where TLC reports a Java exception's text or uses a
/// charset warpspec does not reproduce, and an error for another format, whose definition
/// TLC then evaluates and fails on
pub fn txt_options(opts: &Value, op: &str, budget: Budget<'_>) -> R<Option<TxtOptions>> {
    let Some(fields) = record_fields(opts, budget)? else {
        return Ok(None);
    };
    let get = |name: &str| field(&fields, name);
    match get("format") {
        Some(Value::Str(f)) if f.as_str() == "TXT" => {}
        Some(Value::Str(f)) => {
            return Err(Fault::eval(format!(
                "{op} in the {} format, which TLC evaluates as its definition's CHOOSE over an infinite set",
                f.as_str()
            )));
        }
        _ => return Ok(None),
    }
    let ascii = match get("charset") {
        Some(Value::Str(c)) => match c.as_str().to_ascii_uppercase().as_str() {
            "UTF-8" | "UTF8" => false,
            "US-ASCII" | "ASCII" => true,
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let open = match get("openOptions") {
        Some(Value::Seq(xs, _)) => xs
            .iter()
            .map(|x| match x {
                Value::Str(s) => Some(s.as_str().to_string()),
                _ => None,
            })
            .collect(),
        _ => None,
    };
    Ok(Some(TxtOptions { ascii, open }))
}
