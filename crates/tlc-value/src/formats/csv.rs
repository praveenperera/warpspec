//! The lines CSVWrite and CSVWriteRecord append

use super::java_format::java_format;
use super::java_text::LINE_END;
use super::record_fields::{materialized, record_fields};
use crate::diagnostic::{Position, argument};
use crate::{Atom, Budget, Value};
use warpspec_value::error::{Fault, R};

/// CSVWrite produces one formatted line, including the terminating newline
pub fn csv_write(template: &str, v: &Value, b: Budget<'_>) -> R<String> {
    let Some(xs) = v.tuple_items(b)? else {
        return Err(argument(Position::Only, "CSVWrite", "sequence", v, b));
    };
    // toTuple creates a separate array in index order but shares the nested values
    for item in xs.iter() {
        item.deep_normalize(b)?;
    }
    let params = b.try_collect(xs.iter().map(|v| v.to_tla_string(b)))?;
    let mut line = java_format(template, &params)?;
    line.push_str(LINE_END);
    Ok(line)
}

/// CSVWriteRecord produces an optional header and a line of TLC values
pub fn csv_write_record(v: &Value, delim: &str, headers: bool, b: Budget<'_>) -> R<String> {
    let v = materialized(v, b)?;
    let fields = record_fields(&v, b)?
        .ok_or_else(|| argument(Position::Only, "CSVWriteRecord", "record", &v, b))?;
    v.deep_normalize(b)?;
    let mut out = String::new();
    if headers {
        out.push_str(
            &b.collect(fields.iter().map(|(n, _)| n.as_str()))?
                .join(delim),
        );
        out.push_str(LINE_END)
    }
    out.push_str(
        &b.try_collect(fields.iter().map(|(_, x)| x.to_tla_string(b)))?
            .join(delim),
    );
    out.push_str(LINE_END);
    Ok(out)
}

/// Refuses CSVRead's `rows` records of the columns `names` where TLC's Java builds every
/// row on one shared array of names out of TLC's order of those names: normalizing any row
/// sorts that array in place under the others, whose values then pair with the wrong names
pub fn csv_names_shared(names: &[Atom], rows: usize) -> R<()> {
    if rows < 2 || names.is_sorted() {
        return Ok(());
    }
    Err(Fault::unsupported(format!(
        "CSVRead of {rows} lines whose columns are not in TLC's order of their names, which TLC's Java reads into rows sharing one array of names that normalizing any row reorders under the others"
    )))
}
