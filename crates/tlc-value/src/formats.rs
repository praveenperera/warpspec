//! The text formats of the CommunityModules operators TLC implements in Java
//!
//! Each module owns one format, parses its input once into typed values, and fails with the
//! words and in the order the Java does:
//!
//! - `json`: `ToJson`, `ToJsonArray`, `ToJsonObject` and the JSON and ndjson files
//! - `csv`: the lines `CSVWrite` and `CSVWriteRecord` append, and the shared-name refusal of
//!   `CSVRead`
//! - `java_format`: `String.format` over the strings `CSVWrite` and `IOExec` templates take
//! - `java_text`: Java's line splitting, `String.split`, `Double.parseDouble` and UTF-8 errors
//! - `svg`: `SVGElemToString`, `NodeOfRingNetwork` and `PointOnLine`
//! - `statistics`: `ChiSquare`
//! - `text_options`: the options record of `Serialize` and `Deserialize` in the TXT format
//! - `pretty`: the 80-column layout of `Print` and `PrintT`
//! - `record_fields`: the record view of a value that several of them read

mod csv;
mod java_format;
mod java_text;
mod json;
mod pretty;
mod record_fields;
mod statistics;
mod svg;
#[cfg(test)]
mod tests;
mod text_options;

pub use csv::{csv_names_shared, csv_write, csv_write_record};
pub use java_format::{FormatException, FormatFailure, format_strings, java_format};
pub use java_text::{java_lines, java_malformed_len, java_parse_double, java_split};
pub use json::{
    gson_int, json_fields, json_file_text, json_file_value, nd_json_file_text, nd_json_file_value,
    parse_json, parse_nd_json, to_json, to_json_array, to_json_object,
};
pub use pretty::{ppr, print_text};
pub use statistics::chi_square;
pub use svg::{point_on_line, ring_node, svg_elem_made};
pub use text_options::{OPEN_OPTIONS, TxtOptions, txt_options};
