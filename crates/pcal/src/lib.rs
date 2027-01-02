#![warn(
    clippy::fn_params_excessive_bools,
    clippy::match_wildcard_for_single_variants,
    clippy::wildcard_in_or_patterns,
    clippy::unneeded_field_pattern
)]

//! `warpspec-pcal`: a PlusCal translator in Rust, a port of pcal.trans 1.12 (the translator in
//! the TLA+ tools) that needs no Java. It reads the algorithm in a `.tla` file's comment and
//! writes its TLA+ translation between the `\* BEGIN TRANSLATION` and `\* END TRANSLATION`
//! lines, with the same text pcal.trans writes
//!
//! [`translate_source`] translates a module's text in memory; [`translate_file`] does what
//! `pcal.trans` does to a file: rewrites it (keeping the old text as `.old`) and writes a
//! `.cfg` beside it, or with `check` set only reports whether the translation is up to date

pub mod ast;
mod builtin_symbols;
mod char_reader;
pub mod checksum;
pub mod error;
pub mod expr;
mod file;
mod fix_ids;
pub mod params;
mod parse;
mod symtab;
mod tlagen;
pub mod token;
mod tokenize;
mod trans;
mod translate;

pub use error::{ErrorKind, PcalError, PcalResult, Span};
pub use file::{FileOptions, FileReport, translate_file};
pub use params::{FairnessOption, Params, ParseFlags, VERSION};
pub use trans::{
    BEGIN_XLATION, CfgOutput, ChecksumMatch, END_XLATION, LineOrigin, SourceMap, Translation,
    build_cfg, find_token_pair, match_checksum_line, perform_translation,
};

/// Splits text into lines as Java's `Files.readAllLines` does: at `\n`, `\r\n` or `\r`, with
/// no empty last line for a final line break
pub fn split_lines(text: &str) -> Vec<String> {
    let mut lines = Vec::new();
    let mut cur = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\n' => lines.push(std::mem::take(&mut cur)),
            '\r' => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                lines.push(std::mem::take(&mut cur));
            }
            c => cur.push(c),
        }
    }
    if !cur.is_empty() {
        lines.push(cur);
    }
    lines
}

/// Joins lines as pcal.trans writes a file: each line followed by `\n`
pub fn join_lines<S: AsRef<str>>(lines: &[S]) -> String {
    let mut out = String::new();
    for line in lines {
        out.push_str(line.as_ref());
        out.push('\n');
    }
    out
}

/// Translates a module's text: the module with the algorithm's translation in place
pub fn translate_source(text: &str, params: &mut Params) -> PcalResult<Translation> {
    perform_translation(&split_lines(text), params)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_split_like_java() {
        assert_eq!(split_lines("a\nb\r\nc\rd\n"), vec!["a", "b", "c", "d"]);
        assert_eq!(split_lines("a\n\n"), vec!["a", ""]);
        assert_eq!(split_lines("tail"), vec!["tail"]);
        assert_eq!(join_lines(&["a", ""]), "a\n\n");
    }
}
