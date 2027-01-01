//! The one PlusCal validation outcome that SANY reports as a parse error

use super::Spec;
use super::extract::java_lines;
use crate::diag::{Diagnostic, Phase};

/// Ports SANY's `pcal.Validator.validate` + `pcal.ParseAlgorithm.uncomment`: returns true iff
/// `ParseAlgorithm.uncomment` throws `ParseAlgorithmException` (producing
/// `ValidationResult.ERROR_ENCOUNTERED`), which `SpecObj.validateParseUnit` records as a
/// parse-phase error
fn pcal_uncomment_fails(text: &str, begin_line: u32, end_line: u32) -> bool {
    let mut seen_algo = false;
    let mut lines = Vec::new();
    for (idx, line) in java_lines(text).enumerate() {
        let line_no = (idx + 1) as u32;
        if line_no < begin_line {
            continue;
        }
        if line_no > end_line {
            break;
        }
        // Validator.java: line.indexOf(PcalParams.BeginAlg.substring(2)) > 0
        if line.find("algorithm").is_some_and(|pos| pos > 0) {
            seen_algo = true;
        }
        lines.push(line);
    }
    if !seen_algo {
        return false;
    }

    // pcal.trans.removeTabs: expand tabs to 8-col stops (UTF-16 units) and append one space
    let detabbed: Vec<String> = lines
        .iter()
        .map(|old_line| {
            let mut out = String::with_capacity(old_line.len() + 1);
            let mut col = 0usize;
            for ch in old_line.chars() {
                if ch == '\t' {
                    let add = 8 - (col % 8);
                    for _ in 0..add {
                        out.push(' ');
                    }
                    col += add;
                } else {
                    out.push(ch);
                    col += ch.len_utf16();
                }
            }
            out.push(' ');
            out
        })
        .collect();

    let mut alg_line = 0usize;
    let mut alg_col = 0usize;
    let mut found_begin = false;
    // pcal.trans.removeTabs appends a space to every line before pcal.Validator matches
    // `^[=]+$`, so SANY never stops at an inner `====` (the outer closing `====` is already
    // excluded by `end_line` above)
    while alg_line < detabbed.len() && !found_begin {
        let line = &detabbed[alg_line];
        if let Some(pos) = line.find("--algorithm") {
            alg_col = line[..pos].chars().count() + "--algorithm".len();
            found_begin = true;
        } else if let Some(pos) = line.find("--fair") {
            alg_col = line[..pos].chars().count() + "--fair".len();
            found_begin = true;
        } else {
            alg_line += 1;
        }
    }

    let translation_line = find_token_pair(&detabbed, 0, "BEGIN", "TRANSLATION");
    let end_start = translation_line.map_or(0, |line| line + 1);
    let end_translation_line = find_token_pair(&detabbed, end_start, "END", "TRANSLATION");
    if translation_line.is_none() && end_translation_line.is_none() {
        return false;
    }
    if !found_begin {
        return false;
    }

    // ParseAlgorithm.uncomment: scan from (alg_line, alg_col) to the first unmatched `*)`
    let mut line_idx = alg_line;
    let mut col = alg_col;
    let mut comment_depth = 0usize;
    let mut not_done = true;
    while not_done && line_idx < detabbed.len() {
        let chars: Vec<char> = detabbed[line_idx].chars().collect();
        let mut in_string = false;
        while not_done && col < chars.len() {
            let ch = chars[col];
            if ch == '(' && !in_string && col + 1 < chars.len() && chars[col + 1] == '*' {
                comment_depth += 1;
                col += 2;
            } else if ch == '*' && !in_string && col + 1 < chars.len() && chars[col + 1] == ')' {
                if comment_depth == 0 {
                    not_done = false;
                } else {
                    comment_depth -= 1;
                }
                col += 2;
            } else if comment_depth == 0 {
                if in_string {
                    if ch == '"' {
                        in_string = false;
                        col += 1;
                    } else if ch == '\\' && col + 1 < chars.len() {
                        col += 2;
                    } else {
                        col += 1;
                    }
                } else if ch == '\\' && col + 1 < chars.len() && chars[col + 1] == '*' {
                    break;
                } else if ch == '"' {
                    in_string = true;
                    col += 1;
                } else {
                    col += 1;
                }
            } else {
                col += 1;
            }
        }
        if in_string {
            return true;
        }
        col = 0;
        line_idx += 1;
    }
    false
}

/// Ports `pcal.trans.findTokenPair`: first line at or after `from` where `tok1` is followed by
/// zero or more spaces and `tok2` (at `tok2`'s first occurrence on that line)
fn find_token_pair(lines: &[String], from: usize, tok1: &str, tok2: &str) -> Option<usize> {
    for (i, line) in lines.iter().enumerate().skip(from) {
        let Some(col) = line.find(tok1) else {
            continue;
        };
        let bytes = line.as_bytes();
        let mut next = col + tok1.len();
        while next < bytes.len() && bytes[next] == b' ' {
            next += 1;
        }
        if next < bytes.len() && line.find(tok2) == Some(next) {
            return Some(i);
        }
    }
    None
}

impl Spec<'_> {
    /// SANY's `SpecObj.validateParseUnit` / `pcal.Validator.validate`: checks the parse-time
    /// `ParseAlgorithm.uncomment` error condition (`ValidationResult.ERROR_ENCOUNTERED`), which
    /// is the only validation outcome that turns into a parse-phase error rather than a warning
    pub(super) fn validate_pcal_unit(&mut self, unit: usize) {
        if !self.validated_units.insert(unit) {
            return;
        }
        let file = &self.units[unit].file;
        let range = file.module.range;
        if pcal_uncomment_fails(&file.text, range.begin_line, range.end_line) {
            let diagnostic = Diagnostic::new(
                Phase::Parse,
                file.name.to_string(),
                None,
                format!(
                    "An unexpected problem was encountered attempting to validate the specification for {}",
                    file.name
                ),
            )
            .in_file(file.path.clone());
            if !self.validation_errors.contains(&diagnostic) {
                self.validation_errors.push(diagnostic);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::pcal_uncomment_fails;

    #[test]
    fn pcal_uncomment_matches_sany_around_inner_and_outer_module_end() {
        // SANY validates PlusCal blocks that appear after an inner submodule's `====`
        // (pcal.trans.removeTabs appends a space to every line before Validator checks `^[=]+$`)
        let inner = "\
---- MODULE InnerEq ----
---- MODULE Inner ----
x == 1
====
(* --algorithm A {
  variable y = \"unterminated
} *)
\\* BEGIN TRANSLATION
\\* END TRANSLATION
====
";
        assert!(pcal_uncomment_fails(inner, 1, 10));

        // text after the outer module's closing `====` lies past `end_line` and is ignored
        let after_outer = "\
---- MODULE AfterEnd ----
x == 1
====
(* --algorithm A {
  variable y = \"unterminated
} *)
\\* BEGIN TRANSLATION
\\* END TRANSLATION
";
        assert!(!pcal_uncomment_fails(after_outer, 1, 3));
    }
}
