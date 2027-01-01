//! The module's source around an algorithm: comment removal, token search and its options

use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::params::Params;
use crate::token::IntPair;

fn chars_of(s: &str) -> Vec<char> {
    s.chars().collect()
}

/// Whether `line` from character `col` on starts with `prefix`
fn starts_with_at(line: &[char], col: usize, prefix: &str) -> bool {
    let n = prefix.chars().count();
    col + n <= line.len() && line[col..col + n].iter().copied().eq(prefix.chars())
}

pub(super) fn layout_error(msg: impl Into<String>) -> PcalError {
    PcalError::new(ErrorKind::Layout, msg)
}

/// `ParseAlgorithm.uncomment`: blanks out the comments inside the algorithm, from
/// (`alg_line`, `alg_col`) to the `*)` that closes the comment the algorithm is in. Like
/// Java, it drops the rest of the line after that `*)`
pub fn uncomment(lines: &mut [String], alg_line: usize, alg_col: usize) -> PcalResult<()> {
    let mut line = alg_line;
    let mut col = alg_col;
    let mut not_done = true;
    let mut comment_depth = 0;
    let Some(first) = lines.get(line) else {
        return Err(PcalError::bug(
            "ParseAlgorithm.uncomment past the last line",
        ));
    };
    let mut new_line: String = first.chars().take(col).collect();
    while not_done && line < lines.len() {
        let old_line = chars_of(&lines[line]);
        let len = old_line.len();
        let mut in_string = false;
        while not_done && col < len {
            let in_char = old_line[col];
            let mut out_char = in_char;
            if in_char == '(' && !in_string && col + 1 < len && old_line[col + 1] == '*' {
                comment_depth += 1;
                out_char = ' ';
                col += 1;
                new_line.push(out_char);
            } else if in_char == '*' && !in_string && col + 1 < len && old_line[col + 1] == ')' {
                if comment_depth == 0 {
                    // the `*)` that ends the comment holding the algorithm
                    new_line.push(in_char);
                    out_char = ')';
                    col += 1;
                    not_done = false;
                } else {
                    comment_depth -= 1;
                    out_char = ' ';
                    col += 1;
                    new_line.push(out_char);
                }
            } else if comment_depth == 0 {
                if in_string {
                    if in_char == '"' {
                        in_string = false;
                    } else if in_char == '\\' && col + 1 < len {
                        new_line.push(in_char);
                        out_char = old_line[col + 1];
                        col += 1;
                    }
                } else if in_char == '\\' && col + 1 < len && old_line[col + 1] == '*' {
                    // an end-of-line comment
                    out_char = ' ';
                    col = len;
                } else if in_char == '"' {
                    in_string = true;
                }
            } else {
                // Java blanks a comment one UTF-16 unit at a time, so a character outside
                // the BMP, such as an emoji, leaves two spaces and the columns after it
                // stay where pcal.trans puts them
                for _ in 1..in_char.len_utf16() {
                    new_line.push(' ');
                }
                out_char = ' ';
            }
            new_line.push(out_char);
            col += 1;
        }
        if in_string {
            return Err(PcalError::new(
                ErrorKind::Layout,
                format!("Unterminated string in line {}", line + 1),
            ));
        }
        lines[line] = std::mem::take(&mut new_line);
        col = 0;
        line += 1;
    }
    Ok(())
}

/// `ParseAlgorithm.FindToken`: moves `cur_loc` past the next occurrence of `tok` that starts
/// a space-separated word and is not followed by a letter or `_`, then to the next space, or
/// fails with `msg`
pub fn find_token(lines: &[String], cur_loc: &mut IntPair, tok: &str, msg: &str) -> PcalResult<()> {
    let mut found = false;
    while !found && cur_loc.one < lines.len() {
        let cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
        if starts_with_at(&cur_line, cur_loc.two, tok) {
            let end_loc = cur_loc.two + tok.chars().count();
            if end_loc >= cur_line.len()
                || !(cur_line[end_loc].is_alphabetic() || cur_line[end_loc] == '_')
            {
                found = true;
                cur_loc.two = end_loc;
            }
        }
        cur_loc.two = next_space_col(&cur_line, cur_loc.two);
    }
    if !found {
        return Err(layout_error(msg));
    }
    Ok(())
}

/// `ParseAlgorithm.NextDelimiterCol`: the first space, `,` or `)` at or after `col`
fn next_delimiter_col(s: &[char], col: usize) -> usize {
    s[col..]
        .iter()
        .position(|&c| c == ' ' || c == ',' || c == ')')
        .map_or(s.len(), |p| col + p)
}

/// `ParseAlgorithm.NextSpaceCol`: the first space at or after `col`
fn next_space_col(s: &[char], col: usize) -> usize {
    s[col..]
        .iter()
        .position(|&c| c == ' ')
        .map_or(s.len(), |p| col + p)
}

/// `ParseAlgorithm.NextNonIdChar`: the index of the first character at or after `col` that
/// cannot be in an identifier (Java throws when `col` is past the end; this returns `col`)
pub fn next_non_id_char(s: &str, col: usize) -> usize {
    let chars = chars_of(s);
    let mut cur_col = col;
    let Some(&first) = chars.get(col) else {
        return col;
    };
    let mut c = first;
    while cur_col < chars.len() && (c.is_alphabetic() || c.is_numeric() || c == '_') {
        cur_col += 1;
        if cur_col < chars.len() {
            c = chars[cur_col];
        }
    }
    cur_col
}

/// `ParseAlgorithm.GotoNextNonSpace`: moves `cur_loc` to the next non-space character and
/// returns its line, or an empty string past the end
pub fn goto_next_non_space(lines: &[String], cur_loc: &mut IntPair) -> String {
    let mut found = false;
    while !found && cur_loc.one < lines.len() {
        let line = chars_of(&lines[cur_loc.one]);
        while !found && cur_loc.two < line.len() {
            if line[cur_loc.two] == ' ' {
                cur_loc.two += 1;
            } else {
                found = true;
            }
        }
        if !found {
            cur_loc.one += 1;
            cur_loc.two = 0;
        }
    }
    lines.get(cur_loc.one).cloned().unwrap_or_default()
}

/// `ParseAlgorithm.ProcessOptions`: reads a `PlusCal options (...)` statement at `cur_loc`
/// and applies it with `Params::apply_file_options`
pub fn process_options(
    lines: &[String],
    cur_loc: &mut IntPair,
    params: &mut Params,
) -> PcalResult<()> {
    let mut cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    if !starts_with_at(&cur_line, cur_loc.two, "options") {
        return Ok(());
    }
    cur_loc.two += 7;
    cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    if !starts_with_at(&cur_line, cur_loc.two, "(") {
        cur_loc.one = lines.len();
        return Err(PcalError::new(
            ErrorKind::Options,
            "`PlusCal options' not followed by '('",
        ));
    }
    cur_loc.two += 1;
    cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    let mut args: Vec<String> = Vec::new();
    while cur_loc.one < lines.len() && cur_line[cur_loc.two] != ')' {
        if cur_line[cur_loc.two] == ',' {
            cur_loc.two += 1;
        } else {
            let end_of_arg = next_delimiter_col(&cur_line, cur_loc.two);
            args.push(cur_line[cur_loc.two..end_of_arg].iter().collect());
            cur_loc.two = end_of_arg;
        }
        cur_line = chars_of(&goto_next_non_space(lines, cur_loc));
    }
    if cur_loc.one >= lines.len() {
        return Err(PcalError::new(
            ErrorKind::Options,
            "No closing ')' found in options statement",
        ));
    }
    cur_loc.two += 1;
    goto_next_non_space(lines, cur_loc);
    params.apply_file_options(&args)
}
