//! Line splitting, padding and parenthesis rules Java's translator lays its output out by

/// `String.split("\n")`: Java drops the trailing empty strings
pub(super) fn java_split_lines(s: &str) -> Vec<&str> {
    let mut parts: Vec<&str> = s.split('\n').collect();
    while parts.len() > 1 && parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    if parts.len() == 1 && parts[0].is_empty() && !s.is_empty() {
        parts.clear();
    }
    parts
}

/// `n` spaces, or none if `n` is not positive (`NSpaces`)
pub(super) fn nspaces(n: i32) -> String {
    " ".repeat(usize::try_from(n).unwrap_or(0))
}

/// `String.substring(from, to)` in UTF-16 units, clamped to the string
pub(super) fn jsubstring(s: &str, from: i32, to: i32) -> String {
    let units: Vec<u16> = s.encode_utf16().collect();
    let len = units.len();
    let from = usize::try_from(from).unwrap_or(0).min(len);
    let to = usize::try_from(to).unwrap_or(0).clamp(from, len);
    String::from_utf16_lossy(&units[from..to])
}

/// `NeedsParentheses`: whether an expression's text, put after `x' = `, could parse
/// differently without parentheses. Like pcal.trans, it looks only at the first line, once
/// per line
pub(super) fn needs_parentheses(vec: &[String]) -> bool {
    if vec.is_empty() {
        return false;
    }
    let mut cur_char_num: usize = 0;
    let mut cur_line_num = 0;
    let mut paren_depth: i32 = 0;
    let mut in_string = false;
    let mut need_paren = false;
    let ch = |c: char| c as u16;
    while cur_line_num < vec.len() && !need_paren {
        let cur_line: Vec<u16> = vec[0].encode_utf16().collect();
        while cur_char_num < cur_line.len() && !need_paren {
            let cur_char = cur_line[cur_char_num];
            if in_string {
                if cur_char == ch('"') {
                    in_string = false;
                } else if cur_char == ch('\\') {
                    cur_char_num += 1;
                }
            } else {
                let mut left_paren = false;
                let mut right_paren = false;
                let mut may_need_paren = false;
                let next_char = if cur_char_num + 1 < cur_line.len() {
                    cur_line[cur_char_num + 1]
                } else {
                    ch(' ')
                };
                match char::from_u32(u32::from(cur_char)).unwrap_or('\0') {
                    '"' => in_string = true,
                    '=' | '#' => may_need_paren = true,
                    '<' => {
                        if next_char == ch('<') {
                            cur_char_num += 1;
                            left_paren = true;
                        } else {
                            may_need_paren = true;
                        }
                    }
                    '>' => {
                        if next_char == ch('>') {
                            cur_char_num += 1;
                            right_paren = true;
                        } else {
                            may_need_paren = true;
                        }
                    }
                    '|' => {
                        if next_char == ch('-')
                            || (cur_char_num > 0 && cur_line[cur_char_num - 1] == ch('-'))
                        {
                            may_need_paren = true;
                        }
                    }
                    '\\' => {
                        if !(next_char == ch(' ') || next_char == ch('o') || next_char == ch('X')) {
                            may_need_paren = true;
                        }
                    }
                    '/' => {
                        if next_char == ch('\\') {
                            may_need_paren = true;
                        }
                    }
                    '(' | '[' | '{' => left_paren = true,
                    ')' | ']' | '}' => right_paren = true,
                    _ => {}
                }
                if may_need_paren && paren_depth == 0 {
                    need_paren = true;
                }
                if left_paren {
                    paren_depth += 1;
                }
                if right_paren {
                    if paren_depth == 0 {
                        need_paren = true;
                    }
                    paren_depth -= 1;
                }
            }
            cur_char_num += 1;
        }
        if in_string {
            need_paren = true;
        }
        cur_line_num += 1;
        cur_char_num = 0;
    }
    need_paren
}
