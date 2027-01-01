//! SANY's `MonolithSpecExtractor`: a module copied out of the root file's own text

/// Copies module `name` out of `root` as SANY's `MonolithSpecExtractor.module` does: from the
/// first line that is exactly a `---- MODULE name ----` header through the next line that
/// starts with `====`, or to the end of the text when none does
pub(super) fn extract_module(root: &str, name: &str) -> Option<String> {
    let mut lines = java_lines(root);
    let header = lines.find(|line| is_module_header(line, name))?;
    let mut out = format!("{header}\n");
    for line in lines {
        out.push_str(line);
        out.push('\n');
        if line.starts_with("====") {
            break;
        }
    }
    Some(out)
}

/// Splits text into lines the way Java's `BufferedReader.readLine` does, at `\n`, `\r` or
/// `\r\n`
pub(super) fn java_lines(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    std::iter::from_fn(move || {
        if rest.is_empty() {
            return None;
        }
        let end = rest.find(['\n', '\r']).unwrap_or(rest.len());
        let line = &rest[..end];
        let skip = if rest[end..].starts_with("\r\n") {
            2
        } else {
            usize::from(end < rest.len())
        };
        rest = &rest[end + skip..];
        Some(line)
    })
}

/// Whether `line` matches the whole of Java's `-----*\s*MODULE\s+name\s*----*`
fn is_module_header(line: &str, name: &str) -> bool {
    // java's `\s` is ASCII space, tab, newline, vertical tab, form feed or carriage return
    let space = |c: char| matches!(c, ' ' | '\t' | '\n' | '\u{b}' | '\u{c}' | '\r');
    let after_dashes = line.trim_start_matches('-');
    if line.len() - after_dashes.len() < 4 {
        return false;
    }
    let Some(after_keyword) = after_dashes
        .trim_start_matches(space)
        .strip_prefix("MODULE")
    else {
        return false;
    };
    let after_space = after_keyword.trim_start_matches(space);
    if after_space.len() == after_keyword.len() {
        return false;
    }
    let Some(tail) = after_space.strip_prefix(name) else {
        return false;
    };
    let dashes = tail.trim_start_matches(space);
    dashes.len() >= 3 && dashes.chars().all(|c| c == '-')
}
