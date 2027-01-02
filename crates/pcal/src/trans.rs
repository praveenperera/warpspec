//! The translation driver: finds the algorithm and the translation markers in a module's lines,
//! runs the stages and splices the translation in (pcal.trans's `trans.performTranslation` and
//! `PCalTLAGenerator`), and builds the `.cfg` pcal.trans writes beside the module

use std::ops::Range;

use crate::ast::AstPrinter;
use crate::char_reader::PcalCharReader;
use crate::checksum::{checksum, checksum_lines};
use crate::error::{ErrorKind, PcalError, PcalResult};
use crate::params::{Params, ParseFlags};
use crate::symtab::PcalSymTab;
use crate::token::IntPair;
use crate::{fix_ids, parse, tlagen, translate};

const BEGIN_ALG: &str = "--algorithm";
const BEGIN_FAIR_ALG: &str = "--fair";
pub const BEGIN_XLATION: (&str, &str) = ("BEGIN", "TRANSLATION");
pub const END_XLATION: (&str, &str) = ("END", "TRANSLATION");
const PCAL_TRANSLATION_PREFIX: &str = "\\* BEGIN TRANSLATION";
const TLA_TRANSLATION_PREFIX: &str = "\\* END TRANSLATION";
/// The checksum `FAIR` stands in for the AST of a `--fair algorithm` (`Validator.FAIR`)
const FAIR: &str = "fair";
/// The line before which the user's own `.cfg` statements go (`PcalParams.CfgFileDelimiter`)
pub const CFG_FILE_DELIMITER: &str = "\\* Add statements after this line.";

/// A translated module
#[derive(Clone, Debug)]
pub struct Translation {
    /// The module's lines with the new translation in place
    pub lines: Vec<String>,
    /// The parser's facts, which decide the `.cfg`'s `defaultInitValue` constant
    pub flags: ParseFlags,
    /// What pcal.trans would print besides errors, in order: warnings and parser notes
    pub messages: Vec<String>,
    /// Where each of `lines` comes from
    pub source_map: SourceMap,
}

impl Translation {
    /// The translated module as one text, which the TLA+ loader reads in the source's place
    pub fn text(&self) -> String {
        crate::join_lines(&self.lines)
    }
}

/// Which lines of a translated module the source holds and which the translator wrote, so an
/// error found in the translation can be placed in the module as written
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceMap {
    /// The line the algorithm starts on, counted from 1 in the source
    algorithm: usize,
    /// How many source lines come first
    head: usize,
    /// How many lines the translator wrote after them
    generated: usize,
    /// How many source lines precede those that follow the written ones
    resume: usize,
}

/// Where one line of a translated module comes from, lines counted from 1
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineOrigin {
    /// This line of the source. The checksums of its `BEGIN TRANSLATION` line may be new
    Source(usize),
    /// The translator, for the algorithm that starts on this line of the source
    Algorithm(usize),
}

impl SourceMap {
    /// Where line `line` of the translated module comes from, both counted from 1
    pub fn origin(&self, line: usize) -> LineOrigin {
        if line <= self.head {
            LineOrigin::Source(line)
        } else if line <= self.head + self.generated {
            LineOrigin::Algorithm(self.algorithm)
        } else {
            LineOrigin::Source(line - self.head - self.generated + self.resume)
        }
    }
}

/// `trans.performTranslation`: the module's lines with the algorithm translated. `params`
/// holds the command line's options; a `PlusCal options` statement in the module updates it
pub fn perform_translation(spec: &[String], params: &mut Params) -> PcalResult<Translation> {
    let mut untab = remove_tabs(spec);
    let mut messages = Vec::new();

    // a `PlusCal options (...)` statement anywhere in the module adds options
    let mut search = IntPair::new(0, 0);
    while parse::find_token(&untab, &mut search, "PlusCal", "").is_ok() {
        let line = parse::goto_next_non_space(&untab, &mut search);
        let rest: String = line.chars().skip(search.two).collect();
        if rest.starts_with("options") && parse::next_non_id_char(&rest, 0) == 7 {
            params.options_in_file = true;
            // pcal.trans prints a malformed options statement's error and translates with the
            // options read before it
            match parse::process_options(&untab, &mut search, params) {
                Err(e) if e.kind == ErrorKind::Unsupported => return Err(e),
                Err(e) => messages.push(format!(
                    "Error in the PlusCal options statement: {}",
                    e.message
                )),
                Ok(()) => {}
            }
            break;
        }
    }

    let mut output: Vec<String> = spec.to_vec();
    let mut replaced = 0;
    let translation_line = find_token_pair(&untab, 0, BEGIN_XLATION);
    if let Some(begin) = translation_line {
        let Some(end) = find_token_pair(&untab, begin + 1, END_XLATION) else {
            return Err(layout_error("No line containing `END TRANSLATION"));
        };
        replaced = end - begin - 1;
        output.drain(begin + 1..end);
        untab.drain(begin + 1..end);
    }

    let Some((alg_line, alg_col, fair_begin)) = find_algorithm(&untab) else {
        return Err(layout_error(&format!(
            "Beginning of algorithm string {BEGIN_ALG} not found."
        )));
    };

    let marked = translation_line.is_some();
    let translation_line = match translation_line {
        Some(line) => line,
        None => {
            let (ec_line, ec_col) = end_of_algorithm_comment(&untab, alg_line, alg_col)
                .ok_or_else(|| layout_error("Algorithm not in properly terminated comment"))?;
            let end_stuff: String = untab[ec_line].chars().skip(ec_col).collect();
            let end_stuff = end_stuff.trim();
            if !end_stuff.is_empty() && !end_stuff.starts_with("\\*") {
                return Err(layout_error(
                    "Text on same line following `*)' that ends the \n   comment containing the algorithm.",
                ));
            }
            output.insert(
                ec_line + 1,
                format!(
                    "{PCAL_TRANSLATION_PREFIX} {}",
                    checksum_template("ffffffff", "ffffffff")
                ),
            );
            untab.insert(ec_line + 1, PCAL_TRANSLATION_PREFIX.to_string());
            output.insert(ec_line + 2, format!("{TLA_TRANSLATION_PREFIX} "));
            untab.insert(ec_line + 2, TLA_TRANSLATION_PREFIX.to_string());
            ec_line + 1
        }
    };

    parse::uncomment(&mut untab, alg_line, alg_col)?;
    let reader = PcalCharReader::new(&untab, alg_line, alg_col, output.len(), 0);
    let parsed = parse::get_algorithm(reader, fair_begin, params)?;
    messages.extend(parsed.messages);
    let flags = parsed.flags;
    let mut ast = parsed.ast;

    // `PCalTLAGenerator.removeNameConflicts`
    let mut st = PcalSymTab::new(&ast)?;
    st.disambiguate();
    if !st.disambiguate_report.is_empty() {
        messages.push("Warning: symbols were renamed.".to_string());
    }
    fix_ids::fix(&mut ast, &mut st)?;

    // `PCalTLAGenerator.translate`
    let report = st.disambiguate_report.clone();
    let xast = translate::explode(&mut ast, &st, &flags)?;
    let translation = tlagen::generate(&xast, &st, report, params, &flags)?;
    if flags.has_default_initialization {
        st.check_for_default_init_value()?;
    }

    let marker = &mut output[translation_line];
    if let Some(m) = match_checksum_line(marker) {
        // the TLA+ checksum comes after the PlusCal one, so replacing it first keeps the
        // PlusCal checksum's range valid
        if let Some(range) = m.tla {
            marker.replace_range(range, &checksum_lines(&translation));
        }
        if let Some(range) = m.pcal {
            let pcal = if fair_begin {
                checksum(FAIR)
            } else {
                checksum(&AstPrinter::print_algorithm(params, &ast))
            };
            marker.replace_range(range, &pcal);
        }
    }

    let source_line = |kept: usize| {
        if kept > translation_line {
            kept + replaced
        } else {
            kept
        }
    };
    let written = translation.len();
    let source_map = if marked {
        SourceMap {
            algorithm: source_line(alg_line) + 1,
            head: translation_line + 1,
            generated: written,
            resume: translation_line + 1 + replaced,
        }
    } else {
        // both markers are the translator's
        SourceMap {
            algorithm: alg_line + 1,
            head: translation_line,
            generated: written + 2,
            resume: translation_line,
        }
    };
    let after = translation_line + 1;
    output.splice(after..after, translation);
    Ok(Translation {
        lines: output,
        flags,
        messages,
        source_map,
    })
}

/// `trans.removeTabs`: tabs expanded to multiples of 8, and a space appended to every line
pub fn remove_tabs(input: &[String]) -> Vec<String> {
    input
        .iter()
        .map(|old| {
            let mut new = String::with_capacity(old.len() + 1);
            let mut width = 0usize;
            for c in old.chars() {
                if c == '\t' {
                    let to_add = 8 - (width % 8);
                    new.extend(std::iter::repeat_n(' ', to_add));
                    width += to_add;
                } else {
                    new.push(c);
                    width += c.len_utf16();
                }
            }
            new.push(' ');
            new
        })
        .collect()
}

/// `trans.findTokenPair`: the first line at or after `from` where `first` is followed, after
/// spaces only, by the first occurrence of `second` on that line
pub fn find_token_pair(
    lines: &[String],
    from: usize,
    (first, second): (&str, &str),
) -> Option<usize> {
    lines.iter().enumerate().skip(from).find_map(|(i, line)| {
        let col = line.find(first)?;
        let after = &line[col + first.len()..];
        let next = col + first.len() + (after.len() - after.trim_start_matches(' ').len());
        (next < line.len() && line.find(second) == Some(next)).then_some(i)
    })
}

/// The line and the character column just past `--algorithm` or `--fair`, and whether it was
/// `--fair`
fn find_algorithm(lines: &[String]) -> Option<(usize, usize, bool)> {
    lines.iter().enumerate().find_map(|(i, line)| {
        if let Some(b) = line.find(BEGIN_ALG) {
            return Some((i, line[..b].chars().count() + BEGIN_ALG.len(), false));
        }
        line.find(BEGIN_FAIR_ALG)
            .map(|b| (i, line[..b].chars().count() + BEGIN_FAIR_ALG.len(), true))
    })
}

/// The position just past the `*)` that closes the comment the algorithm starts in
fn end_of_algorithm_comment(
    lines: &[String],
    alg_line: usize,
    alg_col: usize,
) -> Option<(usize, usize)> {
    let mut depth = 1;
    let mut ec_line = alg_line;
    let mut ec_col = alg_col;
    while ec_line < lines.len() {
        let line: Vec<char> = lines[ec_line].chars().collect();
        while ec_col + 1 < line.len() {
            let (ch, ch2) = (line[ec_col], line[ec_col + 1]);
            if ch == '(' && ch2 == '*' {
                depth += 1;
                ec_col += 2;
            } else if ch == '*' && ch2 == ')' {
                depth -= 1;
                ec_col += 2;
                if depth == 0 {
                    return Some((ec_line, ec_col));
                }
            } else {
                ec_col += 1;
            }
        }
        ec_line += 1;
        ec_col = 0;
    }
    None
}

/// `Validator.CHECKSUM_TEMPLATE`
pub fn checksum_template(pcal: &str, tla: &str) -> String {
    format!("(chksum(pcal) = \"{pcal}\" /\\ chksum(tla) = \"{tla}\")")
}

/// Where `Validator.CHECKSUM_PATTERN` found the two checksums in a `BEGIN TRANSLATION` line;
/// a checksum written `\in STRING` has no range
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChecksumMatch {
    pub pcal: Option<Range<usize>>,
    pub tla: Option<Range<usize>>,
}

impl ChecksumMatch {
    /// The `chksum(pcal)` hex digest in `line`, or `None` when written `\in STRING`
    pub fn pcal_in<'a>(&self, line: &'a str) -> Option<&'a str> {
        self.pcal.as_ref().map(|r| &line[r.clone()])
    }

    /// The `chksum(tla)` hex digest in `line`, or `None` when written `\in STRING`
    pub fn tla_in<'a>(&self, line: &'a str) -> Option<&'a str> {
        self.tla.as_ref().map(|r| &line[r.clone()])
    }
}

/// `Validator.CHECKSUM_PATTERN.matcher(line).find()`, written out by hand:
/// `\* BEGIN TRANSLATION\s+(\s*chksum(pcal)\s*(="hex"|\in\s*STRING)\s*/\\\s*chksum(tla)...)`,
/// where the checksum names are case-insensitive and may be spelled `checksum`, `pluscal` and
/// `tla+`
pub fn match_checksum_line(line: &str) -> Option<ChecksumMatch> {
    let mut from = 0;
    while let Some(at) = line[from..].find(PCAL_TRANSLATION_PREFIX) {
        let start = from + at;
        if let Some(m) = match_checksum_at(line.as_bytes(), start + PCAL_TRANSLATION_PREFIX.len()) {
            return Some(m);
        }
        from = start + 1;
    }
    None
}

fn match_checksum_at(s: &[u8], mut i: usize) -> Option<ChecksumMatch> {
    let ws = |i: &mut usize| {
        while *i < s.len() && matches!(s[*i], b' ' | b'\t' | b'\n' | 0x0B | 0x0C | b'\r') {
            *i += 1;
        }
    };
    let lit = |i: &mut usize, text: &str, ci: bool| -> bool {
        let t = text.as_bytes();
        let ok = s.len() >= *i + t.len()
            && s[*i..*i + t.len()].iter().zip(t).all(|(a, b)| {
                if ci {
                    a.eq_ignore_ascii_case(b)
                } else {
                    a == b
                }
            });
        if ok {
            *i += t.len();
        }
        ok
    };
    // `(?i)ch(ec)?ksum\(` then the name
    let name = |i: &mut usize, alternatives: &[&str]| -> bool {
        if !lit(i, "ch", true) {
            return false;
        }
        let _ = lit(i, "ec", true);
        if !lit(i, "ksum(", true) {
            return false;
        }
        alternatives.iter().any(|alt| lit(i, alt, true))
    };
    let value = |i: &mut usize| -> Option<Option<Range<usize>>> {
        if lit(i, "=", false) {
            ws(i);
            if !lit(i, "\"", false) {
                return None;
            }
            let begin = *i;
            while *i < s.len() && s[*i].is_ascii_hexdigit() {
                *i += 1;
            }
            let range = begin..*i;
            lit(i, "\"", false).then_some(Some(range))
        } else if lit(i, "\\in", false) {
            ws(i);
            lit(i, "STRING", false).then_some(None)
        } else {
            None
        }
    };

    let before = i;
    ws(&mut i);
    if i == before || !lit(&mut i, "(", false) {
        return None;
    }
    ws(&mut i);
    if !name(&mut i, &["pluscal)", "pcal)"]) {
        return None;
    }
    ws(&mut i);
    let pcal = value(&mut i)?;
    ws(&mut i);
    if !lit(&mut i, "/\\", false) {
        return None;
    }
    ws(&mut i);
    if !name(&mut i, &["tla+)", "tla)"]) {
        return None;
    }
    ws(&mut i);
    let tla = value(&mut i)?;
    ws(&mut i);
    lit(&mut i, ")", false).then_some(ChecksumMatch { pcal, tla })
}

/// The `.cfg` pcal.trans writes: `existing`'s lines from the delimiter line on (all of them
/// after a new delimiter if it has none), under the statements the translation needs. `None`
/// for `existing` means there is no `.cfg` yet
pub fn build_cfg(existing: Option<&[String]>, params: &Params, flags: &ParseFlags) -> CfgOutput {
    let mut cfg: Vec<String> = match existing {
        Some(lines) => lines.to_vec(),
        None => vec![CFG_FILE_DELIMITER.to_string()],
    };
    match cfg.iter().position(|l| l.contains(CFG_FILE_DELIMITER)) {
        Some(j) => {
            cfg.drain(..j);
        }
        None => cfg.insert(0, CFG_FILE_DELIMITER.to_string()),
    }
    if flags.has_default_initialization {
        cfg.insert(
            0,
            "CONSTANT defaultInitValue = defaultInitValue".to_string(),
        );
    }
    if params.check_termination {
        cfg.insert(0, "PROPERTY Termination".to_string());
    }
    let has_spec = cfg.iter().any(|line| {
        line.find("SPECIFICATION")
            .is_some_and(|spec| line.find("\\*").is_none_or(|comment| comment > spec))
    });
    if !has_spec {
        cfg.insert(0, "SPECIFICATION Spec".to_string());
    }
    CfgOutput {
        lines: cfg,
        kept_specification: has_spec,
    }
}

/// The `.cfg` to write
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CfgOutput {
    pub lines: Vec<String>,
    /// The existing `.cfg` already had a `SPECIFICATION`, so none was added
    pub kept_specification: bool,
}

fn layout_error(msg: &str) -> PcalError {
    PcalError::new(ErrorKind::Layout, msg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checksum_line_forms() {
        let line =
            r#"\* BEGIN TRANSLATION (chksum(pcal) = "1dcb31ed" /\ chksum(tla) = "734d137a")"#;
        let m = match_checksum_line(line).unwrap();
        assert_eq!(m.pcal_in(line), Some("1dcb31ed"));
        assert_eq!(m.tla_in(line), Some("734d137a"));

        let ignore = r#"\* BEGIN TRANSLATION (chksum(pcal) \in STRING /\ chksum(tla) \in STRING)"#;
        let m_ignore = match_checksum_line(ignore).unwrap();
        assert_eq!(
            m_ignore,
            ChecksumMatch {
                pcal: None,
                tla: None
            }
        );
        assert_eq!(m_ignore.pcal_in(ignore), None);
        assert_eq!(m_ignore.tla_in(ignore), None);

        let spelled = r#"\* BEGIN TRANSLATION ( CheckSum(PlusCal)= "" /\ checksum(TLA+) ="ab" )"#;
        let m = match_checksum_line(spelled).unwrap();
        assert_eq!(m.pcal_in(spelled), Some(""));
        assert_eq!(m.tla_in(spelled), Some("ab"));

        assert_eq!(match_checksum_line(r"\* BEGIN TRANSLATION"), None);
        assert_eq!(
            match_checksum_line(r#"\* BEGIN TRANSLATION(chksum(pcal) = "a" /\ chksum(tla) = "b")"#),
            None
        );
    }

    #[test]
    fn tabs_expand_to_multiples_of_eight() {
        let lines = vec!["a\tb".to_string(), "\t".to_string(), String::new()];
        assert_eq!(remove_tabs(&lines), vec!["a       b ", "         ", " "]);
    }

    #[test]
    fn token_pairs_need_only_spaces_between() {
        let lines: Vec<String> = ["x", "\\* BEGIN   TRANSLATION", "\\* END\tTRANSLATION"]
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(find_token_pair(&lines, 0, BEGIN_XLATION), Some(1));
        assert_eq!(find_token_pair(&lines, 2, END_XLATION), None);
    }

    #[test]
    fn cfg_keeps_user_statements_after_delimiter() {
        let params = Params {
            check_termination: true,
            ..Params::default()
        };
        let flags = ParseFlags {
            has_default_initialization: true,
            ..ParseFlags::default()
        };
        let existing: Vec<String> = ["SPECIFICATION Old", CFG_FILE_DELIMITER, "CONSTANT N = 3"]
            .iter()
            .map(ToString::to_string)
            .collect();
        let out = build_cfg(Some(&existing), &params, &flags);
        assert_eq!(
            out.lines,
            vec![
                "SPECIFICATION Spec",
                "PROPERTY Termination",
                "CONSTANT defaultInitValue = defaultInitValue",
                CFG_FILE_DELIMITER,
                "CONSTANT N = 3",
            ]
        );
        assert!(!out.kept_specification);

        let fresh = build_cfg(None, &Params::default(), &ParseFlags::default());
        assert_eq!(fresh.lines, vec!["SPECIFICATION Spec", CFG_FILE_DELIMITER]);
    }
}
