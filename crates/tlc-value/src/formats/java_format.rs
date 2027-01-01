//! Java's `String.format` over string arguments

use super::java_text::LINE_END;
use warpspec_value::error::{Fault, R};

/// The widest field and longest precision written. Java pads to gigabytes, which is refused
/// here rather than allocated
const MAX_PAD: usize = 1 << 20;

/// Java's `String.format(template, params)` for the string parameters CSVWrite passes:
/// `%[index$][flags][width][.precision]conversion`, where `index` is a position or `<` for
/// the last one used. A string takes `s`, `b` (true) and `h` (its hash in hex), each
/// upper-cased as `S`, `B` and `H`, with only the `-` flag; `%%` and `%n` take none. Any
/// other conversion, or a flag a string cannot take, fails with the message Java's does,
/// naming CSVWrite, which a caller for another operator replaces
pub fn java_format(template: &str, params: &[String]) -> R<String> {
    let mut out = String::new();
    let mut arguments = Arguments {
        params,
        next: 0,
        last: None,
    };
    let mut chars = Chars {
        all: &template.chars().collect::<Vec<_>>(),
        at: 0,
    };
    while let Some(c) = chars.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        let Specifier {
            written,
            field,
            conversion,
        } = Specifier::parse(&mut chars)?;
        match conversion {
            Conversion::LineEnd => out.push_str(LINE_END),
            Conversion::Percent => out.push_str(&field.pad("%".into())),
            Conversion::Argument {
                from,
                shown,
                upper,
                precision,
            } => {
                let argument = arguments
                    .take(from)
                    .ok_or_else(|| malformed(format!("Format specifier '{written}'")))?;
                let text = cut(shown.text(argument), precision, &written)?;
                out.push_str(&field.pad(if upper { text.to_uppercase() } else { text }));
            }
        }
    }
    Ok(out)
}

/// The failure Java's Formatter raises with the message `m`
fn malformed(m: String) -> Fault {
    Fault::eval(format!("CSVWrite: {m}"))
}

/// One `%` specifier, checked as Java checks it
struct Specifier {
    /// The specifier as the template has it
    written: String,
    field: Field,
    conversion: Conversion,
}

/// The width a conversion is padded to, and the side its text is on
struct Field {
    width: Option<usize>,
    left: bool,
}

enum Conversion {
    Percent,
    LineEnd,
    Argument {
        from: Source,
        shown: Shown,
        upper: bool,
        precision: Option<usize>,
    },
}

/// Which argument a conversion takes
enum Source {
    Next,
    /// `<`, the one the conversion before took
    Last,
    /// `n$`, counted from 0
    At(usize),
}

/// What a conversion shows of a string
enum Shown {
    Text,
    True,
    Hash,
}

impl Specifier {
    /// The specifier whose `%` was just read
    fn parse(chars: &mut Chars<'_>) -> R<Self> {
        let start = chars.at - 1;
        let index = chars.index()?;
        let mut flags = String::new();
        while let Some(f) = chars.peek().filter(|f| "-#+ 0,(<".contains(*f)) {
            if flags.contains(f) {
                return Err(malformed(format!("Flags = '{f}'")));
            }
            flags.push(f);
            chars.at += 1;
        }
        let width = chars.digits();
        let precision = (chars.peek() == Some('.')).then(|| {
            chars.at += 1;
            chars.digits()
        });
        let Some(letter) = chars.next() else {
            return Err(malformed(format!(
                "Format specifier '{}'",
                chars.since(start)
            )));
        };
        let written = chars.since(start);
        let width = match width.as_str() {
            "" => None,
            n => Some(bounded(n)?),
        };
        let precision = match precision.as_deref() {
            // `%.s` names no precision, so Java reads the `.` as the conversion
            Some("") => return Err(malformed("Conversion = '.'".into())),
            Some(n) => Some(bounded(n)?),
            None => None,
        };
        let left = flags.contains('-');
        if left && width.is_none() {
            return Err(malformed(written));
        }
        let unusable = |usable: &str| flags.chars().find(|f| !usable.contains(*f));
        let conversion = match letter {
            '%' | 'n' => {
                if let Some(f) = unusable("-") {
                    return Err(malformed(format!("Flags = '{f}'")));
                }
                if let Some(p) = precision {
                    return Err(malformed(p.to_string()));
                }
                match (letter, width) {
                    ('n', Some(w)) => return Err(malformed(w.to_string())),
                    ('n', None) => Conversion::LineEnd,
                    _ => Conversion::Percent,
                }
            }
            's' | 'S' | 'b' | 'B' | 'h' | 'H' => {
                // `#` needs a Formattable, which no string is
                if let Some(f) = unusable("-<") {
                    return Err(malformed(format!("Conversion = {letter}, Flags = {f}")));
                }
                Conversion::Argument {
                    from: match index {
                        _ if flags.contains('<') => Source::Last,
                        Some(n) => Source::At(n),
                        None => Source::Next,
                    },
                    shown: match letter.to_ascii_lowercase() {
                        's' => Shown::Text,
                        'b' => Shown::True,
                        _ => Shown::Hash,
                    },
                    upper: letter.is_ascii_uppercase(),
                    precision,
                }
            }
            'c' | 'C' | 'd' | 'o' | 'x' | 'X' | 'e' | 'E' | 'f' | 'g' | 'G' | 'a' | 'A' | 't'
            | 'T' => return Err(malformed(format!("{letter} != java.lang.String"))),
            c => return Err(malformed(format!("Conversion = '{c}'"))),
        };
        Ok(Self {
            written,
            field: Field { width, left },
            conversion,
        })
    }
}

/// A width or precision, which Java reads as an int
fn bounded(n: &str) -> R<usize> {
    match n.parse::<i32>() {
        Ok(v) if (v as usize) <= MAX_PAD => Ok(v as usize),
        Ok(_) => Err(Fault::unsupported(format!(
            "CSVWrite: width or precision {n} is past the {MAX_PAD} warpspec writes"
        ))),
        Err(_) => Err(malformed(n.to_string())),
    }
}

impl Field {
    /// `text` padded in UTF-16 units as Java counts them, so a character past the BMP counts
    /// twice
    fn pad(&self, text: String) -> String {
        let missing = self
            .width
            .map_or(0, |w| w.saturating_sub(text.encode_utf16().count()));
        let fill = " ".repeat(missing);
        if self.left {
            text + &fill
        } else {
            fill + &text
        }
    }
}

impl Shown {
    fn text(&self, argument: &str) -> String {
        match self {
            Self::Text => argument.to_string(),
            Self::True => "true".into(),
            Self::Hash => {
                let hash = argument
                    .encode_utf16()
                    .fold(0i32, |h, u| h.wrapping_mul(31).wrapping_add(i32::from(u)));
                format!("{:x}", hash as u32)
            }
        }
    }
}

/// `text` cut to `precision`, refused where Java might split a character past the BMP
fn cut(text: String, precision: Option<usize>, written: &str) -> R<String> {
    match precision {
        Some(_) if text.chars().any(|c| c.len_utf16() > 1) => Err(Fault::unsupported(format!(
            "the format {written} of {text:?}, which Java cuts in UTF-16 units, past what the interpreter reproduces"
        ))),
        Some(n) => Ok(text.chars().take(n).collect()),
        None => Ok(text),
    }
}

struct Arguments<'a> {
    params: &'a [String],
    /// The one the next conversion without an index takes
    next: usize,
    last: Option<usize>,
}

impl<'a> Arguments<'a> {
    fn take(&mut self, from: Source) -> Option<&'a str> {
        let at = match from {
            Source::Last => self.last?,
            Source::At(n) => n,
            Source::Next => {
                self.next += 1;
                self.next - 1
            }
        };
        self.last = Some(at);
        self.params.get(at).map(String::as_str)
    }
}

struct Chars<'a> {
    all: &'a [char],
    at: usize,
}

impl Chars<'_> {
    fn peek(&self) -> Option<char> {
        self.all.get(self.at).copied()
    }

    fn next(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += 1;
        Some(c)
    }

    fn since(&self, start: usize) -> String {
        self.all[start..self.at].iter().collect()
    }

    fn digits(&mut self) -> String {
        let from = self.at;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.at += 1;
        }
        self.since(from)
    }

    /// An explicit index counted from 0. Digits with no `$` after them are left to read as
    /// flags and a width
    fn index(&mut self) -> R<Option<usize>> {
        let from = self.at;
        let digits = self.digits();
        if digits.is_empty() || self.peek() != Some('$') {
            self.at = from;
            return Ok(None);
        }
        self.at += 1;
        // Java takes an index from 1 to its largest int
        match digits.parse::<i32>() {
            Ok(n) if n > 0 => Ok(Some(n as usize - 1)),
            _ => Err(malformed(format!(
                "Illegal format argument index = {digits}"
            ))),
        }
    }
}
