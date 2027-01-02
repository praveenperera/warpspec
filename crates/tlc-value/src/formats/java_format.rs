//! Java's `String.format` over string arguments

use std::fmt;

use super::java_text::LINE_END;
use warpspec_value::error::{Fault, R};

/// The widest field and longest precision written. Java pads to gigabytes, which is refused
/// here rather than allocated
const MAX_PAD: usize = 1 << 20;

/// Why a template gives no text
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FormatFailure {
    /// Java throws this exception
    Thrown(FormatException),
    /// Java gives a text that is not written here
    Unwritten(String),
}

/// What Java's `Formatter` throws
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatException {
    /// The exception's fully qualified class
    pub class: &'static str,
    /// Its `getMessage()`
    pub message: String,
}

impl fmt::Display for FormatException {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

/// [`format_strings`], whose failure names CSVWrite, which a caller for another operator
/// replaces
pub fn java_format(template: &str, params: &[String]) -> R<String> {
    format_strings(template, params).map_err(|f| match f {
        FormatFailure::Thrown(e) => Fault::eval(format!("CSVWrite: {e}")),
        FormatFailure::Unwritten(why) => Fault::unsupported(format!("CSVWrite: {why}")),
    })
}

/// Java's `String.format(template, params)` for string parameters:
/// `%[index$][flags][width][.precision]conversion`, where `index` is a position and a `<` flag
/// takes the last one used. A string takes `s`, `b` (true) and `h` (its hash in hex), each
/// upper-cased as `S`, `B` and `H`; `%%` and `%n` take none. Java reads the whole template
/// before it formats anything, so what is wrong with a later specifier comes before an argument
/// an earlier one lacks
pub fn format_strings(template: &str, params: &[String]) -> Result<String, FormatFailure> {
    let mut pieces = Vec::new();
    let mut rest = template;
    while let Some((text, after)) = rest.split_once('%') {
        let (specifier, after) = Specifier::parse(after)?;
        pieces.push((text, specifier));
        rest = after;
    }
    let mut out = String::new();
    let mut arguments = Arguments {
        params,
        next: 0,
        last: None,
    };
    for (text, specifier) in &pieces {
        out.push_str(text);
        out.push_str(&specifier.format(&mut arguments)?);
    }
    out.push_str(rest);
    Ok(out)
}

fn thrown(class: &'static str, message: impl Into<String>) -> FormatFailure {
    FormatFailure::Thrown(FormatException {
        class,
        message: message.into(),
    })
}

fn unknown_conversion(c: impl fmt::Display) -> FormatFailure {
    thrown(
        "java.util.UnknownFormatConversionException",
        format!("Conversion = '{c}'"),
    )
}

fn bad_width(width: i32) -> FormatFailure {
    thrown("java.util.IllegalFormatWidthException", width.to_string())
}

fn bad_precision(precision: i32) -> FormatFailure {
    thrown(
        "java.util.IllegalFormatPrecisionException",
        precision.to_string(),
    )
}

/// The flags, in the order Java lists them
const FLAGS: &str = "-#+ 0,(<";

/// The flags of one specifier
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Flags(u8);

impl Flags {
    fn of(flags: &str) -> Self {
        flags.chars().fold(Self::default(), |all, c| {
            FLAGS.find(c).map_or(all, |i| Self(all.0 | 1 << i))
        })
    }

    fn has(self, flag: char) -> bool {
        self != self.without(flag)
    }

    fn without(self, flag: char) -> Self {
        Self(self.0 & !Self::of(flag.encode_utf8(&mut [0; 4])).0)
    }

    fn among(self, flags: &str) -> Self {
        Self(self.0 & Self::of(flags).0)
    }
}

impl fmt::Display for Flags {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, c) in FLAGS.chars().enumerate() {
            if self.0 & 1 << i != 0 {
                write!(f, "{c}")?;
            }
        }
        Ok(())
    }
}

/// One `%` specifier, checked as Java checks it
struct Specifier {
    /// The argument's position from 1, none where the specifier names none
    index: Option<i32>,
    flags: Flags,
    width: Option<i32>,
    precision: Option<i32>,
    /// `t` or `T` before the conversion of a date
    date: Option<char>,
    /// The conversion as written
    letter: char,
}

/// The digits `text` starts with, and what follows them
fn digits(text: &str) -> (&str, &str) {
    text.split_at(
        text.find(|c: char| !c.is_ascii_digit())
            .unwrap_or(text.len()),
    )
}

/// The conversion letter `text` starts with
fn conversion(text: &str) -> Option<(char, &str)> {
    let c = text.chars().next()?;
    (c.is_ascii_alphabetic() || c == '%').then(|| (c, &text[1..]))
}

impl Specifier {
    /// The specifier `text` starts with, after its `%`, and what follows it
    fn parse(text: &str) -> Result<(Self, &str), FormatFailure> {
        let Some(first) = text.chars().next() else {
            return Err(unknown_conversion('%'));
        };
        let malformed = || unknown_conversion(first);
        let (number, after) = digits(text);
        // digits with no `$` after them are a flag and a width
        let (index, text) = match after.strip_prefix('$') {
            Some(after) if !number.is_empty() => (Some(number), after),
            Some(_) | None => (None, text),
        };
        let (flags, text) = text.split_at(text.find(|c| !FLAGS.contains(c)).unwrap_or(text.len()));
        let (width, text) = digits(text);
        let (precision, text) = match text.strip_prefix('.').map(digits) {
            Some(("", _)) => return Err(malformed()),
            Some((number, after)) => (Some(number), after),
            None => (None, text),
        };
        let dated = (text.chars().next())
            .filter(|c| "tT".contains(*c))
            .and_then(|t| Some((Some(t), conversion(&text[1..])?)));
        let (date, (letter, after)) = match dated {
            Some(dated) => dated,
            None => (None, conversion(text).ok_or_else(malformed)?),
        };
        let index = match index.map(str::parse::<i32>) {
            Some(Ok(0)) => {
                return Err(thrown(
                    "java.util.IllegalFormatArgumentIndexException",
                    "Illegal format argument index = 0",
                ));
            }
            Some(Ok(n)) => Some(n),
            Some(Err(_)) => {
                return Err(thrown(
                    "java.util.IllegalFormatArgumentIndexException",
                    "Format argument index: (not representable as int)",
                ));
            }
            None => None,
        };
        let repeated = flags.char_indices().find(|(i, c)| flags[..*i].contains(*c));
        if let Some((_, c)) = repeated {
            return Err(thrown(
                "java.util.DuplicateFormatFlagsException",
                format!("Flags = '{c}'"),
            ));
        }
        let width = match width {
            "" => None,
            n => Some(n.parse().map_err(|_| bad_width(i32::MIN))?),
        };
        let precision = match precision.map(str::parse::<i32>) {
            Some(Ok(n)) => Some(n),
            Some(Err(_)) => return Err(bad_precision(i32::MIN)),
            None => None,
        };
        let flags = Flags::of(flags);
        let specifier = Self {
            // Java forgets the position where `<` takes the last argument instead, and where
            // the conversion takes none
            index: index
                .filter(|_| !flags.has('<') && (date.is_some() || !matches!(letter, '%' | 'n'))),
            flags,
            width,
            precision,
            date,
            letter,
        };
        specifier.check()?;
        Ok((specifier, after))
    }

    /// What `java.util.Formatter` checks of a specifier it read
    fn check(&self) -> Result<(), FormatFailure> {
        if self.date.is_some() {
            if let Some(p) = self.precision {
                return Err(bad_precision(p));
            }
            if !"HIklMNLQpsSTzZaAbBCdehjmyYrRcDF".contains(self.letter) {
                return Err(unknown_conversion(format_args!("t{}", self.letter)));
            }
            self.only("-<")?;
            return self.justified();
        }
        match self.letter {
            'b' | 'B' | 'h' | 'H' | 's' | 'S' => {
                if !matches!(self.letter, 's' | 'S') && self.flags.has('#') {
                    return Err(self.mismatch(Flags::of("#")));
                }
                self.justified()?;
                self.only("-#<")
            }
            'c' | 'C' => {
                if let Some(p) = self.precision {
                    return Err(bad_precision(p));
                }
                self.only("-<")?;
                self.justified()
            }
            'd' | 'o' | 'x' | 'X' => {
                self.numeric()?;
                if let Some(p) = self.precision {
                    return Err(bad_precision(p));
                }
                match self.letter {
                    'd' => self.only("-+ 0,(<"),
                    _ => self.only("-#+ 0(<"),
                }
            }
            'e' | 'E' | 'f' | 'g' | 'G' | 'a' | 'A' => {
                self.numeric()?;
                match self.letter {
                    'f' => Ok(()),
                    'a' | 'A' => self.only("-#+ 0<"),
                    'e' | 'E' => self.only("-#+ 0(<"),
                    _ => self.only("-+ 0,(<"),
                }
            }
            '%' | 'n' => {
                if let Some(p) = self.precision {
                    return Err(bad_precision(p));
                }
                let usable = if self.letter == '%' { "-" } else { "" };
                let illegal = self.flags.among(usable) != self.flags;
                match self.width {
                    Some(w) if self.letter == 'n' => Err(bad_width(w)),
                    _ if illegal => Err(self.illegal_flags()),
                    _ => self.justified(),
                }
            }
            c => Err(unknown_conversion(c)),
        }
    }

    /// The conversion as Java keeps it, where only a date's has a case
    fn kind(&self) -> char {
        match self.date {
            Some(_) => self.letter,
            None => self.letter.to_ascii_lowercase(),
        }
    }

    fn numeric(&self) -> Result<(), FormatFailure> {
        if self.width.is_none() && (self.flags.has('-') || self.flags.has('0')) {
            return Err(self.missing_width());
        }
        let both = |a, b| self.flags.has(a) && self.flags.has(b);
        if both('+', ' ') || both('-', '0') {
            return Err(self.illegal_flags());
        }
        Ok(())
    }

    /// A `-` needs a width
    fn justified(&self) -> Result<(), FormatFailure> {
        match self.width {
            None if self.flags.has('-') => Err(self.missing_width()),
            None | Some(_) => Ok(()),
        }
    }

    /// Fails on a flag not among `usable`
    fn only(&self, usable: &str) -> Result<(), FormatFailure> {
        let bad = Flags(self.flags.0 & !Flags::of(usable).0);
        match bad == Flags::default() {
            true => Ok(()),
            false => Err(self.mismatch(bad)),
        }
    }

    fn mismatch(&self, bad: Flags) -> FormatFailure {
        thrown(
            "java.util.FormatFlagsConversionMismatchException",
            format!("Conversion = {}, Flags = {bad}", self.kind()),
        )
    }

    fn illegal_flags(&self) -> FormatFailure {
        thrown(
            "java.util.IllegalFormatFlagsException",
            format!("Flags = '{}'", self.flags),
        )
    }

    fn missing_width(&self) -> FormatFailure {
        thrown("java.util.MissingFormatWidthException", self.to_string())
    }

    fn format(&self, arguments: &mut Arguments<'_>) -> Result<String, FormatFailure> {
        match self.letter {
            'n' if self.date.is_none() => return Ok(LINE_END.into()),
            '%' if self.date.is_none() => return self.pad("%".into()),
            _ => {}
        }
        let argument = arguments.take(self).ok_or_else(|| {
            thrown(
                "java.util.MissingFormatArgumentException",
                format!("Format specifier '{self}'"),
            )
        })?;
        let text = match self.kind() {
            's' if self.date.is_none() && !self.flags.has('#') => argument.to_string(),
            // `#` needs a Formattable, which no string is
            's' if self.date.is_none() => return Err(self.mismatch(Flags::of("#"))),
            'b' if self.date.is_none() => "true".into(),
            'h' if self.date.is_none() => hash(argument),
            kind => {
                return Err(thrown(
                    "java.util.IllegalFormatConversionException",
                    format!("{kind} != java.lang.String"),
                ));
            }
        };
        let text = self.cut(text)?;
        self.pad(match self.letter.is_ascii_uppercase() {
            true => text.to_uppercase(),
            false => text,
        })
    }

    /// `text` cut to the precision, where Java surely splits no character past the BMP
    fn cut(&self, text: String) -> Result<String, FormatFailure> {
        match self.precision {
            Some(_) if text.chars().any(|c| c.len_utf16() > 1) => {
                Err(FormatFailure::Unwritten(format!(
                    "the format {self} of {text:?}, which Java cuts in UTF-16 units, past what the interpreter reproduces"
                )))
            }
            Some(n) => Ok(text.chars().take(n.unsigned_abs() as usize).collect()),
            None => Ok(text),
        }
    }

    /// `text` padded in UTF-16 units as Java counts them, so a character past the BMP counts
    /// twice
    fn pad(&self, text: String) -> Result<String, FormatFailure> {
        let width = self.width.map_or(0, |w| w.unsigned_abs() as usize);
        if width > MAX_PAD {
            return Err(FormatFailure::Unwritten(format!(
                "width {width} is past the {MAX_PAD} warpspec writes"
            )));
        }
        let fill = " ".repeat(width.saturating_sub(text.encode_utf16().count()));
        Ok(match self.flags.has('-') {
            true => text + &fill,
            false => fill + &text,
        })
    }
}

/// The specifier as Java's `FormatSpecifier.toString` writes it, its flags in Java's order
impl fmt::Display for Specifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "%{}", self.flags)?;
        if let Some(n) = self.index {
            write!(f, "{n}$")?;
        }
        if let Some(n) = self.width {
            write!(f, "{n}")?;
        }
        if let Some(n) = self.precision {
            write!(f, ".{n}")?;
        }
        match self.date {
            Some('T') => write!(f, "T{}", self.letter.to_ascii_uppercase()),
            Some(t) => write!(f, "{t}{}", self.letter),
            None => write!(f, "{}", self.letter),
        }
    }
}

/// `argument.hashCode()` in hex
fn hash(argument: &str) -> String {
    let hash = argument
        .encode_utf16()
        .fold(0i32, |h, u| h.wrapping_mul(31).wrapping_add(i32::from(u)));
    format!("{:x}", hash as u32)
}

struct Arguments<'a> {
    params: &'a [String],
    /// The one the next conversion without an index takes
    next: usize,
    last: Option<usize>,
}

impl<'a> Arguments<'a> {
    fn take(&mut self, specifier: &Specifier) -> Option<&'a str> {
        let at = match specifier.index {
            _ if specifier.flags.has('<') => self.last?,
            Some(n) => n.unsigned_abs() as usize - 1,
            None => {
                self.next += 1;
                self.next - 1
            }
        };
        self.last = Some(at);
        self.params.get(at).map(String::as_str)
    }
}
