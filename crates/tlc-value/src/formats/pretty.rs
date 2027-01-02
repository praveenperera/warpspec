//! Value text laid out to TLC's line width
//!
//! Port of TLC's `tlc2.pprint` (MIT License, Copyright (c) Microsoft Corporation)

/// Value text `v` formatted to 80 columns as TLC's `Values.ppr` (`tlc2.pprint.PrettyPrint.mypp`)
pub fn ppr(v: &str) -> String {
    mypp(v, 80)
}

/// What TLC writes for one `Print` or `PrintT` of the values whose text is `values`
/// (`TLC.Print`, `TLC.PrintT`): each laid out by [`ppr`], two spaces apart, so a value wider
/// than TLC's line takes several lines
pub fn print_text<S: AsRef<str>>(values: &[S]) -> String {
    values
        .iter()
        .map(|v| ppr(v.as_ref()))
        .collect::<Vec<_>>()
        .join("  ")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum K {
    Constant,
    Set,
    Sequence,
    Record,
    RecordPair,
    Function,
    FunctionPair,
    Subset,
}

struct Node {
    k: K,
    first: usize,
    last: usize,
    children: Vec<Node>,
}

impl Node {
    fn value(&self, s: &[char]) -> String {
        s[self.first..=self.last].iter().collect()
    }
    fn len(&self) -> usize {
        self.last + 1 - self.first
    }
}

fn mypp(v: &str, width: usize) -> String {
    let s: Vec<char> = v.chars().collect();
    if s.is_empty() {
        return v.to_string();
    }
    let Some(tree) = parse(&s, 0) else {
        return v.to_string();
    };
    if tree.last + 1 != s.len() {
        return v.to_string();
    }
    format(&s, &tree, width as isize, 0, "")
}

fn at(s: &[char], i: usize) -> Option<char> {
    s.get(i).copied()
}

fn skip_ws(s: &[char], mut i: usize) -> Option<usize> {
    while at(s, i)?.is_whitespace() {
        i += 1;
    }
    Some(i)
}

fn starts(s: &[char], i: usize, p: &str) -> bool {
    let p: Vec<char> = p.chars().collect();
    s.len() >= i + p.len() && s[i..i + p.len()] == p[..]
}

fn parse(s: &[char], i: usize) -> Option<Node> {
    let i = skip_ws(s, i)?;
    match at(s, i)? {
        '{' => list(s, i, K::Set, 1, '}', ","),
        '<' => {
            if !starts(s, i, "<<") {
                return None;
            }
            let mut n = list(s, i, K::Sequence, 2, '>', ",")?;
            if at(s, n.last + 1) != Some('>') {
                return None;
            }
            n.last += 1;
            Some(n)
        }
        '[' => list(s, i, K::Record, 1, ']', ","),
        '(' => list(s, i, K::Function, 1, ')', "@@"),
        _ if starts(s, i, "SUBSET") => {
            let j = skip_ws(s, i + 6)?;
            let e = parse(s, j)?;
            Some(Node {
                k: K::Subset,
                first: i,
                last: e.last,
                children: vec![e],
            })
        }
        _ => constant(s, i),
    }
}

fn list(s: &[char], i: usize, k: K, open: usize, close: char, sep: &str) -> Option<Node> {
    let mut last = skip_ws(s, i + open)?;
    let mut children = Vec::new();
    while at(s, last)? != close {
        let e = match k {
            K::Record => pair(s, last, K::RecordPair, "|->")?,
            K::Function => pair(s, last, K::FunctionPair, ":>")?,
            _ => parse(s, last)?,
        };
        last = skip_ws(s, e.last + 1)?;
        if starts(s, last, sep) {
            last += sep.chars().count();
        }
        last = skip_ws(s, last)?;
        children.push(e);
    }
    Some(Node {
        k,
        first: i,
        last,
        children,
    })
}

fn pair(s: &[char], i: usize, k: K, div: &str) -> Option<Node> {
    let a = parse(s, i)?;
    let mut last = skip_ws(s, a.last + 1)?;
    if !starts(s, last, div) {
        return None;
    }
    last = skip_ws(s, last + div.chars().count())?;
    let b = parse(s, last)?;
    Some(Node {
        k,
        first: i,
        last: b.last,
        children: vec![a, b],
    })
}

fn constant(s: &[char], i: usize) -> Option<Node> {
    let first = skip_ws(s, i)?;
    let mut last = first;
    let node = |last| {
        Some(Node {
            k: K::Constant,
            first,
            last,
            children: Vec::new(),
        })
    };
    if at(s, first)? == '"' {
        loop {
            last += 1;
            if at(s, last)? == '"' {
                break;
            }
        }
        return node(last);
    }
    if at(s, last)?.is_ascii_digit()
        && let Some(n) = interval(s, first)
    {
        return Some(n);
    }
    if at(s, last)? == '-' {
        last += 1;
        while at(s, last)?.is_ascii_digit() {
            last += 1;
            if last == s.len() {
                break;
            }
        }
        return node(last - 1);
    }
    if at(s, last)?.is_alphanumeric() {
        while at(s, last)?.is_alphanumeric() {
            last += 1;
            if last == s.len() {
                break;
            }
        }
        return node(last - 1);
    }
    None
}

fn interval(s: &[char], first: usize) -> Option<Node> {
    let mut last = first;
    if !at(s, last)?.is_ascii_digit() {
        return None;
    }
    while last < s.len() && s[last].is_ascii_digit() {
        last += 1;
    }
    if !starts(s, last, "..") {
        return None;
    }
    last += 2;
    if !at(s, last)?.is_ascii_digit() {
        return None;
    }
    while at(s, last)?.is_ascii_digit() {
        last += 1;
        if last == s.len() {
            break;
        }
    }
    Some(Node {
        k: K::Constant,
        first,
        last: last - 1,
        children: Vec::new(),
    })
}

fn format(s: &[char], v: &Node, width: isize, trailer: isize, pad: &str) -> String {
    if v.len() as isize <= width - trailer {
        return v.value(s);
    }
    match v.k {
        K::Constant | K::RecordPair | K::FunctionPair => v.value(s),
        K::Set => simple(s, v, width, trailer, pad, "{ ", " }", "  ", ","),
        K::Sequence => simple(s, v, width, trailer, pad, "<< ", " >>", "   ", ","),
        K::Subset => simple(s, v, width, trailer, pad, "SUBSET ", " ", " ", ","),
        K::Function => pairs(
            s,
            v,
            width,
            trailer,
            pad,
            ("( ", " )", "  ", " @@", " :>", "    "),
        ),
        K::Record => pairs(
            s,
            v,
            width,
            trailer,
            pad,
            ("[ ", " ]", "  ", ",", " |->", "    "),
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn simple(
    s: &[char],
    v: &Node,
    width: isize,
    trailer: isize,
    pad: &str,
    open: &str,
    close: &str,
    ipad: &str,
    sep: &str,
) -> String {
    let width = width - open.len().max(ipad.len()) as isize;
    let trailer = trailer + close.len() as isize;
    let pad = format!("{pad}{ipad}");
    let mut o = String::from(open);
    let n = v.children.len();
    for (i, c) in v.children.iter().enumerate() {
        if i + 1 < n {
            o += &format(s, c, width, sep.len() as isize, &pad);
            o += sep;
            o.push('\n');
            o += &pad;
        } else {
            o += &format(s, c, width, trailer, &pad);
        }
    }
    o + close
}

fn pairs(
    s: &[char],
    v: &Node,
    width: isize,
    trailer: isize,
    pad: &str,
    (open, close, ipad, sep, div, divpad): (&str, &str, &str, &str, &str, &str),
) -> String {
    let width = width - open.len().max(ipad.len()) as isize;
    let trailer = trailer + close.len() as isize;
    let pad = format!("{pad}{ipad}");
    let dp = format!("{pad}{divpad}");
    let (sepl, divl, dpl) = (
        sep.len() as isize,
        div.len() as isize,
        divpad.len() as isize,
    );
    let mut o = String::from(open);
    let n = v.children.len();
    for (i, p) in v.children.iter().enumerate() {
        let (a, b) = (&p.children[0], &p.children[1]);
        let (al, bl) = (a.len() as isize, b.len() as isize);
        if i + 1 < n {
            if al + divl + 1 + bl + sepl <= width {
                o += &format!("{}{div} {}{sep}\n{pad}", a.value(s), b.value(s));
            } else if al + divl <= width {
                o += &format!(
                    "{}{div}\n{dp}{}{sep}\n{pad}",
                    a.value(s),
                    format(s, b, width - dpl, sepl, &dp)
                );
            } else {
                o += &format!(
                    "{}{div}\n{dp}{}{sep}\n{pad}",
                    format(s, a, width, trailer + divl, &pad),
                    format(s, b, width - dpl, sepl, &dp)
                );
            }
        } else if al + divl + 1 + bl <= width - trailer {
            o += &format!("{}{div} {}", a.value(s), b.value(s));
        } else if al + divl <= width {
            o += &format!(
                "{}{div}\n{dp}{}",
                a.value(s),
                format(s, b, width - dpl, trailer, &dp)
            );
        } else {
            o += &format!(
                "{}{div}\n{dp}{}",
                format(s, a, width, trailer + divl, &pad),
                format(s, b, width - dpl, trailer, &dp)
            );
        }
    }
    o + close
}

#[cfg(test)]
mod tests {
    use super::{mypp, ppr};

    #[test]
    fn pretty_print_only_formats_complete_sequences() {
        for input in [
            "<function>",
            "<filter>",
            "<<>",
            "<<1>",
            "{<function>}",
            "{<<1>}",
            "<x1>>",
            "<<1>x",
        ] {
            assert_eq!(ppr(input), input);
            assert_eq!(mypp(input, 4), input);
        }
        assert_eq!(ppr("<<1, 2>>"), "<<1, 2>>");
        assert_eq!(mypp("<<1, 2>>", 4), "<< 1,\n   2 >>");
    }
    #[test]
    fn short_values_print_as_they_are() {
        assert_eq!(ppr("<<1, \"a\">>"), "<<1, \"a\">>");
        assert_eq!(ppr("[a |-> 1, b |-> {}]"), "[a |-> 1, b |-> {}]");
        // text that does not parse prints as it is
        assert_eq!(ppr("a_b"), "a_b");
    }

    #[test]
    fn long_values_wrap_at_80_columns_as_tlc_wraps_them() {
        let xs: Vec<String> = (1..=30).map(|i| (i * 1000).to_string()).collect();
        let v = format!("<<{}>>", xs.join(", "));
        let want: Vec<String> = xs
            .iter()
            .enumerate()
            .map(|(i, x)| {
                let lead = if i == 0 { "<< " } else { "   " };
                let tail = if i + 1 == xs.len() { " >>" } else { "," };
                format!("{lead}{x}{tail}")
            })
            .collect();
        assert_eq!(ppr(&v), want.join("\n"));
        let r = format!("[a |-> {v}, b |-> 2]");
        let got = ppr(&r);
        assert!(
            got.starts_with("[ a |->\n      << 1000,\n         2000,"),
            "{got}"
        );
        assert!(got.ends_with(" >>,\n  b |-> 2 ]"), "{got}");
    }
}
