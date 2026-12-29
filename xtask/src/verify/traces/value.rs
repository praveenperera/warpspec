use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase", try_from = "String")]
pub(crate) enum Printed {
    Atom(String),
    Interval {
        low: i64,
        high: i64,
    },
    Set(BTreeSet<Printed>),
    Function(Vec<Binding>),
    Powerset(Box<Printed>),
    Product(Vec<Printed>),
    Functions {
        domain: Box<Printed>,
        range: Box<Printed>,
    },
    Records(Vec<Binding>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(crate) struct Binding {
    key: Printed,
    value: Printed,
}

impl TryFrom<String> for Printed {
    type Error = &'static str;

    fn try_from(text: String) -> Result<Self, Self::Error> {
        Self::parse(&text)
    }
}

impl Printed {
    pub(crate) fn parse(text: &str) -> Result<Self, &'static str> {
        let text = text.trim();
        let mut parser = Parser(text);
        match parser.value() {
            Some(value) if parser.0.trim().is_empty() => Ok(value),
            _ => Err("unsupported or incomplete printed TLA+ value"),
        }
    }

    fn integer(&self) -> Option<i64> {
        let Self::Atom(s) = self else { return None };
        let n = s.parse::<i64>().ok()?;
        (n.to_string() == *s).then_some(n)
    }

    fn set_operand(self) -> Option<Self> {
        match self {
            Self::Atom(_) | Self::Function(_) => None,
            Self::Interval { .. }
            | Self::Set(_)
            | Self::Powerset(_)
            | Self::Product(_)
            | Self::Functions { .. }
            | Self::Records(_) => Some(self),
        }
    }

    fn set(members: Vec<Self>) -> Self {
        let unique: BTreeSet<_> = members.into_iter().collect();
        if let Some((low, high)) =
            unique
                .iter()
                .try_fold((i64::MAX, i64::MIN), |(lo, hi), member| {
                    let n = member.integer()?;
                    Some((lo.min(n), hi.max(n)))
                })
            && low <= high
            && low.abs_diff(high) == (unique.len() - 1) as u64
        {
            return Self::Interval { low, high };
        }
        Self::Set(unique)
    }

    fn bindings(mut pairs: Vec<Binding>) -> Option<Vec<Binding>> {
        pairs.sort_unstable_by(|a, b| a.key.cmp(&b.key));
        if pairs.windows(2).any(|w| w[0].key == w[1].key) {
            return None;
        }
        Some(pairs)
    }

    fn render(&self) -> String {
        let set = |mut members: Vec<String>| {
            members.sort_unstable();
            format!("{{{}}}", members.join(", "))
        };
        match self {
            Self::Atom(s) => s.clone(),
            Self::Interval { low, high } if low.abs_diff(*high) < 256 => {
                set((*low..=*high).map(|n| n.to_string()).collect())
            }
            Self::Interval { low, high } => format!("{low}..{high}"),
            Self::Set(members) => set(members.iter().map(Self::render).collect()),
            Self::Powerset(base) => format!("SUBSET ({})", base.render()),
            Self::Product(sets) => format!(
                "({})",
                sets.iter()
                    .map(Self::render)
                    .collect::<Vec<_>>()
                    .join(r" \X ")
            ),
            Self::Functions { domain, range } => {
                format!("[{} -> {}]", domain.render(), range.render())
            }
            Self::Records(pairs) => {
                let fields: Vec<_> = pairs
                    .iter()
                    .map(|p| format!("{}: {}", p.key.render(), p.value.render()))
                    .collect();
                format!("[{}]", fields.join(", "))
            }
            Self::Function(pairs) => {
                let mut entries: Vec<_> = pairs.iter().collect();
                entries.sort_unstable_by_key(|p| p.key.integer());
                if entries
                    .iter()
                    .enumerate()
                    .all(|(i, p)| p.key.integer() == Some(i as i64 + 1))
                {
                    let elems: Vec<_> = entries.iter().map(|p| p.value.render()).collect();
                    return format!("<<{}>>", elems.join(", "));
                }
                let parts: Vec<_> = pairs
                    .iter()
                    .map(|p| format!("{} :> {}", p.key.render(), p.value.render()))
                    .collect();
                format!("({})", parts.join(" @@ "))
            }
        }
    }
}

pub fn canon_tla(text: &str) -> String {
    Printed::parse(text).map_or_else(|_| text.trim().to_owned(), |value| value.render())
}

struct Parser<'a>(&'a str);

impl<'a> Parser<'a> {
    fn take(&mut self, token: &str) -> bool {
        self.0 = self.0.trim_start();
        if let Some(rest) = self.0.strip_prefix(token) {
            self.0 = rest;
            true
        } else {
            false
        }
    }

    fn list<T>(
        &mut self,
        close: &str,
        separator: &str,
        mut item: impl FnMut(&mut Self) -> Option<T>,
    ) -> Option<Vec<T>> {
        let mut items = Vec::new();
        if !self.take(close) {
            loop {
                items.push(item(self)?);
                if self.take(close) {
                    break;
                }
                if !self.take(separator) {
                    return None;
                }
            }
        }
        Some(items)
    }

    fn word(&mut self) -> Option<&'a str> {
        self.0 = self.0.trim_start();
        let n = self
            .0
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let (word, rest) = self.0.split_at(n);
        self.0 = rest;
        (!word.is_empty()).then_some(word)
    }

    fn value(&mut self) -> Option<Printed> {
        let first = self.primary()?;
        if !self.take(r"\X") {
            return Some(first);
        }
        let mut factors = vec![first.set_operand()?];
        loop {
            factors.push(self.primary()?.set_operand()?);
            if !self.take(r"\X") {
                return Some(Printed::Product(factors));
            }
        }
    }

    fn bracket(&mut self) -> Option<Printed> {
        if self.take("]") {
            return Some(Printed::Function(Vec::new()));
        }
        let start = self.0;
        let separator = self
            .word()
            .and_then(|_| ["|->", ":"].into_iter().find(|sep| self.take(sep)));
        self.0 = start;
        if let Some(separator) = separator {
            let fields = Printed::bindings(self.list("]", ",", |p| {
                let name = p.word()?;
                if !p.take(separator) {
                    return None;
                }
                let value = p.value()?;
                let (key, value) = if separator == ":" {
                    (name.to_owned(), value.set_operand()?)
                } else {
                    (format!("\"{name}\""), value)
                };
                Some(Binding {
                    key: Printed::Atom(key),
                    value,
                })
            })?)?;
            return Some(if separator == ":" {
                Printed::Records(fields)
            } else {
                Printed::Function(fields)
            });
        }
        let domain = Box::new(self.value()?.set_operand()?);
        if !self.take("->") {
            return None;
        }
        let range = Box::new(self.value()?.set_operand()?);
        self.take("]")
            .then_some(Printed::Functions { domain, range })
    }

    fn parens(&mut self) -> Option<Printed> {
        let first = self.value()?;
        if self.take(")") {
            return Some(first);
        }
        let mut pairs = Vec::new();
        let mut key = first;
        loop {
            if !self.take(":>") {
                return None;
            }
            pairs.push(Binding {
                key,
                value: self.value()?,
            });
            if self.take(")") {
                return Some(Printed::Function(Printed::bindings(pairs)?));
            }
            if !self.take("@@") {
                return None;
            }
            key = self.value()?;
        }
    }

    fn primary(&mut self) -> Option<Printed> {
        if self.take("<<") {
            let mut index = 0usize;
            let pairs = self.list(">>", ",", |p| {
                index += 1;
                Some(Binding {
                    key: Printed::Atom(index.to_string()),
                    value: p.value()?,
                })
            })?;
            return Some(Printed::Function(Printed::bindings(pairs)?));
        }
        if self.take("{") {
            return Some(Printed::set(self.list("}", ",", Self::value)?));
        }
        if self.take("[") {
            return self.bracket();
        }
        if self.take("(") {
            return self.parens();
        }
        if self.0.starts_with('"') {
            let mut chars = self.0[1..].char_indices();
            while let Some((i, c)) = chars.next() {
                if c == '"' {
                    let (literal, rest) = self.0.split_at(i + 2);
                    self.0 = rest;
                    return Some(Printed::Atom(literal.into()));
                }
                if c == '\\' {
                    chars.next()?;
                }
            }
            return None;
        }
        let atom = self.atom()?;
        if atom == "SUBSET" {
            return Some(Printed::Powerset(Box::new(self.primary()?.set_operand()?)));
        }
        if self.take("..") {
            let low = atom.parse().ok()?;
            let high = self.atom()?.parse().ok()?;
            return Some(if low > high {
                Printed::Set(BTreeSet::new())
            } else {
                Printed::Interval { low, high }
            });
        }
        Some(Printed::Atom(atom))
    }

    fn atom(&mut self) -> Option<String> {
        if !self.take("-") {
            return Some(self.word()?.to_owned());
        }
        let n = format!("-{}", self.word()?);
        n.parse::<i64>().ok()?;
        Some(n)
    }
}
