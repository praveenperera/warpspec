use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase", from = "String")]
pub(crate) enum Printed {
    Atom(String),
    Interval { low: i64, high: i64 },
    Set(BTreeSet<Printed>),
    Function(Vec<Binding>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub(crate) struct Binding {
    key: Printed,
    value: Printed,
}

impl From<String> for Printed {
    fn from(text: String) -> Self {
        Self::parse(&text)
    }
}

impl Printed {
    pub(crate) fn parse(text: &str) -> Self {
        let text = text.trim();
        let mut parser = Parser(text);
        match parser.value() {
            Some(value) if parser.0.trim().is_empty() => value,
            _ => Self::Atom(text.into()),
        }
    }

    fn integer(&self) -> Option<i64> {
        let Self::Atom(s) = self else { return None };
        let n = s.parse::<i64>().ok()?;
        (n.to_string() == *s).then_some(n)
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

    fn function(mut pairs: Vec<Binding>) -> Option<Self> {
        pairs.sort_unstable_by(|a, b| a.key.cmp(&b.key));
        if pairs.windows(2).any(|w| w[0].key == w[1].key) {
            return None;
        }
        Some(Self::Function(pairs))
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
    Printed::parse(text).render()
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
            .take_while(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
            .count();
        let (word, rest) = self.0.split_at(n);
        self.0 = rest;
        (!word.is_empty()).then_some(word)
    }

    fn value(&mut self) -> Option<Printed> {
        if self.take("<<") {
            let mut index = 0usize;
            return Printed::function(self.list(">>", ",", |p| {
                index += 1;
                Some(Binding {
                    key: Printed::Atom(index.to_string()),
                    value: p.value()?,
                })
            })?);
        }
        if self.take("{") {
            return Some(Printed::set(self.list("}", ",", Self::value)?));
        }
        if self.take("[") {
            return Printed::function(self.list("]", ",", |p| {
                let name = p.word()?;
                if name.contains('-') || !p.take("|->") {
                    return None;
                }
                Some(Binding {
                    key: Printed::Atom(format!("\"{name}\"")),
                    value: p.value()?,
                })
            })?);
        }
        if self.take("(") {
            if self.take(")") {
                return None;
            }
            return Printed::function(self.list(")", "@@", |p| {
                let key = p.value()?;
                if !p.take(":>") {
                    return None;
                }
                Some(Binding {
                    key,
                    value: p.value()?,
                })
            })?);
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
        let word = self.word()?;
        if self.take("..") {
            let low = word.parse().ok()?;
            let high = self.word()?.parse().ok()?;
            return Some(if low > high {
                Printed::Set(BTreeSet::new())
            } else {
                Printed::Interval { low, high }
            });
        }
        Some(Printed::Atom(word.into()))
    }
}
