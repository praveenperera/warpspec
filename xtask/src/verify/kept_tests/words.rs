//! The words by which a test names a command or a file, and the sources they may still be in

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use color_eyre::eyre::Result;
use serde::Deserialize;

use super::inventory::Tree;

/// Fewer characters stand in any text
const SHORTEST: usize = 4;

/// Two words or more, a path or an option. One common word says too little to show that a thing
/// is gone
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(try_from = "String")]
pub(super) struct Phrase(String);

impl TryFrom<String> for Phrase {
    type Error = String;

    fn try_from(text: String) -> Result<Self, String> {
        let words = normal(&text);
        if words.len() < SHORTEST {
            Err(format!("{text:?} is shorter than {SHORTEST} characters"))
        } else if words.contains([' ', '/']) || words.starts_with("--") {
            Ok(Self(words))
        } else {
            Err(format!(
                "{text:?} is neither two words, a path nor an option"
            ))
        }
    }
}

impl fmt::Display for Phrase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.0)
    }
}

impl Phrase {
    /// Whether the command lines still accept each word, as `gpu-suite` while `clap` derives it
    /// from a variant `GpuSuite`. Other code may have the same names
    pub fn is_accepted(&self, commands: &BTreeSet<String>) -> bool {
        let plain = |name: &str| name.replace(['-', '_'], "").to_lowercase();
        let commands: BTreeSet<_> = commands.iter().map(|name| plain(name)).collect();
        self.0
            .split(' ')
            .all(|word| commands.contains(&plain(word)))
    }

    /// Whether `strings`, such as the arguments of a command, have it as whole words in a row
    pub fn is_in<'a>(&self, strings: impl Iterator<Item = &'a str>) -> bool {
        let said: Vec<_> = strings.map(normal).collect();
        format!(" {} ", said.join(" ")).contains(&format!(" {} ", self.0))
    }
}

/// The text of each tracked file that may use a command, and its path
#[derive(Debug, Default)]
pub(super) struct Sources(BTreeMap<String, String>);

impl Sources {
    /// Every tracked source, workflow and document. The changelog and recorded results say what
    /// was, but the lists of commands that still run are among those results
    pub fn at(root: &Path, commit: &str) -> Result<Self> {
        const ALL: [&str; 3] = [".", ":(exclude)CHANGELOG.md", ":(exclude)results"];
        const LISTS: &str = "results/kept-answers/*.toml";
        let mut texts = Tree::of_paths(root, commit, &ALL)?.texts()?;
        texts.extend(Tree::of_paths(root, commit, &[LISTS])?.texts()?);
        Ok(Self::of(texts))
    }

    pub fn of(texts: impl IntoIterator<Item = (String, String)>) -> Self {
        let read = |(path, text): (String, String)| {
            let words = format!("{} {}", normal(&path), normal(&text));
            (path, words)
        };
        Self(texts.into_iter().map(read).collect())
    }

    /// A source that has `phrase`, even inside longer words
    pub fn find(&self, phrase: &Phrase) -> Option<&str> {
        let has = |(_, words): &(&String, &String)| words.contains(&phrase.0);
        self.0.iter().find(has).map(|(path, _)| path.as_str())
    }
}

/// The words of `text` with one space between them, however lines, quotes and commas part them
fn normal(text: &str) -> String {
    let text = ["\\n", "\\r", "\\t"]
        .iter()
        .fold(text.to_owned(), |text, escape| text.replace(escape, " "));
    let words = text
        .split(|c: char| !c.is_alphanumeric() && !"-_./".contains(c))
        .map(|word| word.trim_matches(['.', '/']))
        .filter(|word| word.contains(char::is_alphanumeric));
    words.collect::<Vec<_>>().join(" ")
}
