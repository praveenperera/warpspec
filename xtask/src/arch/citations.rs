//! Repository paths the rules and the docs cite

use std::fs;
use std::path::Path;

use super::report::{Found, RuleKind};
use super::rules::SINGLE_OWNERS;

pub(super) fn navigation(root: &Path, found: &mut Found) {
    for rule in SINGLE_OWNERS {
        for owner in rule.owners {
            if !root.join(owner).is_file() {
                found.at_path(
                    RuleKind::MissingSource,
                    Path::new(owner),
                    None,
                    format!(
                        "owns the {} job but is gone; update SINGLE_OWNERS in \
                         xtask/src/arch/rules.rs if the job moved",
                        rule.job
                    ),
                );
            }
        }
    }
    let doc = Path::new("AGENTS.md");
    let text = match fs::read_to_string(root.join(doc)) {
        Ok(text) => text,
        Err(e) => {
            found.at_path(RuleKind::MissingSource, doc, None, e.to_string());
            return;
        }
    };
    for (line, text) in text.lines().enumerate() {
        for word in text.split(|c: char| !c.is_ascii_alphanumeric() && !"/._-".contains(c)) {
            let path = word.trim_end_matches('.');
            let cited = path.split_once('/').is_some_and(|(dir, rest)| {
                !dir.is_empty()
                    && (root.join(dir).is_dir() || rest.contains('.') || rest.contains('/'))
            }) || matches!(
                Path::new(path).extension().and_then(|ext| ext.to_str()),
                Some("rs" | "md" | "toml" | "json" | "yml" | "yaml" | "py" | "sh" | "tla" | "cfg")
            );
            if cited && !root.join(path).exists() {
                found.at_path(
                    RuleKind::MissingSource,
                    doc,
                    Some(line + 1),
                    format!("cites missing path {path}"),
                );
            }
        }
    }
}
