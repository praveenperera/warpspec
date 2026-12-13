//! Where the root module declares a variable or defines an operator, for diagnostics, read
//! from warpspec-syntax's tree of the module: only its top-level units count, so a LET's
//! local definitions and a proof's DEFINE never stand in for the module's own

use std::collections::HashMap;
use std::path::Path;

use warpspec_lir::gpu::Location;
use warpspec_syntax::Range;
use warpspec_syntax::ast::{DefKind, Unit};

/// The root module's top-level variables and definitions, and the file name diagnostics give
pub struct Source {
    file: String,
    /// The module's name
    module: String,
    variables: HashMap<String, Range>,
    definitions: HashMap<String, Range>,
    /// The right-hand side of each operator definition
    bodies: HashMap<String, Range>,
}

/// Where a definition's right-hand side lies, as TLC locates an action or a POSTCONDITION:
/// first and last line and column, counting from 1, and the module
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Span {
    pub begin_line: u32,
    pub begin_col: u32,
    pub end_line: u32,
    pub end_col: u32,
    pub module: String,
}

impl std::fmt::Display for Span {
    /// TLC's `line 8, col 9 to line 8, col 44 of module M`
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "line {}, col {} to line {}, col {} of module {}",
            self.begin_line, self.begin_col, self.end_line, self.end_col, self.module
        )
    }
}

impl Source {
    /// The spec at `path`, or `None` when it cannot be read or parsed (a position is a
    /// nicety, never a reason to fail)
    pub fn read(path: &Path) -> Option<Self> {
        let text = std::fs::read_to_string(path).ok()?;
        let stem = path.file_stem()?.to_string_lossy();
        let module = warpspec_syntax::parse(&stem, &text).ok()?;
        let (mut variables, mut definitions, mut bodies) =
            (HashMap::new(), HashMap::new(), HashMap::new());
        for unit in &module.units {
            match unit {
                Unit::Variables { names, .. } => {
                    for n in names {
                        variables.entry(n.name.to_string()).or_insert(n.range);
                    }
                }
                Unit::Def(d) => {
                    definitions
                        .entry(d.name.name.to_string())
                        .or_insert(d.name.range);
                    if let DefKind::Op { body, .. } = &d.kind {
                        bodies.entry(d.name.name.to_string()).or_insert(body.range);
                    }
                }
                _ => {}
            }
        }
        Some(Self {
            file: path.display().to_string(),
            module: stem.to_string(),
            variables,
            definitions,
            bodies,
        })
    }

    fn at(&self, r: &Range) -> Location {
        Location {
            file: self.file.clone(),
            line: r.begin_line,
            column: r.begin_col,
        }
    }

    /// Where `VARIABLE` or `VARIABLES` names `name`
    pub fn variable(&self, name: &str) -> Option<Location> {
        self.variables.get(name).map(|r| self.at(r))
    }

    /// Where the module defines `name` at its top level: `name ==`, `name(p, q) ==` or
    /// `name[x \in S] ==`
    pub fn definition(&self, name: &str) -> Option<Location> {
        self.definitions.get(name).map(|r| self.at(r))
    }

    /// Where the right-hand side of the root module's operator `name` lies
    pub fn body(&self, name: &str) -> Option<Span> {
        self.bodies.get(name).map(|r| Span {
            begin_line: r.begin_line,
            begin_col: r.begin_col,
            end_line: r.end_line,
            end_col: r.end_col,
            module: self.module.clone(),
        })
    }
}

/// Where the spec at `path`, or another module in its directory, first writes `needle`
/// outside a comment, for a refusal that names an operator call rather than a definition
pub fn call_site(path: &Path, needle: &str) -> Option<Location> {
    let mut files = vec![path.to_path_buf()];
    let dir = path
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if let Ok(dir) = std::fs::read_dir(dir) {
        let mut others: Vec<_> = dir
            .filter_map(|e| Some(e.ok()?.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "tla") && p != path)
            .collect();
        others.sort();
        files.extend(others);
    }
    files.into_iter().find_map(|f| {
        let text = uncommented(&std::fs::read_to_string(&f).ok()?);
        let at = text.find(needle)?;
        let line = text[..at].matches('\n').count() as u32 + 1;
        let column = (at - text[..at].rfind('\n').map_or(0, |i| i + 1)) as u32 + 1;
        Some(Location {
            file: f.display().to_string(),
            line,
            column,
        })
    })
}

/// `text` with its comments blanked, keeping every other byte where it was
fn uncommented(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = b.to_vec();
    let (mut i, mut depth) = (0, 0usize);
    while i < b.len() {
        if b[i..].starts_with(b"(*") {
            depth += 1;
            out[i] = b' ';
            out[i + 1] = b' ';
            i += 2;
        } else if depth > 0 && b[i..].starts_with(b"*)") {
            depth -= 1;
            out[i] = b' ';
            out[i + 1] = b' ';
            i += 2;
        } else if depth == 0 && b[i..].starts_with(b"\\*") {
            while i < b.len() && b[i] != b'\n' {
                out[i] = b' ';
                i += 1;
            }
        } else {
            if depth > 0 && b[i] != b'\n' && b[i].is_ascii() {
                out[i] = b' ';
            }
            i += 1;
        }
    }
    String::from_utf8(out).unwrap_or_else(|_| text.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_top_level_declarations_and_definitions() {
        let dir = std::env::temp_dir().join(format!("ws-locate-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("Spec.tla");
        std::fs::write(
            &path,
            "---- MODULE Spec ----\nEXTENDS Naturals\nVARIABLES x,\n  box\n\n\
             Inc(n) == n + 1\nf[i \\in 1..2] == i\nLive == <>(x = Inc(1))\n\
             R == LET r == [IN |-> 1]\n         Hidden == r.IN\n     IN Hidden\n\
             THEOREM T == x = x\n  <1>1. DEFINE Proved == 1\n  <1> QED\n\
             Hidden2 == 2\n====\n",
        )
        .unwrap();
        let src = Source::read(&path).expect("parses");
        let loc = |l: Option<Location>| l.map(|l| (l.line, l.column));
        assert_eq!(loc(src.variable("x")), Some((3, 11)));
        assert_eq!(loc(src.variable("box")), Some((4, 3)));
        assert_eq!(loc(src.variable("Inc")), None);
        assert_eq!(loc(src.variable("n")), None);
        assert_eq!(loc(src.definition("Inc")), Some((6, 1)));
        assert_eq!(loc(src.definition("f")), Some((7, 1)));
        assert_eq!(loc(src.definition("Live")), Some((8, 1)));
        assert_eq!(loc(src.definition("x")), None);
        // a LET's local definitions, even past a record field named IN, and a proof's
        // DEFINE are not the module's
        assert_eq!(loc(src.definition("R")), Some((9, 1)));
        assert_eq!(loc(src.definition("r")), None);
        assert_eq!(loc(src.definition("Hidden")), None);
        assert_eq!(loc(src.definition("Proved")), None);
        assert_eq!(loc(src.definition("Hidden2")), Some((15, 1)));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn finds_a_call_outside_comments() {
        let dir = std::env::temp_dir().join(format!("ws-call-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("Spec.tla");
        std::fs::write(
            &path,
            "---- MODULE Spec ----\n\\* TLCGet(\"level\") here is a comment\n(* and TLCGet(\"level\") *)\nInv == TLCGet(\"level\") < 3\n====\n",
        )
        .unwrap();
        let at = call_site(&path, "TLCGet(\"level\")").expect("found");
        assert_eq!((at.line, at.column), (4, 8));
        assert!(call_site(&path, "PrintT").is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
