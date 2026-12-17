//! TLC's single-worker output for one finalization fixture (`tests/fixtures/finalize`), read
//! into what a test compares: the print lines in order, each printed state's variable lines,
//! the error lines and the closing counts. The same reader reads `warpspec tlc`'s output, so a
//! test compares like with like
#![allow(dead_code)]

use std::path::{Path, PathBuf};

/// The fixture directory `name`, with TLC's `tlc.out` and `tlc.exit` beside its spec and cfg
pub fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("tests/fixtures/finalize").is_dir())
        .expect("the repository root")
        .join("tests/fixtures/finalize")
        .join(name)
}

/// What one run printed, as the tests compare it
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Printed {
    /// The first line of each Print and PrintT, in the order the run printed them
    pub prints: Vec<String>,
    /// The variable lines of each state the trace printed, in order
    pub states: Vec<Vec<String>>,
    /// Each line starting with `Error: `, in order
    pub errors: Vec<String>,
    /// States generated, distinct states found and states left on the queue
    pub counts: Option<(u64, u64, u64)>,
    /// The prints and states in the order the run printed them: `P:` and a print's first
    /// line, or `S` for a state other than a lasso's closing stutter
    pub order: Vec<String>,
}

/// TLC's output and exit code for the fixture `name`
pub fn tlc(name: &str) -> (Printed, i32) {
    let dir = fixture(name);
    let out = std::fs::read_to_string(dir.join("tlc.out")).expect("TLC's output");
    let exit = std::fs::read_to_string(dir.join("tlc.exit")).expect("TLC's exit code");
    (read(&out), exit.trim().parse().expect("an exit code"))
}

/// Whether `line` starts a Print or PrintT line as TLC prints a value
fn is_print(line: &str) -> bool {
    ["<<", "\"", "{", "[", "TRUE", "FALSE"]
        .iter()
        .any(|p| line.starts_with(p))
        || line.parse::<i64>().is_ok()
}

/// The lines of `text` from TLC's `Starting...` on
pub fn read(text: &str) -> Printed {
    let mut out = Printed::default();
    let mut lines = text
        .lines()
        .skip_while(|l| !l.starts_with("Starting..."))
        .peekable();
    while let Some(line) = lines.next() {
        let initial = line.ends_with(" by the initial state:");
        if initial {
            out.errors.push(line.to_string());
        }
        if line.starts_with("State ") && line.ends_with(": Stuttering") {
            // a lasso closing by stuttering prints no variables, and no ALIAS is evaluated
            // for it
            out.states.push(Vec::new());
        } else if initial || (line.starts_with("State ") && line.contains(':')) {
            let mut vars = Vec::new();
            while let Some(v) = lines.next_if(|l| !l.is_empty()) {
                vars.push(v.to_string());
            }
            out.states.push(vars);
            out.order.push("S".into());
        } else if line == "Error: TLC threw an unexpected exception." {
            out.errors.push(line.to_string());
            // the exception's message, then the string an Assert gave it
            for rest in lines.by_ref() {
                if let Some(message) = rest.strip_prefix(": ") {
                    out.errors.push(message.to_string());
                    break;
                }
            }
            while lines
                .next_if(|l| l.starts_with('"') && l.ends_with('"') && l.matches('"').count() == 2)
                .is_some()
            {}
        } else if line.starts_with("Error: ") {
            out.errors.push(line.to_string());
        } else if let Some(counts) = counts(line) {
            out.counts = Some(counts);
        } else if is_print(line) {
            out.prints.push(line.to_string());
            out.order.push(format!("P:{line}"));
        }
    }
    out
}

/// `N states generated, M distinct states found, K states left on queue.`
fn counts(line: &str) -> Option<(u64, u64, u64)> {
    let words: Vec<&str> = line.split_whitespace().collect();
    match words.as_slice() {
        [
            g,
            "states",
            "generated,",
            d,
            "distinct",
            "states",
            "found,",
            q,
            "states",
            "left",
            "on",
            "queue.",
        ] => Some((g.parse().ok()?, d.parse().ok()?, q.parse().ok()?)),
        _ => None,
    }
}
