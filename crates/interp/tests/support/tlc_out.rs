//! TLC's output for one finalization fixture (`tests/fixtures/finalize`), read into what a
//! test compares: the print lines in order, each printed state's variable lines, the error
//! lines and the closing counts, or the whole output. The same readers read `warpspec tlc`'s
//! output, so a test compares like with like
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

/// TLC's whole output and exit code for the fixture `name` checked with `workers` workers:
/// `tlc.w<workers>.out` where TLC printed otherwise with that many, else the single worker's,
/// which TLC printed with 2 and 4 workers too
pub fn tlc_whole(name: &str, workers: u32) -> (String, i32) {
    let dir = fixture(name);
    let (out, exit) = match dir.join(format!("tlc.w{workers}.out")) {
        own if own.is_file() => (own, dir.join(format!("tlc.w{workers}.exit"))),
        _ => (dir.join("tlc.out"), dir.join("tlc.exit")),
    };
    let text = std::fs::read_to_string(out).expect("TLC's output");
    let exit = std::fs::read_to_string(exit).expect("TLC's exit code");
    (text, exit.trim().parse().expect("an exit code"))
}

/// Lines `warpspec tlc` does not print as TLC does, none of them finalization's, which a
/// comparison of whole outputs leaves out of both sides: the trace-exploration spec TLC
/// writes and warpspec does not, the fingerprint-collision estimate and outdegree warpspec
/// does not compute, the progress and liveness phase lines, and the initial-states line,
/// which TLC prints before the first Next evaluation's prints and warpspec after them
const UNCOMPARED: &[&str] = &[
    "Trace exploration spec path: ",
    "  Estimates of the probability that TLC did not check all reachable states",
    "  because two distinct states had the same fingerprint:",
    "  calculated (optimistic):",
    "The average outdegree of the complete state graph",
    "Progress(",
    "Implied-temporal checking--",
    "Checking temporal properties for ",
    "Finished checking temporal properties ",
    "Finished computing initial states: ",
];

/// `text` as a comparison of whole outputs reads it: its lines from `Starting...` on, with
/// dates and the time taken made alike, each action label without its location (warpspec
/// names the action alone), and without the [`UNCOMPARED`] lines
pub fn whole(text: &str) -> Vec<String> {
    text.lines()
        .skip_while(|l| !l.starts_with("Starting..."))
        .filter(|l| !UNCOMPARED.iter().any(|u| l.starts_with(u)))
        .map(|l| {
            let l = undated(l);
            let l = match l.strip_prefix("Finished in ") {
                Some(rest) => match rest.split_once(" at ") {
                    Some((_, at)) => format!("Finished in T at {at}"),
                    None => l,
                },
                None => l,
            };
            unlocated(&l)
        })
        .collect()
}

/// `line` with each `YYYY-MM-DD HH:MM:SS` replaced by `DATE`, as the stored outputs have it
fn undated(line: &str) -> String {
    const SHAPE: &[u8] = b"dddd-dd-dd dd:dd:dd";
    let bytes = line.as_bytes();
    let mut out = String::new();
    let mut i = 0;
    while i < bytes.len() {
        let fits = bytes.len() - i >= SHAPE.len()
            && SHAPE.iter().zip(&bytes[i..]).all(|(s, b)| match s {
                b'd' => b.is_ascii_digit(),
                s => s == b,
            });
        if fits {
            out.push_str("DATE");
            i += SHAPE.len();
        } else {
            let c = line[i..].chars().next().expect("a char boundary");
            out.push(c);
            i += c.len_utf8();
        }
    }
    out
}

/// A state's header with its action label's location left out: `State 2: <Next line 5, col 9
/// to line 5, col 18 of module R>` as `State 2: <Next>`
fn unlocated(line: &str) -> String {
    if let Some((head, label)) = line.split_once(": <")
        && head.starts_with("State ")
        && let Some((name, _)) = label.split_once(" line ")
        && label.ends_with('>')
        && label.contains(" of module ")
    {
        return format!("{head}: <{name}>");
    }
    line.to_string()
}
