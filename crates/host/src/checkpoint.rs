//! Pause and resume for the CPU searches. `--checkpoint DIR` saves the search at level
//! boundaries, at most every `--checkpoint-interval` seconds and whenever SIGINT or SIGTERM
//! asks the run to pause, and `--recover DIR` continues a saved search to the end
//!
//! A checkpoint is what a level boundary holds: the totals, the visited set as fingerprints
//! and the next level's states, packed in the model's own words each (`Spec::words`, without
//! the padding a model the drivers run at a wider width has). The fingerprints do not depend
//! on how the run kept them, so a checkpoint of the plain table, of the compact set or of the
//! spill tier's runs resumes under any of the three, and a generated model's checkpoint
//! resumes whether rustc or Cranelift compiled the model. `DIR/manifest.json` names the one valid
//! checkpoint; its data sits in `DIR/ckpt-<seq>/`, written first under a `.tmp` name, synced
//! and renamed, before a new manifest replaces the old one by a rename. A run killed while it
//! saves leaves the last committed checkpoint whole, and the next save removes what it left.
//! One run at a time holds `DIR/lock`. The manifest carries its own checksum and the model's
//! identity (a hash of its generated code, which covers the spec, the cfg and every generator
//! flag, and its layout), and `--recover` refuses a checkpoint of another model. The compact
//! set is saved bucket for bucket, so it comes back exactly as it was when the bucket count is
//! the same, and decodes to fingerprints for any other set. Counterexample traces need nothing
//! saved: as in every run, the trace search explores the model again from Init (`trace.rs`)

use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value, json};

use crate::Totals;
use crate::cset;
use crate::generated::{CSet, FpKey, FpTable, InternHooks, ModelCode, Spec, par_over};
use crate::spill::{as_bytes, as_bytes_mut, decode};

const MANIFEST: &str = "manifest.json";
const LOCK: &str = "lock";
const FORMAT: &str = "warpspec-checkpoint";
const VERSION: u64 = 1;
/// The format version of a checkpoint whose visited set holds 128-bit keys
/// ([`Kind::WideKeys`]): a runner that reads only version 1 refuses it rather than take each
/// key's two words for two 64-bit fingerprints
const WIDE_VERSION: u64 = 2;
/// The interned-value arena's snapshot in a data directory, for a model whose states hold
/// handles into it
const ARENA: &str = "arena.bin";
/// Words one read or write of a data file moves: 8 MiB
const BLOCK: usize = 1 << 20;
/// Seconds between checkpoints without `--checkpoint-interval`
const DEFAULT_INTERVAL: u64 = 300;
/// Testing hook: pause, as a signal would, at the first level boundary at this depth or deeper
const PAUSE_AT_DEPTH: &str = "TLAGPU_PAUSE_AT_DEPTH";

/// `--checkpoint`, `--checkpoint-interval` and `--recover`, as the command line gives them
#[derive(clap::Args, Clone, Debug, Default)]
pub struct CheckpointArgs {
    /// Save the search into DIR at level boundaries, every --checkpoint-interval seconds and
    /// when SIGINT or SIGTERM asks the run to pause (a second SIGINT stops it at once). A
    /// paused run exits 3 and resumes with --recover DIR. CPU safety search only
    #[arg(long, value_name = "DIR")]
    pub checkpoint: Option<PathBuf>,
    /// Least seconds between checkpoints; 0 saves every level [default: 300]
    #[arg(long, value_name = "SECS")]
    pub checkpoint_interval: Option<u64>,
    /// Resume the search the checkpoint in DIR saved, and keep checkpointing into DIR unless
    /// --checkpoint names another directory
    #[arg(long, value_name = "DIR")]
    pub recover: Option<PathBuf>,
}

impl CheckpointArgs {
    pub fn active(&self) -> bool {
        self.checkpoint.is_some() || self.recover.is_some()
    }

    /// Checks the flags alone, touching no file
    pub fn validate(&self) -> Result<()> {
        if self.checkpoint_interval.is_some() && !self.active() {
            bail!("--checkpoint-interval spaces the checkpoints --checkpoint or --recover saves; it needs one of them");
        }

        Ok(())
    }
}

/// How the run keeps its visited set, recorded for the report; any of them resumes any other
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Plain,
    Compact,
    Spill,
}

impl Mode {
    fn name(self) -> &'static str {
        match self {
            Mode::Plain => "plain",
            Mode::Compact => "compact",
            Mode::Spill => "spill",
        }
    }
}

/// A word-at-a-time checksum of a data file, to catch a file that changed after it was saved
#[derive(Clone, Copy)]
struct Sum(u64);

impl Sum {
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }

    fn add(&mut self, words: &[u64]) {
        for &w in words {
            self.0 = (self.0 ^ w).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
        }
    }
}

/// FNV-1a of `bytes`, which identifies a model's code and checks a manifest
pub(crate) fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3))
}

/// `v` as compact JSON with every object's keys in order, which the manifest's checksum
/// covers: a runner whose serde_json keeps insertion order and one that sorts keys then agree
/// on the same manifest, and the sorted form is what a sorting runner always wrote
fn canonical(v: &Value) -> String {
    match v {
        Value::Object(o) => {
            let mut keys: Vec<&String> = o.keys().collect();
            keys.sort();
            let fields: Vec<String> = keys.iter().map(|k| format!("{}:{}", Value::String((*k).clone()), canonical(&o[k.as_str()]))).collect();
            format!("{{{}}}", fields.join(","))
        }
        Value::Array(a) => format!("[{}]", a.iter().map(canonical).collect::<Vec<_>>().join(",")),
        v => v.to_string(),
    }
}

/// The lines a model without a VIEW has that the generator emitted before VIEW support,
/// which `source_hash` leaves out so that such a model's checkpoints still resume. The
/// `INIT_EVAL_ERROR` line is hashed as any other: it came with the `fault` function, which
/// changed every model's code, so no older model's checkpoint resumes past it either way
const NO_VIEW_LINES: [&[u8]; 2] = [b"pub const INIT_ERROR: bool = false;", b"pub const VIEW: bool = false;"];

/// The declaration of a model whose initial states and effects come in the order `INIT`
/// lists them, which every model had before the generator recorded Init's order (`INIT_AT`).
/// `source_hash` leaves it out, with the blank line the generator writes after it, so that
/// such a model's checkpoints still resume; a model whose order differs hashes its places
const EMPTY_INIT_AT: &[u8] = b"pub const INIT_AT: &[u32] = &[];";

/// The declarations of whether `invariants_hold` fails with one code only, which the
/// generator added after checkpoints were first saved. Each follows from the invariants' own
/// code and only picks how a failure is settled after the search, never the states a run
/// explores, so `source_hash` leaves them out, with the blank line after them, and a model's
/// checkpoints from before them still resume
const INV_ONE_CODE_LINES: [&[u8]; 2] = [b"pub const INV_ONE_CODE: bool = false;", b"pub const INV_ONE_CODE: bool = true;"];

/// The start of the declaration of the used bits of a one-word model's own key, which the
/// generator added after checkpoints were first saved. It says only which visited set a plain
/// search may keep, never which states it explores, so `source_hash` leaves it out, with the
/// blank line after it, and a model's checkpoints from before it still resume
const DENSE_KEY_BITS_LINE: &[u8] = b"pub const DENSE_KEY_BITS: u32 = ";

/// The `live` items a model checks nothing with that the generator emitted once it followed
/// TLC's liveness solutions: an initial-predicate check and an atom fault that both give 0, and
/// no solutions. `source_hash` leaves each out, with the blank line after it, so that a model
/// whose items are these keeps the identity it had before them and its checkpoints still resume
const EMPTY_LIVE_ITEMS: [&[&[u8]]; 4] = [
    &[b"    pub fn init(s: &State, out: &mut [u64]) -> u32 {", b"        0", b"    }"],
    &[b"    pub fn atom_fault(s: &State, t: &State, k: u32) -> u32 {", b"        0", b"    }"],
    &[b"    pub const SOLUTIONS: &[(&[u32], &[u32], usize, &[&[u32]])] = &[", b"    ];"],
    &[b"    pub const SAFETY_SINKS: &[u32] = &[];"],
];

/// The first lines of the two functions the generator emitted once `--fp128` keyed a run on
/// a second hash, each after `#[inline(always)]`. A 64-bit run never calls them, so
/// `source_hash` leaves each out of its identity through its closing brace, with the blank
/// line after it, and a model's checkpoints from before them still resume ([`SecondHash`])
const SECOND_HASH_ITEMS: [&[u8]; 2] = [b"fn fmix_hi(mut x: u64) -> u64 {", b"pub fn fingerprint_hi(s: &State) -> u64 {"];

/// Whether a model's identity hashes the functions of its second hash: a 64-bit run leaves them
/// out, as it never calls them, so its checkpoints from before them still resume, and a 128-bit
/// run keeps them, since its saved keys are only the keys of a run whose second hash is the same
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SecondHash {
    Left,
    Kept,
}

/// Lines of the second-hash function that starts at `rest[0]`'s attribute, through its
/// closing brace; 0 when `rest` does not start one
fn second_hash_item(rest: &[std::borrow::Cow<'_, [u8]>]) -> usize {
    if rest.len() < 2 || rest[0].as_ref() != b"#[inline(always)]" || !SECOND_HASH_ITEMS.contains(&rest[1].as_ref()) {
        return 0;
    }
    rest.iter().position(|l| l.as_ref() == b"}").map_or(0, |end| end + 1)
}

/// The fault-stage flags every model declares since the generator told a CONSTRAINT's or an
/// ACTION_CONSTRAINT's error from Next's (generator contract 7), and the standard-module flag
/// it declares since it told a module's error from its evaluator's (generator contract 9),
/// which `source_hash` leaves out so that a model that raises none keeps the identity it had
/// before them
const FAULT_STAGE_LINES: [&[u8]; 6] = [
    b"pub const FAULT_CONSTRAINT: u32 = 4;",
    b"pub const FAULT_ACTION_CONSTRAINT: u32 = 8;",
    b"pub const FAULT_PRUNING: u32 = FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT;",
    b"#[allow(dead_code)] pub const FAULT_MODULE: u32 = 16;",
    b"#[allow(dead_code)] pub const FAULT_UNDEFINED: u32 = 32;",
    b"#[allow(dead_code)] pub const FAULT_UNKNOWN: u32 = 64;",
];

/// The flags a `fault` code carries beside a standard module's, undefined-identifier, or
/// unclassified evaluation error, which `source_hash` leaves out: they say how a fault is
/// reported, never which states the search explores, and a search saves a checkpoint only at
/// a level no fault stopped, so a model that differs from an older one only in them resumes
/// that one's checkpoints
const FAULT_EXTRA_FLAGS: [&[u8]; 3] =
    [b" | FAULT_MODULE", b" | FAULT_UNDEFINED", b" | FAULT_UNKNOWN"];

/// `line` without any [`FAULT_EXTRA_FLAGS`]
fn without_module_flag(line: &[u8]) -> std::borrow::Cow<'_, [u8]> {
    if !FAULT_EXTRA_FLAGS
        .iter()
        .any(|f| line.windows(f.len()).any(|w| w == *f))
    {
        return std::borrow::Cow::Borrowed(line);
    }
    let mut out = Vec::with_capacity(line.len());
    let mut rest = line;
    'outer: while !rest.is_empty() {
        for f in FAULT_EXTRA_FLAGS {
            if let Some(after) = rest.strip_prefix(f) {
                rest = after;
                continue 'outer;
            }
        }
        out.push(rest[0]);
        rest = &rest[1..];
    }
    std::borrow::Cow::Owned(out)
}

/// The trace module's `overflows` lines that gained the cursor a slot started from (generator
/// contract 7), each with the line the generator wrote before; `source_hash` hashes the older
/// line in its place, as the cursor feeds only the trace's decoding of a pruned successor
const OVERFLOW_CURSOR_LINES: [(&[u8], &[u8]); 5] = [
    (
        b"    pub fn overflows<F: FnMut(u32, u32, u64, &[u64])>(s: &State, cuts: bool, mut f: F) {",
        b"    pub fn overflows<F: FnMut(u32, u32, u64)>(s: &State, cuts: bool, mut f: F) {",
    ),
    (b"                    f(k, super::fault(s, &mut t, k), site, &[]);", b"                    f(k, super::fault(s, &mut t, k), site);"),
    (b"                    f(k, super::FAULT_OVERFLOW, super::TRUNCATED_SITE, &[]);", b"                    f(k, super::FAULT_OVERFLOW, super::TRUNCATED_SITE);"),
    (
        b"                        f(k, super::fault(s, &mut t, k, &mut at), site, &from);",
        b"                        f(k, super::fault(s, &mut t, k, &mut at), site);",
    ),
    (b"                        f(k, super::FAULT_OVERFLOW, super::TRUNCATED_SITE, &from);", b"                        f(k, super::FAULT_OVERFLOW, super::TRUNCATED_SITE);"),
];

/// The `INIT_AT` declaration `source_hash` leaves out of a model whose places `at` rise:
/// its kept states, then its pruned failures, come in the order a model without places lists
/// them, and the places count only the initial states Init generated between them that the
/// CONSTRAINT pruned and that fail nothing. Those places matter only to a run inside Init,
/// which a checkpoint, saved after Init, never resumes, so such a model's checkpoints from
/// before `INIT_AT` still resume. None for places out of that order, which are hashed
fn skipped_only_init_at(at: &[u32]) -> Option<String> {
    at.is_sorted_by(|a, b| a < b).then(|| format!("pub const INIT_AT: &[u32] = &[{}];", at.iter().map(u32::to_string).collect::<Vec<_>>().join(", ")))
}

/// The hash of a generated model's code, whose places in Init's order are `init_at`: its
/// lines without comments, since the header names the spec and cfg by path, and the same
/// files elsewhere give the same model
fn source_hash(src: &[u8], init_at: &[u32], second: SecondHash) -> u64 {
    let skipped = skipped_only_init_at(init_at);
    let legacy = |l: &[u8]| l == EMPTY_INIT_AT || INV_ONE_CODE_LINES.contains(&l) || l.starts_with(DENSE_KEY_BITS_LINE) || skipped.as_deref().is_some_and(|d| l == d.as_bytes());
    let lines: Vec<std::borrow::Cow<'_, [u8]>> = src
        .split(|&b| b == b'\n')
        .filter(|l| !l.trim_ascii_start().starts_with(b"//") && !NO_VIEW_LINES.contains(l) && !FAULT_STAGE_LINES.contains(l))
        .map(|l| OVERFLOW_CURSOR_LINES.iter().find(|(new, _)| *new == l).map_or(l, |(_, old)| *old))
        .map(without_module_flag)
        .collect();
    let mut code: Vec<&[u8]> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let rest = &lines[i..];
        let skip = match EMPTY_LIVE_ITEMS.iter().find(|item| rest.len() >= item.len() && rest.iter().zip(item.iter()).all(|(a, b)| a.as_ref() == *b)) {
            Some(item) => item.len(),
            None => match (second, second_hash_item(rest)) {
                (SecondHash::Left, n) if n > 0 => n,
                _ => usize::from(legacy(lines[i].as_ref())),
            },
        };
        if skip == 0 {
            code.push(lines[i].as_ref());
            i += 1;
            continue;
        }
        i += skip;
        if lines.get(i).is_some_and(|l| l.is_empty()) {
            i += 1;
        }
    }
    fnv(&code.join(&b'\n'))
}

/// Restore the former copy of a single invariant only for the exact forwarding body.
/// Keep the original check in the hash too, including every binding and failure code
fn inline_invariant(src: &str) -> Option<String> {
    const HOLD: &str = "\npub fn invariants_hold(s: &State, p: &Params) -> u32 {\n";
    const FAILED: &str = "\npub fn invariant_failed(s: &State, p: &Params, k: u32) -> u32 {\n";
    const CALL: &str = "    if k == 1 {\n        return invariants_hold(s, p);\n    }\n";
    let (before, failed) = src.split_once(FAILED)?;
    let after = failed.strip_prefix(CALL)?;
    if !after.starts_with("    0\n}\n") { return None; }
    let (_, hold) = before.split_once(HOLD)?;
    let (body, tail) = hold.split_once("    0\n}")?;
    if !tail.is_empty() && !tail.starts_with('\n') { return None; }
    let mut old = String::from(before);
    old.push_str(FAILED);
    let mut lines = body.split_inclusive('\n').peekable();
    while let Some(line) = lines.next_if(|l| l.starts_with("    let ")) {
        old.push_str(line);
    }
    if lines.peek().is_some() {
        old.push_str("    if k == 1 {\n");
        for line in lines {
            old.push_str("    ");
            old.push_str(line);
        }
        old.push_str("    }\n");
    }
    old.push_str(after);
    Some(old)
}

/// Both comparisons must read the same temporary before eager and lazy bounds agree
fn signed_bounds<'a>(expr: &'a str, join: &str) -> Option<(&'a str, bool)> {
    let inner = expr.strip_prefix('(').and_then(|e| e.strip_suffix(')')).filter(|e| wrapped(e));
    let (left, right) = inner.unwrap_or(expr).strip_prefix("((-2147483648i64) <= ")?
        .strip_suffix(" <= 2147483647i64)")?.split_once(join)?;
    let index = left.strip_prefix('v')?;
    (left == right && !index.is_empty() && index.bytes().all(|b| b.is_ascii_digit()))
        .then_some((left, inner.is_some()))
}

/// Restore the signed bounds and the invariant copy before trying older generator formats
fn prior_source(src: &str) -> String {
    let expanded = inline_invariant(src);
    let mut old = String::new();
    for line in expanded.as_deref().unwrap_or(src).split_inclusive('\n') {
        if let Some(check) = line.trim_start().strip_prefix("if !((")
            && let Some((expr, _)) = check.split_once(")) { ")
            && signed_bounds(expr, ") & (").is_some()
        {
            old.push_str(&line.replacen(") & (", ") && (", 1));
        } else {
            old.push_str(line);
        }
    }
    old
}

/// The fork diagnostic and action indices describe a failure, past the last saved level
fn legacy_source(src: &str) -> String {
    let mut old = String::new();
    for line in src.split_inclusive('\n') {
        let body = line.trim_start_matches(' ');
        let indent = &line[..line.len() - body.len()];
        if body.starts_with("pub const TLC_ACTION_IDS: &[u32] = &[") { continue; }
        let translated = match body {
            "if wide && c != OVERFLOW {\n" => "if wide {\n",
            "if r & 3 == super::OVERFLOW {\n" => "if r & 3 == super::OVERFLOW || (r & 3 != super::DISABLED && r >> 2 == 0) {\n",
            "let site = t[0];\n" => "let site = if r & 3 == super::OVERFLOW { t[0] } else { super::FORK_SITE };\n",
            "} else if r & 3 != super::DISABLED && r >> 2 == 0 {\n" |
            "f(k, super::FAULT_OVERFLOW, super::FORK_SITE, &[]);\n" => continue,
            _ => body,
        };
        old.push_str(indent);
        if translated.starts_with("let v")
            && let Some((binding, expr)) = translated.split_once(" = (")
            && (binding.ends_with(": i64") || binding.ends_with(": bool"))
            && let Some(expr) = expr.strip_suffix(");\n")
            && wrapped(expr)
        {
            old.push_str(&format!("{binding} = {expr};\n"));
        } else if let Some(check) = translated.strip_prefix("if !((")
            && let Some((expr, rest)) = check.split_once(")) { ")
            && wrapped(expr)
        {
            // signed arithmetic used one conjunction for the two TLC integer bounds
            if let Some((v, nested)) = signed_bounds(expr, ") && (") {
                let (open, close) = if nested { ("(", ")") } else { ("", "") };
                old.push_str(&format!("if !(({open}-2147483648i64 <= {v} && {v} <= 2147483647i64{close})) {{ {rest}"));
                continue;
            }
            if expr.starts_with('v') && (expr.contains(" >= ") || expr.contains(" <= ")) {
                old.push_str(&format!("if !({expr}) {{ {rest}"));
            } else {
                old.push_str(translated);
            }
        } else {
            old.push_str(translated);
        }
    }
    old
}

/// Compare complete historical spellings only when the current hash did not match
fn previous_hash_matches<P: Spec>(saved: &Value) -> bool {
    let ModelCode::Generated(src) = P::meta().code else { return false };
    let Ok(src) = std::str::from_utf8(src) else { return false };
    let at = match P::meta().init_replay {
        crate::generated::InitReplay::Indexed(at) => at,
        crate::generated::InitReplay::AllBeforeFirstCheck => &[],
    };
    let second = if P::Fp::BITS == 64 { SecondHash::Left } else { SecondHash::Kept };
    let matches = |s: &str| saved == &format!("{:016x}", source_hash(s.as_bytes(), at, second));
    let prior = prior_source(src);
    (prior != src && matches(&prior)) || (second == SecondHash::Left && matches(&legacy_source(&prior)))
}

/// Only strip the enclosing pair when the expression inside it balances independently
fn wrapped(expr: &str) -> bool {
    let mut open = 0usize;
    for b in expr.bytes() {
        match b {
            b'(' => open += 1,
            b')' if open == 0 => return false,
            b')' => open -= 1,
            b'"' | b'\\' => return false,
            _ => {}
        }
    }
    open == 0
}

/// What must match between the run that saved a checkpoint and the one that resumes it;
/// `deadlock` is whether the run checks deadlock, which `--no-deadlock` turns off. Nothing in
/// it depends on how the model was compiled (its name in the runner, or the width the drivers
/// pad its states to), so a generated model's checkpoint resumes under any CPU backend
fn identity<P: Spec>(deadlock: bool) -> Value {
    let mut id = json!({
        "source_hash": format!("{:016x}", match P::meta().code {
            ModelCode::Generated(src) => source_hash(
                src,
                match P::meta().init_replay {
                    crate::generated::InitReplay::Indexed(at) => at,
                    crate::generated::InitReplay::AllBeforeFirstCheck => &[],
                },
                if P::Fp::BITS == 64 { SecondHash::Left } else { SecondHash::Kept },
            ),
            // a library's bytes, whatever built them, are the model it runs
            ModelCode::Library(hash) => hash,
        }),
        "state_words": P::words(),
        "invariants": P::meta().invariant_names,
        "check_deadlock": deadlock,
        "init_generated": P::meta().init_generated,
        "little_endian": cfg!(target_endian = "little"),
    });
    if P::meta().symmetry {
        id["symmetry_frontier_order"] = json!("bfs-1-worker");
    }
    // a 64-bit run writes nothing new, so a checkpoint saved before `--fp128` still resumes
    if P::Fp::BITS != 64 {
        id[FINGERPRINT_BITS] = json!(P::Fp::BITS);
    }
    id
}

/// The identity's width of the keys the visited set holds, absent for 64
const FINGERPRINT_BITS: &str = "fingerprint_bits";

/// The width of the keys a checkpoint's identity says its visited set holds
fn fingerprint_bits(id: &Value) -> Option<u64> {
    match id.get(FINGERPRINT_BITS) {
        None => Some(64),
        Some(v) => v.as_u64(),
    }
}

/// A saved data file: its name in the checkpoint's data directory, its length and checksum
#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    name: String,
    words: u64,
    sum: u64,
}

impl Entry {
    fn to_json(&self) -> Value {
        json!({"file": self.name, "words": self.words, "sum": format!("{:016x}", self.sum)})
    }

    fn parse(v: &Value) -> Option<Self> {
        let name = v.get("file")?.as_str()?;
        // a file name of the checkpoint's own, never a path out of its directory
        if name.is_empty() || name.contains(['/', '\\']) || name.starts_with('.') {
            return None;
        }

        Some(Self { name: name.to_string(), words: v.get("words")?.as_u64()?, sum: u64::from_str_radix(v.get("sum")?.as_str()?, 16).ok()? })
    }
}

/// A data file being written
pub(crate) struct Out {
    file: BufWriter<File>,
    name: String,
    words: u64,
    sum: Sum,
    /// For states the drivers pad: the padded width, the model's own, and how far into the
    /// current padded state the words put so far reach; only the model's own words are saved
    trim: Option<(usize, usize, usize)>,
}

impl Out {
    fn create(dir: &Path, name: String) -> Result<Self> {
        let path = dir.join(&name);
        let file = File::create(&path).map_err(|e| eyre!("checkpoint {}: {e}", path.display()))?;
        Ok(Self { file: BufWriter::with_capacity(1 << 20, file), name, words: 0, sum: Sum::new(), trim: None })
    }

    pub(crate) fn put(&mut self, words: &[u64]) -> Result<()> {
        let Some((w, own, mut at)) = self.trim else { return self.put_words(words) };
        let mut rest = words;
        while !rest.is_empty() {
            let n = rest.len().min(w - at);
            let keep = own.saturating_sub(at).min(n);
            self.put_words(&rest[..keep])?;
            at = (at + n) % w;
            rest = &rest[n..];
        }
        self.trim = Some((w, own, at));
        Ok(())
    }

    fn put_words(&mut self, words: &[u64]) -> Result<()> {
        self.sum.add(words);
        self.file.write_all(as_bytes(words))?;
        self.words += words.len() as u64;
        Ok(())
    }

    fn finish(self) -> Result<Entry> {
        let file = self.file.into_inner().map_err(|e| e.into_error())?;
        file.sync_all()?;
        Ok(Entry { name: self.name, words: self.words, sum: self.sum.0 })
    }
}

/// How a segment of the visited set holds its fingerprints
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// Distinct fingerprints in no order
    Keys,
    /// Distinct 128-bit fingerprints in no order, two words a key, low word first
    WideKeys,
    /// Distinct fingerprints in ascending order, as a spill run holds them
    Sorted,
    /// The words of a compact set of this many buckets, which `cset::Geo::keys` decodes
    Buckets(u64),
}

impl Kind {
    /// Words one key of such a segment takes once read
    pub(crate) fn key_words(self) -> usize {
        match self {
            Kind::WideKeys => 2,
            Kind::Keys | Kind::Sorted | Kind::Buckets(_) => 1,
        }
    }
}

/// One file of the visited set
#[derive(Clone, Debug)]
pub(crate) struct Segment {
    entry: Entry,
    pub(crate) kind: Kind,
}

impl Segment {
    /// Words the file holds: one a key, or `cset::WORDS` a bucket
    pub(crate) fn words(&self) -> u64 {
        self.entry.words
    }

    fn to_json(&self) -> Value {
        let mut v = self.entry.to_json();
        match self.kind {
            Kind::Keys => v["kind"] = json!("keys"),
            Kind::WideKeys => v["kind"] = json!("keys128"),
            Kind::Sorted => v["kind"] = json!("sorted"),
            Kind::Buckets(nb) => {
                v["kind"] = json!("buckets");
                v["buckets"] = json!(nb);
            }
        }

        v
    }

    fn parse(v: &Value) -> Option<Self> {
        let entry = Entry::parse(v)?;
        let kind = match v.get("kind")?.as_str()? {
            "keys" => Kind::Keys,
            "keys128" if entry.words % 2 == 0 => Kind::WideKeys,
            "sorted" => Kind::Sorted,
            "buckets" => {
                let nb = v.get("buckets")?.as_u64()?;
                if !(cset::MIN_NB..=1 << 32).contains(&nb) || entry.words != nb * cset::WORDS as u64 {
                    return None;
                }

                Kind::Buckets(nb)
            }
            _ => return None,
        };
        Some(Self { entry, kind })
    }
}

/// A checkpoint's data, written into its staging directory
pub(crate) struct Stage {
    dir: PathBuf,
    visited: Vec<Segment>,
    frontier: Option<(Entry, u64)>,
    /// The model's own words per state, which the frontier saves of each state
    words: usize,
}

impl Stage {
    /// Writes one segment of the visited set through `f`
    pub(crate) fn visited(&mut self, kind: Kind, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let mut out = Out::create(&self.dir, format!("visited-{}.bin", self.visited.len()))?;
        f(&mut out)?;
        self.visited.push(Segment { entry: out.finish()?, kind });
        Ok(())
    }

    /// Writes the next level's states, `w` words each, through `f`
    pub(crate) fn frontier(&mut self, w: usize, f: impl FnOnce(&mut Out) -> Result<()>) -> Result<()> {
        let own = self.words;
        let mut out = Out::create(&self.dir, "frontier.bin".to_string())?;
        if own > w {
            bail!("checker error: states of {own} words held in {w}");
        }
        if own < w {
            out.trim = Some((w, own, 0));
        }
        f(&mut out)?;
        if out.trim.is_some_and(|(_, _, at)| at != 0) || out.words % own as u64 != 0 {
            bail!("checker error: a frontier of {} words does not hold whole states of {own} words", out.words);
        }

        let states = out.words / own as u64;
        self.frontier = Some((out.finish()?, states));
        Ok(())
    }
}

/// A committed checkpoint, read back for `--recover`
pub(crate) struct Loaded {
    /// The directory `--recover` named
    from: PathBuf,
    /// The committed data directory's name in `from`
    name: String,
    data: PathBuf,
    seq: u64,
    pub(crate) tot: Totals,
    visited: Vec<Segment>,
    frontier: Entry,
    pub(crate) states: u64,
    /// The model's own words per state, which the frontier holds of each
    words: usize,
    seconds: f64,
    /// The arena snapshot's length and FNV-1a, for a model whose states hold interned handles
    arena: Option<(u64, u64)>,
}

impl Loaded {
    pub(crate) fn segments(&self) -> &[Segment] {
        &self.visited
    }

    /// Calls `f` with the words of `seg` in blocks of whole buckets, then checks they are what
    /// was saved
    pub(crate) fn read(&self, seg: &Segment, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        self.read_entry(&seg.entry, f)
    }

    /// Calls `f` with the 64-bit fingerprints of `seg` in blocks, decoding a compact set's
    /// buckets; a segment of 128-bit keys is refused, as no 64-bit set can hold them
    pub(crate) fn read_keys(&self, seg: &Segment, threads: usize, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        if seg.kind.key_words() != 1 {
            bail!("--recover {}: the checkpoint's visited set holds 128-bit fingerprints, which this run's set does not; resume with --fp128", self.from.display());
        }
        self.read_keys_of(seg, threads, f)
    }

    /// Calls `f` with the keys of `seg` in blocks of whole keys, `seg.kind.key_words()` words
    /// each, decoding a compact set's buckets
    fn read_keys_of(&self, seg: &Segment, threads: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let words = seg.kind.key_words();
        let Kind::Buckets(nb) = seg.kind else { return self.read_entry_in(&seg.entry, BLOCK / words * words, f) };
        let g = cset::Geo::new(nb);
        let mut j0 = 0;
        self.read(seg, |words| {
            let n = (words.len() / cset::WORDS) as u64;
            let keys = decode(&g, j0, n, |b| std::array::from_fn(|k| words[(b - j0) as usize * cset::WORDS + k]), threads);
            j0 += n;
            f(&keys)
        })
    }

    /// Calls `f` with the frontier's packed states, `w` words each with the words past the
    /// model's own zero, in blocks of whole states
    pub(crate) fn read_frontier(&self, w: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let own = self.words;
        if own == w {
            return self.read_entry_in(&self.frontier, BLOCK / w * w, f);
        }
        if own > w {
            bail!("checker error: states of {own} words held in {w}");
        }
        let mut wide = Vec::with_capacity(BLOCK / own * w);
        self.read_entry_in(&self.frontier, BLOCK / own * own, |words| {
            wide.clear();
            for s in words.chunks_exact(own) {
                wide.extend_from_slice(s);
                wide.resize(wide.len() + (w - own), 0);
            }
            f(&wide)
        })
    }

    fn read_entry(&self, e: &Entry, f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        self.read_entry_in(e, BLOCK, f)
    }

    fn read_entry_in(&self, e: &Entry, block: usize, mut f: impl FnMut(&[u64]) -> Result<()>) -> Result<()> {
        let path = self.data.join(&e.name);
        let mut r = BufReader::with_capacity(1 << 20, File::open(&path).map_err(|err| eyre!("--recover {}: {err}", path.display()))?);
        let mut sum = Sum::new();
        let mut left = e.words;
        let mut buf = vec![0u64; block.max(1)];
        while left > 0 {
            let n = left.min(buf.len() as u64) as usize;
            r.read_exact(as_bytes_mut(&mut buf[..n])).map_err(|err| eyre!("--recover {}: {err}", path.display()))?;
            sum.add(&buf[..n]);
            f(&buf[..n])?;
            left -= n as u64;
        }

        if sum.0 != e.sum || r.read(&mut [0u8])? != 0 {
            bail!("--recover {}: {} is corrupt: its contents differ from what the checkpoint saved", self.from.display(), path.display());
        }

        Ok(())
    }
}

/// What a level boundary does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    Go,
    Save,
    Pause,
}

/// A run's checkpointing: where it saves, when, and the checkpoint it resumed from
pub(crate) struct Session {
    dir: PathBuf,
    report_dir: NonEmpty,
    interval: Duration,
    last: Instant,
    started: Instant,
    seq: u64,
    /// The depth of the checkpoint `dir` holds when this run saved it or resumed from it
    saved_depth: Option<u64>,
    pause_at: Option<u64>,
    saves: u64,
    save_s: f64,
    mode: Mode,
    identity: Value,
    /// The model's own words per state
    words: usize,
    /// The model's arena, saved with each checkpoint, when its states hold interned handles
    intern: Option<InternHooks>,
    resume: Option<Loaded>,
    /// `--recover`'s directory and depth, for the report
    resumed: Option<(NonEmpty, u64)>,
    prior_s: f64,
    /// The data directory `dir/manifest.json` names, which no save may touch
    committed: Option<String>,
    /// `dir/lock`, and `--recover`'s when it is another directory, held for the whole run
    _locks: Vec<File>,
}

/// Set by SIGINT or SIGTERM: pause at the next level boundary
static PAUSE: AtomicBool = AtomicBool::new(false);
/// What a second Ctrl-C prints as it stops the run
#[cfg(any(unix, windows))]
const STOPPED: &str = "\nstopped by a second Ctrl-C before the next checkpoint; the last one is kept\n";

#[cfg(unix)]
extern "C" fn on_signal(sig: libc::c_int) {
    // a second Ctrl-C stops the run at once; SIGTERM may arrive twice from a supervisor
    // signalling the whole process group, so it only ever pauses
    if PAUSE.swap(true, Ordering::SeqCst) && sig == libc::SIGINT {
        let msg = STOPPED.as_bytes();
        // SAFETY: write and _exit are async-signal-safe, and msg outlives the call
        unsafe {
            libc::write(2, msg.as_ptr().cast(), msg.len());
            libc::_exit(130);
        }
    }
}

#[cfg(unix)]
fn install_handlers() {
    for sig in [libc::SIGINT, libc::SIGTERM] {
        // SAFETY: the handler only touches an atomic and calls _exit, both async-signal-safe
        unsafe { libc::signal(sig, on_signal as extern "C" fn(libc::c_int) as libc::sighandler_t) };
    }
}

#[cfg(windows)]
unsafe extern "system" fn on_ctrl(kind: u32) -> windows_sys::core::BOOL {
    use windows_sys::Win32::System::Console::{CTRL_BREAK_EVENT, CTRL_C_EVENT};
    if kind != CTRL_C_EVENT && kind != CTRL_BREAK_EVENT {
        return 0;
    }

    if PAUSE.swap(true, Ordering::SeqCst) && kind == CTRL_C_EVENT {
        eprint!("{STOPPED}");
        std::process::exit(130);
    }

    1
}

#[cfg(windows)]
fn install_handlers() {
    // SAFETY: the handler only touches an atomic or exits the process
    unsafe { windows_sys::Win32::System::Console::SetConsoleCtrlHandler(Some(on_ctrl), 1) };
}

#[cfg(not(any(unix, windows)))]
fn install_handlers() {}

/// Syncs a directory's entries to disk, so a rename or a new entry in it outlives a crash; on
/// Windows `rename` writes through instead
fn sync_dir(dir: &Path) -> Result<()> {
    #[cfg(unix)]
    File::open(dir)?.sync_all()?;
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

/// Renames `from` to `to` in `dir`, replacing a file `to`, and returns once the rename is on
/// disk
fn rename(from: &Path, to: &Path, dir: &Path) -> Result<()> {
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        use windows_sys::Win32::Storage::FileSystem::{MOVEFILE_REPLACE_EXISTING, MOVEFILE_WRITE_THROUGH, MoveFileExW};
        // the raw call gets no long-path handling from std, so it gets `\\?\` paths, which
        // must be absolute and normalized as `absolute` leaves them
        let wide = |p: &Path| -> Result<Vec<u16>> {
            let abs = std::path::absolute(p)?;
            let text = abs.to_string_lossy();
            // `\\server\share\x` becomes `\\?\UNC\server\share\x`, and `C:\x` becomes `\\?\C:\x`
            let (prefix, skip) = if text.starts_with(r"\\?\") {
                ("", 0)
            } else if text.starts_with(r"\\") {
                (r"\\?\UNC", 1)
            } else {
                (r"\\?\", 0)
            };
            Ok(prefix.encode_utf16().chain(abs.as_os_str().encode_wide().skip(skip)).chain([0]).collect())
        };
        // a directory cannot be renamed with MOVEFILE_REPLACE_EXISTING
        let flags = if from.is_dir() { MOVEFILE_WRITE_THROUGH } else { MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH };
        let (src, dst) = (wide(from)?, wide(to)?);
        // SAFETY: both paths are NUL-terminated wide strings that outlive the call
        if unsafe { MoveFileExW(src.as_ptr(), dst.as_ptr(), flags) } == 0 {
            bail!("rename {} to {}: {}", from.display(), to.display(), std::io::Error::last_os_error());
        }

        let _ = dir;
        Ok(())
    }

    #[cfg(not(windows))]
    {
        fs::rename(from, to)?;
        sync_dir(dir)
    }
}

/// Whether `name` is one the checkpoint's saves write: `ckpt-<seq>` or `ckpt-<seq>.tmp`
fn ours(name: &str) -> bool {
    let seq = name.strip_prefix("ckpt-").map(|s| s.strip_suffix(".tmp").unwrap_or(s));
    seq.is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
}

/// Takes `dir/lock` for this run, creating `dir` and any missing parents durably
fn lock(dir: &Path, flag: &str) -> Result<File> {
    let made = |e: std::io::Error| eyre!("{flag} {}: {e}", dir.display());
    // each directory this creates is an entry in its parent, which must reach the disk too
    let absent: Vec<&Path> = dir.ancestors().take_while(|a| !a.as_os_str().is_empty() && !a.exists()).collect();
    fs::create_dir_all(dir).map_err(made)?;
    for a in absent.iter().rev() {
        let parent = a.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        sync_dir(parent).map_err(|e| eyre!("{flag} {}: {e}", parent.display()))?;
    }

    let path = dir.join(LOCK);
    let f = fs::OpenOptions::new().create(true).truncate(false).write(true).open(&path).map_err(|e| eyre!("{flag} {}: {e}", path.display()))?;
    match try_lock(&f) {
        Ok(true) => Ok(f),
        Ok(false) => bail!("{flag} {}: another run is using this checkpoint directory", dir.display()),
        Err(e) => bail!("{flag} {}: {e}", path.display()),
    }
}

/// Takes the exclusive lock std's `File::try_lock` takes, without needing its Rust 1.89, and
/// says whether it got it
fn try_lock(f: &File) -> std::io::Result<bool> {
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd;
        // SAFETY: the descriptor is open for the call, and flock touches nothing else
        if unsafe { libc::flock(f.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } == 0 {
            return Ok(true);
        }

        let e = std::io::Error::last_os_error();
        if e.kind() == std::io::ErrorKind::WouldBlock { Ok(false) } else { Err(e) }
    }

    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle;
        use windows_sys::Win32::Foundation::{ERROR_IO_PENDING, ERROR_LOCK_VIOLATION};
        use windows_sys::Win32::Storage::FileSystem::{LOCKFILE_EXCLUSIVE_LOCK, LOCKFILE_FAIL_IMMEDIATELY, LockFileEx};
        // SAFETY: OVERLAPPED is plain data, all zeros locks from offset 0
        let mut at = unsafe { std::mem::zeroed() };
        // SAFETY: the handle is open for the call, and `at` outlives it
        if unsafe { LockFileEx(f.as_raw_handle(), LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY, 0, u32::MAX, u32::MAX, &mut at) } != 0 {
            return Ok(true);
        }

        let e = std::io::Error::last_os_error();
        let held = [ERROR_LOCK_VIOLATION, ERROR_IO_PENDING].map(|c| Some(c as i32));
        if held.contains(&e.raw_os_error()) { Ok(false) } else { Err(e) }
    }

    #[cfg(not(any(unix, windows)))]
    {
        let _ = f;
        Ok(true)
    }
}

use warpspec_abi::wire::{Arena, CheckpointManifest, CheckpointTotals, NonEmpty};

/// The checkpoint `dir/manifest.json` names, checked against the model `id` and its files.
/// Returns whether `totals.init` was absent (a checkpoint written before `init` was recorded),
/// so `Session::open` can recover it from the loaded model once its arena is restored
fn load<P: Spec>(dir: &Path, id: &Value) -> Result<(Loaded, bool)> {
    let bad = |why: &str| eyre!("--recover {}: {why}", dir.display());
    let text = match fs::read(dir.join(MANIFEST)) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(bad(&format!("no checkpoint here ({MANIFEST} is missing); --checkpoint DIR saves one")));
        }
        Err(e) => return Err(bad(&format!("{MANIFEST}: {e}"))),
    };
    let m: Value = serde_json::from_slice(&text).map_err(|e| bad(&format!("{MANIFEST} is corrupt or truncated ({e})")))?;
    if m.get("format").and_then(Value::as_str) != Some(FORMAT) {
        return Err(bad(&format!("{MANIFEST} is not a warpspec checkpoint")));
    }

    let version = m.get("version").and_then(Value::as_u64);
    match version {
        Some(VERSION | WIDE_VERSION) => {}
        v => return Err(bad(&format!("checkpoint format version {} is not this build's {VERSION}", v.map_or("?".to_string(), |v| v.to_string())))),
    }

    let mut body = m.clone();
    let sum = body.as_object_mut().and_then(|o| o.remove("checksum"));
    if sum.as_ref().and_then(Value::as_str) != Some(format!("{:016x}", fnv(canonical(&body).as_bytes())).as_str()) {
        return Err(bad(&format!("{MANIFEST} is corrupt: its contents do not match its checksum")));
    }

    let saved = m.get("identity").ok_or_else(|| bad(&format!("{MANIFEST} has no model identity")))?;
    // the width before the model: a 128-bit identity hashes the second hash a 64-bit one
    // leaves out, so a run at the other width would otherwise read as another model
    match (fingerprint_bits(saved), fingerprint_bits(id)) {
        (Some(n), Some(m)) if n == m => {}
        (Some(n), Some(m)) => {
            let how = if m > 64 { "without" } else { "with" };
            return Err(bad(&format!("the checkpoint keys its visited set on {n}-bit fingerprints and this run on {m}; resume {how} --fp128")));
        }
        _ => return Err(bad(&format!("{MANIFEST} is corrupt: its {FINGERPRINT_BITS} is not a width"))),
    }
    if let Some(obj) = id.as_object() {
        // the model's own identity first: the deadlock check differs only between runs of one
        // model
        let (run, model): (Vec<_>, Vec<_>) = obj.iter().filter(|(k, _)| *k != FINGERPRINT_BITS).partition(|(k, _)| *k == "check_deadlock");
        for (k, want) in model.into_iter().chain(run) {
            let got = saved.get(k).unwrap_or(&Value::Null);
            if got != want {
                if k == "source_hash" && previous_hash_matches::<P>(got) { continue; }
                let why = match k.as_str() {
                    "source_hash" => "the checkpoint is of a different model: the spec, its cfg, a generator flag such as --int-bits or the --lib library differs from the run that saved it".to_string(),
                    "check_deadlock" => format!("the run that saved the checkpoint had deadlock checking {got}, and this one has it {want}; resume with --no-deadlock exactly when the saving run had it"),
                    "symmetry_frontier_order" => "the checkpoint was saved without deterministic SYMMETRY frontier ordering and cannot be resumed safely; start a fresh check".to_string(),
                    _ => format!("the checkpoint is of a different model: its {k} is {got}, this model's is {want}"),
                };
                return Err(bad(&why));
            }
        }
    }

    let parse = || -> Option<(Loaded, bool)> {
        let body: CheckpointManifest = serde_json::from_value(body).ok()?;
        let t = body.totals;
        let init_missing = t.init.is_none();
        let tot = Totals { init: t.init.unwrap_or_default(), gen_all: t.generated_all, gen_in: t.generated_in_model, distinct: t.distinct, depth: t.depth, widest: t.widest_level };
        let data = body.data.as_str();
        if !ours(data) || data.ends_with(".tmp") {
            return None;
        }

        let visited = body.visited.iter().map(Segment::parse).collect::<Option<Vec<_>>>()?;
        // the version says whether the keys are 128-bit, and so does every segment
        if version != Some(version_of(&visited)) {
            return None;
        }
        let f = &body.frontier;
        Some((
            Loaded {
                from: dir.to_path_buf(),
                name: data.to_string(),
                data: dir.join(data),
                seq: body.seq,
                tot,
                visited,
                frontier: Entry::parse(f)?,
                states: f.get("states")?.as_u64()?,
                words: usize::try_from(id.get("state_words")?.as_u64()?).ok().filter(|&w| w > 0)?,
                seconds: body.milliseconds as f64 / 1000.0,
                arena: match body.intern {
                    None => None,
                    Some(a) => Some((a.bytes, u64::from_str_radix(a.fnv.as_str(), 16).ok()?)),
                },
            },
            init_missing,
        ))
    };
    let (l, init_missing) = parse().ok_or_else(|| bad(&format!("{MANIFEST} is corrupt: a field is missing or malformed")))?;
    if l.frontier.words != l.states * id["state_words"].as_u64().unwrap_or(0) {
        return Err(bad(&format!("{MANIFEST} is corrupt: its frontier's length does not match its states")));
    }

    // a truncated or missing file fails here, before the run starts; contents are checked as
    // they are read
    for e in l.visited.iter().map(|s| &s.entry).chain([&l.frontier]) {
        let path = l.data.join(&e.name);
        let len = fs::metadata(&path).map_err(|err| bad(&format!("{}: {err}", path.display())))?.len();
        if len != e.words * 8 {
            return Err(bad(&format!("{} is truncated or corrupt: {len} bytes where the checkpoint saved {}", path.display(), e.words * 8)));
        }
    }

    Ok((l, init_missing))
}

impl Session {
    /// The run's checkpointing, or None without `--checkpoint` or `--recover`; loads the
    /// checkpoint `--recover` names and catches SIGINT and SIGTERM. `deadlock` is whether the
    /// run checks deadlock, which must match the run that saved the checkpoint
    pub(crate) fn open<P: Spec>(args: &CheckpointArgs, mode: Mode, deadlock: bool) -> Result<Option<Self>> {
        args.validate()?;
        let Some(dir) = args.checkpoint.clone().or_else(|| args.recover.clone()) else {
            return Ok(None);
        };
        // refuse unreportable paths before creating or locking either directory
        let path = |d: &Path| NonEmpty::try_from(d.display().to_string()).map_err(|_| eyre!("checkpoint directory cannot be blank"));
        let report_dir = path(&dir)?;
        let recovered_from = args.recover.as_deref().map(path).transpose()?;

        // a signal from here on pauses at the first level boundary rather than ending the run
        install_handlers();
        let id = identity::<P>(deadlock);
        let flag = if args.checkpoint.is_some() { "--checkpoint" } else { "--recover" };
        // the locks come first, so no other run saves into a checkpoint while this one reads it
        let mut locks = vec![lock(&dir, flag)?];
        let same = args.recover.as_deref().is_some_and(|r| same_dir(r, &dir));
        if let (Some(r), false) = (&args.recover, same) {
            locks.push(lock(r, "--recover")?);
        }

        let mut resume = args.recover.as_deref().map(|d| load::<P>(d, &id)).transpose()?;
        let intern = P::meta().intern;
        if let Some((l, init_missing)) = &mut resume {
            restore_arena(l, intern)?;
            if *init_missing {
                l.tot.init = crate::init_order::distinct_init::<P>();
            }
        }
        let resume = resume.map(|(l, _)| l);
        if !same {
            if dir.join(MANIFEST).exists() {
                bail!("--checkpoint {}: the directory holds a checkpoint already; resume it with --recover {}, or remove it", dir.display(), dir.display());
            }

            // a new checkpoint goes in a directory of its own, so no save removes another's file;
            // a first save that never committed leaves only names the next first save replaces
            let first = [LOCK, "ckpt-0", "ckpt-0.tmp", "manifest.json.tmp"];
            let other = fs::read_dir(&dir)?.flatten().map(|e| e.file_name()).find(|n| !first.iter().any(|f| n == f));
            if let Some(n) = other {
                bail!("--checkpoint {}: the directory holds {} already; checkpoints go in a new or empty directory", dir.display(), n.to_string_lossy());
            }
        }

        let pause_at = match std::env::var(PAUSE_AT_DEPTH) {
            Ok(v) => Some(v.trim().parse::<u64>().map_err(|_| eyre!("{PAUSE_AT_DEPTH}={v:?} is not a depth"))?),
            Err(_) => None,
        };
        let now = Instant::now();
        let (seq, saved_depth, committed) = match (&resume, same) {
            (Some(l), true) => (l.seq + 1, Some(l.tot.depth), Some(l.name.clone())),
            _ => (0, None, None),
        };
        Ok(Some(Self {
            dir,
            report_dir,
            interval: Duration::from_secs(args.checkpoint_interval.unwrap_or(DEFAULT_INTERVAL)),
            last: now,
            started: now,
            seq,
            saved_depth,
            pause_at,
            saves: 0,
            save_s: 0.0,
            mode,
            identity: id,
            words: P::words(),
            intern,
            resumed: recovered_from.zip(resume.as_ref().map(|l| l.tot.depth)),
            prior_s: resume.as_ref().map_or(0.0, |l| l.seconds),
            resume,
            committed,
            _locks: locks,
        }))
    }

    /// The checkpoint to resume from, once
    pub(crate) fn take_resume(&mut self) -> Option<Loaded> {
        self.resume.take()
    }

    /// The checkpoint the run will resume from, before it is taken, which sizes what the run
    /// keeps its visited set in
    pub(crate) fn resuming(&self) -> Option<&Loaded> {
        self.resume.as_ref()
    }

    /// Records that the run now keeps its visited set as `mode` says, as an auto-sized search
    /// does once it moves to the spill tier
    pub(crate) fn set_mode(&mut self, mode: Mode) {
        self.mode = mode;
    }

    /// What the level boundary at `depth` does: pause when a signal or the testing hook asks,
    /// else save once the interval has passed since the last save
    fn step(&self, depth: u64) -> Step {
        if PAUSE.load(Ordering::SeqCst) || self.pause_at.is_some_and(|d| depth >= d) {
            Step::Pause
        } else if self.last.elapsed() >= self.interval && self.saved_depth != Some(depth) {
            Step::Save
        } else {
            Step::Go
        }
    }

    /// At the boundary before the level at `depth` (`tot.depth`) expands: saves when the step
    /// says to, writing the visited set and the frontier through `write`. True when the run
    /// should stop here, paused
    pub(crate) fn boundary(&mut self, tot: &Totals, write: impl FnOnce(&mut Stage) -> Result<()>) -> Result<bool> {
        let step = self.step(tot.depth);
        if step == Step::Go || self.saved_depth == Some(tot.depth) {
            return Ok(step == Step::Pause);
        }

        self.save(tot, write)?;
        // a signal that came during the save pauses here, on the checkpoint just written
        Ok(step == Step::Pause || PAUSE.load(Ordering::SeqCst))
    }

    fn save(&mut self, tot: &Totals, write: impl FnOnce(&mut Stage) -> Result<()>) -> Result<()> {
        let t = Instant::now();
        let name = format!("ckpt-{}", self.seq);
        if self.committed.as_deref() == Some(name.as_str()) {
            bail!("checker error: checkpoint {name} would replace the committed one");
        }

        // what an interrupted save left under this save's names was never committed
        let (tmp, data) = (self.dir.join(format!("{name}.tmp")), self.dir.join(&name));
        for stale in [&tmp, &data] {
            if stale.exists() {
                fs::remove_dir_all(stale)?;
            }
        }

        fs::create_dir(&tmp).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))?;
        let mut st = Stage { dir: tmp.clone(), visited: Vec::new(), frontier: None, words: self.words };
        write(&mut st)?;
        let (frontier, states) = st.frontier.take().ok_or_else(|| eyre!("checker error: a checkpoint without its frontier"))?;
        // the saved states name values by handle, so the arena goes with them; at a level
        // boundary no thread interns
        let arena = match self.intern {
            Some(h) => {
                let bytes = (h.export)();
                let mut f = File::create(tmp.join(ARENA)).map_err(|e| eyre!("--checkpoint {}: {e}", tmp.display()))?;
                f.write_all(&bytes)?;
                f.sync_all()?;
                Some(Arena { name: ARENA.to_string().try_into().expect("arena file"), bytes: bytes.len() as u64, fnv: format!("{:016x}", fnv(&bytes)).try_into().expect("hex checksum") })
            }
            None => None,
        };
        sync_dir(&tmp)?;
        rename(&tmp, &data, &self.dir)?;
        let mut fr = frontier.to_json();
        fr["states"] = json!(states);
        let mut manifest = serde_json::to_value(CheckpointManifest {
            format: FORMAT.into(), version: version_of(&st.visited), seq: self.seq,
            data: name.clone().try_into().expect("checkpoint directory"), mode: Some(self.mode.name().into()),
            identity: self.identity.clone(),
            totals: CheckpointTotals { init: Some(tot.init), generated_all: tot.gen_all, generated_in_model: tot.gen_in, distinct: tot.distinct, depth: tot.depth, widest_level: tot.widest },
            visited: st.visited.iter().map(Segment::to_json).collect(),
            frontier: fr, intern: arena,
            milliseconds: ((self.prior_s + self.started.elapsed().as_secs_f64()) * 1000.0).round() as u64,
        })?;
        manifest["checksum"] = json!(format!("{:016x}", fnv(canonical(&manifest).as_bytes())));
        let next = self.dir.join(format!("{MANIFEST}.tmp"));
        {
            let mut f = File::create(&next)?;
            f.write_all(serde_json::to_string_pretty(&manifest)?.as_bytes())?;
            f.sync_all()?;
        }

        rename(&next, &self.dir.join(MANIFEST), &self.dir)?;
        // the new manifest is on disk, so the data the last one named is stale; nothing else
        // here is removed, as a save knows only the names it wrote
        if let Some(old) = self.committed.replace(name) {
            let _ = fs::remove_dir_all(self.dir.join(old));
        }

        self.seq += 1;
        self.saves += 1;
        self.saved_depth = Some(tot.depth);
        self.last = Instant::now();
        self.save_s += t.elapsed().as_secs_f64();
        Ok(())
    }

    /// Adds the checkpointing report to a run's summary, marking it paused when it stopped at
    /// a boundary
    pub(crate) fn report(&self, mut out: Value, paused: bool) -> Value {
        warpspec_abi::wire::CheckpointReport {
            dir: self.report_dir.clone(), saves: Some(self.saves), save_s: Some(self.save_s),
            depth: self.saved_depth, mode: Some(self.mode.name().into()),
            recovered_from: self.resumed.as_ref().map(|(d, _)| d.clone()),
            recovered_depth: self.resumed.as_ref().map(|(_, d)| *d),
            seconds_total: Some(self.prior_s + self.started.elapsed().as_secs_f64()),
        }.attach(&mut out, paused);

        out
    }
}

/// Whether two paths name one directory
fn same_dir(a: &Path, b: &Path) -> bool {
    match (fs::canonicalize(a), fs::canonicalize(b)) {
        (Ok(x), Ok(y)) => x == y,
        _ => a == b,
    }
}

/// Restores the arena snapshot a checkpoint of a model with interned states saved, before the
/// model first uses its arena, so the saved states' handles mean what they meant
fn restore_arena(l: &Loaded, intern: Option<InternHooks>) -> Result<()> {
    let bad = |why: String| eyre!("--recover {}: {why}", l.from.display());
    match (intern, l.arena) {
        (None, None) => Ok(()),
        (Some(h), Some((len, sum))) => {
            let path = l.data.join(ARENA);
            let bytes = fs::read(&path).map_err(|e| bad(format!("{}: {e}", path.display())))?;
            if bytes.len() as u64 != len || fnv(&bytes) != sum {
                return Err(bad(format!("{} is truncated or corrupt", path.display())));
            }

            (h.install)(&bytes).map_err(|e| bad(format!("restoring the interned values: {e}")))
        }
        (Some(_), None) => Err(bad(format!("{MANIFEST} has no interned-value arena, which this model's states need"))),
        (None, Some(_)) => Err(bad(format!("{MANIFEST} saved an interned-value arena, which this model has none of"))),
    }
}

/// The format version of a checkpoint whose visited set is `visited`: [`WIDE_VERSION`] when it
/// holds 128-bit keys, which a runner of 64-bit keys alone must refuse
fn version_of(visited: &[Segment]) -> u64 {
    if visited.iter().any(|s| s.kind == Kind::WideKeys) { WIDE_VERSION } else { VERSION }
}

/// Saves the plain table's keys as one segment, `K::WORDS` words a key
pub(crate) fn put_table<K: FpKey>(st: &mut Stage, t: &FpTable<K>) -> Result<()> {
    st.visited(if K::WORDS == 1 { Kind::Keys } else { Kind::WideKeys }, |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        let mut w = [0u64; 2];
        for k in t.keys() {
            k.put(&mut w);
            buf.extend_from_slice(&w[..K::WORDS]);
            if buf.len() + K::WORDS > BLOCK {
                out.put(&buf)?;
                buf.clear();
            }
        }

        out.put(&buf)
    })
}

/// Saves the compact set's buckets as they are, as one segment
pub(crate) fn put_cset(st: &mut Stage, v: &CSet) -> Result<()> {
    st.visited(Kind::Buckets(v.g.nb), |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        for c in v.w.chunks(BLOCK) {
            buf.clear();
            buf.extend(c.iter().map(|w| w.load(Ordering::Relaxed)));
            out.put(&buf)?;
        }

        Ok(())
    })
}

/// Saves a level kept as vectors of states
pub(crate) fn put_states<P: Spec>(st: &mut Stage, cur: &[Vec<P::St>]) -> Result<()> {
    st.frontier(P::W, |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        for s in cur.iter().flatten() {
            buf.extend_from_slice(s.as_ref());
            if buf.len() >= BLOCK {
                out.put(&buf)?;
                buf.clear();
            }
        }

        out.put(&buf)
    })
}

/// Saves a packed level's states, `put_states` for the plain search's frontier; every block
/// is whole, as a checkpoint is taken before a level is expanded
pub(crate) fn put_packed<P: Spec>(st: &mut Stage, cur: &warpspec_store::packed::Level) -> Result<()> {
    st.frontier(P::W, |out| {
        let mut buf = Vec::with_capacity(BLOCK);
        let mut one = vec![0u64; P::W];
        for m in &cur.blocks {
            let b = m.lock().unwrap_or_else(|e| e.into_inner());
            b.each(P::W, &mut one, |s| buf.extend_from_slice(s));
            if buf.len() >= BLOCK {
                out.put(&buf)?;
                buf.clear();
            }
        }

        out.put(&buf)
    })
}

/// Puts every saved key into the plain table
pub(crate) fn restore_table<P: Spec>(l: &Loaded, t: &FpTable<P::Fp>, threads: usize) -> Result<()> {
    let words = <P::Fp as FpKey>::WORDS;
    for seg in l.segments() {
        // the identity's width matched, so a segment of the other width is a corrupt manifest
        if seg.kind.key_words() != words {
            bail!("--recover {}: a segment of the visited set holds {}-bit keys where this run keys on {} bits", l.from.display(), 64 * seg.kind.key_words(), <P::Fp as FpKey>::BITS);
        }
        l.read_keys_of(seg, threads, |keys| {
            // a zero word is an empty slot's, and a wide slot with a zero high word reads as
            // one an insert has not finished, which a probe for its low word would wait on
            if keys.contains(&0) {
                bail!("--recover {}: a segment of the visited set holds a zero fingerprint word, which no state hashes to", l.from.display());
            }
            let keys: Vec<P::Fp> =keys.chunks_exact(words).map(<P::Fp as FpKey>::get).collect();
            let full: u64 = par_over(&[keys], threads, || 0u64, |full, &k| *full += u64::from(t.insert::<P>(k) == 2)).into_iter().sum();
            if full > 0 {
                return Err(color_eyre::Report::new(crate::HostStop::capacity(
                    warpspec_abi::CapacityKind::TableFull,
                    format!("checker error: table full: the checkpoint's {} states do not fit in {} slots; raise --slots", l.tot.distinct, t.cap()),
                )));
            }

            Ok(())
        })?;
    }

    Ok(())
}

/// Puts every saved fingerprint into the compact set, which starts empty: a saved compact set
/// of the same geometry comes back word for word, so it holds what it held however full it
/// was, and anything else is inserted key by key; keys repeat only across segments
pub(crate) fn restore_cset(l: &Loaded, v: &CSet, threads: usize) -> Result<()> {
    for (i, seg) in l.segments().iter().enumerate() {
        if i == 0 && seg.kind == Kind::Buckets(v.g.nb) {
            let mut at = 0;
            l.read(seg, |words| {
                for (a, &w) in v.w[at..at + words.len()].iter().zip(words) {
                    a.store(w, Ordering::Relaxed);
                }

                at += words.len();
                Ok(())
            })?;
            continue;
        }

        l.read_keys(seg, threads, |keys| {
            // a segment's keys are distinct, so the inserts after this filter race only with
            // each other on distinct keys, as `CSet::add` needs
            let fresh: Vec<u64> = par_over(&[keys], threads, Vec::new, |f: &mut Vec<u64>, &k| {
                if !v.has(k) {
                    f.push(k);
                }
            })
            .concat();
            let lost: u64 = par_over(&[fresh], threads, || 0u64, |lost, &k| *lost += u64::from(!v.add(k))).into_iter().sum();
            if lost > 0 {
                return Err(color_eyre::Report::new(crate::HostStop::capacity(
                    warpspec_abi::CapacityKind::CompactSetFull,
                    format!("checker error: compact set full: the checkpoint's {} states do not fit in {} buckets; raise --compact or add --spill", l.tot.distinct, v.g.nb),
                )));
            }

            Ok(())
        })?;
    }

    Ok(())
}

/// Stops `restore_packed` once the frontier it packs passes the bytes it may take
#[derive(Debug)]
struct PastBudget;

impl std::fmt::Display for PastBudget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the checkpoint's frontier passes the memory budget")
    }
}

impl std::error::Error for PastBudget {}

/// The saved frontier packed as the plain search keeps its levels (`put_packed` saved it whole),
/// or None once the bytes it packs to pass `most`, where reading it stops
pub(crate) fn restore_packed<P: Spec>(l: &Loaded, most: u64) -> Result<Option<warpspec_store::packed::Level>> {
    let mut p = warpspec_store::packed::Packer::new(P::W);
    let read = l.read_frontier(P::W, |words| {
        for s in words.chunks_exact(P::W) {
            p.push(s);
        }
        if p.held() > most {
            return Err(color_eyre::eyre::Report::new(PastBudget));
        }

        Ok(())
    });
    match read {
        Ok(()) => Ok(Some(warpspec_store::packed::Level::new(p.finish().0))),
        Err(e) if e.downcast_ref::<PastBudget>().is_some() => Ok(None),
        Err(e) => Err(e),
    }
}

/// The saved frontier as one vector of states
pub(crate) fn restore_states<P: Spec>(l: &Loaded) -> Result<Vec<Vec<P::St>>> {
    let mut states = Vec::with_capacity(l.states as usize);
    l.read_frontier(P::W, |words| {
        states.extend(words.chunks_exact(P::W).map(P::load));
        Ok(())
    })?;
    Ok(vec![states])
}

/// `out`, with the checkpointing report when the run has one
pub(crate) fn reported(ck: Option<Session>, out: Value, paused: bool) -> Value {
    match ck {
        Some(ck) => ck.report(out, paused),
        None => out,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(warpspec_repo_models)]
    #[test]
    fn blank_checkpoint_paths_fail_before_locking() {
        type P = crate::generated::trace_diehard::Params;
        for args in [
            CheckpointArgs { checkpoint: Some(PathBuf::new()), ..Default::default() },
            CheckpointArgs { recover: Some(PathBuf::from("   ")), ..Default::default() },
        ] {
            let err = Session::open::<P>(&args, Mode::Plain, true).err().expect("blank path");
            assert_eq!(err.to_string(), "checkpoint directory cannot be blank");
        }
    }

    #[test]
    fn a_forwarded_invariant_preserves_the_whole_saved_check() {
        let model = r#"
pub fn invariants_hold(s: &State, p: &Params) -> u32 {
    let v7: bool = (s[0] <= 20);
    if !(v7) {
        return 1;
    }
    0
}
pub fn invariant_failed(s: &State, p: &Params, k: u32) -> u32 {
    if k == 1 {
        return invariants_hold(s, p);
    }
    0
}
"#;
        let saved = model.replace("    if k == 1 {\n        return invariants_hold(s, p);", "    let v7: bool = (s[0] <= 20);\n    if k == 1 {\n        if !(v7) {\n            return 1;\n        }");
        assert_eq!(prior_source(model), saved);
        for second in [SecondHash::Left, SecondHash::Kept] {
            let hash = |s: &str| source_hash(s.as_bytes(), &[], second);
            for changed in [
                model.replace("<= 20", "< 20"),
                model.replace("return 1;", "return INV_EVAL_ERROR | 1;"),
                model.replace("k == 1", "k == 2"),
            ] {
                assert_ne!(hash(&prior_source(&changed)), hash(&saved));
                assert_ne!(hash(&legacy_source(&prior_source(&changed))), hash(&legacy_source(&saved)));
            }
        }
    }

    #[test]
    fn only_matching_signed_bounds_recover_the_short_circuit_spelling() {
        let guard = "    if !((((-2147483648i64) <= v69) & (v69 <= 2147483647i64))) { break 'b FAULT_EVAL; }\n";
        assert_eq!(prior_source(guard), guard.replace(" & ", " && "));
        for other in [guard.replace("(v69 <=", "(v70 <="), guard.replace(" & ", " | "), guard.replace("2147483647", "2147483646")] {
            assert_eq!(prior_source(&other), other);
        }
    }

    /// A model without a VIEW keeps the identity it had before VIEW support added its two
    /// flags, so a checkpoint an older warpspec saved resumes, while a VIEW model's flags count
    #[test]
    fn a_model_without_a_view_hashes_as_before_view_support() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        // the two flags, which the generator emitted nothing in place of; their doc comments
        // are left out of the hash as every comment is
        let flag = |l: &&str| NO_VIEW_LINES.contains(&l.as_bytes());
        assert_eq!(src.split('\n').filter(flag).count(), 2, "INIT_ERROR and VIEW, each unset");
        let before = src.split('\n').filter(|l| !flag(l)).collect::<Vec<_>>().join("\n");
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        for flag in ["INIT_ERROR", "VIEW"] {
            let set = src.replace(&format!("pub const {flag}: bool = false;"), &format!("pub const {flag}: bool = true;"));
            assert_ne!(source_hash(set.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left), "{flag}");
        }
        let raised = src.replace("pub const INIT_EVAL_ERROR: &str = \"\";", "pub const INIT_EVAL_ERROR: &str = \"boom\";");
        assert_ne!(source_hash(raised.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left), "INIT_EVAL_ERROR");
    }

    /// A model keeps the identity it had before generator contract 7 added the fault-stage flags
    /// and the cursor `overflows` hands on, so a checkpoint an older warpspec saved resumes,
    /// while another change to those lines counts
    #[test]
    fn a_model_hashes_as_before_fault_stages() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let mut before = src.split('\n').filter(|l| !FAULT_STAGE_LINES.contains(&l.as_bytes())).collect::<Vec<_>>().join("\n");
        assert_eq!(src.len() - before.len(), FAULT_STAGE_LINES.iter().map(|l| l.len() + 1).sum::<usize>(), "every flag is declared once");
        let mut mapped = 0;
        for (new, old) in OVERFLOW_CURSOR_LINES {
            let (new, old) = (std::str::from_utf8(new).unwrap(), std::str::from_utf8(old).unwrap());
            mapped += before.matches(&format!("{new}\n")).count();
            before = before.replace(&format!("{new}\n"), &format!("{old}\n"));
        }
        assert_eq!(mapped, 3, "the signature and a slot's two calls, as a model without families has them");
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        let other = src.replace("pub const FAULT_CONSTRAINT: u32 = 4;", "pub const FAULT_CONSTRAINT: u32 = 16;");
        assert_ne!(source_hash(other.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
    }

    /// A model keeps the identity it had before the generator emitted the second hash
    /// `--fp128` pairs with its fingerprint, so a checkpoint an older warpspec saved resumes,
    /// while a 128-bit run, whose keys hold the second hash, counts a change to it
    #[test]
    fn a_model_hashes_as_before_the_second_hash() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let start = src.find("/// MurmurHash3's 64-bit finalizer").expect("fmix_hi's doc comment");
        let body = "    if h == 0 { 1 } else { h }\n}\n\n";
        let end = src[start..].find(body).expect("fingerprint_hi's end") + start + body.len();
        let before = format!("{}{}", &src[..start], &src[end..]);
        assert!(!before.contains("fingerprint_hi") && before.contains("pub fn fingerprint(s: &State) -> u64 {"));
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        let other = src.replace("let mut h = 0x6a09_e667_f3bc_c909u64;", "let mut h = 0x6a09_e667_f3bc_c90bu64;");
        assert_ne!(other, src);
        assert_eq!(source_hash(other.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left), "a 64-bit run leaves the whole function out");
        // a 128-bit run's keys hold the second hash, so another one is another model to it
        assert_ne!(source_hash(other.as_bytes(), &[], SecondHash::Kept), source_hash(src.as_bytes(), &[], SecondHash::Kept), "a 128-bit run hashes it");
        assert_ne!(source_hash(src.as_bytes(), &[], SecondHash::Kept), source_hash(before.as_bytes(), &[], SecondHash::Kept));
        // the fingerprint itself still counts
        let moved = src.replace("fmix(0x9e37_79b9_7f4a_7c15 ^ s[0])", "fmix(0x9e37_79b9_7f4a_7c17 ^ s[0])");
        assert_ne!(moved, src);
        assert_ne!(source_hash(moved.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
    }

    /// A model whose `live` items check nothing keeps the identity it had before the generator
    /// emitted them, so a checkpoint an older warpspec saved resumes, while an item that checks
    /// something counts
    #[test]
    fn a_model_without_live_items_hashes_as_before_them() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let lines: Vec<&str> = src.split('\n').filter(|l| !l.trim_start().starts_with("//")).collect();
        let mut before = Vec::new();
        let mut i = 0;
        let mut found = 0;
        while i < lines.len() {
            match EMPTY_LIVE_ITEMS.iter().find(|item| lines[i..].iter().map(|l| l.as_bytes()).take(item.len()).eq(item.iter().copied())) {
                Some(item) => {
                    found += 1;
                    i += item.len();
                    if lines.get(i).is_some_and(|l| l.is_empty()) {
                        i += 1;
                    }
                }
                None => {
                    before.push(lines[i]);
                    i += 1;
                }
            }
        }
        assert_eq!(found, 4, "init, atom_fault, SOLUTIONS and SAFETY_SINKS, each empty");
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.join("\n").as_bytes(), &[], SecondHash::Left));
        let checks = src.replacen("    pub fn init(s: &State, out: &mut [u64]) -> u32 {\n        0\n", "    pub fn init(s: &State, out: &mut [u64]) -> u32 {\n        1\n", 1);
        assert_ne!(checks, src, "the empty init");
        assert_ne!(source_hash(checks.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
    }

    /// A model whose initial states come in `INIT`'s order keeps the identity it had before
    /// the generator recorded Init's order, so a checkpoint an older warpspec saved resumes,
    /// even when its places skip pruned states that fail nothing, while a model whose order
    /// differs hashes its places
    #[test]
    fn a_model_in_inits_order_hashes_as_before_init_at() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let at = src.find("/// The place in Init's order").expect("INIT_AT's doc comment");
        let end = src[at..].find("pub const INIT_AT: &[u32] = &[];\n\n").expect("an empty INIT_AT") + at;
        let before = format!("{}{}", &src[..at], &src[end + "pub const INIT_AT: &[u32] = &[];\n\n".len()..]);
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        let placed = src.replace("pub const INIT_AT: &[u32] = &[];", "pub const INIT_AT: &[u32] = &[1, 0];");
        assert_ne!(source_hash(placed.as_bytes(), &[1, 0], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
        // places that rise count only pruned states that fail nothing, whose order a model
        // without places has too, so its older checkpoints resume
        let skipped = src.replace("pub const INIT_AT: &[u32] = &[];", "pub const INIT_AT: &[u32] = &[1, 3];");
        assert_eq!(source_hash(skipped.as_bytes(), &[1, 3], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
        // only the declaration of the model's own places is left out
        assert_ne!(source_hash(skipped.as_bytes(), &[1, 2], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
        let tied = src.replace("pub const INIT_AT: &[u32] = &[];", "pub const INIT_AT: &[u32] = &[1, 1];");
        assert_ne!(source_hash(tied.as_bytes(), &[1, 1], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
        // a blank line is code to the hash anywhere but after the empty declaration
        let spaced = src.replace("pub const INIT_PRUNED: &[u32] = &[];\n", "pub const INIT_PRUNED: &[u32] = &[];\n\n");
        assert_ne!(source_hash(spaced.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
    }

    /// A model keeps the identity it had before the generator declared whether its
    /// invariants fail with one code, whichever way it declares it, so a checkpoint an older
    /// warpspec saved resumes
    #[test]
    fn a_model_hashes_as_before_inv_one_code() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let line = INV_ONE_CODE_LINES.iter().map(|l| std::str::from_utf8(l).expect("utf-8")).find(|l| src.contains(&format!("{l}\n\n"))).expect("an INV_ONE_CODE declaration");
        let before = src.replace(&format!("{line}\n\n"), "");
        assert_ne!(before, src);
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        for l in INV_ONE_CODE_LINES {
            let set = src.replace(line, std::str::from_utf8(l).expect("utf-8"));
            assert_eq!(source_hash(set.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        }
        // any other change to the line is code to the hash
        let other = src.replace(line, "pub const INV_ONE_CODE: bool = !false;");
        assert_ne!(source_hash(other.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
    }

    /// A one-word model keeps the identity it had before the generator declared the used bits
    /// of its own key, so a checkpoint an older warpspec saved resumes, whatever the width
    #[test]
    fn a_model_hashes_as_before_dense_key_bits() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let start = src.find("pub const DENSE_KEY_BITS: u32 = ").expect("a DENSE_KEY_BITS declaration");
        let end = start + src[start..].find(";\n\n").expect("the declaration's end") + 3;
        let before = format!("{}{}", &src[..start], &src[end..]);
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        let wider = format!("{}pub const DENSE_KEY_BITS: u32 = 27;\n\n{}", &src[..start], &src[end..]);
        assert_eq!(source_hash(wider.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        // the line's prefix alone marks it, so a different constant is code to the hash
        let other = src.replace("pub const DENSE_KEY_BITS: u32 = ", "pub const DENSE_KEY_BYTES: u32 = ");
        assert_ne!(source_hash(other.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
    }

    /// A v1 checkpoint saved before `totals.init` existed must recover the seed count from the
    /// loaded model rather than defaulting to 0, while a malformed `totals.init` is rejected
    #[cfg(warpspec_repo_models)]
    #[test]
    fn legacy_v1_checkpoint_without_init_recovers_seed_count() {
        type P = crate::generated::trace_diehard::Params;
        let dir = std::env::temp_dir().join(format!("warpspec-v1-ckpt-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("temp dir");
        let data_name = "ckpt-0";
        let data = dir.join(data_name);
        fs::create_dir_all(&data).expect("data dir");
        // one visited key and one frontier state (matching DieHard's 1-word state)
        let key: u64 = 0x1234_5678_9abc_def0;
        let state: u64 = 0;
        let write_words = |path: &Path, words: &[u64]| -> String {
            let mut sum = Sum::new();
            sum.add(words);
            fs::write(path, as_bytes(words)).expect("write words");
            format!("{:016x}", sum.0)
        };
        let v_sum = write_words(&data.join("visited-0.bin"), &[key]);
        let f_sum = write_words(&data.join("frontier.bin"), &[state]);
        let id = identity::<P>(true);
        let write_manifest = |totals: Value| {
            let mut m = json!({
                "format": FORMAT,
                "version": VERSION,
                "seq": 0,
                "mode": "plain",
                "data": data_name,
                "identity": id,
                "totals": totals,
                "visited": [{"kind": "keys", "file": "visited-0.bin", "words": 1, "sum": v_sum}],
                "frontier": {"file": "frontier.bin", "words": 1, "sum": f_sum, "states": 1},
                "milliseconds": 10,
            });
            let sum = format!("{:016x}", fnv(canonical(&m).as_bytes()));
            m["checksum"] = Value::String(sum);
            fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");
        };

        // missing `init` (v1 checkpoint from base)
        write_manifest(json!({"generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 0, "widest_level": 1}));
        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };
        let mut sess = Session::open::<P>(&args, Mode::Plain, true).expect("open legacy checkpoint").expect("active");
        let loaded = sess.take_resume().expect("resume");
        assert_eq!(loaded.tot.init, 1);
        drop(sess);

        // malformed `init` must be rejected as corrupt
        write_manifest(json!({"init": "bad", "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 0, "widest_level": 1}));
        let err = Session::open::<P>(&args, Mode::Plain, true).err().expect("malformed init fails");
        assert!(format!("{err:#}").contains("corrupt"), "{err:#}");

        let _ = fs::remove_dir_all(&dir);
    }

    /// A non-SYMMETRY model keeps its exact prior checkpoint identity, while a SYMMETRY model
    /// requires `symmetry_frontier_order` so pre-fix checkpoints whose frontiers may hold
    /// race-selected orbit representatives are refused on recovery
    #[test]
    fn symmetry_checkpoints_refuse_pre_ordered_manifests() {
        type NonSym = crate::generated::trace_diehard::Params;
        type Sym = crate::generated::voting::Params;
        assert!(identity::<NonSym>(true).get("symmetry_frontier_order").is_none());
        let sym_id = identity::<Sym>(true);
        assert_eq!(sym_id.get("symmetry_frontier_order"), Some(&json!("bfs-1-worker")));

        let dir = std::env::temp_dir().join(format!("warpspec-ck-sym-order-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let data_name = "data-000000";
        let data = dir.join(data_name);
        fs::create_dir_all(&data).expect("create checkpoint dir");
        let w = Sym::words();
        let write_words = |path: &Path, words: &[u64]| -> String {
            let mut sum = Sum::new();
            sum.add(words);
            fs::write(path, as_bytes(words)).expect("write words");
            format!("{:016x}", sum.0)
        };
        let v_sum = write_words(&data.join("visited-0.bin"), &[0x1234_5678_9abc_def0]);
        let f_sum = write_words(&data.join("frontier.bin"), &vec![0u64; w]);

        // Pre-fix manifest: same model identity except `symmetry_frontier_order` is absent
        let mut old_id = sym_id;
        old_id.as_object_mut().expect("object").remove("symmetry_frontier_order");
        let mut m = json!({
            "format": FORMAT,
            "version": VERSION,
            "seq": 0,
            "mode": "plain",
            "data": data_name,
            "identity": old_id,
            "totals": {"init": 1, "generated_all": 1, "generated_in_model": 1, "distinct": 1, "depth": 0, "widest_level": 1},
            "visited": [{"kind": "keys", "file": "visited-0.bin", "words": 1, "sum": v_sum}],
            "frontier": {"file": "frontier.bin", "words": w, "sum": f_sum, "states": 1},
            "milliseconds": 10,
        });
        let sum = format!("{:016x}", fnv(canonical(&m).as_bytes()));
        m["checksum"] = Value::String(sum);
        fs::write(dir.join(MANIFEST), serde_json::to_vec_pretty(&m).expect("json")).expect("write manifest");

        let args = CheckpointArgs { checkpoint: None, checkpoint_interval: None, recover: Some(dir.clone()) };
        let err = Session::open::<Sym>(&args, Mode::Plain, true).err().expect("pre-fix symmetry checkpoint must be refused");
        assert!(format!("{err:#}").contains("deterministic SYMMETRY frontier ordering"), "{err:#}");

        let _ = fs::remove_dir_all(&dir);
    }

    /// The standard-module flag, declared in every model since generator contract 9 and
    /// raised beside an older code, leaves a model's identity as it was without it, while a
    /// `fault` that raises where it raised nothing before is a model of its own
    #[test]
    fn the_module_flag_leaves_the_identity_as_before_it() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        let line = "#[allow(dead_code)] pub const FAULT_MODULE: u32 = 16;";
        assert_eq!(src.split('\n').filter(|l| *l == line).count(), 1, "FAULT_MODULE");
        let before = src.split('\n').filter(|l| *l != line).collect::<Vec<_>>().join("\n");
        assert_ne!(before, src);
        assert_eq!(source_hash(src.as_bytes(), &[], SecondHash::Left), source_hash(before.as_bytes(), &[], SecondHash::Left));
        let raise = |code: &str| src.replacen("        0 => 'b: {\n            0\n", &format!("        0 => 'b: {{\n            {code}\n"), 1);
        let older = raise("FAULT_EVAL");
        assert_ne!(older, src);
        assert_ne!(source_hash(older.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left), "a new raise");
        assert_eq!(source_hash(raise("FAULT_EVAL | FAULT_MODULE").as_bytes(), &[], SecondHash::Left), source_hash(older.as_bytes(), &[], SecondHash::Left));
        assert_ne!(source_hash(raise("FAULT_ASSERT").as_bytes(), &[], SecondHash::Left), source_hash(older.as_bytes(), &[], SecondHash::Left));
    }

    /// The generator emits a CONSTRAINT's Init error only for a model that has one, so every
    /// other model keeps the identity it had before it and its checkpoints resume, while a
    /// model with one is a model of its own
    #[test]
    fn init_constraint_error_counts_only_where_emitted() {
        let src = include_str!("../../../model/gen/trace_diehard.rs");
        assert!(!src.contains("INIT_CONSTRAINT_ERROR"), "INIT_CONSTRAINT_ERROR is left out where unset");
        let anchor = "pub const VIEW: bool = false;";
        let line = "pub const INIT_CONSTRAINT_ERROR: &str = \"boom\";";
        let with = src.replacen(anchor, &format!("{line}\n{anchor}"), 1);
        assert_ne!(with, src);
        assert_ne!(source_hash(with.as_bytes(), &[], SecondHash::Left), source_hash(src.as_bytes(), &[], SecondHash::Left));
    }
}
