//! The explored states, in one of the forms TLC's `-dump` writes
//!
//! As Graphviz DOT, the form of `-dump dot,actionlabels`: initial states filled, each state
//! keyed by its fingerprint as a signed 64-bit number and labeled as TLC prints it, one edge
//! per successor generated (a successor TLC generates twice gets two), each labeled with its
//! action, and one `rank = same` group per breadth-first level of the states it generated
//! successors from, kept or pruned by the CONSTRAINT: TLC ranks a state as it writes its first
//! successor, so a state the search stopped before, or one with no successor, is in no group,
//! except that the first group holds every initial state, which TLC ranks as it writes it.
//! Without `actionlabels` the edges' labels are empty, and with `colorize` each edge takes the
//! color of its action from Graphviz's `paired12` scheme, numbered from 2 in the order the
//! search meets the actions, as TLC numbers them.
//!
//! As TLC's plain `-dump` writes them: each distinct state as `State n:` and its variables as
//! TLC prints them, numbered in the order the search meets them.
//!
//! Initial states are written once every one of them passes the invariants and the
//! PROPERTIES' initial predicates. Lines go to the file as the search meets them

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

use color_eyre::eyre::{Result, WrapErr};
use serde_json::{Value, json};

use crate::generated::{FpKey, Spec};

/// The node a dot graph names a state by: its 64-bit fingerprint as TLC writes one, signed,
/// or under `--fp128` the 128-bit key, so two states the run keeps apart stay two nodes
fn node_id<K: FpKey>(k: K) -> i128 {
    let mut w = [0u64; 2];
    k.put(&mut w);
    if K::WORDS == 1 { i128::from(w[0] as i64) } else { ((u128::from(w[1]) << 64) | u128::from(w[0])) as i128 }
}

/// How a dump writes the states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    /// DOT, with each edge labeled by its action or left blank, and colored by its action or
    /// black
    Dot { labels: bool, colorize: bool },
    /// TLC's plain list of states
    States,
}

/// Writes to `path` the dump of a search that met no state, as TLC leaves it when it stops
/// before writing one: an empty file, or a DOT graph with no node. Writes via a sibling
/// staging file and renames atomically into place so a failure never leaves a partial file.
pub fn empty(path: &Path, format: Format) -> Result<()> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "dump".into());
    let part = path.with_file_name(format!(
        ".{name}.warpspec-{}-{}.part",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let res = DumpWriter::create(&part, format)
        .and_then(|w| w.finish())
        .and_then(|_| {
            std::fs::rename(&part, path)
                .wrap_err_with(|| format!("rename dump {}", path.display()))
        });
    if res.is_err() {
        let _ = std::fs::remove_file(&part);
    }
    res
}

/// Writes the states a search meets to a file as TLC's `-dump` does
pub struct DumpWriter {
    out: BufWriter<File>,
    path: PathBuf,
    format: Format,
    nodes: u64,
    edges: u64,
    /// Each action's color under `colorize`, by its operator's name
    colors: HashMap<String, u32>,
    /// Scratch space for one state's text
    text: String,
    /// The current level's states with edges written from them, for its rank group
    rank: Vec<i128>,
    /// The open group is Init's, which holds every initial state already
    init_level: bool,
}

/// `text` as the body of a DOT string: TLC's escaping, which keeps the text's own
/// backslashes and quotes and turns its line breaks into `\n`
fn escape(text: &str, out: &mut String) {
    for c in text.trim().chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
}

/// The bucket of a Java `HashMap` holding `len` entries that the string `key` falls in: the
/// table starts at 16 buckets and doubles once it is more than three quarters full
fn java_bucket(key: &str, len: usize) -> u32 {
    let mut buckets = 16usize;
    while len * 4 > buckets * 3 {
        buckets *= 2;
    }
    let h = key
        .encode_utf16()
        .fold(0u32, |h, c| h.wrapping_mul(31).wrapping_add(u32::from(c)));
    (h ^ (h >> 16)) & (buckets as u32 - 1)
}

impl DumpWriter {
    /// Creates `path` and writes the dump's header
    pub fn create(path: &Path, format: Format) -> Result<Self> {
        let flag = match format {
            Format::Dot { .. } => "--dump-dot",
            Format::States => "--dump-states",
        };
        let file = File::create(path).wrap_err_with(|| format!("{flag} {}", path.display()))?;
        let mut w = Self {
            out: BufWriter::with_capacity(1 << 20, file),
            path: path.to_path_buf(),
            format,
            nodes: 0,
            edges: 0,
            colors: HashMap::new(),
            text: String::new(),
            rank: Vec::new(),
            init_level: false,
        };
        if let Format::Dot { colorize, .. } = format {
            w.out
                .write_all(b"strict digraph DiskGraph {\nnode [shape=box,style=rounded]\n")?;
            if colorize {
                w.out.write_all(b"edge [colorscheme=\"paired12\"]\n")?;
            }
            w.out
                .write_all(b"nodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n")?;
        }
        Ok(w)
    }

    /// `s` as `State n:` and its variables, the next state of a plain dump
    fn state<P: Spec>(&mut self, s: &P::St) -> Result<()> {
        let raw = crate::trace::state_text::<P>(s)?;
        self.nodes += 1;
        writeln!(self.out, "State {}:\n{}\n", self.nodes, raw.trim_end())?;
        Ok(())
    }

    /// `s` as an escaped label in `self.text`
    fn label<P: Spec>(&mut self, s: &P::St) -> Result<()> {
        let raw = crate::trace::state_text::<P>(s)?;
        self.text.clear();
        escape(&raw, &mut self.text);
        Ok(())
    }

    /// An initial state, met for the first time
    pub fn init<P: Spec>(&mut self, fp: P::Fp, s: &P::St) -> Result<()> {
        let fp = node_id(fp);
        if self.format == Format::States {
            return self.state::<P>(s);
        }
        self.label::<P>(s)?;
        writeln!(
            self.out,
            "{} [label=\"{}\",style = filled]",
            fp, self.text
        )?;
        self.nodes += 1;
        self.rank.push(fp);
        self.init_level = true;
        Ok(())
    }

    /// Puts `from` in its level's rank group, once: a state that generated a successor
    pub fn rank<K: FpKey>(&mut self, from: K) {
        let from = node_id(from);
        // a state's successors are written together, and a plain dump has no groups
        if self.format != Format::States && !self.init_level && self.rank.last() != Some(&from) {
            self.rank.push(from);
        }
    }

    /// `mult` edges `from -> to` taken by `action`
    pub fn edge<K: FpKey>(&mut self, from: K, to: K, action: &str, mult: u32) -> Result<()> {
        self.edges += u64::from(mult);
        let Format::Dot { labels, colorize } = self.format else {
            return Ok(());
        };
        self.rank(from);

        self.text.clear();
        if labels {
            escape(action, &mut self.text);
        }
        let color = if colorize {
            // TLC colors the calls `A(1)` and `A(2)` of one action alike
            let op = action.split_once('(').map_or(action, |(op, _)| op);
            let next = self.colors.len() as u32 + 2;
            self.colors.entry(op.to_string()).or_insert(next).to_string()
        } else {
            "black".to_string()
        };
        for _ in 0..mult {
            writeln!(
                self.out,
                "{} -> {} [label=\"{}\",color=\"{color}\",fontcolor=\"{color}\"];",
                node_id(from),
                node_id(to),
                self.text
            )?;
        }
        Ok(())
    }

    /// A successor met for the first time, after the edge that reached it
    pub fn node<P: Spec>(&mut self, fp: P::Fp, s: &P::St) -> Result<()> {
        if self.format == Format::States {
            return self.state::<P>(s);
        }
        self.label::<P>(s)?;
        writeln!(
            self.out,
            "{fp} [label=\"{t}\",tooltip=\"{t}\"];",
            fp = node_id(fp),
            t = self.text
        )?;
        self.nodes += 1;
        Ok(())
    }

    /// Closes the rank group of the level just expanded
    pub fn level(&mut self) -> Result<()> {
        self.init_level = false;
        if self.rank.is_empty() || self.format == Format::States {
            return Ok(());
        }

        self.out.write_all(b"{rank = same; ")?;
        for fp in self.rank.drain(..) {
            write!(self.out, "{fp};")?;
        }

        self.out.write_all(b"}\n")?;
        Ok(())
    }

    /// The legend `colorize` adds for more than one action, each action in its color, listed
    /// in the order TLC's Java `HashMap` of them iterates
    fn legend(&mut self) -> Result<()> {
        self.out.write_all(b"subgraph cluster_legend {graph[style=bold];label = \"Next State Actions\" style=\"solid\"\nnode [ labeljust=\"l\",colorscheme=\"paired12\",style=filled,shape=record ]\n")?;
        let mut actions: Vec<(&String, u32)> = self.colors.iter().map(|(a, c)| (a, *c)).collect();
        // colors count up in the order the actions were added, which breaks ties in a bucket
        actions.sort_by_key(|(a, c)| (java_bucket(a, self.colors.len()), *c));
        for (a, c) in actions {
            self.text.clear();
            escape(a, &mut self.text);
            // a node id cannot hold the `!` of an instance's action, so TLC writes `:`
            let id = a.replace('!', ":");
            writeln!(self.out, "{id} [label=\"{}\",fillcolor={c}]", self.text)?;
        }
        self.out.write_all(b"}")?;
        Ok(())
    }

    /// Ends the dump and flushes it; the runner's JSON field for it and what it reports
    /// about the file
    pub fn finish(mut self) -> Result<(&'static str, Value)> {
        self.level()?;
        let path = self.path.display().to_string();
        let (field, flag, report) = match self.format {
            Format::Dot { colorize, .. } => {
                // TLC needs no legend for one color
                if colorize && self.colors.len() > 1 {
                    self.out.write_all(b"}\n")?;
                    self.legend()?;
                    self.out.write_all(b"}\n")?;
                } else {
                    self.out.write_all(b"}\n}\n")?;
                }
                let report = json!({"path": path, "nodes": self.nodes, "edges": self.edges});
                ("dump_dot", "--dump-dot", report)
            }
            Format::States => (
                "dump_states",
                "--dump-states",
                json!({"path": path, "states": self.nodes}),
            ),
        };
        self.out
            .flush()
            .wrap_err_with(|| format!("{flag} {}", self.path.display()))?;
        Ok((field, report))
    }
}
