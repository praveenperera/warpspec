//! Reads of files as the Java of CSV, Json, CBOR, Serialization and IOUtils makes them: the
//! path each name resolves to, what the writes the check still holds leave there, and the
//! values read back

use std::path::{Component, Path, PathBuf};

use warpspec_sema::hir::JavaNative;
use warpspec_tlc_value::file::{self, FileWas};

use super::pending_writes::PendingWrite;
use super::{Call, short_name};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::host::HostReads;
use crate::value::{Atom, Value};
use crate::{cbor, formats};

/// The text of the bytes read from `p`, or `op`'s error for bytes that are not UTF-8
fn utf8(bytes: Vec<u8>, p: &Path, op: &str) -> R<String> {
    String::from_utf8(bytes).map_err(|_| {
        Fault::eval(format!(
            "{op}: {}: stream did not contain valid UTF-8",
            p.display()
        ))
    })
}

impl<'p> Machine<'p> {
    /// The value a [`super::Reach::Read`] operator gives, from the environment or a file
    pub(super) fn read_host(&self, call: &Call<'_>) -> R<Value> {
        let op = call.op();
        match (op, call.vals) {
            (JavaNative::IoEnv, []) => self.env_record(),
            (JavaNative::IoEnvField, [Value::Str(name)]) => self.env_var(name),
            (JavaNative::IoEnvHas, [Value::Str(name)]) => self.env_has(name).map(Value::Bool),
            // TLC tests another value against the record's string names, which tier 0 does
            // not compare
            (JavaNative::IoEnvHas, [v]) => Err(Fault::unsupported(format!(
                "{v} \\in DOMAIN IOEnv, a value other than a string tested against the environment's names"
            ))),
            (JavaNative::CsvRead, [cols, Value::Str(delim), Value::Str(p)]) => {
                self.csv_read(cols, delim.as_str(), p.as_str())
            }
            (JavaNative::CsvRecords, [Value::Str(p)]) => Ok(Value::Int(
                match self.read_if_exists(p.as_str(), short_name(op))? {
                    Some(text) => formats::java_lines(&text).len() as i64,
                    None => 0,
                },
            )),
            (JavaNative::JsonDeserialize, [Value::Str(p)]) => {
                let text = self.read_json(p.as_str(), op, "deserialize")?;
                formats::json_file_value(&text, p.as_str(), call.interner, call.budget)
            }
            (JavaNative::NdJsonDeserialize, [Value::Str(p)]) => {
                let text = self.read_json(p.as_str(), op, "ndDeserialize")?;
                formats::nd_json_file_value(&text, p.as_str(), call.interner, call.budget)
            }
            (JavaNative::CborDeserialize, [Value::Str(p)]) => self.cbor_deserialize(p.as_str()),
            (JavaNative::IoDeserialize, [Value::Str(path), Value::Bool(compressed)]) => {
                let name = short_name(op);
                let p = self.path(path.as_str(), name)?;
                let bytes = self.bytes_of(&p, self.read_was(&p, name)?, name)?;
                let models = self.all_models();
                crate::tlc_bin::decode(&bytes, *compressed, call.interner, &models, call.budget)
            }
            _ => Err(call.rejected()),
        }
    }

    /// `p` resolved against the working directory as the system resolves it: a `..` steps
    /// out of what the name before it links to, and fails after a directory that is not on
    /// disk. Whatever part exists is spelled canonically
    pub(super) fn path(&self, p: &str, op: &str) -> R<PathBuf> {
        // Java keeps a `.` past the first name, an empty name and a trailing slash, and
        // fails or succeeds on them as this resolution, which drops them, does not
        let odd = p
            .split('/')
            .enumerate()
            .any(|(i, name)| i > 0 && (name == "." || name.is_empty()))
            // Java reads the empty path as the working directory, and `File` as no file
            || p.is_empty();
        if odd {
            return Err(Fault::unsupported(format!(
                "{op} of the path {p:?}, spelled empty, with a `.`, an empty name or a trailing slash, which Java resolves otherwise than the interpreter does"
            )));
        }
        let host = self.reads(op, &format!("resolving {p:?}"))?;
        let raw = Path::new(p);
        let full = if raw.is_absolute() {
            raw.to_path_buf()
        } else {
            host.absolute(raw)
        };
        let missing = || Fault::eval(format!("{op}: {p}: No such file or directory"));
        let mut cur = PathBuf::new();
        for c in full.components() {
            match c {
                Component::CurDir => {}
                Component::ParentDir => {
                    if host.is_dir(&cur) {
                        cur = host.canonicalize(&cur).map_err(|_| missing())?;
                    } else {
                        cur = host.on_disk(&cur);
                        if !self.pending_directory(host, &cur)? {
                            return Err(missing());
                        }
                    }
                    cur.pop();
                }
                c => cur.push(c),
            }
        }
        Ok(host.on_disk(&cur))
    }

    /// The bytes [`Machine::read_was`] found at `p`, or the error reading them gives
    fn bytes_of(&self, p: &Path, was: FileWas, op: &str) -> R<Vec<u8>> {
        match was {
            FileWas::Bytes(b) => Ok(b),
            FileWas::Missing => Err(Fault::eval(format!(
                "{op}: {}: No such file or directory (os error 2)",
                p.display()
            ))),
            FileWas::Dir => Err(Fault::eval(format!(
                "{op}: {}: Is a directory (os error 21)",
                p.display()
            ))),
            FileWas::Unreadable(e) => Err(Fault::eval(format!("{op}: {}: {e}", p.display()))),
        }
    }

    /// A staged dump has neither TLC's visible name nor its buffered contents
    fn check_dump_read(&self, host: &HostReads, path: &Path) -> R<()> {
        if let Some(dump) = &self.prog.dump {
            for target in [&dump.shown, &dump.path] {
                if file::same_path(path, &host.absolute(target), &mut |p| host.identity(p))? {
                    let flag = match dump.format {
                        crate::DumpFormat::Dot { .. } => "--dump-dot",
                        crate::DumpFormat::States => "--dump-states",
                    };
                    return Err(Fault::unsupported(format!(
                        "reading the active {flag} destination {}",
                        dump.shown.display()
                    )));
                }
            }
        }
        Ok(())
    }

    /// What file `p` holds, looked at without opening anything a read would consume: a
    /// pipe, socket or device gives what it reads to one reader, and a speculative check, or
    /// one that may read it more or fewer times than TLC, would take input TLC or the
    /// pipeline after it reads, so tier 0 refuses one before it opens it
    pub(super) fn read_was(&self, p: &Path, op: &str) -> R<FileWas> {
        self.log_shared(|| crate::eval::Shared::FileRead);
        let host = self.reads(op, &format!("reading {}", p.display()))?;
        self.check_dump_read(host, p)?;
        if host.is_special(p) {
            return Err(Fault::unsupported(format!(
                "{op} reading {}, which is no regular file, so reading it takes what it holds from every later reader",
                p.display()
            )));
        }
        host.file_was(p).overlay(
            p,
            self.output
                .pending_writes
                .borrow()
                .iter()
                .map(PendingWrite::pending),
            |p| host.identity(p),
        )
    }

    fn pending_directory(&self, host: &HostReads, p: &Path) -> R<bool> {
        for w in self.output.pending_writes.borrow().iter() {
            if w.pending()
                .creates_directory(p, &mut |p| host.identity(p))?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `p` is a directory once the writes the check holds have landed, as TLC, which
    /// made them already, finds it
    pub(super) fn directory_at(&self, host: &HostReads, p: &Path) -> R<bool> {
        self.log_shared(|| crate::eval::Shared::FileRead);
        self.check_dump_read(host, p)?;
        Ok(host.is_dir(p) || self.pending_directory(host, p)?)
    }

    /// A missing JSON file raises the override's IOException at the first use
    fn read_json(&self, path: &str, op: JavaNative, method: &str) -> R<String> {
        self.read_if_exists(path, short_name(op))?.ok_or_else(|| {
            Fault::Method(format!(
                "Attempted to apply the operator overridden by the Java method\n\
                 public static tlc2.value.IValue tlc2.overrides.Json.{method}(tlc2.value.impl.StringValue) throws java.io.IOException,\n\
                 but it produced the following error:\n{path} (No such file or directory)"
            ))
        })
    }

    /// The text of file `path`, or `None` when nothing is there, read once, as a pipe gives
    /// its text only to the first reader
    fn read_if_exists(&self, path: &str, op: &str) -> R<Option<String>> {
        let p = self.path(path, op)?;
        match self.read_was(&p, op)? {
            FileWas::Missing => Ok(None),
            was => utf8(self.bytes_of(&p, was, op)?, &p, op).map(Some),
        }
    }

    /// CSVRead: each line of the file, split where Java's `String.split` splits it on
    /// `delim`, as a record of `columns`; `<<>>` for a file that does not exist
    fn csv_read(&self, columns: &Value, delim: &str, path: &str) -> R<Value> {
        let Some(cols) = self.to_tuple(columns)? else {
            return Err(Fault::eval(format!(
                "CSVRead of the columns {columns}, which are not a sequence"
            )));
        };
        // the Java reads the columns' names only once it has a file to read
        let Some(text) = self.read_if_exists(path, "CSVRead")? else {
            return Ok(Value::empty_seq());
        };
        let names = cols
            .iter()
            .map(|c| match c {
                Value::Str(n) => Ok(n.clone()),
                _ => Err(Fault::eval(format!(
                    "CSVRead of the column {c}, which is no string"
                ))),
            })
            .collect::<R<Vec<Atom>>>()?;
        let mut rows = Vec::new();
        for line in formats::java_lines(&text) {
            let vals = formats::java_split(line, delim)?;
            // TLC's Java pairs the names and the values as given, which leaves a record it
            // cannot use when their counts differ
            if vals.len() != names.len() {
                return Err(Fault::unsupported(format!(
                    "CSVRead of a line with {} fields for {} columns, which TLC's Java leaves malformed",
                    vals.len(),
                    names.len()
                )));
            }
            let i = &self.prog.interner;
            let vals = vals.iter().map(|v| Value::Str(i.atom(v)));
            rows.push(names.iter().cloned().zip(vals).collect::<Vec<_>>());
        }
        // TLC's Java builds every row on one array of names
        let record = match rows.len() {
            0 | 1 => Value::insertion_record,
            _ => Value::shared_names_record,
        };
        let row = |fields: Vec<_>| match fields.len() {
            0 => Ok(Value::empty_seq()),
            _ => record(fields, self.budget()),
        };
        let out = rows.into_iter().map(row).collect::<R<Vec<_>>>()?;
        Value::seq(out, self.budget())
    }

    /// CBORDeserialize: the value a file's bytes encode
    fn cbor_deserialize(&self, path: &str) -> R<Value> {
        let op = format!("CBORDeserialize could not read {path}");
        let p = self.path(path, "CBORDeserialize")?;
        let bytes = match self.read_was(&p, "CBORDeserialize")? {
            FileWas::Missing => {
                return Err(Fault::eval(format!("{op}: the file does not exist.")));
            }
            FileWas::Dir => {
                return Err(Fault::eval(format!(
                    "{op}: java.io.IOException: Is a directory"
                )));
            }
            was => self.bytes_of(&p, was, "CBORDeserialize")?,
        };
        cbor::decode(
            &bytes,
            &op,
            &self.prog.interner,
            &|m| self.has_model(m),
            self.budget(),
        )
    }
}
