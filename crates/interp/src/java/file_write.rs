//! The file writers of CSV, Json, Serialization and IOUtils: what each encodes, when it may
//! write, and the errors opening its file gives

use std::path::Path;

use warpspec_sema::hir::JavaNative;
use warpspec_tlc_value::file::{self, FileWas, FileWriter, Unopened};

use super::effects::StartupWrite;
use super::pending_writes::PendingWrite;
use super::{Call, short_name};
use crate::capability::HeldBy;
use crate::error::{Fault, R};
use crate::eval::{Machine, Stage, concrete_function};
use crate::host::{HeldBytes, HostReads, HostServices, WriteMode};
use crate::value::{Atom, Value};
use crate::{cbor, formats};

/// The directory a writer opens its file in
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Parent {
    Present,
    Missing,
}

/// How `writer` changes the file it opens
fn write_mode(writer: FileWriter) -> WriteMode {
    if writer.appends() {
        WriteMode::Append
    } else {
        WriteMode::Replace
    }
}

impl<'p> Machine<'p> {
    /// Encodes the value a [`super::Reach::Write`] operator is given and writes its file,
    /// encoding it whole first, so a value the Java refuses leaves the file as it was. Each of
    /// them gives TRUE
    pub(super) fn write_host(&self, call: &Call<'_>) -> R<Value> {
        let budget = call.budget;
        let (writer, path, data) = match (call.op(), call.vals) {
            (JavaNative::CsvWrite, [Value::Str(template), v, Value::Str(p)]) => {
                // the sequence's members, each as TLC prints it, formatted into the template
                (
                    FileWriter::CsvWrite,
                    p,
                    formats::csv_write(template.as_str(), v, budget)?.into_bytes(),
                )
            }
            (
                JavaNative::CsvWriteRecord,
                [r, Value::Str(delim), Value::Bool(headers), Value::Str(p)],
            ) => {
                // the record's field names where `headers` holds, and then its values
                let text = formats::csv_write_record(r, delim.as_str(), *headers, budget)?;
                (FileWriter::CsvWriteRecord, p, text.into_bytes())
            }
            (JavaNative::JsonSerialize, [Value::Str(p), v]) => {
                let text = match self.to_tuple(v)? {
                    Some(xs) => formats::json_file_text(&Value::tuple(xs), budget)?,
                    None => {
                        formats::json_file_text(concrete_function(v, budget)?.as_ref(), budget)?
                    }
                };
                (FileWriter::Json, p, text.into_bytes())
            }
            (JavaNative::NdJsonSerialize, [Value::Str(p), v]) => {
                let Some(xs) = self.to_tuple(v)? else {
                    return Err(Fault::eval(format!(
                        "ndJsonSerialize of {v}, which is not a sequence"
                    )));
                };
                (
                    FileWriter::NdJson,
                    p,
                    formats::nd_json_file_text(&Value::tuple(xs), budget)?.into_bytes(),
                )
            }
            (JavaNative::CborSerialize, [Value::Str(p), v]) => (
                FileWriter::Cbor,
                p,
                cbor::encode(v, "CBORSerialize", budget)?,
            ),
            (JavaNative::IoSerialize, [v, Value::Str(p), Value::Bool(compress)]) => {
                let model = |name: &str| self.model_index(name);
                (
                    FileWriter::IoSerialize,
                    p,
                    crate::tlc_bin::encode(v, &model, *compress, budget)?,
                )
            }
            _ => return Err(call.rejected()),
        };
        self.write_file(call.op(), writer, path, data)?;
        Ok(Value::TRUE)
    }

    /// Retains the encoded bytes until trace recovery can no longer repeat the write
    fn write_file(&self, op: JavaNative, writer: FileWriter, path: &Atom, data: Vec<u8>) -> R<()> {
        if self.stage.get() == Stage::Ordered {
            if !op.id().runtime_writer() || !self.authority.is_live() {
                return Err(Fault::unsupported("runtime write without an ordered check"));
            }
            let shown = path.as_str();
            let path = self.path(shown, &op.name())?;
            if writer == FileWriter::Json {
                let host = self.host(&op.name(), "checking the JSON destination")?;
                self.check_open(host, writer, &path, shown)?;
            }
            return self.hold(
                HeldBytes {
                    path,
                    data,
                    mode: write_mode(writer),
                    create_parents: writer.creates_parents(),
                },
                HeldBy::Search,
            );
        }
        self.write_now(op, writer, path.as_str(), &data)
    }

    /// Java reports an open failure in the evaluating operator even when we hold its bytes
    fn check_open(&self, host: &HostServices, writer: FileWriter, p: &Path, shown: &str) -> R<()> {
        if self.directory_at(host.reads(), p)? {
            return Err(Fault::eval(writer.unopened(shown, Unopened::Directory)));
        }
        if writer == FileWriter::Json && host.write_denied(p) {
            return Err(Fault::eval(
                writer.unopened(shown, Unopened::PermissionDenied),
            ));
        }
        Ok(())
    }

    /// The error Java raises where it cannot open the file, with the directory it is in
    fn check_opens(
        &self,
        host: &HostServices,
        op: JavaNative,
        writer: FileWriter,
        path: &str,
        p: &Path,
    ) -> R<()> {
        self.check_open(host, writer, p, path)?;
        if !writer.creates_parents()
            && self.parent_of(op, host.reads(), p, path)? == Parent::Missing
        {
            return Err(Fault::eval(writer.unopened(path, Unopened::NoParent)));
        }
        Ok(())
    }

    fn write_now(&self, op: JavaNative, writer: FileWriter, path: &str, data: &[u8]) -> R<()> {
        let p = self.path(path, short_name(op))?;
        // CSV, Json and CBOR writers return TRUE on success, unlike Serialize and IOExec
        if self.stage.get() == Stage::Startup
            && let Some(host) = self.authority.host()
            && host.startup_write(&p) == StartupWrite::Withheld
        {
            self.check_opens(host, op, writer, path, &p)?;
            if host.write_denied(&p) {
                return Err(Fault::unsupported(format!(
                    "{} writes {path}, which this user may not open",
                    op.name()
                )));
            }
            return Ok(());
        }
        self.write_opened(op, writer, path, &p, || (data, ()))
    }

    /// Check the open before encoding. The writer can truncate a file even
    /// when encoding fails, so the conversion result travels with the bytes
    pub(super) fn write_opened<T, B: AsRef<[u8]>>(
        &self,
        op: JavaNative,
        writer: FileWriter,
        path: &str,
        p: &Path,
        encode: impl Fn() -> (B, T),
    ) -> R<T> {
        self.write_with(op, p, path, |granted| {
            self.check_opens(granted.host(), op, writer, path, p)?;
            let (data, result) = encode();
            granted
                .write_bytes(
                    p,
                    data.as_ref(),
                    write_mode(writer),
                    writer.creates_parents(),
                )
                .map_err(|e| {
                    let short = short_name(op);
                    Fault::Internal(format!("{short}: {}: {e}", p.display()))
                })?;
            Ok(result)
        })
    }

    /// The directory a writer that makes none opens `p` in, once the writes the check holds
    /// have landed; one that is neither there nor missing, such as a file, is refused, since
    /// Java's error for it is not modelled
    pub(super) fn parent_of(
        &self,
        op: JavaNative,
        host: &HostReads,
        p: &Path,
        shown: &str,
    ) -> R<Parent> {
        let Some(dir) = p.parent().filter(|d| !d.as_os_str().is_empty()) else {
            return Ok(Parent::Present);
        };
        if self.directory_at(host, dir)? {
            return Ok(Parent::Present);
        }
        let held = FileWas::Missing.overlay(
            dir,
            self.output
                .pending_writes
                .borrow()
                .iter()
                .map(PendingWrite::pending),
            |p| host.identity(p),
        )?;
        match (host.identity(dir), held) {
            (file::Identity::Missing { .. }, FileWas::Missing) => Ok(Parent::Missing),
            _ => Err(Fault::unsupported(format!(
                "{} writes {shown}, in {}, which is no directory",
                op.name(),
                dir.display()
            ))),
        }
    }
}
