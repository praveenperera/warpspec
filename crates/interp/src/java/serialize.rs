//! IOUtils' `Serialize` and `Deserialize` in the TXT format, whose Java turns most failures
//! into the record it returns

use std::path::Path;

use warpspec_sema::hir::{Expr, JavaNative};
use warpspec_tlc_value::file::FileWas;

use super::admission::Admitted;
use super::file_write::Parent;
use super::java_form::{JavaForm, unheld};
use super::short_name;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Env, Machine};
use crate::formats;
use crate::host::{GrantedWrite, WriteMode};
use crate::value::Value;

/// The refusal of what an argument's error becomes in an operator that turns any exception
/// into its own result record, whose Java text tier 0 does not reproduce
fn caught(op: JavaNative, f: Fault) -> Fault {
    match f {
        Fault::Eval(m) | Fault::Undefined(m) | Fault::Assert(m) => Fault::unsupported(format!(
            "{}'s argument failing ({m}), which TLC's Java reports in its result as the Java exception's text",
            op.name()
        )),
        u => u,
    }
}

impl<'p> Machine<'p> {
    /// Evaluates argument `a` of `op`, an operator whose Java turns an argument's error into
    /// its result record
    fn caught_arg(&self, op: JavaNative, a: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.eval(a, env, cx).map_err(|f| caught(op, f))
    }

    /// The TXT options of Serialize or Deserialize, or the record the Java gives for them:
    /// `Err` holds what the operator gives instead
    fn txt_options(
        &self,
        op: JavaNative,
        opts: &Value,
        e: &'p Expr,
        env: &Env<'p>,
    ) -> R<Result<formats::TxtOptions, Value>> {
        let short = short_name(op);
        match self.java_form_of(opts, e, env) {
            JavaForm::Function => {
                return Ok(Err(self.exec_record(
                    1,
                    "",
                    &format!(
                        "{short} error invalid parameters: java.lang.ClassCastException: class tlc2.value.impl.FcnRcdValue cannot be cast to class tlc2.value.impl.RecordValue (tlc2.value.impl.FcnRcdValue and tlc2.value.impl.RecordValue are in unnamed module of loader 'app')"
                    ),
                )?));
            }
            JavaForm::Unknown => return Err(unheld(op, opts)),
            JavaForm::Plain => {}
        }
        match formats::txt_options(opts, short, self.budget())? {
            Some(o) => Ok(Ok(o)),
            None => Err(Fault::unsupported(format!(
                "{} of the options {opts}, which TLC's Java does not read as the TXT format",
                op.name()
            ))),
        }
    }

    /// IOUtils' Serialize in the TXT format, which writes string `v` to `dest` with the
    /// options' charset and open options and reports how that went
    pub(super) fn serialize(
        &self,
        admitted: Admitted,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let op = admitted.op();
        // the Java reads the options first
        let opts = self.caught_arg(op, &args[2], env, cx)?;
        let txt = match self.txt_options(op, &opts, &args[2], env)? {
            Ok(t) => t,
            Err(record) => return Ok(record),
        };
        // the Java casts the open options to a tuple
        if let Some(a) = self.prog.interner.get("openOptions") {
            match self.java_form_of_field(&args[2], env, &a, 0) {
                JavaForm::Plain => {}
                _ => {
                    return Err(Fault::unsupported(
                        "Serialize's open options, which the interpreter cannot tell TLC holds as a tuple rather than a function",
                    ));
                }
            }
        }
        let payload = self.caught_arg(op, &args[0], env, cx)?;
        let dest = self.caught_arg(op, &args[1], env, cx)?;
        let (Value::Str(payload), Value::Str(path)) = (&payload, &dest) else {
            return Err(Fault::unsupported(format!(
                "Serialize of {payload} to {dest}, which TLC's Java fails to cast with an exception text the interpreter does not reproduce"
            )));
        };
        let (payload, path) = (payload.as_str(), path.as_str());
        let Some(open) = &txt.open else {
            return Err(Fault::unsupported(
                "Serialize's open options, which TLC's Java fails on with an exception text the interpreter does not reproduce",
            ));
        };
        if !txt.charset_holds(payload) {
            return Err(Fault::unsupported(
                "Serialize of characters outside its charset, which Java replaces in a way the interpreter does not reproduce",
            ));
        }
        let failed = |m: String| {
            self.exec_record(1, "", &format!("Serialize error writing to the file: {m}"))
        };
        let mut set: Vec<&str> = Vec::new();
        for o in open {
            match formats::OPEN_OPTIONS.iter().find(|x| **x == o.as_str()) {
                Some(x) => {
                    if !set.contains(x) {
                        set.push(x);
                    }
                }
                None => {
                    return failed(format!(
                        "java.lang.IllegalArgumentException: No enum constant java.nio.file.StandardOpenOption.{o}"
                    ));
                }
            }
        }
        // Files.writeString opens with CREATE, TRUNCATE_EXISTING and WRITE when given none
        if set.is_empty() {
            set.extend(["CREATE", "TRUNCATE_EXISTING", "WRITE"]);
        }
        let has = |o: &str| set.contains(&o);
        if has("READ") {
            return failed("java.lang.IllegalArgumentException: READ not allowed".into());
        }
        if has("APPEND") && has("TRUNCATE_EXISTING") {
            return failed(
                "java.lang.IllegalArgumentException: APPEND + TRUNCATE_EXISTING not allowed".into(),
            );
        }
        // options that change how the file is kept on disk, not what it holds
        if has("DELETE_ON_CLOSE") || has("SPARSE") || has("SYNC") || has("DSYNC") {
            return Err(Fault::unsupported(format!(
                "Serialize with the open options {open:?}, which change how the file is kept on disk"
            )));
        }

        let p = match self.path(path, "Serialize") {
            Ok(p) => p,
            Err(f @ Fault::Unsupported(_)) => return Err(f),
            Err(_) => return failed(format!("java.nio.file.NoSuchFileException: {path}")),
        };
        self.write_with(op, &p, path, |granted| {
            self.serialize_file(granted, &p, path, payload, has, failed)
        })
    }

    pub(super) fn serialize_file(
        &self,
        granted: GrantedWrite<'_>,
        p: &Path,
        path: &str,
        payload: &str,
        has: impl Fn(&str) -> bool,
        failed: impl Fn(String) -> R<Value>,
    ) -> R<Value> {
        let host = granted.host();
        // Java writes without reading what was there, where reading a pipe would take it
        let was = self.read_was(p, "Serialize")?;
        let is_dir = was == FileWas::Dir;
        // Java writes bytes without decoding what was there, so any bytes may be replaced;
        // it reads none, so a file it may write but not read takes a write that replaces or
        // extends it whole
        let whole = has("TRUNCATE_EXISTING") || has("APPEND");
        let prior = match was {
            // CREATE_NEW finds the link itself and makes nothing where it leads
            FileWas::Missing if has("CREATE_NEW") && host.reads().is_link(p) => {
                return failed(format!("java.nio.file.FileAlreadyExistsException: {path}"));
            }
            FileWas::Missing => None,
            FileWas::Dir => Some(Vec::new()),
            FileWas::Bytes(b) => Some(b),
            FileWas::Unreadable(_) if whole || has("CREATE_NEW") || host.write_denied(p) => {
                Some(Vec::new())
            }
            FileWas::Unreadable(e) => {
                return Err(Fault::unsupported(format!(
                    "Serialize over part of {}, which the interpreter cannot read to keep the rest: {e}",
                    p.display()
                )));
            }
        };
        let missing_dir = || {
            self.parent_of(JavaNative::Serialize, host.reads(), p, path)
                .map(|parent| parent == Parent::Missing)
        };
        match &prior {
            None if !(has("CREATE") || has("CREATE_NEW")) || missing_dir()? => {
                return failed(format!("java.nio.file.NoSuchFileException: {path}"));
            }
            Some(_) if has("CREATE_NEW") => {
                return failed(format!("java.nio.file.FileAlreadyExistsException: {path}"));
            }
            Some(_) if is_dir => {
                return failed(format!(
                    "java.nio.file.FileSystemException: {path}: Is a directory"
                ));
            }
            // a file this user may not write, which Java opens and fails on
            _ if host.write_denied(p) => {
                return failed(format!("java.nio.file.AccessDeniedException: {path}"));
            }
            _ => {}
        }
        // without APPEND or TRUNCATE_EXISTING the payload overwrites the file from its start
        // and leaves what lies past it
        let bytes = payload.as_bytes();
        let (data, append) = match prior {
            Some(_) if has("APPEND") => (bytes.to_vec(), true),
            Some(old) if !has("TRUNCATE_EXISTING") && old.len() > bytes.len() => {
                ([bytes, &old[bytes.len()..]].concat(), false)
            }
            _ => (bytes.to_vec(), false),
        };
        let mode = if append {
            WriteMode::Append
        } else {
            WriteMode::Replace
        };
        let r = granted.write_bytes(p, &data, mode, false);
        r.map_err(|e| Fault::unsupported(format!("Serialize: {}: {e}", p.display())))?;
        self.exec_record(0, "Finish writing to the file with success!", "")
    }

    /// IOUtils' Deserialize in the TXT format: the file's text as `stdout`, or the error
    /// reading it gave
    pub(super) fn deserialize(
        &self,
        admitted: Admitted,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let op = admitted.op();
        let opts = self.caught_arg(op, &args[1], env, cx)?;
        let txt = match self.txt_options(op, &opts, &args[1], env)? {
            Ok(t) => t,
            Err(record) => return Ok(record),
        };
        let src = self.caught_arg(op, &args[0], env, cx)?;
        let Value::Str(path) = &src else {
            return Err(Fault::unsupported(format!(
                "Deserialize of {src}, which TLC's Java fails to cast with an exception text the interpreter does not reproduce"
            )));
        };
        let path = path.as_str();
        let failed = |m: String| {
            self.exec_record(
                1,
                "",
                &format!("Deserialize error reading from the file: {m}"),
            )
        };
        let missing = || failed(format!("java.nio.file.NoSuchFileException: {path}"));
        let p = match self.path(path, "Deserialize") {
            Ok(p) => p,
            Err(Fault::Eval(_)) => return missing(),
            Err(f) => return Err(f),
        };
        match self.read_was(&p, "Deserialize")? {
            FileWas::Missing => missing(),
            FileWas::Dir => failed("java.io.IOException: Is a directory".into()),
            FileWas::Bytes(bytes) => match String::from_utf8(bytes) {
                Ok(text) if txt.charset_holds(&text) => self.exec_record(0, &text, ""),
                Err(e) if !txt.ascii => failed(format!(
                    "java.nio.charset.MalformedInputException: Input length = {}",
                    formats::java_malformed_len(e.as_bytes())
                )),
                _ => Err(Fault::unsupported(
                    "Deserialize of characters outside its charset, whose Java error the interpreter does not reproduce",
                )),
            },
            FileWas::Unreadable(e) => Err(Fault::unsupported(format!(
                "Deserialize of {}, which reading fails on with an error whose Java text the interpreter does not reproduce: {e}",
                p.display()
            ))),
        }
    }
}
