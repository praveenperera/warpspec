//! TLC's `-dumpTrace` POSTCONDITIONs, `_JsonTrace` and `_TLAPlusCounterExample`, which write
//! the counterexample through the same file writers a spec's own Json and IOUtils calls take

use warpspec_tlc_value::file::{FileWriter, Identity, Unopened};
use warpspec_tlc_value::order::fields_in_tlc_order;

use super::JavaNative;
use super::counterexample::{StepAction, unnamed_action};
use crate::action::LabelArgs;
use crate::check::CheckError;
use crate::diag::{TraceDump, TraceFormat};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::execution::Behavior;
use crate::finalize::DumpWrite;
use crate::load::SpecEntry;
use crate::value::Value;

impl TraceFormat {
    /// The POSTCONDITION TLC writes the file in, and where its module defines it
    pub(crate) fn postcondition(&self) -> (&'static str, &'static str) {
        match self {
            TraceFormat::Json => (
                "_JsonTrace",
                "line 11, col 5 to line 15, col 63 of module _JsonTrace",
            ),
            TraceFormat::Tla { .. } => (
                "_TLAPlusCounterExample",
                "line 19, col 5 to line 28, col 75 of module _TLAPlusCounterExample",
            ),
        }
    }
}

/// A refusal to write the file at `path` leaves out a file the check was asked for, which is
/// a fault of its output rather than of the spec
fn unwritten(path: &str, fault: Fault) -> Fault {
    if fault.is_refusal() {
        return Fault::Internal(format!(
            "cannot write the counterexample to {path}: {}",
            fault.message()
        ));
    }
    fault
}

impl Machine<'_> {
    /// Writes the counterexample `behavior` to the file `dump` names, held with the check's
    /// other writes until its answer stands
    pub(crate) fn write_trace_dump(&self, dump: &TraceDump, behavior: &Behavior) -> R<DumpWrite> {
        let budget = self.budget();
        let i = &self.prog.interner;
        // the command line's POSTCONDITIONs run before the one that writes the spec
        let trace = self.recorded(behavior, false, |action| self.dumped_action(action))?;
        let written = match &dump.format {
            TraceFormat::Json => {
                let mut names = Vec::new();
                for state in behavior.states() {
                    let Value::Rec(fields, _) = state else {
                        return Err(Fault::Internal("a trace state that is no record".into()));
                    };
                    for (name, _) in fields_in_tlc_order(fields) {
                        let name = Value::Str(name.clone());
                        if !names.contains(&name) {
                            names.push(name);
                        }
                    }
                }
                let fields = vec![
                    (i.atom("counterexample"), trace),
                    (i.atom("vars"), Value::set(names, budget, true)?),
                ];
                let value = Value::insertion_record(fields, budget)?;
                if self.leads_through_a_file(&dump.path)? {
                    let why = FileWriter::Json.unopened(&dump.path, Unopened::NotDirectory);
                    return Err(Fault::eval(why));
                }
                // Json.serialize opens FileWriter before getNode. Hold the empty
                // replacement on conversion failure just like a successful dump
                let path = self.path(&dump.path, "JsonSerialize")?;
                let converted = self
                    .holding_trace_dump(|| {
                        self.write_opened(
                            JavaNative::JsonSerialize,
                            FileWriter::Json,
                            &dump.path,
                            &path,
                            || match warpspec_tlc_value::formats::json_file_text(&value, budget) {
                                Ok(text) => (text, Ok(())),
                                Err(f) => (String::new(), Err(f)),
                            },
                        )
                    })
                    .map_err(|f| unwritten(&dump.path, f))?;
                if let Err(f) = converted {
                    return Ok(DumpWrite::Conversion(CheckError::raised(f)?));
                }
                true
            }
            TraceFormat::Tla { module } => {
                // Serialize evaluates its text argument before opening the file
                let body = match trace.to_tla_string(budget) {
                    Ok(body) => body,
                    Err(f) => return Ok(DumpWrite::Conversion(CheckError::raised(f)?)),
                };
                let text = format!(
                    "---- MODULE {module} ----\nLOCAL INSTANCE TLC\n\nCounterExample == \n\t{body}\n\n===="
                );
                self.holding_trace_dump(|| self.serialize_module(&dump.path, &text))?
            }
        };
        if !written {
            return Ok(DumpWrite::False);
        }
        if dump.announce {
            let said = i.atom(&format!("CounterExample written: {}", dump.path));
            self.print_line(vec![Value::Str(said).to_string()])?;
        }
        Ok(DumpWrite::Written)
    }

    /// Whether some directory `path` names is a file, so nothing can be written there
    fn leads_through_a_file(&self, path: &str) -> R<bool> {
        let at = self.path(path, "JsonSerialize")?;
        let reads = self.reads(&JavaNative::JsonSerialize.name(), "writes a trace dump")?;
        let nearest = at.ancestors().skip(1).find(|dir| {
            !matches!(
                reads.identity(dir),
                Identity::Missing { .. } | Identity::Unknown
            )
        });
        Ok(nearest.is_some_and(|dir| !reads.is_dir(dir)))
    }

    /// Replaces the file at `path` by `text`, false where Java could not write it
    fn serialize_module(&self, path: &str, text: &str) -> R<bool> {
        if self.leads_through_a_file(path)? {
            return Ok(false);
        }
        let op = JavaNative::Serialize;
        let at = self.path(path, "Serialize")?;
        let has = |option: &str| ["WRITE", "CREATE", "TRUNCATE_EXISTING"].contains(&option);
        let failed = |_: String| Ok(Value::FALSE);
        self.write_with(op, &at, path, |granted| {
            self.serialize_file(granted, &at, path, text, has, failed)
        })
        .map(|result| result != Value::FALSE)
        .map_err(|f| unwritten(path, f))
    }

    /// TLC's record of the action a dumped step took: its name, where it is, and the values
    /// it was called with
    fn dumped_action(&self, action: StepAction<'_>) -> R<Value> {
        let refuse = |why: String| Fault::unsupported(format!("a trace dump whose step {why}"));
        let StepAction::Taken(Some(label)) = action else {
            // a stutter on an initial state, which no action reached
            return self.spec_entry_record(&unnamed_action());
        };
        let sites = self.prog.sites.as_ref();
        let site = sites.and_then(|s| s.action(&label.name));
        let body = || {
            let action = self
                .actions
                .get()?
                .get(usize::try_from(label.split).ok()?)?;
            self.prog.locations.get(&action.predicate().0.id())
        };
        // TLC places a step through an INSTANCE at the INSTANCE
        let at = site.as_ref().and_then(|s| s.instance).or_else(body);
        let at =
            at.ok_or_else(|| refuse(format!("takes {}, which has no known location", label.name)))?;
        let entry = self.spec_entry_record(&SpecEntry {
            name: label.name.to_string(),
            loc: at.clone(),
        })?;
        let args = match &label.args {
            None => return Ok(entry),
            Some(LabelArgs::Values(args)) => args,
            Some(LabelArgs::WithOperator(_)) => {
                return Err(refuse(format!(
                    "takes {}, which was called with an operator",
                    label.name
                )));
            }
        };
        let params = site
            .map(|s| s.params)
            .filter(|p| p.len() == args.len())
            .ok_or_else(|| {
                refuse(format!(
                    "takes {}, whose parameters are not known",
                    label.name
                ))
            })?;
        let Value::Rec(fields, _) = &entry else {
            return Err(Fault::Internal("an action entry that is no record".into()));
        };
        let i = &self.prog.interner;
        let budget = self.budget();
        let context = params.iter().map(|p| i.atom(p)).zip(args.iter().cloned());
        let names = params.iter().map(|p| Value::Str(i.atom(p))).collect();
        let mut fields: Vec<_> = fields_in_tlc_order(fields).cloned().collect();
        fields.push((
            i.atom("context"),
            Value::insertion_record(context.collect(), budget)?,
        ));
        fields.push((i.atom("parameters"), Value::tuple(budget.items(names)?)));
        Value::insertion_record(fields, budget)
    }
}
