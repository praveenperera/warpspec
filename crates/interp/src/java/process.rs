//! IOUtils' process operators: the command they run and the record of how it ended

use warpspec_sema::hir::{Expr, JavaNative};

use super::java_form::{JavaForm, unheld};
use super::{Call, short_name};
use crate::error::{Fault, R};
use crate::eval::{Env, Machine, concrete_function};
use crate::formats;
use crate::value::Value;

impl<'p> Machine<'p> {
    /// Runs the command of a [`super::Reach::Process`] operator, whose arguments `args` give
    /// how TLC holds the tuples the Java takes
    pub(super) fn run_process(&self, call: &Call<'_>, args: &'p [Expr], env: &Env<'p>) -> R<Value> {
        let op = call.op();
        match (op, call.vals) {
            (JavaNative::IoExec, [cmd]) => self.exec(op, None, cmd, &args[0], None, env),
            (JavaNative::IoEnvExec, [vars, cmd]) => {
                self.exec(op, Some(vars), cmd, &args[1], None, env)
            }
            (JavaNative::IoExecTemplate, [cmd, ps]) => {
                self.exec(op, None, cmd, &args[0], Some((ps, &args[1])), env)
            }
            (JavaNative::IoEnvExecTemplate, [vars, cmd, ps]) => {
                self.exec(op, Some(vars), cmd, &args[1], Some((ps, &args[2])), env)
            }
            _ => Err(call.rejected()),
        }
    }

    /// The record IOUtils' process and serialization operators give, its fields in the Java's
    /// order, which [`Machine::result_order`] has found to be TLC's where it is taken whole
    pub(super) fn exec_record(&self, exit: i64, stdout: &str, stderr: &str) -> R<Value> {
        let i = &self.prog.interner;
        Value::insertion_record(
            vec![
                (i.atom("exitValue"), Value::Int(exit)),
                (i.atom("stdout"), Value::Str(i.atom(stdout))),
                (i.atom("stderr"), Value::Str(i.atom(stderr))),
            ],
            self.budget(),
        )
    }

    /// Refuses `op`'s result record taken whole where TLC's order of the names `exitValue`,
    /// `stdout`, `stderr` is not the Java's. Every such record shares one static array of
    /// those names, which normalizing any of them sorts in place under all the others, whose
    /// values then pair with the wrong names
    pub(super) fn result_order(&self, op: JavaNative) -> R<()> {
        let i = &self.prog.interner;
        let names = [i.atom("exitValue"), i.atom("stdout"), i.atom("stderr")];
        if names[0] < names[1] && names[1] < names[2] {
            return Ok(());
        }
        Err(Fault::unsupported(format!(
            "{}'s result record taken whole, which TLC holds with its fields in the Java's order exitValue, stdout, stderr, unlike its order of those names here (reading one field is computed)",
            op.name()
        )))
    }

    /// IOUtils' process operators: runs `cmd`, a sequence of strings, each first formatted
    /// with `params` as Java's `String.format` does for the template operators, in the
    /// working directory with the environment plus `vars`, and gives its exit value and output
    fn exec(
        &self,
        op: JavaNative,
        vars: Option<&Value>,
        cmd: &Value,
        cmd_expr: &'p Expr,
        params: Option<(&Value, &'p Expr)>,
        env: &Env<'p>,
    ) -> R<Value> {
        let short = short_name(op);
        // the Java takes the command and its parameters only as tuples
        for (v, e) in std::iter::once((cmd, cmd_expr)).chain(params) {
            match self.java_form_of(v, e, env) {
                JavaForm::Function => {
                    return Err(Fault::eval(format!(
                        "The argument of {short} should be a sequence, but instead it is:\n{v}"
                    )));
                }
                JavaForm::Unknown => return Err(unheld(op, v)),
                JavaForm::Plain => {}
            }
        }
        let strings = |v: &Value| -> R<Vec<String>> {
            let Value::Seq(xs, _) = v else {
                return Err(Fault::eval(format!(
                    "{short} of {v}, which is not a sequence of strings"
                )));
            };
            xs.iter()
                .map(|x| match x {
                    Value::Str(s) => Ok(s.as_str().to_string()),
                    _ => Err(Fault::eval(format!(
                        "{short} of {v}, which holds {x}, not a string"
                    ))),
                })
                .collect()
        };
        let mut argv = strings(cmd)?;
        if let Some((ps, _)) = params {
            let ps = strings(ps)?;
            for a in &mut argv {
                *a = formats::java_format(a, &ps).map_err(|f| match f {
                    Fault::Eval(m) => Fault::eval(m.replacen("CSVWrite", short, 1)),
                    f => f,
                })?;
            }
        }
        let vars = vars
            .map(|v| concrete_function(v, self.budget()))
            .transpose()?;
        let vars: Vec<(String, String)> = match vars.as_deref() {
            None => Vec::new(),
            Some(Value::Rec(fs, _)) => fs
                .iter()
                // TLC passes a string as it is and any other value as it prints it
                .map(|(k, v)| {
                    let v = match v {
                        Value::Str(s) => s.as_str().to_string(),
                        v => v.to_tla_string(self.budget())?,
                    };
                    Ok((k.as_str().to_string(), v))
                })
                .collect::<R<_>>()?,
            Some(Value::Seq(xs, _)) if xs.is_empty() => Vec::new(),
            Some(e) => {
                return Err(Fault::eval(format!(
                    "{short} of the environment {e}, which is not a record"
                )));
            }
        };
        if argv.is_empty() {
            return Err(Fault::eval(format!("{short} of an empty command")));
        }
        if cfg!(not(unix)) {
            // Java's launcher finds and starts a program its own way there (`PATHEXT`, `cmd`
            // for a script, names whose case it ignores), which this does not reproduce
            return Err(Fault::unsupported(format!(
                "{short} running {} on this system, where Java's launcher finds and starts programs otherwise than on Unix",
                argv[0]
            )));
        }
        let (host, grant) = self.process_grant(op, &format!("runs {}", argv.join(" ")))?;
        let Some(program) = host.program(&argv[0]) else {
            return Err(Fault::eval(format!(
                "{short}: Cannot run program \"{}\": error=2, No such file or directory",
                argv[0]
            )));
        };
        let args: Vec<_> = argv[1..].iter().map(Into::into).collect();
        let env: Vec<_> = vars
            .into_iter()
            .map(|(k, v)| (k.into(), Some(v.into())))
            .collect();
        let out = host
            .run(grant, program.as_os_str(), &args, &env, &mut || {
                self.output.changed_world.set(true)
            })
            .map_err(Fault::unsupported)?
            .map_err(|e| {
                Fault::eval(format!("{short}: Cannot run program \"{}\": {e}", argv[0]))
            })?;
        self.exec_record(
            out.exit,
            &String::from_utf8_lossy(&out.stdout),
            &String::from_utf8_lossy(&out.stderr),
        )
    }
}
