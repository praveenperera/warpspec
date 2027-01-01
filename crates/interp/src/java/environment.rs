//! IOUtils' `IOEnv`: the environment record, one of its fields, and the names it holds

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::value::{Atom, Value};

impl<'p> Machine<'p> {
    /// The whole environment record, using the same order as IOUtils initialization
    pub(super) fn env_record(&self) -> R<Value> {
        let env = self.authority.environment().ok_or_else(|| {
            Fault::unsupported("IOUtils!IOEnv in an evaluation that may not read the host")
        })?;
        let entries = env
            .all()
            .and_then(|vars| warpspec_sema::order::io_environment_of(vars, &[]))
            .map_err(|why| Fault::unsupported(format!("IOUtils!IOEnv: {why}")))?;
        let budget = self.budget();
        let mut fields = budget.vec(entries.len())?;
        let interner = &self.prog.interner;
        for (name, value) in entries {
            fields.push((interner.atom(&name), Value::Str(interner.atom(&value))));
        }
        Value::rec(fields, budget)
    }

    /// The value of the environment variable `name` as the run reads the host; IOUtils interned
    /// it already
    fn env_lookup(&self, name: &str) -> R<Option<String>> {
        let env = self.authority.environment().ok_or_else(|| {
            Fault::unsupported(format!(
                "IOUtils!IOEnv reading {name}, in an evaluation that may not read the host"
            ))
        })?;
        env.var(name).map_err(|why| {
            Fault::unsupported(format!(
                "IOUtils!IOEnv reading {name} from a captured environment IOUtils cannot read: \
                 {why}"
            ))
        })
    }

    /// A projection from the environment already interned by IOUtils
    pub(super) fn env_var(&self, name: &Atom) -> R<Value> {
        let Some(v) = self.env_lookup(name.as_str())? else {
            return Err(Fault::eval(format!(
                "Attempted to access nonexistent field {} of the record IOEnv",
                name.as_str()
            )));
        };
        Ok(Value::Str(self.prog.interner.atom(&v)))
    }

    /// Whether the environment sets `name`, which interns nothing: TLC's record holds every
    /// variable, and the name is a string the check has interned already
    pub(super) fn env_has(&self, name: &Atom) -> R<bool> {
        let n = name.as_str();
        // the environment holds no such name, which TLC's Java parses differently
        if n.is_empty() || n.contains(['=', '\0']) {
            return Err(Fault::unsupported(format!(
                "\"{n}\" \\in DOMAIN IOEnv, a name no environment variable can have"
            )));
        }
        Ok(self.env_lookup(n)?.is_some())
    }
}
