//! The CommunityModules and TLCExt operators TLC computes in Java, which tier 0 computes as
//! the Java does, value for value
//!
//! Each operator is bound by its module of origin and name, as TLC binds an override, so a
//! cfg replacement or another module's definition of the same name is evaluated as written.
//! [`Machine::java_call`] is the one way in. [`Machine::admit`] first decides whether the
//! operator may run where it is evaluated. The [`Admitted`] it gives is what the owner of the
//! operator's effect class takes, which the catalog in `warpspec_sema::overrides` assigns
//! ([`Reach`]):
//!
//! | Effect class | Owner | Where it may run |
//! | --- | --- | --- |
//! | [`Reach::Pure`] | `values`, `graphs`, `causal_order` | wherever TLC evaluates it |
//! | [`Reach::Read`] | `file_read`, `environment` | with a grant to read, after the check's own writes |
//! | [`Reach::Write`] | `file_write` | startup, ordered search and finalizers of a committed check |
//! | [`Reach::Process`] | `process` | startup and finalizers of a committed check |
//! | [`Reach::Random`] | `random` | wherever a draw may be recorded |
//! | [`Reach::Names`], [`Reach::Registers`], [`Reach::State`] | `run_state`, `counterexample` | where the run has what it reads |
//!
//! A pure method that only computes gets a [`Call`], which holds no [`Machine`], so it has
//! nothing to cause an effect with. `tlc_ext` and `serialize` hold the operators that evaluate
//! their own arguments. `effects` grants every host access, `pending_writes` holds what the
//! search and finalizers write until the answer stands, `java_form` tells a function from the
//! tuple or record it equals, and `trace_dump` writes `-dumpTrace` files
//!
//! Where TLC's answer rests on what tier 0 cannot reproduce (a Java exception's text, a
//! Java hash map's order, a value the Java holds as a function where an equal tuple or
//! record would pass) the operator is refused with the reason

mod admission;
mod causal_order;
mod counterexample;
mod effects;
mod environment;
mod file_read;
mod file_write;
mod graphs;
mod java_form;
mod pending_writes;
mod process;
mod random;
mod run_state;
mod serialize;
#[cfg(test)]
mod tests;
mod tlc_ext;
mod trace_dump;
mod values;

use warpspec_sema::hir::{Expr, ExprKind, JavaNative};
use warpspec_sema::overrides::EnvironmentInit;
pub use warpspec_sema::overrides::OverrideEffect as Reach;
use warpspec_sema::overrides::call::JavaCall;
use warpspec_tlc_value::java_call::check_values;

use crate::error::{Fault, R};
use crate::eval::{Binding, Ctx, Deferral, Effects, Env, Machine, lookup};
use crate::value::{Budget, Interner, Value};

use admission::Admitted;
pub(crate) use counterexample::unnamed_action;
pub use effects::{EffectObserver, StartupWrite};
pub(crate) use pending_writes::PendingWrite;
pub use pending_writes::{HeldUpdate, HeldWrite, PendingWrites};

/// How much of a Java operator's value its caller takes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Taken {
    Whole,
    /// One field of a result record, whose order of fields the caller cannot see
    OneField,
}

/// A Java method with its evaluated arguments, and all that a method which only computes may
/// use. It holds no [`Machine`], so no implementation given one alone can reach the host, a
/// register, a random draw or the state being evaluated
struct Call<'a> {
    admitted: Admitted,
    vals: &'a [Value],
    interner: &'a Interner,
    budget: Budget<'a>,
}

impl Call<'_> {
    fn op(&self) -> JavaNative {
        self.admitted.op()
    }

    /// The string `s`, interned as the Java interns each string it builds
    fn string(&self, s: &str) -> Value {
        Value::Str(self.interner.atom(s))
    }

    /// Why the arguments fit no method the owner of this operator's effect class computes
    fn rejected(&self) -> Fault {
        if !matches!(
            self.op(),
            JavaNative::JsonSerialize
                | JavaNative::NdJsonSerialize
                | JavaNative::JsonDeserialize
                | JavaNative::NdJsonDeserialize
                | JavaNative::CsvWrite
                | JavaNative::CsvWriteRecord
                | JavaNative::CsvRead
                | JavaNative::CsvRecords
                | JavaNative::CborSerialize
                | JavaNative::CborDeserialize
                | JavaNative::ChiSquare
                | JavaNative::IoSerialize
                | JavaNative::IoDeserialize
                | JavaNative::BitNot
                | JavaNative::BitShiftR
        ) {
            return Fault::unsupported(format!(
                "{} applied to {} arguments",
                self.op().name(),
                self.vals.len()
            ));
        }
        let vals: Vec<_> = self.vals.iter().map(Value::to_string).collect();
        Fault::eval(format!(
            "{} of {}, an argument of a type TLC's Java rejects",
            self.op().name(),
            vals.join(", ")
        ))
    }
}

/// The unqualified name of `op`, as the Java words its own errors
fn short_name(op: JavaNative) -> &'static str {
    op.id().operator().name
}

impl<'p> Machine<'p> {
    /// Raises the error TLC meets in the operands of `op` before its method does anything,
    /// where a witness repeats a search
    fn rejected_first(&self, op: JavaNative, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<()> {
        let repeats = Effects::Deferred(Deferral::Verification);
        let fixed = Effects::Deferred(Deferral::FixedRegisters);
        let effects = self.effects();
        if (effects != repeats && effects != fixed)
            || op.id().has_fallback()
            || op.id().call().is_none_or(JavaCall::takes_operator)
        {
            return Ok(());
        }
        let vals = (args.iter())
            .map(|arg| self.eval(arg, env, cx))
            .collect::<R<Vec<_>>>()?;
        check_values(op.id(), &vals.iter().collect::<Vec<_>>(), self.budget()).map(drop)
    }

    /// The value of Java operator `op` applied to `args`, of which the caller takes what
    /// `taken` says. Refuses an operator that may not run here before evaluating any argument,
    /// then evaluates them as TLC's Java takes them and hands them to the owner of `op`'s
    /// effect class
    pub(crate) fn java_call(
        &self,
        op: JavaNative,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        taken: Taken,
    ) -> R<Value> {
        let admitted = match self.admit(op) {
            Ok(admitted) => admitted,
            Err(refusal) => {
                self.rejected_first(op, args, env, cx)?;
                return Err(refusal);
            }
        };
        // the names' order is fixed at load, so this refuses before any effect
        if taken == Taken::Whole && op.gives_result_record() {
            self.result_order(op)?;
        }
        if op.id().environment_init() == Some(EnvironmentInit::BeforeArguments) {
            self.initialize_io_utils()?;
        }
        // the Java of these turns its arguments' errors into its result record, reads
        // its options first, or controls argument evaluation directly
        match op {
            JavaNative::Serialize => return self.serialize(admitted, args, env, cx),
            JavaNative::Deserialize => return self.deserialize(admitted, args, env, cx),
            // its last three arguments are operators, which it applies
            JavaNative::CausalOrder => return self.causal_order(args, env, cx),
            JavaNative::AssertError => return self.assert_error(args, env, cx),
            JavaNative::TlcDefer => return Ok(Value::TRUE),
            JavaNative::TlcCache => return self.tlc_cache(args, env, cx),
            JavaNative::PickSuccessor => return self.pick_successor(args, env, cx),
            JavaNative::ToTrace => return self.to_trace(args, env, cx),
            JavaNative::KSubset => {
                return Err(Fault::unsupported(
                    "FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, \
                     which the interpreter does not evaluate",
                ));
            }
            _ => {}
        }
        let (args, fallback) = if op.id().has_fallback() {
            let (body, params) = args.split_last().expect("lowered callback body");
            (params, Some(body))
        } else {
            (args, None)
        };
        let vals = args
            .iter()
            .map(|a| {
                // Java evaluates the caller's expressions before TLC creates the
                // source body's LazyValues, so leave the parameter memos untouched
                if fallback.is_some()
                    && let ExprKind::Local(slot) = &a.kind
                    && let Binding::Arg(expr, outer, _) = lookup(env, *slot).0
                {
                    return self.eval(expr, outer, cx);
                }
                self.eval(a, env, cx)
            })
            .collect::<R<Vec<Value>>>()?;
        if op.id().environment_init() == Some(EnvironmentInit::AfterArguments) {
            self.initialize_io_utils()?;
        }
        let call = Call {
            admitted,
            vals: &vals,
            interner: &self.prog.interner,
            budget: self.budget(),
        };
        match op.reach() {
            Reach::Pure => match (op, call.vals) {
                // the Java picks the JSON form by how TLC holds the value, which only the
                // argument's expression can tell of a sequence
                (JavaNative::ToJsonObject, [v @ Value::Seq(..)]) => {
                    let form = self.java_form_of(v, &args[0], env);
                    call.sequence_to_json_object(v, form)
                }
                (JavaNative::IsStronglyConnected, [g]) => self.is_strongly_connected(g),
                (JavaNative::AreConnectedIn | JavaNative::UndirectedAreConnectedIn, [m, n, g]) => {
                    self.are_connected_in(m, n, g, op == JavaNative::UndirectedAreConnectedIn)
                }
                (JavaNative::ReplaceFirstSubSeq | JavaNative::ReplaceAllSubSeqs, _) => {
                    match call.replace_sub_strings() {
                        Some(replaced) => replaced,
                        None => self.eval(fallback.expect("callback body"), env, cx),
                    }
                }
                _ => match call.community_method() {
                    Some(result) => result.map_err(|f| self.leaves_method(f)),
                    None => call.compute(),
                },
            },
            Reach::Read => self.read_host(&call),
            Reach::Write => self.write_host(&call),
            Reach::Process => self.run_process(&call, args, env),
            Reach::Names | Reach::Registers | Reach::State => self.read_run(&call, cx),
            Reach::Random => self.draw_at_random(&call),
        }
    }
}
