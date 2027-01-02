//! TLCExt's `Trace`, `CounterExample` and `ToTrace`: the states behind the one being
//! evaluated, and the failure a finalizer reads

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative};

use crate::action::Label;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Env, Machine, St};
use crate::execution::{Behavior, Context, Counterexample, Final, TraceBinding};
use crate::finalize::ClosingAction;
use crate::load::{SpecEntry, SpecLoc};
use crate::value::{Atom, Value};

/// The action a counterexample records for one step
#[derive(Clone, Copy)]
pub(super) enum StepAction<'a> {
    /// The one that took it, none where the search did not keep it
    Taken(Option<&'a Label>),
    /// TLC's `Action.UNKNOWN`
    Unnamed,
}

/// TLC's `Action.UNKNOWN`, which it records for a step no action took
pub(crate) fn unnamed_action() -> SpecEntry {
    SpecEntry {
        name: "UnnamedAction".into(),
        loc: SpecLoc {
            module: "--TLA+ BUILTINS--".into(),
            begin_line: 0,
            begin_col: 0,
            end_line: 0,
            end_col: 0,
        },
    }
}

/// Why a counterexample whose ALIAS raised is refused
const UNREADABLE: &str = "a counterexample on whose state the worker's ALIAS raised, which TLC \
                          keeps as an _ALIASEvalError record";

impl<'p> Machine<'p> {
    /// `TLCExt!Trace`: the states up to the one being evaluated, as the printer, the worker's
    /// own lookup or the search supplies them
    pub(super) fn trace(&self, cx: &Ctx) -> R<Value> {
        let budget = self.budget();
        match &*self.context() {
            // the printer binds `Trace` to the trace it prints, and the worker's pass
            // reads TLC's own lookup of the state
            Context::Alias(frame) => {
                let records = match &frame.trace {
                    TraceBinding::Supplied(records) | TraceBinding::Lookup(Ok(records)) => {
                        records.clone()
                    }
                    TraceBinding::Lookup(Err(why)) => {
                        frame.lookup_raised.set(true);
                        return Err(Fault::unsupported(format!(
                            "TLCExt!Trace in the worker's ALIAS on {why}"
                        )));
                    }
                    TraceBinding::Unbound => {
                        return Err(Fault::unsupported(
                            "TLCExt!Trace in the ALIAS on a safety-temporal violation's \
                             trace, where TLC's own lookup reads past the states its \
                             liveness checker holds",
                        ));
                    }
                };
                return Ok(Value::tuple(budget.items(records)?));
            }
            Context::Postcondition(_) => {
                return Err(Fault::unsupported(
                    "TLCExt!Trace in a POSTCONDITION, which has no current state",
                ));
            }
            // TLC looks the state up in the trace, which an initial state begins and a
            // successor is not in yet, and labels that one with the exception its Java raises
            Context::Label(label) if label.level > 1 => {
                return Err(Fault::unsupported(
                    "TLCExt!Trace in the ALIAS that labels a successor in a DOT state graph, \
                     which TLC evaluates before the state is in its trace",
                ));
            }
            Context::Running | Context::Label(_) => {}
        }
        if let Some(prefix) = self.search.trace_prefix.borrow().clone() {
            // TLC builds each state's record afresh on every call, so no comparison
            // made on an earlier call has normalized the one this call shows
            let fresh = prefix
                .iter()
                .map(|rec| self.fresh_state_record(rec))
                .collect::<R<Vec<Value>>>()?;
            return Ok(Value::tuple(budget.items(fresh)?));
        }
        // inside Init once all state variables are assigned, TLC exposes the 1-state
        // prefix `<<[v1 |-> ..., ...]>>`
        let Some(current) = self.complete_state(cx.cur) else {
            return Err(Fault::eval(
                "Trace cannot be evaluated without a current state",
            ));
        };
        let rec = self.state_record(&current)?;
        Ok(Value::tuple(budget.items(vec![rec])?))
    }

    /// The values of the spec's variables in `st`, or `None` while any is unassigned
    pub(super) fn complete_state(&self, st: St<'_>) -> Option<Vec<Value>> {
        match st {
            St::Full(vals) => Some(vals.to_vec()),
            St::Partial(slots) => slots
                .get(..self.prog.hir.vars.len())?
                .iter()
                .cloned()
                .collect(),
            St::None => None,
        }
    }

    /// `TLCExt!CounterExample`: the failure a POSTCONDITION reads, and empty until there is one
    pub(super) fn counterexample(&self) -> R<Value> {
        match &*self.context() {
            Context::Running
            | Context::Label(_)
            | Context::Postcondition(Final {
                counterexample: Counterexample::Empty,
                ..
            }) => {
                // TLC leaves the empty record unnormalized, in the order its Java names them
                let (action, state) = self.counterexample_fields(self.prog.generate_spec_te);
                Value::insertion_record(
                    vec![(action, Value::empty_set()), (state, Value::empty_set())],
                    self.budget(),
                )
            }
            Context::Postcondition(Final {
                counterexample: Counterexample::States(behavior),
                ..
            }) => self.recorded(behavior, self.prog.generate_spec_te, |label| {
                self.action_record(label)
            }),
            Context::Postcondition(Final {
                counterexample: Counterexample::Lasso,
                ..
            }) => Err(Fault::unsupported(
                "TLCExt!CounterExample of a temporal property's lasso, whose closing step \
                 the interpreter does not keep",
            )),
            Context::Postcondition(Final {
                counterexample: Counterexample::SafetyPrefix,
                ..
            }) => Err(Fault::unsupported(
                "TLCExt!CounterExample of a safety-temporal violation's trace, which TLC's \
                 liveness checker records under the ALIAS",
            )),
            Context::Postcondition(Final {
                counterexample: Counterexample::Unreadable,
                ..
            }) => Err(Fault::unsupported(UNREADABLE)),
            Context::Alias(_) => Err(Fault::unsupported("TLCExt!CounterExample in an ALIAS")),
        }
    }

    /// The names `action` and `state`, interned in the order TLC first meets them: its
    /// trace-exploration spec, where it makes one, names `state` first
    fn counterexample_fields(&self, spec_te: bool) -> (Atom, Atom) {
        let i = &self.prog.interner;
        if spec_te {
            let state = i.atom("state");
            (i.atom("action"), state)
        } else {
            let action = i.atom("action");
            (action, i.atom("state"))
        }
    }

    /// TLC's `CounterExample` over `behavior` (`tlc2.value.impl.CounterExample`): each state
    /// numbered from 1, each step as the action `record` gives it between its two states, and
    /// `console |-> FALSE` where the worker that reads it did not report the failure. `spec_te`
    /// says TLC's trace-exploration spec read it first
    pub(super) fn recorded(
        &self,
        behavior: &Behavior,
        spec_te: bool,
        record: impl Fn(StepAction<'_>) -> R<Value>,
    ) -> R<Value> {
        let i = &self.prog.interner;
        let budget = self.budget();
        let states = behavior.states();
        let numbered = |k: usize| -> R<Value> {
            let n = i64::try_from(k + 1).map_err(|_| Fault::unsupported("a state number"))?;
            Ok(Value::tuple(
                budget.items(vec![Value::Int(n), states[k].clone()])?,
            ))
        };
        let mut numbered_states = Vec::new();
        for k in 0..states.len() {
            budget.push(&mut numbered_states, numbered(k)?)?;
        }
        let mut steps = Vec::new();
        let taken = behavior.steps().iter().enumerate();
        let taken = taken.map(|(k, label)| (k, StepAction::Taken(label.as_ref()), k + 1));
        let close = behavior.close().map(|c| {
            let action = match &c.action {
                ClosingAction::Taken(label) => StepAction::Taken(label.as_ref()),
                ClosingAction::Unnamed => StepAction::Unnamed,
            };
            (states.len() - 1, action, c.to)
        });
        for (from, action, to) in taken.chain(close) {
            let step = budget.items(vec![numbered(from)?, record(action)?, numbered(to)?])?;
            budget.push(&mut steps, Value::tuple(step))?;
        }
        // TLC constructs CounterExample unnormalized as [action, state] (+ console when
        // !reported). When SpecTE is enabled (default, not -noGenerateSpecTE/-noTE/-tool/-continue)
        // and the counterexample was reported, TLC's SpecTE interns "state" before "action" and
        // deep-normalizes the record (sorting top-level fields by intern order and normalizing
        // inner aliased records); otherwise TLC leaves it unnormalized with "action" first
        let (action, state) = self.counterexample_fields(spec_te);
        let mut fields = vec![
            (action, Value::set_sorted(budget.items(steps)?)),
            (state, Value::set_sorted(budget.items(numbered_states)?)),
        ];
        if !behavior.reported() {
            fields.push((i.atom("console"), Value::FALSE));
            return Value::insertion_record(fields, budget);
        }
        let rec = Value::insertion_record(fields, budget)?;
        if spec_te {
            crate::fingerprint::settle_counterexample(rec, budget)
        } else {
            Ok(rec)
        }
    }

    /// TLC's record of the action a counterexample's step took, `RecordValue(Action)`: its
    /// name and where its definition is, from TLC's split of Next where the interpreter
    /// knows it
    fn action_record(&self, action: StepAction<'_>) -> R<Value> {
        let refuse =
            |why: &str| Fault::unsupported(format!("TLCExt!CounterExample's action record {why}"));
        let label = match action {
            StepAction::Unnamed => return self.spec_entry_record(&unnamed_action()),
            StepAction::Taken(label) => {
                label.ok_or_else(|| refuse("of a step whose action the search did not keep"))?
            }
        };
        // TLC adds the context and parameters of an action that has them
        if label.args.is_some() {
            return Err(refuse(&format!("of {}, which has parameters", label.name)));
        }
        let entries = self.prog.spec_info.actions.as_deref().ok_or_else(|| {
            refuse("of an action TLC's split of Next gives, which the interpreter does not know")
        })?;
        let mut named = entries.iter().filter(|e| *e.name == *label.name);
        match (named.next(), named.next()) {
            (Some(entry), None) => self.spec_entry_record(entry),
            _ => Err(refuse(&format!(
                "of {}, which is not one action of TLC's split of Next",
                label.name
            ))),
        }
    }

    /// The state record `rec` of the trace rebuilt as a new record, unnormalized in the
    /// variables' order as TLC builds it
    fn fresh_state_record(&self, rec: &Value) -> R<Value> {
        let Value::Rec(fs, _) = rec else {
            return Ok(rec.clone());
        };
        let i = &self.prog.interner;
        let vals = self
            .prog
            .hir
            .vars
            .iter()
            .map(|name| {
                let a = i.atom(name);
                fs.iter()
                    .find(|(k, _)| *k == a)
                    .map(|(_, v)| v.clone())
                    .ok_or_else(|| Fault::eval(format!("a trace state without {name}")))
            })
            .collect::<R<Vec<Value>>>()?;
        self.state_record(&vals)
    }

    /// `TLCExt!ToTrace(CE)`: TLC accepts only a native `CounterExample` value (returning `<<>>`
    /// during startup/search when no counterexample exists) and rejects ordinary records. When
    /// the argument evaluates to the empty counterexample shape `[state |-> {}, action |-> {}]`
    /// via an expression whose origin cannot be proven (e.g. `Head(<<CounterExample>>)`), this
    /// refuses instead of falsely accepting or rejecting
    pub(super) fn to_trace(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let is_ce = self.resolve(&args[0], env.clone(), 0).is_some_and(
            |(e, _)| matches!(&e.kind, ExprKind::Builtin(BuiltinId::Java(JavaNative::CounterExample), a) if a.is_empty()),
        );
        if is_ce {
            return match &*self.context() {
                Context::Running
                | Context::Label(_)
                | Context::Postcondition(Final {
                    counterexample: Counterexample::Empty,
                    ..
                }) => Ok(Value::empty_seq()),
                Context::Postcondition(Final {
                    counterexample: Counterexample::States(behavior),
                    ..
                }) => Ok(Value::tuple(
                    self.budget().items(behavior.states().to_vec())?,
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::Lasso,
                    ..
                }) => Err(Fault::unsupported(
                    "TLCExt!ToTrace of a temporal property's lasso",
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::SafetyPrefix,
                    ..
                }) => Err(Fault::unsupported(
                    "TLCExt!ToTrace of a safety-temporal violation's trace",
                )),
                Context::Postcondition(Final {
                    counterexample: Counterexample::Unreadable,
                    ..
                }) => Err(Fault::unsupported(UNREADABLE)),
                Context::Alias(_) => Err(Fault::unsupported(
                    "TLCExt!ToTrace(CounterExample) in an ALIAS",
                )),
            };
        }
        let ce = self.eval(&args[0], env, cx)?;
        let i = &self.prog.interner;
        let is_empty_ce_shape = if let Value::Rec(fs, _) = &ce {
            fs.len() == 2
                && i.get("state").is_some_and(|sa| {
                    fs.iter()
                        .any(|(k, v)| *k == sa && matches!(v, Value::Set(xs) if xs.is_empty()))
                })
                && i.get("action").is_some_and(|aa| {
                    fs.iter()
                        .any(|(k, v)| *k == aa && matches!(v, Value::Set(xs) if xs.is_empty()))
                })
        } else {
            false
        };
        if is_empty_ce_shape {
            return Err(Fault::unsupported(
                "ToTrace of a record whose runtime origin (native CounterExample vs ordinary record) is not tracked",
            ));
        }
        Err(Value::module_fault(
            &ce,
            format!("ToTrace: {ce} is not a TLC CounterExample"),
        ))
    }
}
