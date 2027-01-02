//! VectorClocks' `CausalOrder`, which applies its operator arguments as the Java does and
//! orders the log under the check's fingerprint function

use warpspec_sema::hir::{Expr, JavaNative};
use warpspec_sema::overrides::JavaOverride;
use warpspec_tlc_value::stdlib;

use super::java_form::{JavaForm, unheld};
use crate::builtins::Operand;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Env, Machine};
use crate::value::Value;

impl<'p> Machine<'p> {
    /// VectorClocks' CausalOrder of the log `args[0]` by the operators `args[1..]` giving a
    /// line's vector clock, its host and a clock's hosts, applied in the Java's order, line by
    /// line, and ordered by [`warpspec_modules::causal_order`] under the check's `-fp`. Where
    /// the Java fails, or TLC's order is not known, it is refused, as tier 0 does not
    /// reproduce the Java's exception text
    pub(super) fn causal_order(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        use warpspec_modules::causal_order::{Line, causal_order};
        use warpspec_modules::fp64::Key;
        let decline = |why: String| Fault::unsupported(format!("VectorClocks!CausalOrder {why}"));
        let call = (JavaOverride::CausalOrder.call()).expect("a method the table states");
        let operands = self.java_arguments(call, args, env, cx)?;
        let [
            Operand::Value(log),
            Operand::Operator(clock),
            Operand::Operator(node),
            Operand::Operator(domain),
        ] = operands.as_slice()
        else {
            unreachable!("the table states a log and three operators")
        };
        // the Java takes the log only as a tuple
        match self.java_form_of(log, &args[0], env) {
            JavaForm::Plain => {}
            JavaForm::Function | JavaForm::Unknown => {
                return Err(unheld(JavaNative::CausalOrder, log));
            }
        }
        let Value::Seq(xs, _) = log else {
            return Err(decline(format!("of {log}, which is no tuple")));
        };
        self.check_operands(call, &operands)?;
        // an operator argument's error is the Java's exception, whose text TLC wraps
        let apply = |c, v: Value| {
            self.apply_closure(c, vec![v], cx).map_err(|f| match f {
                u if u.is_refusal() => u,
                f => decline(format!(
                    "with an operator argument failing ({}), which TLC reports as the Java's exception",
                    f.message()
                )),
            })
        };
        let budget = self.budget();
        // the hosts, as the Java's hash map keys them: strings and integers, which Java
        // tells apart and compares as tier 0 does
        let mut hosts: Vec<Value> = Vec::new();
        let host_of = |hosts: &[Value], v: &Value| hosts.iter().position(|h| h == v);
        let time_of = |vc: &Value, h: &Value| -> R<i64> {
            match vc.apply(h, budget) {
                Ok(Some(Value::Int(t))) => Ok(t),
                _ => Err(decline(format!(
                    "of a clock {vc} that gives host {h} no integer time, where the Java fails"
                ))),
            }
        };
        let mut lines = Vec::with_capacity(xs.len());
        let mut clocks = Vec::with_capacity(xs.len());
        for x in xs.iter() {
            budget.tick()?;
            let id = apply(node, x.clone())?;
            stdlib::clock_key(&id, budget)?;
            let vc = apply(clock, x.clone())?;
            let time = time_of(&vc, &id)?;
            let dom = apply(domain, vc.clone())?;
            if !dom.is_set() {
                return Err(decline(format!("with a clock domain {dom} that is no set")));
            }
            let host = match host_of(&hosts, &id) {
                Some(h) => h,
                None => {
                    hosts.push(id.clone());
                    hosts.len() - 1
                }
            };
            let mut known = Vec::new();
            for d in dom.members(budget)?.iter() {
                known.push((d.clone(), time_of(&vc, d)?));
            }
            lines.push(Line {
                host,
                time,
                clock: Vec::new(),
            });
            clocks.push(known);
        }
        // every host is known once the log is read, as the Java's map is
        for (line, known) in lines.iter_mut().zip(clocks) {
            for (d, t) in known {
                let Some(h) = host_of(&hosts, &d) else {
                    return Err(decline(format!(
                        "with a clock naming {d}, which logged no line, where the Java fails"
                    )));
                };
                line.clock.push((h, t));
            }
        }
        let keys: Vec<Key<'_>> = hosts
            .iter()
            .map(|h| stdlib::clock_key(h, budget))
            .collect::<R<_>>()?;
        let order = causal_order(&lines, &keys, self.prog.fp.map(usize::from)).map_err(decline)?;
        Ok(Value::tuple(budget.items_from(
            order.len(),
            order.into_iter().map(|i| xs[i].clone()),
        )?))
    }
}
