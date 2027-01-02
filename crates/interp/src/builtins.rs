//! The standard modules' operators, evaluated natively as TLC's Java does
//!
//! [`Machine::builtin`] is the one way in. It decides whether the operator may run where it is
//! evaluated, evaluates its operands in TLC's order and hands them to the operator's family:
//!
//! | Module | Operators |
//! | --- | --- |
//! | `arithmetic` | `Integers` and `Naturals`, and the casts their Java makes |
//! | `sets` | union, intersection, difference, `\subseteq`, `SUBSET`, `UNION`, `Permutations` |
//! | `sequences` | `Sequences`, over tuples and strings, and `SortSeq` |
//! | `bags` | `Bags`, and the order `FoldBag` may fold in |
//! | `higher_order` | folds, `Quantify` and the searches CommunityModules writes in Java |
//! | `operators` | operators passed as arguments, and the Java signatures that take them |
//! | `tlc` | the `TLC` module's prints, assertions, registers and draws |
//! | `tlc_get` | what each key of `TLCGet` reads |
//! | `graph_viz` | `GraphViz!DotDiGraph` |
//!
//! [`BuiltinId::Java`] operators belong to [`crate::java`]. A family's methods take evaluated
//! operands unless TLC checks one operand before it evaluates the next

mod arithmetic;
mod bags;
mod graph_viz;
mod higher_order;
mod operators;
mod sequences;
mod sets;
mod tlc;
mod tlc_get;

use warpspec_sema::IntegerPolicy;
use warpspec_sema::builtin::Replay;
use warpspec_sema::hir::{BuiltinId, Expr};
use warpspec_tlc_value::{LazySet, stdlib};
use warpspec_value::integer::Division;

use crate::error::{Fault, R};
use crate::eval::{Ctx, Deferral, Effects, Env, Machine};
use crate::value::{Dom, Items, Lazy, Value};

pub(crate) use sets::{Keeps, subset_of};

/// The error `fault` is where a standard module's Java raises it: a module `EvalException`
fn in_module(fault: Fault) -> Fault {
    match fault {
        Fault::Eval(m) => Fault::Module(m),
        other => other,
    }
}

/// TLC's `EvalException` for an override's argument of the wrong kind
/// (`EC.TLC_MODULE_ARGUMENT_ERROR`)
fn arg_error(which: &str, name: &str, kind: &str, v: &Value) -> Fault {
    Value::module_fault(
        v,
        format!("The {which} argument of {name} should be a {kind}, but instead it is:\n{v}"),
    )
}

/// The set TLC holds unlisted as `set`
fn unlisted(set: Lazy) -> R<Value> {
    Ok(Value::Lazy(LazySet::new(set)))
}

impl<'p> Machine<'p> {
    /// The value of `e`, operator `bi` applied to `args`
    pub(crate) fn builtin(
        &self,
        (e, bi): (&Expr, BuiltinId),
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        if let BuiltinId::Java(op) = bi {
            return self.java_call(op, args, env, cx);
        }
        self.admit_builtin(bi, args, env, cx)?;
        let ev = |i: usize| self.eval(&args[i], env, cx);
        // TLC evaluates Java method arguments left to right before checking their types
        let both = || -> R<(Value, Value)> { Ok((ev(0)?, ev(1)?)) };
        match bi {
            BuiltinId::Java(_) => unreachable!("dispatched above"),

            BuiltinId::Plus => self.arithmetic("Plus", both()?, IntegerPolicy::add),
            BuiltinId::Minus => self.arithmetic("Minus", both()?, IntegerPolicy::subtract),
            BuiltinId::Times => self.arithmetic("Times", both()?, IntegerPolicy::multiply),
            BuiltinId::Div => self.arithmetic("Divide", both()?, |integers, a, b| {
                integers.divide(Division::Quotient, a, b)
            }),
            BuiltinId::Mod => self.arithmetic("Mod", both()?, |integers, a, b| {
                integers.divide(Division::Modulo, a, b)
            }),
            BuiltinId::Pow => self.arithmetic("Expt", both()?, IntegerPolicy::power),
            BuiltinId::Neg => self.negated(&ev(0)?),
            BuiltinId::Lt => arithmetic::compare(both()?, i64::lt),
            BuiltinId::Gt => arithmetic::compare(both()?, i64::gt),
            BuiltinId::Le => arithmetic::compare(both()?, i64::le),
            BuiltinId::Ge => arithmetic::compare(both()?, i64::ge),
            BuiltinId::Range => {
                arithmetic::range(both()?).inspect_err(|fault| self.raised_here(fault))
            }

            BuiltinId::Nat => unlisted(Lazy::Nat),
            BuiltinId::IntSet => unlisted(Lazy::Int),
            BuiltinId::Strings => unlisted(Lazy::Strings),
            BuiltinId::Any => unlisted(Lazy::Any),
            // TLC holds Real as a placeholder, which fails as a set in its own words
            BuiltinId::Real => Err(Fault::unsupported(
                "Real, which TLC holds as a placeholder rather than a set",
            )),
            BuiltinId::Boolean => Ok(Value::set_sorted(Items::small(vec![
                Value::FALSE,
                Value::TRUE,
            ]))),

            BuiltinId::Union => self.union(args, env, cx),
            BuiltinId::SetMinus => self.set_minus(args, env, cx),
            BuiltinId::Intersect => {
                let (a, b) = both()?;
                let sources = [
                    self.receiver(&args[0], &a, env, cx),
                    self.receiver(&args[1], &b, env, cx),
                ];
                self.builtin_intersect_vals(a, b, sources)
            }
            BuiltinId::Subseteq => {
                let (a, b) = both()?;
                let sources = [
                    self.receiver(&args[0], &a, env, cx),
                    self.receiver(&args[1], &b, env, cx),
                ];
                self.subseteq(&a, &b, sources).map(Value::Bool)
            }
            BuiltinId::Subset => subset_of(ev(0)?),
            BuiltinId::BigUnion => self.big_union(&args[0], env, cx),
            BuiltinId::IsFiniteSet => stdlib::is_finite_set(&ev(0)?, self.budget())
                .map_err(|f| self.leaves_method(f))
                .map(Value::Bool),
            BuiltinId::Cardinality => {
                stdlib::cardinality(&ev(0)?, self.budget()).map_err(|f| self.leaves_method(f))
            }
            BuiltinId::Permutations => self.permutations(&ev(0)?),

            BuiltinId::Domain => self.eval_domain(&args[0], env, cx),
            // TLC builds `:>` and `@@` on their keys listed, whatever the operands were built on
            BuiltinId::ColonGt => Value::fun(vec![both()?], Dom::Listed, self.budget()),
            BuiltinId::AtAt => {
                let (f, g) = both()?;
                // MethodValue wraps errors inside CombineFcn, not errors evaluating its arguments
                stdlib::override_function(&f, &g, self.budget()).map_err(|f| self.leaves_method(f))
            }

            // TLC checks that the base is a set only when an operation inspects it
            BuiltinId::Seq => unlisted(Lazy::Seq(ev(0)?)),
            BuiltinId::Len => self.sequence_len(&ev(0)?),
            BuiltinId::Concat => {
                let (a, b) = both()?;
                let joined = self.concat(&a, &b)?;
                // TLC gives back one side where the other is empty
                let holds_any = |v: &Value| matches!(v, Value::Seq(xs, _) if !xs.is_empty());
                self.note_made(e.id(), holds_any(&a) && holds_any(&b));
                Ok(joined)
            }
            BuiltinId::Append => {
                let (s, x) = (ev(0)?, self.held(&args[1], env, cx)?);
                self.append(&s, x)
            }
            BuiltinId::Head => self.head(&ev(0)?),
            BuiltinId::Tail => self.tail(&ev(0)?),
            BuiltinId::SubSeq => self.sub_seq(&ev(0)?, &ev(1)?, &ev(2)?),
            BuiltinId::SelectSeq => self.select_seq(args, env, cx),
            BuiltinId::SortSeq => self.sort_seq(args, env, cx),

            BuiltinId::BagMethod(check) => self.bag_method(check, args, env, cx),
            BuiltinId::FoldSet
            | BuiltinId::FoldFunction
            | BuiltinId::FoldSeq
            | BuiltinId::FoldFunctionOnSet
            | BuiltinId::FoldLeft
            | BuiltinId::FoldRight
            | BuiltinId::FoldLeftDomain
            | BuiltinId::FoldRightDomain
            | BuiltinId::FoldBag
            | BuiltinId::Quantify
            | BuiltinId::SelectInSeq
            | BuiltinId::SelectInSubSeq
            | BuiltinId::SelectLastInSeq
            | BuiltinId::SelectLastInSubSeq
            | BuiltinId::RemoveFirstMatch => self.java_method(bi, args, env, cx),
            BuiltinId::DotDiGraph => self.dot_di_graph(args, env, cx),

            BuiltinId::Print => {
                let (out, v) = (self.held(&args[0], env, cx)?, self.held(&args[1], env, cx)?);
                let line = vec![self.print_operand(&out)?, self.print_operand(&v)?];
                self.print_line(line)?;
                Ok(v)
            }
            BuiltinId::PrintT => {
                let out = self.print_operand(&self.held(&args[0], env, cx)?)?;
                self.print_line(vec![out])?;
                Ok(Value::TRUE)
            }
            BuiltinId::Assert => {
                let (holds, message) = both()?;
                tlc::assert(&holds, &message)
            }
            BuiltinId::ToString => {
                let text = ev(0)?
                    .to_tla_string(self.budget())
                    .map_err(|f| self.leaves_method(f))?;
                Ok(Value::Str(self.prog.interner.atom(&text)))
            }
            // EvaluatingValue.eval wraps every throwable from the Java override
            BuiltinId::TlcEval => self
                .tlc_eval(&args[0], env, cx)
                .map_err(|fault| self.leaves_method(fault.wrapped())),
            BuiltinId::TlcGet => self.tlc_get(self.tlc_get_key(args, env, cx)?, cx),
            BuiltinId::TlcSet => {
                let (key, v) = (ev(0)?, self.held(&args[1], env, cx)?);
                self.tlc_set(key, v)
            }
            BuiltinId::RandomElement => self.random_element(args, env, cx),
            BuiltinId::JavaTime => self.java_time(),
        }
    }

    /// Refuses `bi` where running it again would repeat an effect or read one the run has not
    /// made, once its operands have raised the errors TLC meets first
    fn admit_builtin(&self, bi: BuiltinId, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<()> {
        let (replay, at) = match (bi.facts().replay(), self.effects()) {
            (_, Effects::Run | Effects::Deferred(Deferral::Recount))
            | (Replay::Direct | Replay::Native, _)
            | (Replay::ReadRegister, Effects::Deferred(Deferral::Reading))
            | (Replay::ReadRegister | Replay::WriteRegister, Effects::Rehearsed) => return Ok(()),
            (Replay::Effect, Effects::Rehearsed)
                if matches!(bi, BuiltinId::Print | BuiltinId::PrintT) =>
            {
                return Ok(());
            }
            (replay, Effects::Rehearsed) => (replay, Deferral::Verification),
            (replay, Effects::Deferred(at)) => (replay, at),
        };
        if at == Deferral::Verification {
            if replay == Replay::ReadRegister {
                self.tlc_get_key(args, env, cx)?;
            } else {
                for arg in args {
                    self.eval(arg, env, cx)?;
                }
            }
        }
        Err(Fault::unsupported(format!("{bi:?} in {}", at.site())))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::stack_for;
    use crate::load::{LoadMode, Options, load};
    use std::path::Path;

    #[test]
    fn witness_verification_defers_prints_with_valid_arguments() {
        use warpspec_sema::hir::{ExprKind, Literal};

        let int = |n| Expr::new(ExprKind::Lit(Literal::Int(n)));
        let call = int(0);
        let args = [int(1)];
        let nested = [
            Expr::new(ExprKind::Builtin(BuiltinId::PrintT, vec![int(1)])),
            int(2),
        ];
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Simulate { seed: None },
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let _deferred = m.defer_as(Deferral::Verification);
        for (builtin, args) in [
            (BuiltinId::PrintT, args.as_slice()),
            (BuiltinId::Print, nested.as_slice()),
        ] {
            assert!(matches!(
                m.builtin((&call, builtin), args, &None, &Ctx::CONSTANT),
                Err(Fault::Unsupported(reason)) if reason == "PrintT in compiled witness verification"
            ));
        }
        m.set_effects(Effects::Rehearsed);
        assert!(matches!(
            m.builtin((&call, BuiltinId::Print), &nested, &None, &Ctx::CONSTANT),
            Ok(Value::Int(2))
        ));
        assert_eq!(m.output.prints.len(), 0);
    }

    #[test]
    fn big_union_lists_symbolic_permutations_under_the_machine_limit() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        let options = Options {
            max_set_size: 5,
            ..Options::default()
        };
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &options,
            LoadMode::Simulate { seed: None },
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let union = |n| {
            let base = Value::Lazy(Lazy::Interval(1, n).into());
            let p = Value::Lazy(Lazy::Perms(base).into());
            assert!(warpspec_tlc_value::is_set_enum(&p));
            assert!(warpspec_tlc_value::set_enum_items(&p).is_none());
            warpspec_tlc_value::stdlib::union(Value::set_sorted(Items::small(vec![p])), m.budget())
        };
        assert_eq!(union(2).unwrap().to_string(), "{<<1, 2>>, <<2, 1>>}");
        assert!(
            matches!(union(4), Err(Fault::Eval(msg)) if msg == "Attempted to construct a set with too many elements (>5).")
        );
    }

    #[test]
    fn a_union_of_function_sets_tests_a_member_without_listing_them() {
        use crate::eval::St;

        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
        let text = r"---- MODULE M ----
EXTENDS Naturals
VARIABLES n, f
Init == n = 0 /\ f = <<>>
Next == UNCHANGED <<n, f>>
Seqs(S) == UNION {IF k = 0 THEN {<<>>} ELSE [1..k -> S] : k \in 0..(6 + n)}
Inv == f \in Seqs(0..3)
====";
        std::fs::write(&spec, text).unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let prog = load(&spec, &cfg, &Options::default(), LoadMode::Finalized).unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        for (items, inside) in [
            (vec![3; 6], true),
            (vec![0], true),
            (vec![], true),
            (vec![3, 4], false),
            (vec![3; 7], false),
        ] {
            let f = Value::tuple(Items::small(items.into_iter().map(Value::Int).collect()));
            let state = [Value::Int(0), f.clone()];
            let before = m.limits.ticks.get();
            let value = m.eval(
                &prog.plan.invariants[0].1,
                &None,
                &Ctx::succ(None, St::Full(&state)),
            );
            assert_eq!(value, Ok(Value::Bool(inside)), "{f}");
            let steps = m.limits.ticks.get() - before;
            assert!(steps < 500, "{steps} steps for {f} in 5461 functions");
        }
    }
}
