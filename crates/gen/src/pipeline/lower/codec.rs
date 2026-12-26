//! Functions that read or write one large part of a state, called where the walks would
//! otherwise write its code out again: a variable of many leaves, or the entry of one at a
//! constant key

use warpspec_lir::build::{BlockBuilder, ModuleBuilder, StagedArg, StagedLocal, StagedVal};
use warpspec_lir::ir::{Pass, Ty};
use warpspec_sema::hir::VarId;
use warpspec_value::canon::CanonValue;

use super::parts::{Part, Parts, Vars};
use super::rep::{Rep, Seen, Universes, visit_program};
use super::state::Field;
use super::stop::{LR, carry};
use super::{Repeats, words_ty};
use crate::pipeline::core_ir::{CoreBinOp, CoreExpr, CoreProgram, CoreVal};

/// A state variable, or its entry at a constant key
type Place = (VarId, Option<CanonValue>);

/// The parts of a state with a function to read or to write them
#[derive(Clone)]
pub struct Codecs {
    /// What the functions' names start with, so two modules in one file name theirs apart
    prefix: &'static str,
    reads: Vec<Place>,
    stores: Vec<Place>,
    repeats: Repeats,
}

impl Codecs {
    /// The parts `p` reads into a register or writes from one, each of enough leaves for a
    /// function
    pub(super) fn of(p: &CoreProgram, vars: Vars<'_>, parts: &Parts, repeats: Repeats) -> Self {
        let mut codecs = Codecs {
            prefix: "",
            reads: Vec::new(),
            stores: Vec::new(),
            repeats,
        };
        let add = |list: &mut Vec<Place>, var: VarId, key: Option<&CanonValue>| {
            let field = match key {
                None => vars.fields.get(var.index()),
                Some(key) => vars.entry(var, key).map(|e| e.field),
            };
            let large = field.is_some_and(|f| f.leaves() >= repeats.packed());
            if large && !list.iter().any(|(v, k)| *v == var && k.as_ref() == key) {
                list.push((var, key.cloned()));
            }
        };
        visit_program(p, &mut |seen| match seen {
            Seen::Let(t, _, CoreExpr::ReadVar(var) | CoreExpr::ReadPrime(var))
                if !parts.stays_packed(t) =>
            {
                add(&mut codecs.reads, *var, None);
            }
            Seen::Let(_, _, CoreExpr::Binary(CoreBinOp::Apply, f, CoreVal::Static(key))) => {
                if let Some(Part::Read { var, .. }) = parts.part(f) {
                    add(&mut codecs.reads, *var, Some(key));
                }
            }
            Seen::State(i, v) => {
                let var = VarId::from_index(i);
                let mut at = match v {
                    CoreVal::Dynamic(t, _) => Some(*t),
                    // a constant is written as the bits it packs to
                    CoreVal::Static(_) => return,
                };
                loop {
                    match at.and_then(|t| parts.def(t)) {
                        Some(Part::Update {
                            var: of, key, base, ..
                        }) if *of == var => {
                            add(&mut codecs.stores, var, Some(key));
                            at = Some(*base);
                        }
                        Some(Part::Read {
                            var: of,
                            next: false,
                        }) if *of == var => break,
                        Some(Part::Read { .. } | Part::Update { .. }) | None => {
                            add(&mut codecs.stores, var, None);
                            break;
                        }
                    }
                }
            }
            Seen::Let(..)
            | Seen::Producer(..)
            | Seen::Coerce(..)
            | Seen::Key(_)
            | Seen::Val(..) => {}
        });
        codecs
    }

    /// No shared state part functions, for a module whose walks inline their reads and writes
    pub fn empty(prefix: &'static str) -> Self {
        Codecs {
            prefix,
            reads: Vec::new(),
            stores: Vec::new(),
            repeats: Repeats::InPlace,
        }
    }

    /// Defines the functions, once the universes are declared
    pub fn declare(&self, out: &mut ModuleBuilder, vars: Vars<'_>) -> LR<()> {
        for (i, place) in self.reads.iter().enumerate() {
            let Some((field, rep)) = part(vars, place) else {
                continue;
            };
            carry(|held| {
                out.func(self.reader(i), rep.ty(vars.u), false, |f| {
                    let s = f.param("s", words_ty(vars.words as u64), self.repeats.pass())?;
                    let mut b = f.body();
                    let x = held.hold(field.read(&mut b, &s.get(), rep, vars.u))?;
                    b.ret(x)
                })
            })?;
        }
        for (i, place) in self.stores.iter().enumerate() {
            let Some((field, rep)) = part(vars, place) else {
                continue;
            };
            let state = words_ty(vars.words as u64);
            carry(|held| match self.repeats {
                Repeats::InPlace => out.func(self.writer(i), Ty::Bool, false, |f| {
                    let t = f.param("t", state, Pass::RefMut)?;
                    let x = f.param("x", rep.ty(vars.u), Pass::Ref)?;
                    let mut b = f.body();
                    let fits = held.hold(field.fits(&mut b, &x.get(), rep, vars.u))?;
                    b.guard(fits, |b| b.ret(StagedVal::bool(false)))?;
                    held.hold(field.store(&mut b, &t.place(), x.get(), rep, vars.u))?;
                    b.ret(StagedVal::bool(true))
                }),
                Repeats::Called => {
                    let ret = Ty::Tuple(vec![state.clone(), Ty::Bool]);
                    out.func(self.writer(i), ret, false, |f| {
                        let t = f.param("t", state, Pass::Value)?;
                        let x = f.param("x", rep.ty(vars.u), Pass::Value)?;
                        let mut b = f.body();
                        let answer = |t: &StagedLocal, fits| {
                            StagedVal::tuple(vec![t.get(), StagedVal::bool(fits)])
                        };
                        let fits = held.hold(field.fits(&mut b, &x.get(), rep, vars.u))?;
                        b.guard(fits, |b| b.ret(answer(&t, false)))?;
                        let next = b.let_val("next", t.get())?;
                        held.hold(field.store(&mut b, &next.place(), x.get(), rep, vars.u))?;
                        b.ret(answer(&next, true))
                    })
                }
            })?;
        }
        Ok(())
    }

    /// How a function takes the state it only reads
    pub fn pass(&self) -> Pass {
        self.repeats.pass()
    }

    /// What the names of the module's functions start with
    pub fn prefix(&self) -> &'static str {
        self.prefix
    }

    /// Whether these are the functions of the search's own module
    pub fn shared(&self) -> bool {
        self.prefix.is_empty()
    }

    fn reader(&self, i: usize) -> String {
        format!("{}read_part_{i}", self.prefix)
    }

    fn writer(&self, i: usize) -> String {
        format!("{}store_part_{i}", self.prefix)
    }

    /// The part of `state` at `var`, or its entry at `key`, by its function where it has one
    pub fn read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedLocal,
        (var, key): (VarId, Option<&CanonValue>),
        (field, rep): (&Field, &Rep),
        u: &Universes,
    ) -> LR<StagedVal> {
        match find(&self.reads, var, key) {
            Some(i) => Ok(b.call(&self.reader(i), vec![StagedArg::local_ref(state)])?),
            None => field.read(b, &state.get(), rep, u),
        }
    }

    /// Stores `x` in the part of the state `t` at `var`, or in its entry at `key`, calling
    /// `misfit` where the part cannot hold it
    pub fn store(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (t, x): (&StagedLocal, &StagedLocal),
        (var, key): (VarId, Option<&CanonValue>),
        (field, rep): (&Field, &Rep),
        u: &Universes,
        misfit: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> LR<()>,
    ) -> LR<()> {
        match find(&self.stores, var, key) {
            Some(i) => {
                let args = vec![StagedArg::local_ref(t), StagedArg::local_ref(x)];
                let answer = b.call(&self.writer(i), args)?;
                match self.repeats {
                    Repeats::InPlace => {
                        let fits = b.let_val("fits", answer)?;
                        misfit(b, fits.get())
                    }
                    Repeats::Called => {
                        let stored = b.let_val("stored", answer)?;
                        misfit(b, stored.get().field(1)?)?;
                        Ok(b.assign_local(t, stored.get().field(0)?)?)
                    }
                }
            }
            None => {
                let fits = field.fits(b, &x.get(), rep, u)?;
                misfit(b, fits)?;
                field.store(b, &t.place(), x.get(), rep, u)
            }
        }
    }
}

/// The packed and register forms of `place`
fn part<'m>(vars: Vars<'m>, (var, key): &Place) -> Option<(&'m Field, &'m Rep)> {
    match key {
        Some(key) => vars.entry(*var, key).map(|e| (e.field, e.rep)),
        None => vars.fields.get(var.index()).zip(vars.reps.get(var.index())),
    }
}

fn find(places: &[Place], var: VarId, key: Option<&CanonValue>) -> Option<usize> {
    places
        .iter()
        .position(|(v, k)| *v == var && k.as_ref() == key)
}
