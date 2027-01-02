//! Functions that read or write one large part of a state, called where the walks would
//! otherwise write its code out again: a variable of many leaves, or the entry of one at a
//! constant key

use warpspec_lir::build::{BlockBuilder, ModuleBuilder, StagedArg, StagedLocal, StagedVal};
use warpspec_lir::ir::{Pass, Ty};
use warpspec_sema::hir::VarId;

use super::edge::Side;
use super::parts::{Part, Parts, Place, Vars};
use super::rep::{Seen, Universes, visit_program};
use super::state::Entry;
use super::stop::{LR, carry};
use super::{Repeats, words_ty};
use crate::pipeline::core_ir::{CoreBinOp, CoreExpr, CoreProgram, CoreVal};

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
        let add = |list: &mut Vec<Place>, place: Place| {
            let large = (vars.entry(&place))
                .is_some_and(|e| e.field.effective_leaves(e.rep, vars.u) >= repeats.packed());
            if large && !list.contains(&place) {
                list.push(place);
            }
        };
        visit_program(p, &mut |seen| match seen {
            Seen::Let(t, _, e) => {
                if let Some((place, _)) = parts.def(t).and_then(Part::read)
                    && !parts.stays_packed(t)
                    && !matches!(e, CoreExpr::Binary(CoreBinOp::Apply, f, _) if parts.in_register(f))
                {
                    add(&mut codecs.reads, place.clone());
                }
            }
            Seen::State(i, v) => {
                // a constant is written as the bits it packs to
                let packs = |place: &Place, v: &CoreVal| matches!(v, CoreVal::Static(c) if vars.packed(place, c).is_some());
                let CoreVal::Dynamic(t, _) = v else { return };
                let mut left = vec![(Place::from(VarId::from_index(i)), *t)];
                while let Some((place, t)) = left.pop() {
                    match parts.def(t) {
                        Some(Part::Update {
                            place: of,
                            key,
                            base,
                            value,
                        }) if *of == place => {
                            match (parts.replaced_within(t), key) {
                                (Some(within), _) => left.push(within),
                                (None, CoreVal::Static(key)) => {
                                    let entry = place.at(key);
                                    if !packs(&entry, value) {
                                        add(&mut codecs.stores, entry);
                                    }
                                }
                                (None, CoreVal::Dynamic(..)) => {}
                            }
                            left.push((place, *base));
                        }
                        Some(Part::Read {
                            place: of,
                            side: Side::Current,
                        }) if *of == place => {}
                        Some(Part::Read { .. } | Part::Update { .. }) | None => {
                            add(&mut codecs.stores, place);
                        }
                    }
                }
            }
            Seen::Producer(..) | Seen::Coerce(..) | Seen::Key(_) | Seen::Val(..) => {}
        });
        codecs
    }

    /// Defines the functions, once the universes are declared
    pub fn declare(&self, out: &mut ModuleBuilder, vars: Vars<'_>) -> LR<()> {
        for (i, place) in self.reads.iter().enumerate() {
            let Some(Entry { field, rep, .. }) = vars.entry(place) else {
                continue;
            };
            carry(|held| {
                out.func(self.reader(i), rep.ty(vars.u), false, |f| {
                    let s = f.param("s", words_ty(vars.used.len() as u64), self.repeats.pass())?;
                    let mut b = f.body();
                    let x = held.hold(field.read(&mut b, &s.get(), rep, vars.u))?;
                    b.ret(x)
                })
            })?;
        }
        for (i, place) in self.stores.iter().enumerate() {
            let Some(Entry { field, rep, .. }) = vars.entry(place) else {
                continue;
            };
            let state = words_ty(vars.used.len() as u64);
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

    /// The part of `state` at `place`, by its function where it has one
    pub fn read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedLocal,
        place: &Place,
        part: &Entry<'_>,
        u: &Universes,
    ) -> LR<StagedVal> {
        match find(&self.reads, place) {
            Some(i) => Ok(b.call(&self.reader(i), vec![StagedArg::local_ref(state)])?),
            None => part.field.read(b, &state.get(), part.rep, u),
        }
    }

    /// Stores `x` in the part of the state `t` at `place`, calling `misfit` where the part
    /// cannot hold it
    pub fn store(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (t, x): (&StagedLocal, &StagedLocal),
        place: &Place,
        part: &Entry<'_>,
        u: &Universes,
        misfit: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> LR<()>,
    ) -> LR<()> {
        match find(&self.stores, place) {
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
                let fits = part.field.fits(b, &x.get(), part.rep, u)?;
                misfit(b, fits)?;
                part.field.store(b, &t.place(), x.get(), part.rep, u)
            }
        }
    }
}

fn find(places: &[Place], place: &Place) -> Option<usize> {
    places.iter().position(|p| p == place)
}
