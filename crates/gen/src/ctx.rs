//! State shared by the attempts to generate one model

use crate::{ty::Reach, univ::Value};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::const_eval::{DiskReplay, Io};

/// One generation, including retries that must observe the same external effects
#[derive(Default)]
pub(crate) struct GenSession {
    pub(crate) generation: Rc<RefCell<crate::const_eval::Generation>>,
    pub(crate) name_domain: Rc<()>,
    pub(crate) undecided: Rc<RefCell<Option<String>>>,
    pub(crate) meta: Rc<crate::meta::MetaSink>,
    pub(crate) nullable: Cell<crate::ty::Nullable>,
    pub(crate) disk: Rc<RefCell<DiskReplay>>,
    pub(crate) failed_io: RefCell<Option<Io>>,
}

/// State of one staging attempt
#[derive(Default)]
pub(crate) struct RoundState {
    pub(crate) words: crate::stage::WordHelpers,
    pub(crate) frames: crate::stage::Frames,
    pub(crate) feedback: Rc<Feedback>,
    pub(crate) sites: crate::stage::Sites,
}

/// Requests from staging to the enclosing retry loops
#[derive(Default)]
pub(crate) struct Feedback {
    pub(crate) encoding: Rc<EncodingRequests>,
    /// Values a successor stored into an inferred universe that does not hold them, as
    /// (tag, value); the driver widens those universes and generates again
    pub(crate) widen: RefCell<Vec<(String, Value)>>,
    /// Values past an inferred universe's integer room (see `univ::IntRoom`) that widened it,
    /// by tag, with the encoding's slack. A finite set Next builds from other values widens
    /// past the room a step at a time, such as `{x + 100}` and then `{x + 200}`, while one
    /// built by arithmetic on its own members, such as a bag of tokens each passing on
    /// `tok.q + counter`, creeps on from its widest members by at most the slack each round.
    /// Both list a runtime integer's whole range, so the driver tells them apart by how far a
    /// round's values reach past the ones before: it holds a universe that creeps in
    /// `CREEP_ROUNDS` rounds, or that widened past its room for more than `PAST_ROOM_ROUNDS`
    /// rounds, to the room, dropping these values, and generates again. A value another
    /// universe had widened to hold before the round is a copy of what a variable may hold,
    /// as `dst' = src` stores a round after `src` widens, so it neither creeps nor is dropped
    pub(crate) past_room: RefCell<Vec<(String, Value, i64)>>,
    /// How far successors were staged to reach past invariant integer bounds, by leaf; the
    /// driver widens those bounds and generates again (see `Ty::widen`)
    pub(crate) reach: RefCell<BTreeMap<Rc<str>, Reach>>,
}

/// Encoding requests accumulate across all widening rounds of one choice of representation
#[derive(Default)]
pub(crate) struct EncodingRequests {
    /// Variables a successor stored a value into that no listing of a universe holds, each
    /// with why; the driver types them `Ty::Dyn` and generates again (see `dynv`)
    pub(crate) dyn_want: RefCell<BTreeMap<String, String>>,
    /// Variables typed with a sparse set, which the driver holds as interned handles when
    /// the model fails to generate with them sparse
    pub(crate) sparsified: RefCell<BTreeSet<String>>,
    /// Whether the current generation unrolled an action `\E` over more than `WITNESS_ELEMS`
    /// members, so retrying with `member_loops` on a temporaries failure can actually help
    pub(crate) unrolled_members: Cell<bool>,
}
