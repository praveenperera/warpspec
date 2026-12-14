//! Values staged past their encoding
//!
//! A packed carrier holds some other value wherever an encoding check raised alongside it
//! fails: an integer past its field's range, a member outside its universe, a sequence past
//! its cap. A carrier Next stages (an `Append`'s element, a sequence `EXCEPT`, an `IF` between
//! packed arms, a set built into a bitset) is a value its guards, its constraints and the
//! checks TLC makes on a pruned successor go on to read, so each such check is a witness the
//! value must carry to every reader.
//!
//! Every staged value comes out of [`Gen::ev`], which collects the checks its own operator
//! raises (those of the nodes inside it are their own) and registers each encoding check
//! among them as a [`Cut`] on every temp the value reads: the mechanism a value an `Append`
//! cut short already used. A guard that reads a cut value raises the check at its position
//! (`Cx::push_guard`), and a slot stops the run on it before any check or pruning
//! that reads the value (`emit::Lossy`). No operator, present or added later, can stage a
//! value whose witness is lost: a value folded to a constant, which no reader can trace,
//! stops the run where it was staged.
//!
//! Which temps of each [`V`] a witness is a cut on (`v_temps`), so a reader of any of them
//! raises it:
//!
//! | `V`                        | temps a witness covers                                         |
//! |----------------------------|----------------------------------------------------------------|
//! | `C`                        | none: the checks stop the run where the value was staged       |
//! | `I`, `B`, `E`, `H`         | its code's                                                     |
//! | `Seq`                      | its carrier's, and those of a `Repr::Mixed` interval bound     |
//! | `Set`                      | each word's code's                                             |
//! | `Sparse`                   | its count's and each order key's                               |
//! | `Var`                      | its field set index's and each field's                         |
//! | `Rec`, `Fun`, `Tup`, `Elems` | each component's                                             |
//! | `Map`                      | its domain words', a `Repr::Mixed` bound's and each value's    |
//! | `RtFun`                    | its domain's and each member's, membership's and value's       |
//! | `X`                        | none: a described set is ranged over or tested, never read whole, so its checks stop the run where it was staged |

use super::{Cut, CutWhy, Cx, Gen, Kind, V, temp::Temp};

/// One check raised while the innermost [`Gen::ev`] was staging its operator: its index in
/// `Cx::checks`, its unguarded condition and its kind
#[derive(Clone, Debug)]
pub(crate) struct Raised {
    pub ix: usize,
    pub ok: super::Root,
    pub kind: Kind,
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// Registers each encoding check among `raised`, which the operator that staged `v`
    /// raised itself, as a cut on every temp `v` reads: those checks say whether `v` holds
    /// the value it stands for
    pub(crate) fn witness_value(&self, cx: &mut Cx, v: &V, raised: Vec<Raised>) {
        let raised: Vec<Raised> = raised.into_iter().filter(|r| r.kind.overflows()).collect();
        if raised.is_empty() {
            return;
        }
        let mut temps: Vec<Temp> = Vec::new();
        super::v_temps(v, &mut temps);
        // a value folded to a constant reads no temp a later reader could raise the checks
        // through, so they stop the run here, wherever the guards before this point hold
        if temps.is_empty() {
            for r in &raised {
                cx.raise_check_here(r.ix, &r.ok, r.kind);
            }
            return;
        }
        for t in temps {
            let value = super::Root::from(t);
            for r in &raised {
                if !cx.cut.iter().any(|c| c.value == value && c.ix == r.ix) {
                    cx.cut.push(Cut {
                        value: value.clone(),
                        ok: r.ok.clone(),
                        kind: r.kind,
                        ix: r.ix,
                        why: CutWhy::Witness,
                        len: None,
                    });
                }
            }
        }
    }
}
