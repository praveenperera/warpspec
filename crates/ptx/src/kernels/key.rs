//! A state's key in the visited set, and the only ways a kernel gets one

use crate::isa::{Body, Class, Cmp, It, Mt, Reg, Space};
use crate::kernels::frame::{entry_addr, store_state};
use crate::kernels::model::FINGERPRINT_FN;

/// A register holding a state's key, never 0
///
/// The register is private, so a probe or insert can only be given a key the model computed
/// ([`Key::of`]) or one that came from it: read back from where [`Key::store`] or an insert put
/// it, or passed to a device function. A state whose key cannot be computed traps, which ends
/// the launch with a driver error before [`Key::of`] gives a value
#[derive(Clone, Copy, Debug)]
pub(crate) struct Key(Reg);

impl Key {
    /// The key of `state`, the only call of the model's fingerprint
    pub(crate) fn of(b: &mut Body, state: &[Reg]) -> Self {
        Self(
            b.call(FINGERPRINT_FN, Some(Class::B64), state.to_vec())
                .expect("a return register"),
        )
    }

    /// The key [`Key::store`] left at `keys[i]`, which nothing writes while the kernel runs
    pub(super) fn read(b: &mut Body, keys: Reg, i: Reg) -> Self {
        let at = entry_addr(b, keys, i, 1);
        Self(b.ld(Space::GlobalNc, Mt::U64, at, 0))
    }

    /// The key in slot `i` of `table`, going to `empty` when the slot holds none
    pub(super) fn read_slot(b: &mut Body, table: Reg, i: Reg, empty: u32) -> Self {
        let key = Self::read(b, table, i);
        let none = b.setp(Cmp::Eq, It::U64, key.0, 0);
        b.branch(none, true, empty);
        key
    }

    /// The key a device function takes as its parameter `p`; its callers pass [`Key::reg`]
    pub(crate) fn param(p: Reg) -> Self {
        Self(p)
    }

    /// Stores the key at `keys[i]`
    pub(crate) fn store(self, b: &mut Body, keys: Reg, i: Reg) {
        let at = entry_addr(b, keys, i, 1);
        store_state(b, at, &[self.0]);
    }

    /// The key's register, to hash, compare or pass on
    pub(crate) fn reg(self) -> Reg {
        self.0
    }
}
