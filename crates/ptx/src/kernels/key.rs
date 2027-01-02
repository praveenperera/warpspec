//! A state's key in the visited set, and the only ways a kernel gets one

use warpspec_abi::INV_OVERFLOW;

use crate::isa::{Body, Class, Cmp, It, Mt, Reg, Space};
use crate::kernels::frame::{entry_addr, mov, store_state};
use crate::kernels::model::{FINGERPRINT_FN, invariant_code};

/// What [`FINGERPRINT_FN`] gives for a state whose key trapped. No key is 0, which marks an
/// empty slot
pub(super) const NO_KEY: u64 = 0;

/// A register holding a state's key, never 0
///
/// The register is private, so a probe or insert can only be given a key the model computed
/// ([`Key::of`]) or one that came from it: read back from where [`Key::store`] or an insert put
/// it, or passed to a device function. A state whose key trapped has none, so a kernel neither
/// looks it up nor stores it
#[derive(Clone, Copy, Debug)]
pub(crate) struct Key(Reg);

impl Key {
    /// The key of `state`, going to the label `missing` when evaluating it trapped: the only
    /// call of the model's fingerprint
    pub(crate) fn of(b: &mut Body, state: &[Reg], missing: u32) -> Self {
        let key = b
            .call(FINGERPRINT_FN, Some(Class::B64), state.to_vec())
            .expect("a return register");
        let trapped = b.setp(Cmp::Eq, It::U64, key, NO_KEY);
        b.branch(trapped, true, missing);
        Self(key)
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

/// The key and invariant code of a state the host reads back, as bfs.cuh's `ws_key_and_code`.
/// [`INV_OVERFLOW`] stands for a trapped key, and the host refuses it before it reads the key
pub(crate) fn key_and_code(b: &mut Body, state: &[Reg]) -> (Reg, Reg) {
    let (key, code) = (
        b.imm(Class::B64, NO_KEY),
        b.imm(Class::B32, INV_OVERFLOW.into()),
    );
    let missing = b.label();
    let found = Key::of(b, state, missing);
    mov(b, key, found.reg());
    let c = invariant_code(b, state);
    mov(b, code, c);
    b.place(missing);
    (key, code)
}
