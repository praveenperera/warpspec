prelude
import Init

namespace CompactGeo

structure Geo where
  nb : Nat
  lower : 16 ≤ nb
  upper : nb ≤ 2^32

-- the fixed layout keeps 36 bits even above 2^28 buckets
def Geo.rbits (g : Geo) := if g.nb ≥ 2^28 then 36 else 64 - g.nb.log2
def Geo.home (g : Geo) (fp : Nat) := fp / 2^32 * g.nb / 2^32
def Geo.rem (g : Geo) (fp : Nat) := fp % 2^g.rbits

variable (g : Geo) {x y : Nat}

theorem product_fits (hx : x < 2^64) : x / 2^32 * g.nb < 2^64 := by
  have ht : x / 2^32 < 2^32 := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ g.upper)
    (Nat.mul_lt_mul_of_pos_right ht (by decide : 0 < 2^32))

theorem home_bound (hx : x < 2^64) : g.home x < g.nb := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^32)).2
  rw [Nat.mul_comm g.nb]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.lt_of_lt_of_le (by decide) g.lower)

theorem power_home (k : Nat) (hk : k ≤ 32) (hn : g.nb = 2^k) :
    g.home x = x / 2^(64-k) := by
  have p : 2^32 = 2^k * 2^(32-k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  unfold Geo.home
  rw [hn, Nat.mul_comm, show 64-k = 32+(32-k) by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul]
  conv => lhs; rhs; rw [p]
  rw [Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]

private theorem span : 2^32 ≤ 2^(g.rbits-32) * g.nb := by
  unfold Geo.rbits
  split
  next h => exact Nat.mul_le_mul_left (2^4) h
  next h =>
    have nz : g.nb ≠ 0 := by have := g.lower; omega
    have hk := (Nat.log2_lt nz).2 (Nat.lt_of_not_ge h)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.log2_self_le nz))
    rw [← Nat.pow_add, show 64 - g.nb.log2 - 32 + g.nb.log2 = 32 by omega]
    exact Nat.le_refl _

-- moving one remainder period crosses at least one bucket boundary
theorem separated (h : x + 2^g.rbits ≤ y) : g.home x < g.home y := by
  have hr : 32 ≤ g.rbits := by
    unfold Geo.rbits
    split
    · decide
    · have nz : g.nb ≠ 0 := by have := g.lower; omega
      have := (Nat.log2_lt nz).2 (Nat.lt_of_le_of_lt g.upper (by decide : 2^32 < 2^33))
      omega
  rw [show 2^g.rbits = 2^(g.rbits-32) * 2^32 by rw [← Nat.pow_add, Nat.sub_add_cancel hr]] at h
  have t : x / 2^32 + 2^(g.rbits-32) ≤ y / 2^32 := by omega
  have m := Nat.mul_le_mul_right g.nb t
  rw [Nat.add_mul] at m
  have := span g
  unfold Geo.home
  omega

theorem injective (hh : g.home x = g.home y) (hr : g.rem x = g.rem y) : x = y := by
  unfold Geo.rem at hr
  have close : ∀ a b, g.home a = g.home b → a < b + 2^g.rbits := by
    intro a b hab
    exact Nat.lt_of_not_ge fun h => (Nat.ne_of_lt (separated g h)) hab.symm
  have le : ∀ a b, g.home a = g.home b → a % 2^g.rbits = b % 2^g.rbits →
      a / 2^g.rbits ≤ b / 2^g.rbits := by
    intro a b hab he
    apply Nat.le_of_not_gt
    intro h
    have m := Nat.mul_le_mul_left (2^g.rbits) h
    rw [Nat.mul_succ] at m
    have := close a b hab
    have := Nat.mod_add_div a (2^g.rbits)
    have := Nat.mod_add_div b (2^g.rbits)
    omega
  have eq := Nat.le_antisymm (le x y hh hr) (le y x hh.symm hr.symm)
  exact (Nat.mod_add_div x _).symm.trans (by rw [eq, hr, Nat.mod_add_div])

end CompactGeo
