import Init

/-!
Trap-or-value semantics of LIR integer operations and the lowerings that implement them

An integer is its mathematical value together with a proof that its type holds it. Wrapping
to a type is modular reduction, as `Int::wrap` in `crates/lir/src/ir.rs` computes it.
-/

namespace LirTrapParity

/-! ## Integer types -/

inductive Width where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq, Repr

inductive IntTy where
  | signed (w : Width)
  | unsigned (w : Width)
  deriving DecidableEq, Repr

namespace Width

def bits : Width → Nat
  | w8 => 8 | w16 => 16 | w32 => 32 | w64 => 64 | w128 => 128

/-- `2 ^ bits`, spelled out so that linear arithmetic decides facts about it -/
def modulus : Width → Int
  | w8 => 256
  | w16 => 65536
  | w32 => 4294967296
  | w64 => 18446744073709551616
  | w128 => 340282366920938463463374607431768211456

def half : Width → Int
  | w8 => 128
  | w16 => 32768
  | w32 => 2147483648
  | w64 => 9223372036854775808
  | w128 => 170141183460469231731687303715884105728

theorem modulus_eq (w : Width) : w.modulus = 2 ^ w.bits := by cases w <;> decide
theorem half_eq (w : Width) : w.modulus = 2 * w.half := by cases w <;> decide

end Width

namespace IntTy

def width : IntTy → Width
  | signed w | unsigned w => w

def lo : IntTy → Int
  | signed w => -w.half
  | unsigned _ => 0

def hi : IntTy → Int
  | signed w => w.half - 1
  | unsigned w => w.modulus - 1

def Holds (t : IntTy) (v : Int) : Prop := t.lo ≤ v ∧ v ≤ t.hi

instance (t : IntTy) (v : Int) : Decidable (t.Holds v) := inferInstanceAs (Decidable (_ ∧ _))

/-- Two's-complement reduction, which `as` performs -/
def wrap : IntTy → Int → Int
  | signed w, v => (v + w.half) % w.modulus - w.half
  | unsigned w, v => v % w.modulus

/-- Every value of `t` is a value of `c`, so moving it there changes nothing -/
def Embeds (t c : IntTy) : Prop := c.lo ≤ t.lo ∧ t.hi ≤ c.hi

end IntTy

open Width IntTy

/-- Unfold every type bound to a literal and finish by linear arithmetic -/
macro "ranges" : tactic => `(tactic|
  (simp only [Holds, Embeds, IntTy.wrap, lo, hi, half, modulus] at *; omega))

theorem wrap_holds (t : IntTy) (v : Int) : t.Holds (t.wrap v) := by
  rcases t with w | w <;> cases w <;> ranges

theorem wrap_id {t : IntTy} {v : Int} (h : t.Holds v) : t.wrap v = v := by
  rcases t with w | w <;> cases w <;> ranges

/-- A wrap depends only on the residue -/
theorem wrap_congr {t : IntTy} {a b : Int} (h : a % t.width.modulus = b % t.width.modulus) :
    t.wrap a = t.wrap b := by
  rcases t with w | w <;> cases w <;> simp only [width] at h <;> ranges

theorem wrap_residue (t : IntTy) (v : Int) : t.wrap v % t.width.modulus = v % t.width.modulus := by
  rcases t with w | w <;> cases w <;> simp only [width] <;> ranges

/-- Wrapping in a register at least as wide first loses nothing -/
theorem wrap_wrap {t c : IntTy} (h : t.width.modulus ≤ c.width.modulus) (v : Int) :
    t.wrap (c.wrap v) = t.wrap v := by
  rcases t with w | w <;> cases w <;> rcases c with u | u <;> cases u <;>
    simp only [width] at h <;> ranges

/-- A value of a type -/
abbrev Num (t : IntTy) := { v : Int // t.Holds v }

def IntTy.num (t : IntTy) (v : Int) : Num t := ⟨t.wrap v, wrap_holds t v⟩

theorem num_id {t : IntTy} (x : Num t) : t.num x.1 = x := Subtype.ext (wrap_id x.2)

/-! ## Outcomes -/

inductive Cause where
  | bounds | zero | overflow
  deriving DecidableEq, Repr

/-- What an operation does. `undefined` is behavior a target language leaves open -/
inductive Outcome (α : Type) where
  | value (a : α)
  | trap (why : Cause)
  | undefined
  deriving DecidableEq, Repr

namespace Outcome

def bind (o : Outcome α) (f : α → Outcome β) : Outcome β :=
  match o with
  | value a => f a
  | trap why => trap why
  | undefined => undefined

def map (f : α → β) (o : Outcome α) : Outcome β := o.bind (value ∘ f)

end Outcome

open Outcome

/-! ## The canonical division contract -/

inductive Quot where
  | div | rem | divEuclid | remEuclid
  deriving DecidableEq, Repr

/-- The exact result over the integers. Lean's `/` and `%` are Euclidean -/
def Quot.exact : Quot → Int → Int → Int
  | div, x, y => x.tdiv y
  | rem, x, y => x.tmod y
  | divEuclid, x, y => x / y
  | remEuclid, x, y => x % y

/-- Trap on a zero divisor or a truncated quotient the type cannot hold. A remainder traps
where its quotient would, so `MIN % -1` traps although its exact result is zero -/
def quotient (t : IntTy) (op : Quot) (x y : Num t) : Outcome (Num t) :=
  if y.1 = 0 then trap .zero
  else if t.Holds (x.1.tdiv y.1) then value (t.num (op.exact x.1 y.1))
  else trap .overflow

section Division

variable {x y : Int}

theorem rem_facts (hy : y ≠ 0) :
    x = y * x.tdiv y + x.tmod y ∧ (x.tmod y).natAbs < y.natAbs ∧
    (0 ≤ x → 0 ≤ x.tmod y) ∧ (x ≤ 0 → x.tmod y ≤ 0) := by
  refine ⟨(Int.mul_tdiv_add_tmod x y).symm, ?_, fun h => Int.tmod_nonneg y h, fun h => ?_⟩
  · rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hy)
  · have := Int.tmod_nonneg y (show 0 ≤ -x by omega)
    rw [Int.neg_tmod] at this
    omega

theorem quot_facts (hy : y ≠ 0) :
    (x.tdiv y).natAbs ≤ x.natAbs ∧
    (y ≠ 1 → y ≠ -1 → 2 * (x.tdiv y).natAbs ≤ x.natAbs) := by
  rw [Int.natAbs_tdiv]
  constructor
  · exact Nat.div_le_self ..
  · intro h1 h2
    have : 2 ≤ y.natAbs := by omega
    calc 2 * (x.natAbs / y.natAbs) ≤ y.natAbs * (x.natAbs / y.natAbs) := Nat.mul_le_mul_right _ this
      _ ≤ x.natAbs := Nat.mul_div_le ..

/-- The correction every target applies to a truncated quotient -/
def fixQuot (q r y : Int) : Int := if r < 0 then (if 0 < y then q - 1 else q + 1) else q

/-- The remainder correction, `r + |y|` -/
def fixRem (r y : Int) : Int := if r < 0 then r + (if y < 0 then -y else y) else r

theorem ediv_unique {q r : Int} (hy : y ≠ 0) (e : r + y * q = x) (low : 0 ≤ r)
    (high : r < y.natAbs) : x / y = q ∧ x % y = r := by
  rcases Int.lt_or_gt_of_ne hy with neg | pos
  · exact (Int.ediv_emod_unique' neg).mpr ⟨e, low, by omega⟩
  · exact (Int.ediv_emod_unique pos).mpr ⟨e, low, by omega⟩

theorem euclid_fix (hy : y ≠ 0) :
    x / y = fixQuot (x.tdiv y) (x.tmod y) y ∧ x % y = fixRem (x.tmod y) y := by
  obtain ⟨e, b, _, _⟩ := rem_facts (x := x) hy
  have up : y * (x.tdiv y + 1) = y * x.tdiv y + y := by rw [Int.mul_add, Int.mul_one]
  have down : y * (x.tdiv y - 1) = y * x.tdiv y - y := by rw [Int.mul_sub, Int.mul_one]
  apply ediv_unique hy <;> simp only [fixQuot, fixRem] <;> repeat' split
  all_goals omega

/-- Truncated division overflows a type only at `MIN / -1` -/
theorem overflow_iff {t : IntTy} (hx : t.Holds x) (hy : t.Holds y) (nz : y ≠ 0) :
    ¬ t.Holds (x.tdiv y) ↔ t.lo < 0 ∧ x = t.lo ∧ y = -1 := by
  obtain ⟨le, half⟩ := quot_facts (x := x) nz
  by_cases one : y = 1
  · subst one; rw [Int.tdiv_one]; simp [hx]
  by_cases minus : y = -1
  · subst minus
    have e : x.tdiv (-1) = -x := by rw [Int.tdiv_neg, Int.tdiv_one]
    rw [e]
    clear e le half nz one
    rcases t with w | w <;> cases w <;>
      simp only [Holds, lo, hi, IntTy.lo, Width.half, modulus, and_true] at * <;> omega
  · have half := half one minus
    have pos : 0 ≤ x → 0 ≤ y → 0 ≤ x.tdiv y := Int.tdiv_nonneg
    generalize x.tdiv y = q at *
    rcases t with w | w <;> cases w <;> ranges

/-- When the truncated quotient fits, so does every exact result -/
theorem exact_holds {t : IntTy} (hx : t.Holds x) (hy : t.Holds y) (nz : y ≠ 0)
    (fits : t.Holds (x.tdiv y)) (op : Quot) : t.Holds (op.exact x y) := by
  obtain ⟨le, half⟩ := quot_facts (x := x) nz
  obtain ⟨-, small, pos, neg⟩ := rem_facts (x := x) nz
  obtain ⟨eq, er⟩ := euclid_fix (x := x) nz
  cases op <;> simp only [Quot.exact]
  · exact fits
  · generalize x.tmod y = r at *
    rcases t with w | w <;> cases w <;> ranges
  · rw [eq]; unfold fixQuot
    generalize x.tmod y = r at *
    generalize x.tdiv y = q at *
    rcases t with w | w <;> cases w <;> ranges
  · rw [er]; unfold fixRem
    generalize x.tmod y = r at *
    rcases t with w | w <;> cases w <;> ranges

end Division

/-! ## Division as targets compute it -/

/-- The operations a target's lowering uses, each on a value held in type `c` -/
structure Machine where
  div : IntTy → Int → Int → Outcome Int
  rem : IntTy → Int → Int → Outcome Int
  /-- `q - 1` or `q + 1` -/
  adjust : IntTy → Int → Outcome Int
  /-- `r + |y|` -/
  addAbs : IntTy → Int → Int → Outcome Int
  /-- Whether a Euclidean quotient takes the remainder before the quotient -/
  remFirst : Bool

/-- Arithmetic that wraps in its register -/
def wrapping (c : IntTy) (v : Int) : Outcome Int := value (c.wrap v)

def wrappingAddAbs (c : IntTy) (r y : Int) : Outcome Int :=
  value (c.wrap (r + c.wrap (if y < 0 then -y else y)))

/-- C++ arithmetic on a signed type, undefined when the result does not fit -/
def strict (c : IntTy) (v : Int) : Outcome Int := if c.Holds v then value v else undefined

/-- A division that stops itself, as Rust's operators and Cranelift's `sdiv` and `udiv` do -/
def trapping (f : Int → Int → Int) (c : IntTy) (x y : Int) : Outcome Int :=
  if y = 0 then trap .zero else if c.Holds (x.tdiv y) then value (f x y) else trap .overflow

/-- A division whose bad operands have no defined result, as in C++, MSL and PTX -/
def unchecked (f : Int → Int → Int) (c : IntTy) (x y : Int) : Outcome Int :=
  if y ≠ 0 ∧ c.Holds (x.tdiv y) then value (f x y) else undefined

def rustMachine : Machine where
  div := trapping Int.tdiv
  rem := trapping Int.tmod
  adjust := wrapping
  addAbs := wrappingAddAbs
  remFirst := false

/-- Cranelift's `srem` gives 0 for `MIN % -1` instead of trapping -/
def craneliftMachine : Machine where
  div := trapping Int.tdiv
  rem := fun _ x y => if y = 0 then trap .zero else value (x.tmod y)
  adjust := wrapping
  addAbs := wrappingAddAbs
  remFirst := true

def ptxMachine : Machine where
  div := unchecked Int.tdiv
  rem := unchecked Int.tmod
  adjust := wrapping
  addAbs := wrappingAddAbs
  remFirst := true

def cMachine : Machine where
  div := unchecked Int.tdiv
  rem := unchecked Int.tmod
  adjust := strict
  addAbs := fun c r y => strict c (if y < 0 then r - y else r + y)
  remFirst := false

def compute (m : Machine) (c : IntTy) (op : Quot) (x y : Int) : Outcome Int :=
  let finish := fun q r => if r < 0 then m.adjust c (if 0 < y then q - 1 else q + 1) else value q
  match op with
  | .div => m.div c x y
  | .rem => m.rem c x y
  | .divEuclid =>
    if m.remFirst then (m.rem c x y).bind fun r => (m.div c x y).bind fun q => finish q r
    else (m.div c x y).bind fun q => (m.rem c x y).bind fun r => finish q r
  | .remEuclid => (m.rem c x y).bind fun r => if r < 0 then m.addAbs c r y else value r

/-- A machine is exact wherever its operands and results are in range -/
structure Machine.Exact (m : Machine) : Prop where
  div : ∀ c x y, y ≠ 0 → c.Holds (x.tdiv y) → m.div c x y = value (x.tdiv y)
  rem : ∀ c x y, y ≠ 0 → c.Holds (x.tdiv y) → m.rem c x y = value (x.tmod y)
  adjust : ∀ c v, c.Holds v → m.adjust c v = value v
  addAbs : ∀ c r y, c.Holds y → c.Holds (r + if y < 0 then -y else y) →
    m.addAbs c r y = value (r + if y < 0 then -y else y)

theorem wrapping_exact (c : IntTy) (v : Int) (h : c.Holds v) : wrapping c v = value v := by
  simp [wrapping, wrap_id h]

/-- `|MIN|` wraps to `MIN`, and adding it still gives the exact sum -/
theorem wrappingAddAbs_exact (c : IntTy) (r y : Int) (hy : c.Holds y)
    (h : c.Holds (r + if y < 0 then -y else y)) :
    wrappingAddAbs c r y = value (r + if y < 0 then -y else y) := by
  unfold wrappingAddAbs
  congr 1
  rcases c with w | w <;> cases w <;> ranges

theorem rust_exact : rustMachine.Exact where
  div c x y nz h := by simp [rustMachine, trapping, nz, h]
  rem c x y nz h := by simp [rustMachine, trapping, nz, h]
  adjust := wrapping_exact
  addAbs := wrappingAddAbs_exact

theorem cranelift_exact : craneliftMachine.Exact where
  div c x y nz h := by simp [craneliftMachine, trapping, nz, h]
  rem c x y nz _ := by simp [craneliftMachine, nz]
  adjust := wrapping_exact
  addAbs := wrappingAddAbs_exact

theorem ptx_exact : ptxMachine.Exact where
  div c x y nz h := by simp [ptxMachine, unchecked, nz, h]
  rem c x y nz h := by simp [ptxMachine, unchecked, nz, h]
  adjust := wrapping_exact
  addAbs := wrappingAddAbs_exact

theorem c_exact : cMachine.Exact where
  div c x y nz h := by simp [cMachine, unchecked, nz, h]
  rem c x y nz h := by simp [cMachine, unchecked, nz, h]
  adjust c v h := by simp [cMachine, strict, h]
  addAbs c r y _ h := by
    have e : (if y < 0 then r - y else r + y) = r + if y < 0 then -y else y := by omega
    simp only [cMachine, strict, e, h, ite_true]

theorem compute_exact {m : Machine} (hm : m.Exact) {c : IntTy} {x y : Int} (hx : c.Holds x)
    (hy : c.Holds y) (nz : y ≠ 0) (fits : c.Holds (x.tdiv y)) (op : Quot) :
    compute m c op x y = value (op.exact x y) := by
  have hq := exact_holds hx hy nz fits .divEuclid
  have hr := exact_holds hx hy nz fits .remEuclid
  obtain ⟨eq, er⟩ := euclid_fix (x := x) nz
  simp only [Quot.exact, eq, er, fixQuot, fixRem] at hq hr
  cases op <;>
    simp only [compute, hm.div c x y nz fits, hm.rem c x y nz fits, Outcome.bind, Quot.exact,
      eq, er, fixQuot, fixRem]
  · by_cases neg : x.tmod y < 0
    · simp only [neg, ite_true] at hq ⊢
      simp only [hm.adjust c _ hq, ite_self]
    · simp [neg]
  · by_cases neg : x.tmod y < 0
    · simp only [neg, ite_true] at hr ⊢
      exact hm.addAbs c _ y hy hr
    · simp [neg]

/-- What a lowering tests before it divides -/
inductive Guard where
  | none
  /-- `MIN` by -1 only -/
  | overflow
  | full
  deriving DecidableEq, Repr

/-- The guard reads operands of type `t`, the machine divides them in `c`, and the result is
narrowed back to `t` -/
def lower (g : Guard) (m : Machine) (c t : IntTy) (op : Quot) (x y : Num t) :
    Outcome (Num t) :=
  if g = .full ∧ y.1 = 0 then trap .zero
  else if g ≠ .none ∧ t.lo < 0 ∧ x.1 = t.lo ∧ y.1 = -1 then trap .overflow
  else (compute m c op x.1 y.1).map t.num

theorem embeds_holds {t c : IntTy} (h : t.Embeds c) {v : Int} (hv : t.Holds v) : c.Holds v :=
  ⟨Int.le_trans h.1 hv.1, Int.le_trans hv.2 h.2⟩

/-- **Guarded lowering is exact in any wider register.** Testing the operands at their LIR
width before dividing gives the canonical outcome, whatever the machine does with bad operands -/
theorem guarded_refines {m : Machine} (hm : m.Exact) {t c : IntTy} (h : t.Embeds c)
    (op : Quot) (x y : Num t) : lower .full m c t op x y = quotient t op x y := by
  unfold lower quotient
  by_cases nz : y.1 = 0
  · simp [nz]
  · have ov := overflow_iff x.2 y.2 nz
    by_cases fits : t.Holds (x.1.tdiv y.1)
    · have no : ¬ (t.lo < 0 ∧ x.1 = t.lo ∧ y.1 = -1) := fun b => ov.mpr b fits
      simp [nz, no, fits, Outcome.map, Outcome.bind,
        compute_exact hm (embeds_holds h x.2) (embeds_holds h y.2) nz (embeds_holds h fits)]
    · have yes := eq_true (ov.mp fits)
      simp [nz, yes, fits]

/-- The register already holds a value of the LIR type, so a lowering that skips the final
narrowing is exact too -/
theorem result_normal {m : Machine} (hm : m.Exact) {t c : IntTy} (h : t.Embeds c) (op : Quot)
    (x y : Num t) (nz : y.1 ≠ 0) (fits : t.Holds (x.1.tdiv y.1)) :
    ∃ v, compute m c op x.1 y.1 = value v ∧ t.Holds v :=
  ⟨_, compute_exact hm (embeds_holds h x.2) (embeds_holds h y.2) nz (embeds_holds h fits) op,
    exact_holds x.2 y.2 nz fits op⟩

/-- Rust's own operators need no guard at their own width -/
theorem rust_refines (t : IntTy) (op : Quot) (x y : Num t) :
    lower .none rustMachine t t op x y = quotient t op x y := by
  unfold lower quotient
  by_cases nz : y.1 = 0
  · cases op <;> simp [nz, compute, rustMachine, trapping, Outcome.map, Outcome.bind]
  · by_cases fits : t.Holds (x.1.tdiv y.1)
    · simp [nz, fits, Outcome.map, Outcome.bind, compute_exact rust_exact x.2 y.2 nz fits]
    · cases op <;> simp [nz, fits, compute, rustMachine, trapping, Outcome.map, Outcome.bind]

/-- Cranelift tests `MIN` by -1 before a remainder and leaves the rest to `sdiv` and `udiv` -/
def craneliftGuard : Quot → Guard
  | .rem | .remEuclid => .overflow
  | .div | .divEuclid => .none

theorem cranelift_refines (t : IntTy) (op : Quot) (x y : Num t) :
    lower (craneliftGuard op) craneliftMachine t t op x y = quotient t op x y := by
  unfold lower quotient
  by_cases nz : y.1 = 0
  · cases op <;>
      simp [nz, craneliftGuard, compute, craneliftMachine, trapping, Outcome.map, Outcome.bind]
  · have ov := overflow_iff x.2 y.2 nz
    by_cases fits : t.Holds (x.1.tdiv y.1)
    · have no : ¬ (t.lo < 0 ∧ x.1 = t.lo ∧ y.1 = -1) := fun b => ov.mpr b fits
      simp [nz, no, fits, Outcome.map, Outcome.bind, compute_exact cranelift_exact x.2 y.2 nz fits]
    · have yes := eq_true (ov.mp fits)
      cases op <;>
        simp [nz, fits, yes, craneliftGuard, compute, craneliftMachine, trapping,
          Outcome.map, Outcome.bind]

/-- A literal divisor other than 0, and other than -1 for a signed type, needs no guard -/
theorem safe_divisor (t : IntTy) (op : Quot) (x y : Num t) (nz : y.1 ≠ 0)
    (safe : ¬ (t.lo < 0 ∧ y.1 = -1)) : quotient t op x y = value (t.num (op.exact x.1 y.1)) := by
  have fits : t.Holds (x.1.tdiv y.1) := by
    refine Decidable.byContradiction fun bad => safe ?_
    obtain ⟨neg, -, minus⟩ := (overflow_iff x.2 y.2 nz).mp bad
    exact ⟨neg, minus⟩
  simp [quotient, nz, fits]

/-- A quotient that does not trap is the exact integer, not a wrapped one -/
theorem quotient_exact {t : IntTy} {op : Quot} {x y z : Num t}
    (h : quotient t op x y = value z) : z.1 = op.exact x.1 y.1 := by
  unfold quotient at h
  by_cases nz : y.1 = 0
  · simp [nz] at h
  by_cases fits : t.Holds (x.1.tdiv y.1)
  · simp only [nz, fits, ite_true, ite_false, value.injEq] at h
    rw [← h]
    exact wrap_id (exact_holds x.2 y.2 nz fits op)
  · simp [nz, fits] at h

/-! ## Operations that never trap -/

/-- The residue modulo a narrower type survives a wrap to any type at least as wide -/
theorem wrap_mod {t c : IntTy} (h : t.width.modulus ≤ c.width.modulus) (v : Int) :
    c.wrap v % t.width.modulus = v % t.width.modulus := by
  rcases t with w | w <;> cases w <;> rcases c with u | u <;> cases u <;>
    simp only [width] at h ⊢ <;> ranges

theorem embeds_modulus {t c : IntTy} (h : t.Embeds c) : t.width.modulus ≤ c.width.modulus := by
  rcases t with w | w <;> cases w <;> rcases c with u | u <;> cases u <;>
    simp only [width] <;> ranges

inductive Arith where
  | add | sub | mul
  deriving DecidableEq, Repr

def Arith.exact : Arith → Int → Int → Int
  | add, x, y => x + y
  | sub, x, y => x - y
  | mul, x, y => x * y

/-- LIR addition, subtraction and multiplication wrap. None of them traps -/
def arith (t : IntTy) (op : Arith) (x y : Num t) : Num t := t.num (op.exact x.1 y.1)

/-- Converting the operands to an unsigned type `u` and computing in a register `c`, as the
C-family helpers do, keeps the canonical residue -/
theorem arith_refines {t u c : IntTy} (hu : t.width.modulus ≤ u.width.modulus)
    (hc : t.width.modulus ≤ c.width.modulus) (op : Arith) (x y : Num t) :
    t.num (c.wrap (op.exact (u.wrap x.1) (u.wrap y.1))) = arith t op x y := by
  apply Subtype.ext
  simp only [IntTy.num, arith, wrap_wrap hc]
  apply wrap_congr
  cases op <;> simp only [Arith.exact]
  · rw [Int.add_emod, wrap_mod hu, wrap_mod hu, ← Int.add_emod]
  · rw [Int.sub_emod, wrap_mod hu, wrap_mod hu, ← Int.sub_emod]
  · rw [Int.mul_emod, wrap_mod hu, wrap_mod hu, ← Int.mul_emod]

/-- Absolute value wraps, so `|MIN|` is `MIN` -/
def abs (t : IntTy) (x : Num t) : Num t := t.num x.1.natAbs

theorem abs_refines {t c : IntTy} (h : t.Embeds c) (x : Num t) :
    t.num (if x.1 < 0 then c.wrap (-x.1) else x.1) = abs t x := by
  apply Subtype.ext
  simp only [IntTy.num, abs]
  split
  · rw [wrap_wrap (embeds_modulus h), show ((x.1.natAbs : Nat) : Int) = -x.1 by omega]
  · rw [show ((x.1.natAbs : Nat) : Int) = x.1 by omega]

/-- The canonical shift amount, which may come from any integer type -/
def amount (t : IntTy) (n : Int) : Nat := (n % t.width.bits).toNat

/-- Masking after any truncation of the amount gives the same shift. A narrow signed amount,
such as -1 of type `i8`, keeps its low bits -/
theorem amount_refines (t a : IntTy) (n : Int) : amount t (a.wrap n) = amount t n := by
  unfold amount
  rcases t with w | w <;> cases w <;> rcases a with u | u <;> cases u <;>
    simp only [width, bits] <;> ranges

theorem amount_lt (t : IntTy) (n : Int) : amount t n < t.width.bits := by
  unfold amount
  rcases t with w | w <;> cases w <;> simp only [width, bits] <;> omega

inductive Shift where
  | left | right
  deriving DecidableEq, Repr

/-- A right shift rounds down, which is arithmetic for a signed value and logical otherwise -/
def Shift.exact : Shift → Int → Nat → Int
  | left, x, n => x * 2 ^ n
  | right, x, n => x / 2 ^ n

def shift (t : IntTy) (op : Shift) (x : Num t) (n : Int) : Num t :=
  t.num (op.exact x.1 (amount t n))

/-- The value a lowering shifts: left shifts read the bits as unsigned -/
def shiftOperand (u : IntTy) : Shift → Int → Int
  | .left, x => u.wrap x
  | .right, x => x

theorem shift_refines {t u c : IntTy} (a : IntTy) (hu : t.width.modulus ≤ u.width.modulus)
    (hc : t.width.modulus ≤ c.width.modulus) (op : Shift) (x : Num t) (n : Int) :
    t.num (c.wrap (op.exact (shiftOperand u op x.1) (amount t (a.wrap n)))) =
      shift t op x n := by
  apply Subtype.ext
  simp only [IntTy.num, shift, wrap_wrap hc, amount_refines]
  cases op <;> simp only [Shift.exact, shiftOperand]
  apply wrap_congr
  rw [Int.mul_emod, wrap_mod hu, ← Int.mul_emod]

/-! ## Checked indexing -/

inductive Ptr where
  | p32 | p64
  deriving DecidableEq, Repr

namespace Ptr

def usize : Ptr → IntTy
  | p32 => unsigned w32
  | p64 => unsigned w64

/-- No array is longer than the pointer width's largest signed value -/
def maxLen : Ptr → Nat
  | p32 => 2147483647
  | p64 => 9223372036854775807

end Ptr

/-- The canonical index: compare the mathematical value, then select the element -/
def index (t : IntTy) (n : Nat) (i : Num t) : Outcome (Fin n) :=
  if h : 0 ≤ i.1 ∧ i.1 < n then value ⟨i.1.toNat, by omega⟩ else trap .bounds

/-- An array access that checks its register -/
def checkedSlot (n : Nat) (r : Int) : Outcome (Fin n) :=
  if h : 0 ≤ r ∧ r < n then value ⟨r.toNat, by omega⟩ else trap .bounds

/-- An array access that trusts its register -/
def rawSlot (n : Nat) (r : Int) : Outcome (Fin n) :=
  if h : 0 ≤ r ∧ r < n then value ⟨r.toNat, by omega⟩ else undefined

/-- `usize::try_from(i).unwrap_or(usize::MAX)`, then Rust's own check -/
def rustIndex (p : Ptr) (t : IntTy) (n : Nat) (i : Num t) : Outcome (Fin n) :=
  checkedSlot n (if p.usize.Holds i.1 then i.1 else p.usize.hi)

/-- The interpreter holds a value as `i128`, so a large `u128` becomes its negative twin -/
def interpIndex (p : Ptr) (t : IntTy) (n : Nat) (i : Num t) : Outcome (Fin n) :=
  let twin := (signed w128).wrap i.1
  if p.usize.Holds twin then checkedSlot n twin else trap .bounds

/-- The unsigned type a C-family guard compares in: 64 bits, or 128 for a 128-bit index -/
def compareTy (t : IntTy) : IntTy :=
  match t.width with
  | .w128 => unsigned w128
  | _ => unsigned w64

/-- `i < 0 || (wide)i >= n` guards an access through a pointer-sized index -/
def cIndex (p : Ptr) (t : IntTy) (n : Nat) (i : Num t) : Outcome (Fin n) :=
  if i.1 < 0 ∨ ↑n ≤ (compareTy t).wrap i.1 then trap .bounds else rawSlot n (p.usize.wrap i.1)

/-- Cranelift and PTX extend a narrow index to 64 bits and compare it unsigned. They split a
128-bit index and trap when its high half is not zero -/
def nativeIndex (t : IntTy) (n : Nat) (i : Num t) : Outcome (Fin n) :=
  let low := (unsigned w64).wrap i.1
  let high := (unsigned w128).wrap i.1 / 18446744073709551616
  if t.width = w128 ∧ high ≠ 0 then trap .bounds
  else if ↑n ≤ low then trap .bounds
  else rawSlot n low

section Index

variable {t : IntTy} {n : Nat} {i : Num t} {r : Int}

theorem checked_slot (inside : 0 ≤ i.1 ∧ i.1 < n → r = i.1)
    (outside : 0 ≤ r ∧ r < n → 0 ≤ i.1 ∧ i.1 < n) : checkedSlot n r = index t n i := by
  unfold checkedSlot index
  by_cases h : 0 ≤ i.1 ∧ i.1 < n
  · simp only [inside h]
  · rw [dite_eq_right (fun g => h (outside g)), dite_eq_right h]

theorem raw_slot (here : 0 ≤ i.1 ∧ i.1 < n) (same : r = i.1) : rawSlot n r = index t n i := by
  subst same
  simp only [rawSlot, index, here, and_self, dite_true]

theorem trap_slot (h : ¬ (0 ≤ i.1 ∧ i.1 < n)) : trap .bounds = index t n i := by
  rw [index, dite_eq_right h]

/-- Decide the arithmetic of one index lowering at every index and pointer width -/
macro "widths " p:ident t:ident : tactic => `(tactic|
  (cases $p:ident <;> rcases $t:ident with w | w <;> cases w <;>
    simp only [Holds, IntTy.wrap, lo, hi, half, modulus, width, Ptr.usize, Ptr.maxLen,
      compareTy, reduceCtorEq, ne_eq, true_and, false_and, not_false_eq_true] at * <;> omega))

theorem rust_index (p : Ptr) (small : n ≤ p.maxLen) : rustIndex p t n i = index t n i := by
  unfold rustIndex
  have := i.2
  split <;> apply checked_slot <;> intro h <;> widths p t

theorem interp_index (p : Ptr) (small : n ≤ p.maxLen) : interpIndex p t n i = index t n i := by
  unfold interpIndex
  have := i.2
  dsimp only
  split
  · apply checked_slot <;> intro h <;> widths p t
  · apply trap_slot
    widths p t

theorem c_index (p : Ptr) (small : n ≤ p.maxLen) : cIndex p t n i = index t n i := by
  unfold cIndex
  have := i.2
  split
  · apply trap_slot
    widths p t
  · apply raw_slot <;> widths p t

theorem native_index (p : Ptr) (small : n ≤ p.maxLen) : nativeIndex t n i = index t n i := by
  unfold nativeIndex
  have := i.2
  dsimp only
  split
  · apply trap_slot
    widths p t
  split
  · apply trap_slot
    widths p t
  · apply raw_slot <;> widths p t

end Index

/-- **The check is total.** It selects an element or traps for its bounds, and it selects one
exactly when the mathematical value is in range -/
theorem index_total (t : IntTy) (n : Nat) (i : Num t) :
    (∃ k, index t n i = value k ∧ (k.1 : Int) = i.1) ∨
    (index t n i = trap .bounds ∧ ¬ (0 ≤ i.1 ∧ i.1 < n)) := by
  unfold index
  split
  · exact .inl ⟨_, rfl, by simp only; omega⟩
  · exact .inr ⟨rfl, by assumption⟩

/-- **No aliasing.** Two indices of any two types that select one element are one integer -/
theorem index_injective {t u : IntTy} {n : Nat} {i : Num t} {j : Num u} {k : Fin n}
    (hi : index t n i = value k) (hj : index u n j = value k) : i.1 = j.1 := by
  rcases index_total t n i with ⟨a, ea, va⟩ | ⟨ea, _⟩ <;> rw [ea] at hi <;> cases hi
  rcases index_total u n j with ⟨b, eb, vb⟩ | ⟨eb, _⟩ <;> rw [eb] at hj <;> cases hj
  exact va.symm.trans vb

/-- `i as usize` before the check, which is what an unchecked conversion does -/
def wrappedIndex (p : Ptr) (t : IntTy) (n : Nat) (i : Num t) : Outcome (Fin n) :=
  checkedSlot n (p.usize.wrap i.1)

/-- A plain conversion is exact when the pointer holds every bit of the index -/
theorem wrapped_index (p : Ptr) (t : IntTy) (n : Nat) (small : n ≤ p.maxLen)
    (narrow : t.width.modulus ≤ p.usize.width.modulus) (i : Num t) :
    wrappedIndex p t n i = index t n i := by
  unfold wrappedIndex
  have := i.2
  apply checked_slot <;> intro h <;> widths p t

/-! ## Unguarded lowerings that are wrong -/

/-- `2^64` of type `u128` reads element 0 after `as usize`, where the contract traps -/
theorem wide_index_aliases :
    let i := (unsigned w128).num 18446744073709551616
    wrappedIndex .p64 _ 1 i = value 0 ∧ index _ 1 i = trap .bounds := by decide +kernel

/-- The same happens to `2^32` of type `u64` when a pointer has 32 bits -/
theorem pointer_index_aliases :
    let i := (unsigned w64).num 4294967296
    wrappedIndex .p32 _ 1 i = value 0 ∧ index _ 1 i = trap .bounds := by decide +kernel

/-- The type C++ and MSL compute a type in: `int` for 8 and 16 bits of either sign -/
def promote : IntTy → IntTy
  | signed .w8 | signed .w16 | unsigned .w8 | unsigned .w16 => signed w32
  | t => t

theorem promote_embeds (t : IntTy) : t.Embeds (promote t) := by
  rcases t with w | w <;> cases w <;> simp only [promote] <;> ranges

/-- **Promotion hides the overflow.** Without a guard at the LIR width, `MIN` by -1 on 8 and
16 bits gives a value in `int` arithmetic: `MIN` for a quotient and 0 for a remainder -/
theorem promoted_overflow_is_silent (w : Width) (narrow : w = w8 ∨ w = w16) :
    let t := signed w
    let run := fun op => lower .none cMachine (promote t) t op (t.num (-w.half)) (t.num (-1))
    run .div = value (t.num (-w.half)) ∧ run .rem = value (t.num 0) ∧
    run .divEuclid = value (t.num (-w.half)) ∧ run .remEuclid = value (t.num 0) ∧
    ∀ op, quotient t op (t.num (-w.half)) (t.num (-1)) = trap .overflow := by
  rcases narrow with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun op => by cases op <;> decide +kernel⟩

/-- At 32 bits and above the unguarded operator has no defined result at all -/
theorem wide_overflow_is_undefined (w : Width) (wide : w = w32 ∨ w = w64 ∨ w = w128) (op : Quot) :
    let t := signed w
    lower .none cMachine (promote t) t op (t.num (-w.half)) (t.num (-1)) = undefined := by
  rcases wide with rfl | rfl | rfl <;> cases op <;> decide +kernel

/-- Every unguarded division by zero is undefined in C++ -/
theorem zero_is_undefined (t : IntTy) (op : Quot) (x : Num t) :
    lower .none cMachine (promote t) t op x (t.num 0) = undefined := by
  have z : (t.num 0).1 = 0 := wrap_id (by rcases t with w | w <;> cases w <;> ranges)
  cases op <;> simp [lower, z, compute, cMachine, unchecked, Outcome.map, Outcome.bind]

/-- Cranelift's `srem` alone gives 0 for `MIN % -1`, which is why its lowering tests for it -/
theorem cranelift_needs_guard :
    let t := signed w64
    lower .none craneliftMachine t t .rem (t.num (-9223372036854775808)) (t.num (-1)) =
      value (t.num 0) := by decide +kernel

/-! ## Programs -/

/-- LIR value types. An array carries the bound on its length that the target enforces -/
inductive Ty (p : Ptr) where
  | bool
  | int (t : IntTy)
  | arr (elem : Ty p) (n : Nat) (small : n ≤ p.maxLen)

def Ty.Val : Ty p → Type
  | .bool => Bool
  | .int t => Num t
  | .arr e n _ => Fin n → e.Val

inductive Var : List (Ty p) → Ty p → Type where
  | here : Var (t :: g) t
  | there (x : Var g t) : Var (u :: g) t

def Env (g : List (Ty p)) := ∀ t, Var g t → t.Val

def Env.push (env : Env g) (v : u.Val) : Env (u :: g)
  | _, .here => v
  | _, .there x => env _ x

def Env.set : {g : List (Ty p)} → Env g → Var g t → t.Val → Env g
  | _ :: _, env, .here, v => fun
    | _, .here => v
    | _, .there y => env _ (.there y)
  | _ :: _, env, .there x, v => fun
    | _, .here => env _ .here
    | _, .there y => Env.set (fun _ z => env _ (.there z)) x v _ y

inductive Cmp where
  | lt | le | eq
  deriving DecidableEq, Repr

def Cmp.holds : Cmp → Int → Int → Bool
  | lt, x, y => x < y
  | le, x, y => x ≤ y
  | eq, x, y => x = y

/-- Expressions the verifier accepts. The type of each operand is part of the term, and an
index may have any integer type -/
inductive Expr : List (Ty p) → Ty p → Type where
  | int (t : IntTy) (v : Num t) : Expr g (.int t)
  | bool (b : Bool) : Expr g .bool
  | var (x : Var g t) : Expr g t
  | arith (op : Arith) (a b : Expr g (.int t)) : Expr g (.int t)
  | quotient (op : Quot) (a b : Expr g (.int t)) : Expr g (.int t)
  | abs (a : Expr g (.int (signed w))) : Expr g (.int (signed w))
  | shift (op : Shift) (a : Expr g (.int t)) (n : Expr g (.int u)) : Expr g (.int t)
  | cast (u : IntTy) (a : Expr g (.int t)) : Expr g (.int u)
  | cmp (op : Cmp) (a b : Expr g (.int t)) : Expr g .bool
  | and (a b : Expr g .bool) : Expr g .bool
  | select (c : Expr g .bool) (a b : Expr g t) : Expr g t
  | fill (a : Expr g t) : Expr g (.arr t n small)
  | index (a : Expr g (.arr t n small)) (i : Expr g (.int u)) : Expr g t
  | bind (a : Expr g u) (body : Expr (u :: g) t) : Expr g t

inductive Stmt (g : List (Ty p)) where
  | skip
  | assign (x : Var g t) (e : Expr g t)
  /-- The value is computed before the index is checked -/
  | store (x : Var g (.arr t n small)) (i : Expr g (.int u)) (e : Expr g t)
  | seq (a b : Stmt g)
  | ite (c : Expr g .bool) (a b : Stmt g)
  | loop (c : Expr g .bool) (body : Stmt g)

/-- The integer operations a backend supplies -/
structure Backend (p : Ptr) where
  arith : ∀ t, Arith → Num t → Num t → Outcome (Num t)
  quotient : ∀ t, Quot → Num t → Num t → Outcome (Num t)
  abs : ∀ w, Num (signed w) → Outcome (Num (signed w))
  shift : ∀ t u, Shift → Num t → Num u → Outcome (Num t)
  index : ∀ t n, n ≤ p.maxLen → Num t → Outcome (Fin n)

def eval (b : Backend p) : {g : List (Ty p)} → {t : Ty p} → Expr g t → Env g → Outcome t.Val
  | _, _, .int _ v, _ => value v
  | _, _, .bool v, _ => value v
  | _, _, .var x, env => value (env _ x)
  | _, _, .arith op x y, env => (eval b x env).bind fun x => (eval b y env).bind fun y => b.arith _ op x y
  | _, _, .quotient op x y, env =>
    (eval b x env).bind fun x => (eval b y env).bind fun y => b.quotient _ op x y
  | _, _, .abs x, env => (eval b x env).bind fun x => b.abs _ x
  | _, _, .shift op x n, env => (eval b x env).bind fun x => (eval b n env).bind fun n => b.shift _ _ op x n
  | _, _, .cast u x, env => (eval b x env).bind fun (x : Num _) => value (u.num x.1)
  | _, _, .cmp op x y, env =>
    (eval b x env).bind fun (x : Num _) => (eval b y env).bind fun (y : Num _) =>
      value (op.holds x.1 y.1)
  | _, _, .and x y, env => (eval b x env).bind fun (x : Bool) => if x then eval b y env else value false
  | _, _, .select c x y, env => (eval b c env).bind fun (c : Bool) =>
      if c then eval b x env else eval b y env
  | _, _, .fill x, env => (eval b x env).bind fun x => value fun _ => x
  | _, _, .index (small := small) a i, env =>
    (eval b a env).bind fun a => (eval b i env).bind fun i =>
      (b.index _ _ small i).bind fun k => value (a k)
  | _, _, .bind x body, env => (eval b x env).bind fun x => eval b body (env.push x)

/-- Runs a statement with a loop budget. `none` means the budget ran out -/
def run {g : List (Ty p)} (b : Backend p) : Nat → Stmt g → Env g → Option (Outcome (Env g))
  | _, .skip, env => some (value env)
  | _, .assign x e, env => some ((eval b e env).bind fun v => value (env.set x v))
  | _, .store (small := small) x i e, env =>
    some <| (eval b e env).bind fun v => (eval b i env).bind fun i =>
      (b.index _ _ small i).bind fun k =>
        value (env.set x fun j => if j = k then v else env _ x j)
  | fuel, .seq s r, env =>
    match run b fuel s env with
    | some (value env) => run b fuel r env
    | stop => stop
  | fuel, .ite c s r, env =>
    match eval b c env with
    | value true => run b fuel s env
    | value false => run b fuel r env
    | trap why => some (trap why)
    | undefined => some undefined
  | 0, .loop .., _ => none
  | fuel + 1, .loop c s, env =>
    match eval b c env with
    | value false => some (value env)
    | value true =>
      match run b (fuel + 1) s env with
      | some (value env) => run b fuel (.loop c s) env
      | stop => stop
    | trap why => some (trap why)
    | undefined => some undefined
termination_by fuel s => (fuel, s)

/-- The one meaning of LIR integer operations -/
def canonical (p : Ptr) : Backend p where
  arith t op x y := value (arith t op x y)
  quotient t op x y := quotient t op x y
  abs w x := value (abs (signed w) x)
  shift t _ op x n := value (shift t op x n.1)
  index t n _ i := index t n i

inductive Target where
  | interp | rust | cuda | metal | cranelift | ptx
  deriving DecidableEq, Repr

/-- 128 bits of the value's own sign -/
def wide128 : IntTy → IntTy
  | signed _ => signed w128
  | unsigned _ => unsigned w128

/-- A PTX register: 32 or 64 bits, or a pair of 64-bit halves -/
def ptxReg : IntTy → IntTy
  | signed .w8 | signed .w16 => signed w32
  | unsigned .w8 | unsigned .w16 => unsigned w32
  | t => t

/-- MSL's Euclidean helpers divide everything an `int` holds as `long` -/
def metalReg (op : Quot) (t : IntTy) : IntTy :=
  match op, promote t with
  | .divEuclid, signed .w32 | .remEuclid, signed .w32 => signed w64
  | _, c => c

theorem wide128_embeds (t : IntTy) : t.Embeds (wide128 t) := by
  rcases t with w | w <;> cases w <;> simp only [wide128] <;> ranges

theorem ptxReg_embeds (t : IntTy) : t.Embeds (ptxReg t) := by
  rcases t with w | w <;> cases w <;> simp only [ptxReg] <;> ranges

theorem metalReg_embeds (op : Quot) (t : IntTy) : t.Embeds (metalReg op t) := by
  cases op <;> rcases t with w | w <;> cases w <;> simp only [metalReg, promote] <;> ranges

namespace Target

/-- The register each target computes a type in -/
def reg : Target → IntTy → IntTy
  | interp, t => wide128 t
  | rust, t | cranelift, t => t
  | cuda, t | metal, t => promote t
  | ptx, t => ptxReg t

theorem reg_embeds (k : Target) (t : IntTy) : t.Embeds (k.reg t) := by
  cases k <;> simp only [reg]
  · exact wide128_embeds t
  · exact ⟨Int.le_refl _, Int.le_refl _⟩
  · exact promote_embeds t
  · exact promote_embeds t
  · exact ⟨Int.le_refl _, Int.le_refl _⟩
  · exact ptxReg_embeds t

/-- The unsigned type a lowering reinterprets operands in: the C-family helpers use the LIR
width's and the others the register's -/
def bitsTy : Target → IntTy → IntTy
  | cuda, t | metal, t => unsigned t.width
  | k, t => unsigned (k.reg t).width

theorem bitsTy_wide (k : Target) (t : IntTy) :
    t.width.modulus ≤ (k.bitsTy t).width.modulus := by
  have := embeds_modulus (k.reg_embeds t)
  cases k <;> simp only [bitsTy, width] <;> first | exact this | exact Int.le_refl _

/-- The type a shift amount is cut to before it is masked -/
def amountTy : Target → IntTy → IntTy
  | cranelift, u => unsigned u.width
  | _, _ => unsigned w32

def quotient : Target → ∀ t, Quot → Num t → Num t → Outcome (Num t)
  | interp, t, op, x, y => lower .full rustMachine (wide128 t) t op x y
  | rust, t, op, x, y => lower .none rustMachine t t op x y
  | cuda, t, op, x, y => lower .full cMachine (promote t) t op x y
  | metal, t, op, x, y => lower .full cMachine (metalReg op t) t op x y
  | cranelift, t, op, x, y => lower (craneliftGuard op) craneliftMachine t t op x y
  | ptx, t, op, x, y => lower .full ptxMachine (ptxReg t) t op x y

def index (p : Ptr) : Target → ∀ t n, Num t → Outcome (Fin n)
  | interp => interpIndex p
  | rust => rustIndex p
  | cuda | metal => cIndex p
  | cranelift | ptx => nativeIndex

/-- A target's lowering of every integer operation -/
def lowering (p : Ptr) (k : Target) : Backend p where
  arith t op x y :=
    value (t.num ((k.reg t).wrap (op.exact ((k.bitsTy t).wrap x.1) ((k.bitsTy t).wrap y.1))))
  quotient := k.quotient
  abs w x :=
    value ((signed w).num (if x.1 < 0 then (k.reg (signed w)).wrap (-x.1) else x.1))
  shift t u op x n :=
    value (t.num ((k.reg t).wrap (op.exact (shiftOperand (k.bitsTy t) op x.1)
      (amount t ((k.amountTy u).wrap n.1)))))
  index t n _ i := k.index p t n i

theorem quotient_refines (k : Target) (t : IntTy) (op : Quot) (x y : Num t) :
    k.quotient t op x y = LirTrapParity.quotient t op x y := by
  cases k <;> simp only [quotient]
  · exact guarded_refines rust_exact (wide128_embeds t) op x y
  · exact rust_refines t op x y
  · exact guarded_refines c_exact (promote_embeds t) op x y
  · exact guarded_refines c_exact (metalReg_embeds op t) op x y
  · exact cranelift_refines t op x y
  · exact guarded_refines ptx_exact (ptxReg_embeds t) op x y

theorem index_refines (p : Ptr) (k : Target) (t : IntTy) (n : Nat) (small : n ≤ p.maxLen)
    (i : Num t) : k.index p t n i = LirTrapParity.index t n i := by
  cases k <;> simp only [index]
  · exact interp_index p small
  · exact rust_index p small
  · exact c_index p small
  · exact c_index p small
  · exact native_index p small
  · exact native_index p small

/-- Every target implements every integer operation as the contract states it -/
theorem lowering_canonical (p : Ptr) (k : Target) : k.lowering p = canonical p := by
  have reg := fun t => embeds_modulus (k.reg_embeds t)
  simp only [lowering, canonical, Backend.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext t op x y
    rw [arith_refines (k.bitsTy_wide t) (reg t)]
  · funext t op x y
    exact k.quotient_refines t op x y
  · funext w x
    rw [abs_refines (k.reg_embeds _)]
  · funext t u op x n
    rw [shift_refines _ (k.bitsTy_wide t) (reg t)]
  · funext t n small i
    exact k.index_refines p t n small i

end Target

/-- **Trap-or-value parity.** Any two targets give a verified program the same outcome: the
same final values or the same trap, for every loop budget -/
theorem programs_agree {g : List (Ty p)} (j k : Target) (fuel : Nat) (s : Stmt g) (env : Env g) :
    run (j.lowering p) fuel s env = run (k.lowering p) fuel s env := by
  rw [j.lowering_canonical, k.lowering_canonical]

theorem expressions_agree {g : List (Ty p)} {t : Ty p} (j k : Target) (e : Expr g t) (env : Env g) :
    eval (j.lowering p) e env = eval (k.lowering p) e env := by
  rw [j.lowering_canonical, k.lowering_canonical]

theorem bind_defined {o : Outcome α} {f : α → Outcome β} (h : o ≠ undefined)
    (hf : ∀ a, f a ≠ undefined) : o.bind f ≠ undefined := by
  cases o <;> simp_all [Outcome.bind]

theorem value_defined (a : α) : value a ≠ undefined := nofun

theorem quotient_defined (t : IntTy) (op : Quot) (x y : Num t) :
    quotient t op x y ≠ undefined := by
  unfold quotient
  repeat' split
  all_goals simp

theorem index_defined (t : IntTy) (n : Nat) (i : Num t) : index t n i ≠ undefined := by
  unfold index
  split <;> simp

theorem eval_defined {g : List (Ty p)} {t : Ty p} (e : Expr g t) (env : Env g) :
    eval (canonical p) e env ≠ undefined := by
  induction e <;> simp only [eval]
  case and _ _ ha hb => exact bind_defined (ha env) fun a => by split <;> simp [hb env]
  case select _ _ _ hc ha hb =>
    exact bind_defined (hc env) fun c => by split <;> first | exact ha env | exact hb env
  case bind _ _ ha hb => exact bind_defined (ha env) fun a => hb _
  case fill _ ha => exact bind_defined (ha env) fun _ => value_defined _
  case abs _ ha => exact bind_defined (ha env) fun _ => value_defined _
  case cast _ _ ha => exact bind_defined (ha env) fun _ => value_defined _
  case index _ _ ha hi =>
    exact bind_defined (ha env) fun _ => bind_defined (hi env) fun _ =>
      bind_defined (index_defined _ _ _) fun _ => value_defined _
  case quotient _ _ _ ha hb =>
    exact bind_defined (ha env) fun _ => bind_defined (hb env) fun _ => quotient_defined _ _ _ _
  case arith _ _ _ ha hb | shift _ _ _ ha hb | cmp _ _ _ ha hb =>
    exact bind_defined (ha env) fun _ => bind_defined (hb env) fun _ => value_defined _
  all_goals simp

/-- **No undefined behavior.** A verified program never reaches an operation its target
language leaves undefined -/
theorem programs_defined {g : List (Ty p)} (k : Target) (fuel : Nat) (s : Stmt g) (env : Env g) :
    run (k.lowering p) fuel s env ≠ some undefined := by
  rw [k.lowering_canonical]
  fun_induction run (canonical p) fuel s env <;> simp_all [eval_defined]
  case case2 => exact bind_defined (eval_defined _ _) fun _ => value_defined _
  case case3 =>
    exact bind_defined (eval_defined _ _) fun _ => bind_defined (eval_defined _ _) fun _ =>
      bind_defined (index_defined _ _ _) fun _ => value_defined _

/-- info: 'LirTrapParity.programs_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms programs_agree

/-- info: 'LirTrapParity.programs_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms programs_defined

/-! ## Boundary vectors -/

namespace Vectors

def types : List IntTy :=
  [.w8, .w16, .w32, .w64, .w128].map .signed ++ [.w8, .w16, .w32, .w64, .w128].map .unsigned

def IntTy.name : IntTy → String
  | .signed w => s!"i{w.bits}"
  | .unsigned w => s!"u{w.bits}"

def Cause.name : Cause → String
  | .bounds => "bounds" | .zero => "zero" | .overflow => "overflow"

def quoted (s : String) := "\"" ++ s ++ "\""
def number (v : Int) := quoted (toString v)
def object (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => quoted k ++ ": " ++ v) ++ "}"
def array (rows : List String) : String := "[\n    " ++ ",\n    ".intercalate rows ++ "\n  ]"

def outcome (show_ : α → Int) : Outcome α → String
  | .value v => object [("value", number (show_ v))]
  | .trap why => object [("trap", quoted (Cause.name why))]
  | .undefined => "null"

/-- The listed values that `t` holds, once each -/
def members (t : IntTy) (vs : List Int) : List (Num t) :=
  (vs.eraseDups).filterMap fun v => if h : t.Holds v then some ⟨v, h⟩ else none

def dividends (t : IntTy) := members t [t.lo, t.lo + 1, -7, -1, 0, 1, 7, t.hi]
def divisors (t : IntTy) := members t [t.lo, -3, -1, 0, 1, 3, t.hi]

def divisionRows : List String := types.flatMap fun t =>
  (dividends t).flatMap fun x => (divisors t).map fun y =>
    let on op := outcome (·.1) (quotient t op x y)
    object [("type", quoted (IntTy.name t)), ("x", number x.1), ("y", number y.1),
      ("div", on .div), ("rem", on .rem), ("div_euclid", on .divEuclid),
      ("rem_euclid", on .remEuclid)]

def arithRows : List String := types.flatMap fun t =>
  (dividends t).flatMap fun x => (divisors t).map fun y =>
    let on op := number (arith t op x y).1
    object [("type", quoted (IntTy.name t)), ("x", number x.1), ("y", number y.1),
      ("add", on .add), ("sub", on .sub), ("mul", on .mul)]

def unaryRows : List String := types.flatMap fun t => (dividends t).map fun x =>
  object [("type", quoted (IntTy.name t)), ("x", number x.1),
    ("neg", number (arith t .sub (t.num 0) x).1), ("abs", number (abs t x).1)]

def shiftRows : List String := types.flatMap fun t =>
  (members t [t.lo, -1, 1, t.hi]).flatMap fun x =>
    let w : Int := t.width.bits
    [0, 1, w - 1, w, w + 1, -1].map fun n =>
      object [("type", quoted (IntTy.name t)), ("x", number x.1), ("amount", number n),
        ("shl", number (shift t .left x n).1), ("shr", number (shift t .right x n).1)]

def indexRows : List String := types.flatMap fun t => [0, 1, 3].flatMap fun (n : Nat) =>
  (members t [t.lo, -1, 0, n - 1, n, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 64, 2 ^ 64 + 1, t.hi]).map fun i =>
    object [("type", quoted (IntTy.name t)), ("len", toString n), ("index", number i.1),
      ("slot", outcome (fun (j : Fin n) => (j.1 : Int)) (index t n i))]

def all : String := "{\n" ++ ",\n".intercalate [
  "  \"division\": " ++ array divisionRows,
  "  \"arithmetic\": " ++ array arithRows,
  "  \"unary\": " ++ array unaryRows,
  "  \"shift\": " ++ array shiftRows,
  "  \"index\": " ++ array indexRows] ++ "\n}"

end Vectors

end LirTrapParity

def main : IO Unit := IO.println LirTrapParity.Vectors.all
