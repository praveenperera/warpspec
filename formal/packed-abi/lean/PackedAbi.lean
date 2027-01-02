import Init

/-!
The packed `build` result and failure codes of `crates/abi/src/packed.rs`

Each definition follows the Rust function of the same name, operator for operator, on machine
words. The theorems cover every input. Running the file prints the boundary vectors.
-/

namespace PackedAbi

def OUTCOME_MASK : UInt32 := 3
def COUNT_SHIFT : UInt32 := 2
def BUILT : UInt32 := 0
def CONSTRAINED : UInt32 := 1
def DISABLED : UInt32 := 2
def OVERFLOW : UInt32 := 3
def MULT_MAX : UInt32 := 0x3fffffff

def NO_SITE : UInt64 := 0xffffffffffffffff
def TRUNCATED_SITE := NO_SITE - 1
def FORK_SITE := NO_SITE - 2
def INCOMPLETE_SITE := NO_SITE - 3
def COMPOSED_SITE := NO_SITE - 4
def GENERATED_SITE := NO_SITE - 5

inductive Outcome where
  | built | constrained | disabled | overflow
  /-- A positive count with no successor or check -/
  | intermediate
  deriving DecidableEq, Repr

def Outcome.all : List Outcome := [.built, .constrained, .disabled, .overflow, .intermediate]

def Outcome.toBits : Outcome → UInt32
  | .built => BUILT
  | .constrained => CONSTRAINED
  | .disabled => DISABLED
  | .overflow => OVERFLOW
  | .intermediate => (1 <<< COUNT_SHIFT) ||| DISABLED

def Outcome.fromBits (bits : UInt32) : Outcome :=
  let low := bits &&& OUTCOME_MASK
  if low = BUILT then .built
  else if low = CONSTRAINED then .constrained
  else if low = DISABLED then (if bits = DISABLED then .disabled else .intermediate)
  else .overflow

structure Decoded where
  outcome : Outcome
  copies : UInt32
  forkOverflow : Bool
  deriving DecidableEq, Repr

def Decoded.stopsSearch (d : Decoded) : Bool := d.outcome = .overflow || d.forkOverflow

def Decoded.overflowSite (d : Decoded) (firstWord : UInt64) : UInt64 :=
  if d.outcome = .overflow then firstWord else FORK_SITE

def packBuild (out : Outcome) (count : UInt32) : UInt32 :=
  let unfit := count = 0 ∨ MULT_MAX < count
  match out with
  | .disabled => DISABLED
  | .intermediate => if unfit then BUILT
      else (count <<< COUNT_SHIFT) ||| (out.toBits &&& OUTCOME_MASK)
  | _ => ((if unfit then 0 else count) <<< COUNT_SHIFT) ||| (out.toBits &&& OUTCOME_MASK)

def decodeBuild (raw : UInt32) : Decoded :=
  let out := Outcome.fromBits raw
  let count := raw >>> COUNT_SHIFT
  let fork := out ≠ .disabled ∧ count = 0
  ⟨out, if out = .disabled then 0 else if fork then 1 else count, fork⟩

/-- A count the field holds: neither empty nor past `MULT_MAX` -/
def Fits (count : UInt32) : Prop := 0 < count.toNat ∧ count.toNat ≤ MULT_MAX.toNat

instance (count : UInt32) : Decidable (Fits count) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Words as numbers -/

theorem low_two (x : UInt32) : (x &&& 3).toNat = x.toNat % 4 := by
  rw [UInt32.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

theorem shift_two (x : UInt32) : (x >>> 2).toNat = x.toNat / 4 := by
  rw [UInt32.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow x.toNat 2

/-- The count and the tag occupy separate bits, so `|` adds them -/
theorem join {count tag : UInt32} (hc : count.toNat ≤ MULT_MAX.toNat) (ht : tag.toNat < 4) :
    ((count <<< 2) ||| tag).toNat = 4 * count.toNat + tag.toNat := by
  have hc : count.toNat ≤ 1073741823 := hc
  have shift : (count <<< 2).toNat = 2 ^ 2 * count.toNat := by
    rw [UInt32.toNat_shiftLeft]
    change count.toNat <<< 2 % 2 ^ 32 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [UInt32.toNat_or, shift, ← Nat.two_pow_add_eq_or_of_lt (by simpa using ht)]

theorem unfit_iff (count : UInt32) : (count = 0 ∨ MULT_MAX < count) ↔ ¬ Fits count := by
  rw [Fits, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj, show (0 : UInt32).toNat = 0 from rfl]
  omega

theorem decode_join {count : UInt32} (fits : Fits count) (out : Outcome)
    (enabled : out ≠ .disabled) :
    decodeBuild ((count <<< 2) ||| (out.toBits &&& 3)) = ⟨out, count, false⟩ := by
  have tag : (out.toBits &&& 3).toNat < 4 := by rw [low_two]; exact Nat.mod_lt _ (by decide)
  obtain ⟨lo, hi⟩ := fits
  have raw := join hi tag
  generalize hr : (count <<< 2) ||| (out.toBits &&& 3) = r at raw
  have low : r &&& 3 = out.toBits &&& 3 := by
    rw [← UInt32.toNat_inj, low_two, raw]; omega
  have field : r >>> 2 = count := by rw [← UInt32.toNat_inj, shift_two, raw]; omega
  have nonzero : count ≠ 0 := by
    rw [ne_eq, ← UInt32.toNat_inj]; exact Nat.ne_of_gt lo
  have big : r ≠ DISABLED := by
    rw [ne_eq, ← UInt32.toNat_inj, raw, show DISABLED.toNat = 2 from rfl]; omega
  have back : Outcome.fromBits r = out := by
    simp only [Outcome.fromBits, OUTCOME_MASK, low]
    cases out <;> first | contradiction | (simp [big]; decide) | decide
  simp [decodeBuild, back, COUNT_SHIFT, field, enabled, nonzero]

/-! ## Packing -/

/-- An enabled build keeps its outcome and its exact count, up to `MULT_MAX` -/
theorem pack_in_range {out : Outcome} {count : UInt32} (enabled : out ≠ .disabled)
    (fits : Fits count) : decodeBuild (packBuild out count) = ⟨out, count, false⟩ := by
  have no := mt (unfit_iff count).1 (not_not_intro fits)
  have h := decode_join fits out enabled
  cases out <;> simp only [packBuild, ite_eq_right no] <;> first | contradiction | exact h

/-- A zero or oversized count is the fork sentinel, which counts one copy and leaves the outcome
readable. An intermediate build has no such encoding and stops as a plain fork -/
theorem pack_fork {out : Outcome} {count : UInt32} (enabled : out ≠ .disabled)
    (unfit : ¬ Fits count) :
    decodeBuild (packBuild out count) =
      ⟨if out = .intermediate then .built else out, 1, true⟩ := by
  have yes := (unfit_iff count).2 unfit
  cases out <;> simp only [packBuild, ite_eq_left yes] <;> first | contradiction | decide

/-- A disabled slot ignores its count -/
theorem pack_disabled (count : UInt32) :
    packBuild .disabled count = 2 ∧ decodeBuild (packBuild .disabled count) = ⟨.disabled, 0, false⟩ :=
  ⟨rfl, show decodeBuild DISABLED = _ by decide⟩

/-- The search stops on an explicit fault or a fork, and never because of anything else -/
theorem stops_iff (out : Outcome) (count : UInt32) :
    (decodeBuild (packBuild out count)).stopsSearch = true ↔
      out = .overflow ∨ (out ≠ .disabled ∧ ¬ Fits count) := by
  by_cases en : out = .disabled
  · subst en; rw [(pack_disabled count).2]; simp [Decoded.stopsSearch]
  · by_cases fits : Fits count
    · rw [pack_in_range en fits]; simp [Decoded.stopsSearch, fits]
    · rw [pack_fork en fits]; simp [Decoded.stopsSearch, fits, en]

/-- An explicit fault outranks a fork in the same result: word zero names the site even where the
count is the sentinel -/
theorem fault_precedes_fork (count : UInt32) (firstWord : UInt64) :
    (decodeBuild (packBuild .overflow count)).overflowSite firstWord = firstWord := by
  by_cases fits : Fits count
  · rw [pack_in_range (by decide) fits]; rfl
  · rw [pack_fork (by decide) fits]; rfl

/-- Every other stop reports the fork site, whatever word zero holds -/
theorem fork_site {out : Outcome} (count : UInt32) (firstWord : UInt64) (h : out ≠ .overflow)
    (stops : (decodeBuild (packBuild out count)).stopsSearch = true) :
    (decodeBuild (packBuild out count)).overflowSite firstWord = FORK_SITE := by
  have ⟨en, unfit⟩ := ((stops_iff out count).1 stops).resolve_left h
  rw [pack_fork en unfit]
  cases out <;> first | contradiction | rfl

/-- The decoder's rule on any word, written by a generator or not: zero count bits mean a fork
except in the one word that means disabled -/
theorem zero_count (raw : UInt32) :
    (decodeBuild raw).forkOverflow = true ↔ raw.toNat < 4 ∧ raw ≠ DISABLED := by
  have field : raw >>> 2 = 0 ↔ raw.toNat < 4 := by
    rw [← UInt32.toNat_inj, shift_two]
    simp only [UInt32.toNat_zero]
    omega
  have disabled : Outcome.fromBits raw = .disabled ↔ raw = DISABLED := by
    constructor
    · intro h
      simp only [Outcome.fromBits] at h
      repeat' split at h
      all_goals first | assumption | contradiction
    · rintro rfl; decide
  simp only [decodeBuild, COUNT_SHIFT, decide_eq_true_eq, ne_eq, disabled, field]
  exact And.comm

/-- An enabled build always counts a copy, and a disabled one counts none -/
theorem copies_zero (raw : UInt32) :
    (decodeBuild raw).copies = 0 ↔ (decodeBuild raw).outcome = .disabled := by
  simp only [decodeBuild]
  by_cases d : Outcome.fromBits raw = .disabled
  · simp [d]
  · by_cases z : raw >>> COUNT_SHIFT = 0
    · simp [d, z]
    · simp [d, z]

/-! ## Counting copies -/

def saturatingAdd (acc copies : UInt32) : UInt32 :=
  UInt32.ofNat (min (acc.toNat + copies.toNat) 0xffffffff)

def multiplyCopies (copies choices : UInt32) : UInt32 :=
  let product := copies.toUInt64 * choices.toUInt64
  if MULT_MAX.toUInt64 < product then MULT_MAX + 1 else product.toUInt32

theorem saturating_add_exact (a b : UInt32) :
    (saturatingAdd a b).toNat = min (a.toNat + b.toNat) 0xffffffff := by
  rw [saturatingAdd, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- A total that counted something never wraps to the zero that means deadlock -/
theorem total_zero (counts : List UInt32) :
    counts.foldl saturatingAdd 0 = 0 ↔ ∀ c ∈ counts, c = 0 := by
  have step : ∀ (cs : List UInt32) acc, cs.foldl saturatingAdd acc = 0 ↔
      acc = 0 ∧ ∀ c ∈ cs, c = 0 := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro acc
      have add : saturatingAdd acc c = 0 ↔ acc = 0 ∧ c = 0 := by
        simp only [← UInt32.toNat_inj, saturating_add_exact, UInt32.toNat_zero]
        omega
      simp [List.foldl_cons, ih, add, and_assoc]
  simpa using step counts 0

/-- The product is exact up to `MULT_MAX`, and one value stands for every larger one. The 64-bit
intermediate never wraps -/
theorem multiply_copies (a b : UInt32) :
    (multiplyCopies a b).toNat = min (a.toNat * b.toNat) (MULT_MAX.toNat + 1) := by
  have ha : a.toNat ≤ 4294967295 := Nat.le_of_lt_succ a.toNat_lt
  have hb : b.toNat ≤ 4294967295 := Nat.le_of_lt_succ b.toNat_lt
  have wide : a.toNat * b.toNat ≤ 4294967295 * 4294967295 := Nat.mul_le_mul ha hb
  have product : (a.toUInt64 * b.toUInt64).toNat = a.toNat * b.toNat := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt wide (by decide))
  have max : MULT_MAX.toUInt64.toNat = 1073741823 := rfl
  have cap : (MULT_MAX + 1).toNat = 1073741824 := rfl
  simp only [multiplyCopies, UInt64.lt_iff_toNat_lt, product, max]
  rw [show MULT_MAX.toNat = 1073741823 from rfl]
  split
  · rw [cap]; omega
  · rw [UInt64.toNat_toUInt32, product, Nat.mod_eq_of_lt (by omega)]; omega

/-- Packing a product of choices stops exactly where the true product does not fit, an empty
product included -/
theorem pack_product {out : Outcome} (a b : UInt32) (enabled : out ≠ .disabled) :
    (decodeBuild (packBuild out (multiplyCopies a b))).forkOverflow = true ↔
      a.toNat * b.toNat = 0 ∨ MULT_MAX.toNat < a.toNat * b.toNat := by
  have fits : Fits (multiplyCopies a b) ↔
      0 < a.toNat * b.toNat ∧ a.toNat * b.toNat ≤ MULT_MAX.toNat := by
    rw [Fits, multiply_copies, show MULT_MAX.toNat = 1073741823 from rfl]
    omega
  by_cases h : Fits (multiplyCopies a b)
  · rw [pack_in_range enabled h]
    have := fits.1 h
    simp only [Bool.false_eq_true, false_iff]
    omega
  · rw [pack_fork enabled h]
    have := mt fits.2 h
    simp only [true_iff]
    omega

/-! ## Invariant and pruned failure codes -/

def INV_EVAL_ERROR : UInt32 := (1 : UInt32) <<< (30 : UInt32)
def INV_OVERFLOW : UInt32 := (1 : UInt32) <<< (29 : UInt32)
def PRUNED_PROPERTY : UInt32 := (1 : UInt32) <<< (28 : UInt32)
def PRUNED_TRUNCATED : UInt32 := (1 : UInt32) <<< (27 : UInt32)
def INV_TRAP_SHIFT : UInt32 := 23
def INV_TRAP_MASK : UInt32 := (0xf : UInt32) <<< INV_TRAP_SHIFT
def INV_CODE_MASK : UInt32 := ~~~(INV_EVAL_ERROR ||| INV_OVERFLOW ||| INV_TRAP_MASK)
def INDEX_MASK : UInt32 := ((1 : UInt32) <<< INV_TRAP_SHIFT) - 1
def CODE_RESERVED : UInt32 := (1 : UInt32) <<< (31 : UInt32)

/-- The flags, the trap field, the property index and the reserved bit never share a bit. `INV_CODE_MASK` drops every error flag and keeps the other bits -/
theorem code_fields_apart :
    [INV_EVAL_ERROR, INV_OVERFLOW, PRUNED_PROPERTY, PRUNED_TRUNCATED, INV_TRAP_MASK, INDEX_MASK,
      CODE_RESERVED].Pairwise (fun a b => a &&& b = 0) ∧
    INV_CODE_MASK &&& (INV_EVAL_ERROR ||| INV_OVERFLOW ||| INV_TRAP_MASK) = 0 ∧
    INV_CODE_MASK ||| (INV_EVAL_ERROR ||| INV_OVERFLOW ||| INV_TRAP_MASK) = 0xffffffff := by
  decide

/-- `TrapReason`, in wire-code order from 1 -/
inductive Trap where
  | unsupported | setOrder | setCharge | mixedKinds | outsideUniverse | capacity | intervalRoom
  | recursionDepth | unsupportedBuiltin
  deriving DecidableEq, Repr

def Trap.all : List Trap := [.unsupported, .setOrder, .setCharge, .mixedKinds, .outsideUniverse,
  .capacity, .intervalRoom, .recursionDepth, .unsupportedBuiltin]

def Trap.code : Trap → UInt32
  | .unsupported => 1 | .setOrder => 2 | .setCharge => 3 | .mixedKinds => 4
  | .outsideUniverse => 5 | .capacity => 6 | .intervalRoom => 7 | .recursionDepth => 8
  | .unsupportedBuiltin => 9

/-- `FaultCause` -/
inductive Cause where
  | encodingLimit | trap (reason : Trap) | evalError | assertFalse | moduleError | undefinedIdent
  | unknownError
  deriving DecidableEq, Repr

def Cause.all : List Cause := [.encodingLimit, .evalError, .assertFalse, .moduleError,
  .undefinedIdent, .unknownError] ++ Trap.all.map .trap

theorem Cause.mem_all (c : Cause) : c ∈ all := by
  cases c with
  | trap r => cases r <;> decide
  | _ => decide

/-- The bits `FaultCause::check_code` adds to a pruned property's code -/
def Cause.propertyBits : Cause → UInt32
  | .encodingLimit => INV_OVERFLOW
  | .trap r => INV_OVERFLOW ||| (r.code <<< INV_TRAP_SHIFT)
  | .evalError => INV_EVAL_ERROR
  | .assertFalse => INV_EVAL_ERROR ||| INV_OVERFLOW
  | .moduleError => INV_EVAL_ERROR ||| ((13 : UInt32) <<< INV_TRAP_SHIFT)
  | .undefinedIdent => INV_EVAL_ERROR ||| ((14 : UInt32) <<< INV_TRAP_SHIFT)
  | .unknownError => INV_EVAL_ERROR ||| ((15 : UInt32) <<< INV_TRAP_SHIFT)

/-- An invariant keeps one generic evaluation error -/
def Cause.invariantBits : Cause → UInt32
  | .encodingLimit => INV_OVERFLOW
  | .trap r => INV_OVERFLOW ||| (r.code <<< INV_TRAP_SHIFT)
  | _ => INV_EVAL_ERROR

inductive Kind where
  | violated | evalError | overflow
  deriving DecidableEq, Repr

def Cause.kind : Option Cause → Kind
  | none => .violated
  | some .encodingLimit | some (.trap _) => .overflow
  | some _ => .evalError

def Cause.trapOf : Option Cause → Option Trap
  | some (.trap r) => some r
  | _ => none

inductive Code where
  | truncated
  | property (index : UInt32) (error : Option Cause)
  | invariant (index : UInt32) (kind : Kind) (trap : Option Trap)
  deriving DecidableEq, Repr

def flagBits (code : UInt32) : UInt32 := code &&& (INV_EVAL_ERROR ||| INV_OVERFLOW ||| INV_TRAP_MASK)

/-- `decode_inv` with the canonical masks -/
def decodeInv (code : UInt32) : Option Code :=
  if code = 0 ∨ code &&& (PRUNED_PROPERTY ||| PRUNED_TRUNCATED ||| CODE_RESERVED) ≠ 0 then none
  else
    let index := code &&& INV_CODE_MASK
    if index = 0 then none
    else if flagBits code = 0 then some (.invariant (index - 1) .violated none)
    else if flagBits code = INV_EVAL_ERROR then some (.invariant (index - 1) .evalError none)
    else if flagBits code = INV_OVERFLOW ∨ flagBits code = INV_EVAL_ERROR ||| INV_OVERFLOW then
      some (.invariant (index - 1) .overflow none)
    else (Trap.all.find? fun r => flagBits code = (Cause.trap r).invariantBits).map fun r =>
      .invariant (index - 1) .overflow (some r)

/-- `decode_pruned` with the canonical masks -/
def decodePruned (code : UInt32) : Option Code :=
  if code = 0 then none
  else if code = PRUNED_TRUNCATED then some .truncated
  else if code &&& PRUNED_PROPERTY ≠ 0 then
    let index := code &&& ~~~(INV_EVAL_ERROR ||| INV_OVERFLOW ||| PRUNED_PROPERTY
      ||| PRUNED_TRUNCATED ||| INV_TRAP_MASK)
    if code &&& (PRUNED_TRUNCATED ||| CODE_RESERVED) ≠ 0 ∨ index = 0 ∨ INDEX_MASK < index then none
    else if flagBits code = 0 then some (.property (index - 1) none)
    else (Cause.all.find? fun c => flagBits code = c.propertyBits).map fun c =>
      .property (index - 1) (some c)
  else decodeInv code

/-- A one-based index that fits below the detail bits -/
def Valid (index : UInt32) : Prop := index ≠ 0 ∧ index.toNat < 2 ^ 23

/-- Bits of a valid index never meet a mask of higher bits -/
theorem index_apart {index : UInt32} (h : index.toNat < 2 ^ 23) (bits mask : UInt32)
    (low : ∀ i : Fin 32, i.val < 23 → (bits &&& mask).toBitVec.getLsbD i = false)
    (keeps : ∀ i : Fin 32, i.val < 23 → mask.toBitVec.getLsbD i = false) :
    (index ||| bits) &&& mask = bits &&& mask := by
  apply UInt32.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have l := low ⟨i, hi⟩
  have k := keeps ⟨i, hi⟩
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at *
  by_cases small : i < 23
  · simp [k small]
  · have : index.toBitVec.getLsbD i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small))
    simp [this]

/-- A mask that keeps the index bits and drops the flags gives the index back -/
theorem index_back {index : UInt32} (h : index.toNat < 2 ^ 23) (bits mask : UInt32)
    (keeps : ∀ i : Fin 32, i.val < 23 → mask.toBitVec.getLsbD i = true)
    (drops : bits &&& mask = 0) : (index ||| bits) &&& mask = index := by
  apply UInt32.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k := keeps ⟨i, hi⟩
  have d := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) drops
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
    UInt32.toBitVec_ofNat, BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false] at *
  by_cases small : i < 23
  · have := k small
    simp only [this, Bool.and_true] at d ⊢
    simp [d]
  · have : index.toBitVec.getLsbD i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small))
    simp [this, d]

theorem index_nonzero {index : UInt32} (h : Valid index) (bits : UInt32) : index ||| bits ≠ 0 := by
  intro z
  exact h.1 (UInt32.or_eq_zero_iff.1 z).1

def invariantBits : Option Cause → UInt32
  | none => 0
  | some c => c.invariantBits

def propertyBits : Option Cause → UInt32
  | none => 0
  | some c => c.propertyBits

def causes : List (Option Cause) := none :: Cause.all.map some

theorem mem_causes (c : Option Cause) : c ∈ causes := by
  cases c with
  | none => exact List.mem_cons_self
  | some c => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (Cause.mem_all c))

/-- An invariant's code gives back its index, how it failed and the trap, for every index the
format holds and every cause -/
theorem invariant_roundtrip {index : UInt32} (h : Valid index) (cause : Option Cause) :
    decodePruned (index ||| invariantBits cause) =
        some (.invariant (index - 1) (Cause.kind cause) (Cause.trapOf cause)) ∧
      decodeInv (index ||| invariantBits cause) =
        some (.invariant (index - 1) (Cause.kind cause) (Cause.trapOf cause)) := by
  have nz := index_nonzero h (invariantBits cause)
  have facts : ∀ c ∈ causes,
      invariantBits c &&& (PRUNED_PROPERTY ||| PRUNED_TRUNCATED ||| CODE_RESERVED) = 0 ∧
      invariantBits c &&& PRUNED_PROPERTY = 0 ∧ invariantBits c &&& PRUNED_TRUNCATED = 0 ∧
      invariantBits c &&& INV_CODE_MASK = 0 ∧ flagBits (invariantBits c) = invariantBits c ∧
      (if invariantBits c = 0 then some (Kind.violated, (none : Option Trap))
       else if invariantBits c = INV_EVAL_ERROR then some (.evalError, none)
       else if invariantBits c = INV_OVERFLOW ∨ invariantBits c = INV_EVAL_ERROR ||| INV_OVERFLOW
         then some (.overflow, none)
       else (Trap.all.find? fun r => invariantBits c = (Cause.trap r).invariantBits).map fun r =>
         (.overflow, some r)) = some (Cause.kind c, Cause.trapOf c) := by decide
  obtain ⟨both, prop, trunc, code, flags, kind⟩ := facts cause (mem_causes cause)
  generalize invariantBits cause = bits at *
  have pick := index_apart h.2 bits
  have both' : (index ||| bits) &&& (PRUNED_PROPERTY ||| PRUNED_TRUNCATED ||| CODE_RESERVED) = 0 := by
    rw [pick _ (by simp [both]) (by decide), both]
  have prop' : (index ||| bits) &&& PRUNED_PROPERTY = 0 := by
    rw [pick _ (by simp [prop]) (by decide), prop]
  have trunc' : index ||| bits ≠ PRUNED_TRUNCATED := by
    intro e
    have := pick PRUNED_TRUNCATED (by simp [trunc]) (by decide)
    rw [trunc, e] at this
    exact absurd this (by decide)
  have index' : (index ||| bits) &&& INV_CODE_MASK = index := index_back h.2 _ _ (by decide) code
  have flags' : flagBits (index ||| bits) = bits := by
    rw [flagBits] at flags ⊢
    rw [index_apart h.2 _ _ ?_ (by decide), flags]
    intro i small
    have : (bits &&& (INV_EVAL_ERROR ||| INV_OVERFLOW ||| INV_TRAP_MASK)).toBitVec.getLsbD i =
      (bits.toBitVec.getLsbD i && (INV_EVAL_ERROR ||| INV_OVERFLOW ||| INV_TRAP_MASK).toBitVec.getLsbD i) := by
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
    rw [this, (by decide : ∀ i : Fin 32, i.val < 23 →
      (INV_EVAL_ERROR ||| INV_OVERFLOW ||| INV_TRAP_MASK).toBitVec.getLsbD i = false) i small,
      Bool.and_false]
  have inv : decodeInv (index ||| bits) =
      some (.invariant (index - 1) (Cause.kind cause) (Cause.trapOf cause)) := by
    simp only [decodeInv, nz, both', index', h.1, flags', false_or, ne_eq, not_true_eq_false,
      ite_false]
    have lifted := congrArg (Option.map fun p : Kind × Option Trap =>
      Code.invariant (index - 1) p.1 p.2) kind
    simpa [apply_ite (Option.map _), Option.map_map, Function.comp_def] using lifted
  exact ⟨by simp only [decodePruned, nz, trunc', prop', ite_false, ne_eq, not_true_eq_false, inv],
    inv⟩

/-- A pruned property's code also gives back the exact cause -/
theorem property_roundtrip {index : UInt32} (h : Valid index) (cause : Option Cause) :
    decodePruned (index ||| (PRUNED_PROPERTY ||| propertyBits cause)) =
      some (.property (index - 1) cause) := by
  have nz := index_nonzero h (PRUNED_PROPERTY ||| propertyBits cause)
  have facts : ∀ c ∈ causes, let bits := PRUNED_PROPERTY ||| propertyBits c
      bits &&& PRUNED_PROPERTY ≠ 0 ∧ bits &&& PRUNED_TRUNCATED = 0 ∧
      bits &&& (PRUNED_TRUNCATED ||| CODE_RESERVED) = 0 ∧
      bits &&& ~~~(INV_EVAL_ERROR ||| INV_OVERFLOW ||| PRUNED_PROPERTY ||| PRUNED_TRUNCATED
        ||| INV_TRAP_MASK) = 0 ∧ flagBits bits = propertyBits c ∧
      (if propertyBits c = 0 then some none
       else (Cause.all.find? fun d => propertyBits c = d.propertyBits).map some) = some c := by
    decide
  obtain ⟨prop, trunc, none, code, flags, kind⟩ := facts cause (mem_causes cause)
  generalize propertyBits cause = detail at *
  generalize PRUNED_PROPERTY ||| detail = bits at *
  have clear : ∀ mask : UInt32, (∀ i : Fin 32, i.val < 23 → mask.toBitVec.getLsbD i = false) →
      (index ||| bits) &&& mask = bits &&& mask := fun mask low =>
    index_apart h.2 bits mask (fun i small => by
      rw [UInt32.toBitVec_and, BitVec.getLsbD_and, low i small, Bool.and_false]) low
  have prop' := clear PRUNED_PROPERTY (by decide)
  have trunc' := clear PRUNED_TRUNCATED (by decide)
  have none' := clear (PRUNED_TRUNCATED ||| CODE_RESERVED) (by decide)
  have whole : index ||| bits ≠ PRUNED_TRUNCATED := by
    intro e
    rw [e, trunc] at trunc'
    exact absurd trunc' (by decide)
  have index' := index_back h.2 bits _ (by decide) code
  have small : ¬ INDEX_MASK < index := by
    rw [UInt32.lt_iff_toNat_lt, show INDEX_MASK.toNat = 2 ^ 23 - 1 from by decide]
    exact Nat.not_lt.2 (Nat.le_sub_one_of_lt h.2)
  have flags' : flagBits (index ||| bits) = detail := (clear _ (by decide)).trans flags
  simp only [decodePruned, nz, whole, prop', prop, none', none, index', h.1, small, flags',
    ite_false, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, or_false]
  have lifted := congrArg (Option.map fun c : Option Cause => Code.property (index - 1) c) kind
  simpa [apply_ite (Option.map _), Option.map_map, Function.comp_def] using lifted

/-- Zero means no failure, and the whole truncated code is not an invariant -/
theorem empty_codes : decodePruned 0 = none ∧ decodeInv 0 = none ∧
    decodePruned PRUNED_TRUNCATED = some .truncated ∧ decodeInv PRUNED_TRUNCATED = none := by decide +kernel

def sentinels : List UInt64 :=
  [NO_SITE, TRUNCATED_SITE, FORK_SITE, INCOMPLETE_SITE, COMPOSED_SITE, GENERATED_SITE]

/-- The site sentinels are distinct and lie past every 32-bit table entry -/
theorem sentinels_apart : sentinels.Nodup ∧ GENERATED_SITE.toNat > 2 ^ 32 - 1 := by
  decide

/-! ## Boundary vectors -/

def Outcome.name : Outcome → String
  | .built => "built" | .constrained => "constrained" | .disabled => "disabled"
  | .overflow => "overflow" | .intermediate => "intermediate"

def Trap.name : Trap → String
  | .unsupported => "unsupported" | .setOrder => "set_order" | .setCharge => "set_charge"
  | .mixedKinds => "mixed_kinds" | .outsideUniverse => "outside_universe"
  | .capacity => "capacity" | .intervalRoom => "interval_room"
  | .recursionDepth => "recursion_depth" | .unsupportedBuiltin => "unsupported_builtin"

def Cause.name : Cause → String
  | .encodingLimit => "encoding_limit" | .trap r => "trap:" ++ r.name
  | .evalError => "eval_error" | .assertFalse => "assert_false" | .moduleError => "module_error"
  | .undefinedIdent => "undefined_ident" | .unknownError => "unknown_error"

def Kind.name : Kind → String
  | .violated => "violated" | .evalError => "eval_error" | .overflow => "overflow"

def counts : List UInt32 :=
  [0, 1, 2, 3, MULT_MAX - 1, MULT_MAX, MULT_MAX + 1, 0x7fffffff, 0x80000000, 0xffffffff]

def quoted (s : String) := "\"" ++ s ++ "\""
def orNull : Option String → String
  | none => "null"
  | some s => quoted s
def object (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => quoted k ++ ": " ++ v) ++ "}"
def array (rows : List String) : String := "[\n    " ++ ",\n    ".intercalate rows ++ "\n  ]"

def decodedFields (d : Decoded) : List (String × String) :=
  [("decoded", quoted d.outcome.name), ("copies", toString d.copies),
    ("fork_overflow", toString d.forkOverflow), ("stops", toString d.stopsSearch),
    ("site_if_word0_is_7", if d.stopsSearch then quoted (toString (d.overflowSite 7)) else "null")]

def packRows : List String := Outcome.all.flatMap fun out => counts.map fun count =>
  let raw := packBuild out count
  object ([("outcome", quoted out.name), ("count", toString count), ("raw", toString raw)] ++
    decodedFields (decodeBuild raw))

def rawRows : List String :=
  [0, 1, 2, 3, 4, 5, 6, 7, 0xfffffffc, 0xfffffffd, 0xfffffffe, 0xffffffff].map fun raw =>
    object (("raw", toString raw) :: decodedFields (decodeBuild raw))

def productRows : List String :=
  ([(0, 0), (1, 0), (MULT_MAX + 1, 0), (1024, 1024), (1048576, 1023), (1048576, 1024),
    (MULT_MAX, 1), (MULT_MAX + 1, 1), (3, 357913941), (65536, 65536),
    (0xffffffff, 0xffffffff)] : List (UInt32 × UInt32)).map fun (a, b) =>
    object [("copies", toString a), ("choices", toString b),
      ("product", toString (multiplyCopies a b))]

def sumRows : List String :=
  ([(0, 0), (0xfffffffe, 1), (0xffffffff, 0), (0xffffffff, 1), (0x80000000, 0x80000000),
    (0xffffffff, 0xffffffff)] : List (UInt32 × UInt32)).map fun (a, b) =>
    object [("acc", toString a), ("copies", toString b), ("sum", toString (saturatingAdd a b))]

def indexes : List UInt32 := [1, 2, 0x7ffffe, 0x7fffff]

def invariantRows : List String := indexes.flatMap fun index => causes.map fun cause =>
  object [("index", toString (index - 1)), ("cause", orNull (cause.map Cause.name)),
    ("code", toString (index ||| invariantBits cause)),
    ("kind", quoted (Cause.kind cause).name),
    ("trap", orNull ((Cause.trapOf cause).map Trap.name))]

def propertyRows : List String := indexes.flatMap fun index => causes.map fun cause =>
  object [("index", toString (index - 1)), ("cause", orNull (cause.map Cause.name)),
    ("code", toString (index ||| (PRUNED_PROPERTY ||| propertyBits cause)))]

/-- Codes that no failure encodes to -/
def refused : List UInt32 := [0, INV_EVAL_ERROR, INV_OVERFLOW, PRUNED_PROPERTY,
  PRUNED_PROPERTY ||| PRUNED_TRUNCATED ||| 1, PRUNED_TRUNCATED ||| 1,
  1 ||| INV_OVERFLOW ||| ((10 : UInt32) <<< (23 : UInt32)), 1 ||| ((1 : UInt32) <<< (23 : UInt32)), 1 ||| INV_EVAL_ERROR ||| ((1 : UInt32) <<< (23 : UInt32)),
  1 ||| PRUNED_PROPERTY ||| INV_EVAL_ERROR ||| INV_OVERFLOW ||| ((13 : UInt32) <<< (23 : UInt32)),
  1 ||| PRUNED_PROPERTY ||| CODE_RESERVED, 1 ||| CODE_RESERVED]

theorem refused_codes : refused.map decodePruned = List.replicate 12 none := by decide

/-- Every constant the definitions above take from the code -/
def constants : List (String × UInt64) :=
  [("OUTCOME_MASK", OUTCOME_MASK), ("COUNT_SHIFT", COUNT_SHIFT), ("BUILT", BUILT),
    ("CONSTRAINED", CONSTRAINED), ("DISABLED", DISABLED), ("OVERFLOW", OVERFLOW),
    ("MULT_MAX", MULT_MAX), ("INV_EVAL_ERROR", INV_EVAL_ERROR), ("INV_OVERFLOW", INV_OVERFLOW),
    ("PRUNED_PROPERTY", PRUNED_PROPERTY), ("PRUNED_TRUNCATED", PRUNED_TRUNCATED),
    ("INV_TRAP_SHIFT", INV_TRAP_SHIFT), ("INV_TRAP_MASK", INV_TRAP_MASK),
    ("INV_CODE_MASK", INV_CODE_MASK), ("PRUNED_PROPERTY_INDEX_MASK", INDEX_MASK)].map
      (fun (name, v) => (name, v.toUInt64)) ++
  [("NO_SITE", NO_SITE), ("TRUNCATED_SITE", TRUNCATED_SITE), ("FORK_SITE", FORK_SITE),
    ("INCOMPLETE_SITE", INCOMPLETE_SITE), ("COMPOSED_SITE", COMPOSED_SITE),
    ("GENERATED_SITE", GENERATED_SITE)]

def constantRows : List String := constants.map fun (name, v) =>
  object [("name", quoted name), ("value", quoted (toString v))]

def vectors : String := "{\n" ++ ",\n".intercalate [
  "  \"constant\": " ++ array constantRows,
  "  \"pack_build\": " ++ array packRows,
  "  \"decode_build\": " ++ array rawRows,
  "  \"multiply_copies\": " ++ array productRows,
  "  \"saturating_copies_add\": " ++ array sumRows,
  "  \"invariant_code\": " ++ array invariantRows,
  "  \"pruned_property_code\": " ++ array propertyRows,
  "  \"refused_pruned_code\": " ++ toString refused] ++ "\n}"

end PackedAbi

def main : IO Unit := IO.println PackedAbi.vectors
