import Init

namespace WarpSpec.Compiled

def ABI_VERSION := 21
def MIN_ABI_VERSION := 1
def ENTRY_SYMBOL := "warpspec_model_vtable"
def WIDTHS : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 32, 48, 64, 80, 96, 128, 192,
   256, 384, 512]
def MAX_WORDS := 512

def OUTCOME_MASK := 3
def COUNT_SHIFT := 2
def BUILT := 0
def CONSTRAINED := 1
def DISABLED := 2
def OVERFLOW := 3
def MULT_MAX := 0x3fffffff
def MULT_MAX_I64 : Int := MULT_MAX
def MULT_CAP_I64 := MULT_MAX_I64 + 1

def NO_SITE : UInt64 := 0xffffffffffffffff
def TRUNCATED_SITE := NO_SITE - 1
def FORK_SITE := NO_SITE - 2
def INCOMPLETE_SITE := NO_SITE - 3
def COMPOSED_SITE := NO_SITE - 4
def GENERATED_SITE := NO_SITE - 5
def NO_SLOT : UInt32 := 0xffffffff
def SATURATED : UInt32 := 0xffffffff

def SUCC_KEPT := 0
def SUCC_CONSTRAINED := 1
def SUCC_OVERFLOW := 2
def SUCC_PRUNED := 3

def INV_EVAL_ERROR := 2^30
def INV_OVERFLOW := 2^29
def PRUNED_PROPERTY := 2^28
def PRUNED_TRUNCATED := 2^27
def INV_TRAP_SHIFT := 23
def INV_TRAP_MASK := 15 * 2^INV_TRAP_SHIFT
def MODULE := 9 * 2^INV_TRAP_SHIFT
def UNDEFINED := 10 * 2^INV_TRAP_SHIFT
def UNKNOWN := 11 * 2^INV_TRAP_SHIFT
def INV_CODE_MASK := 2^32 - 1 - (INV_EVAL_ERROR + INV_OVERFLOW + INV_TRAP_MASK)
def PRUNED_PROPERTY_INDEX_MASK := 2^INV_TRAP_SHIFT - 1

def KIND_SET := 0
def KIND_SEQ := 1
def KIND_REC := 2
def KIND_FUN := 3
def ERR_INVARIANT := 1
def ERR_FRONTIER_FULL := 2
def ERR_ENCODING := 4
def ERR_TABLE_FULL := 8
def ERR_DEADLOCK := 16
def ERR_SET_FULL := 32
def ERR_STATES_FULL := 64
def ERR_EDGES_FULL := 128
def ERR_INIT := 256
def SPEC_ERRORS := ERR_DEADLOCK + ERR_INVARIANT + ERR_ENCODING
def NEED_DISABLED := 1

def MAX_INVARIANTS := PRUNED_TRUNCATED - 1
def MANY := 2^15
def LOOPED := 256

inductive BuildOutcome where
  | built | constrained | disabled | overflow
  deriving DecidableEq, Repr

def BuildOutcome.tag : BuildOutcome → Nat
  | .built => BUILT
  | .constrained => CONSTRAINED
  | .disabled => DISABLED
  | .overflow => OVERFLOW

def BuildOutcome.ofTag (n : Nat) : BuildOutcome :=
  if n = BUILT then .built else if n = CONSTRAINED then .constrained
  else if n = DISABLED then .disabled else .overflow

structure DecodedBuild where
  outcome : BuildOutcome
  copies : UInt32
  forkOverflow : Bool
  deriving DecidableEq, Repr

def DecodedBuild.stopSite (d : DecodedBuild) (firstWord : UInt64) : Option UInt64 :=
  if d.outcome = .overflow then some firstWord
  else if d.forkOverflow then some FORK_SITE else none

def packBuild (out : BuildOutcome) (count : UInt32) : UInt32 :=
  if out = .disabled then UInt32.ofNat DISABLED
  else
    let field := if count.toNat ≤ MULT_MAX then count.toNat else 0
    UInt32.ofNat (out.tag + 2^COUNT_SHIFT * field)

def decodeBuild (raw : UInt32) : DecodedBuild :=
  let out := BuildOutcome.ofTag (raw.toNat % (OUTCOME_MASK + 1))
  let field := raw.toNat / 2^COUNT_SHIFT
  if out = .disabled then ⟨out, 0, false⟩
  else if field = 0 then ⟨out, 1, true⟩
  else ⟨out, UInt32.ofNat field, false⟩

/-- One low digit and the remaining higher digits fit in the product of their radices. -/
theorem join_lt {a b m n : Nat} (ha : a < m) (hb : b < n) :
    a + m * b < m * n := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (m * b))
  rw [Nat.add_comm, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hb

theorem split_join {a m : Nat} (ha : a < m) (b : Nat) :
    (a + m * b) / m = b ∧ (a + m * b) % m = a :=
  (Nat.div_mod_unique (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).mpr ⟨rfl, ha⟩

theorem pack_decode_in_range (out : BuildOutcome) (count : UInt32)
    (enabled : out ≠ .disabled) (lo : 0 < count.toNat) (hi : count.toNat ≤ MULT_MAX) :
    decodeBuild (packBuild out count) = ⟨out, count, false⟩ := by
  have tag : out.tag < 4 := by cases out <;> decide
  have back : BuildOutcome.ofTag out.tag = out := by cases out <;> rfl
  have fit : out.tag + 4 * count.toNat < 2^32 :=
    join_lt (n := 2^30) tag (Nat.lt_succ_of_le hi)
  obtain ⟨div, rem⟩ := split_join tag count.toNat
  simp only [packBuild, ite_eq_right enabled, ite_eq_left hi, decodeBuild, UInt32.toNat_ofNat']
  simp only [show 2^COUNT_SHIFT = 4 from rfl, show OUTCOME_MASK + 1 = 4 from rfl,
    Nat.mod_eq_of_lt fit, rem, div, back, ite_eq_right enabled, ite_eq_right (Nat.ne_of_gt lo),
    UInt32.ofNat_toNat]

theorem pack_decode_fork_overflow (out : BuildOutcome) (count : UInt32)
    (enabled : out ≠ .disabled) (over : count.toNat = 0 ∨ MULT_MAX < count.toNat) :
    decodeBuild (packBuild out count) = ⟨out, 1, true⟩ := by
  have zero : (if count.toNat ≤ MULT_MAX then count.toNat else 0) = 0 := by
    rcases over with z | h
    · simp [z]
    · exact ite_eq_right (Nat.not_le.mpr h)
  rw [packBuild, ite_eq_right enabled]
  simp only [zero]
  cases out <;> first | contradiction | rfl

theorem pack_decode_disabled (count : UInt32) :
    decodeBuild (packBuild .disabled count) = ⟨.disabled, 0, false⟩ := by rfl

def multiplyCopies (a b : UInt32) : UInt32 :=
  UInt32.ofNat (min (a.toNat * b.toNat) (MULT_MAX + 1))

theorem multiply_copies_exact_or_sentinel (a b : UInt32) :
    let product := a.toNat * b.toNat
    product < 2^64 ∧
    (product ≤ MULT_MAX → (multiplyCopies a b).toNat = product) ∧
    (MULT_MAX < product → (multiplyCopies a b).toNat = MULT_MAX + 1) := by
  have wide := Nat.mul_le_mul (Nat.le_of_lt_succ (show a.toNat < 4294967295 + 1 from a.toNat_lt))
    (Nat.le_of_lt_succ (show b.toNat < 4294967295 + 1 from b.toNat_lt))
  have small : min (a.toNat * b.toNat) (MULT_MAX + 1) < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide)
  simp only [multiplyCopies, UInt32.toNat_ofNat', Nat.mod_eq_of_lt small]
  exact ⟨Nat.lt_of_le_of_lt wide (by decide),
    fun h => Nat.min_eq_left (Nat.le_succ_of_le h), fun h => Nat.min_eq_right h⟩

def disjointBits (a b : Nat) : Prop :=
  ∀ i : Fin 32, a / 2^i.val % 2 = 0 ∨ b / 2^i.val % 2 = 0

instance : DecidableRel disjointBits := fun a b => by unfold disjointBits; infer_instance

theorem pruned_codes_disjoint :
    [INV_EVAL_ERROR, INV_OVERFLOW, PRUNED_PROPERTY, PRUNED_TRUNCATED, INV_TRAP_MASK,
      PRUNED_PROPERTY_INDEX_MASK, 2^31].Pairwise disjointBits ∧
    disjointBits INV_CODE_MASK (INV_EVAL_ERROR + INV_OVERFLOW + INV_TRAP_MASK) := by
  decide

theorem sentinels_disjoint :
    [NO_SITE, TRUNCATED_SITE, FORK_SITE, INCOMPLETE_SITE, COMPOSED_SITE, GENERATED_SITE].Nodup ∧
    (GENERATED_SITE.toNat > 2^32 - 1) := by decide

end WarpSpec.Compiled
