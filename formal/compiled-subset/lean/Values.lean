import Init

namespace WarpSpec.Compiled

inductive FaultStage where
  | init | next | constraint | actionConstraint | invariant | view | property
  deriving DecidableEq, Repr

structure Site where
  stage : FaultStage
  id : Nat
  deriving DecidableEq, Repr

inductive Fault where
  | overflow | divisionByZero | invalidModulo | evaluation
  deriving DecidableEq, Repr

inductive StopReason where
  | encodingLimit | capacity | arithmeticOverflow | unsupported
  deriving DecidableEq, Repr

inductive Defect where
  | invalidProgram | panic | wrongAnswer
  deriving DecidableEq, Repr

inductive Answer (α : Type) where
  | value (a : α)
  | tlcFault (site : Site) (cause : Fault)
  deriving DecidableEq, Repr

inductive Exit (α : Type) where
  | answer (result : Answer α)
  | stopped (reason : StopReason)
  | internalFault (cause : Defect)
  deriving DecidableEq, Repr

def Exit.soundFor (expected : Answer α) : Exit α → Prop
  | .answer result => result = expected
  | .stopped _ => True
  | .internalFault _ => False

inductive IntPolicy where
  | math64 | tlc32
  deriving DecidableEq, Repr

namespace IntPolicy

def lo : IntPolicy → Int
  | .math64 => -9223372036854775808
  | .tlc32 => -2147483648

def hi : IntPolicy → Int
  | .math64 => 9223372036854775807
  | .tlc32 => 2147483647

def Fits (p : IntPolicy) (x : Int) := p.lo ≤ x ∧ x ≤ p.hi

instance (p : IntPolicy) (x : Int) : Decidable (p.Fits x) := by unfold Fits; infer_instance

def checked (p : IntPolicy) (s : Site) (x : Int) : Exit Int :=
  if p.Fits x then .answer (.value x)
  else match p with
    | .math64 => .stopped .arithmeticOverflow
    | .tlc32 => .answer (.tlcFault s .overflow)

variable (p : IntPolicy) (s : Site) (x y z : Int)

def add := p.checked s (x + y)
def sub := p.checked s (x - y)
def neg := p.checked s (-x)
def mul := p.checked s (x * y)

def div : Exit Int :=
  if y = 0 then .answer (.tlcFault s .divisionByZero)
  else p.checked s (if y < 0 ∧ x % y ≠ 0 then x / y - 1 else x / y)

def mod : Exit Int :=
  if 0 < y then p.checked s (x % y)
  else .answer (.tlcFault s .invalidModulo)

theorem checked_exact :
    p.checked s x = .answer (.value z) ↔ x = z ∧ p.Fits x := by
  unfold checked
  split
  · rename_i h
    simp [h]
  · rename_i h
    cases p <;> simp [h]

theorem checked_out_of_range (bad : ¬ p.Fits x) :
    p.checked s x = match p with
      | .math64 => .stopped .arithmeticOverflow
      | .tlc32 => .answer (.tlcFault s .overflow) := by
  unfold checked
  rw [ite_eq_right bad]
  cases p <;> rfl

theorem add_exact : p.add s x y = .answer (.value z) ↔ x + y = z ∧ p.Fits (x + y) :=
  checked_exact ..

theorem sub_exact : p.sub s x y = .answer (.value z) ↔ x - y = z ∧ p.Fits (x - y) :=
  checked_exact ..

theorem neg_exact : p.neg s x = .answer (.value z) ↔ -x = z ∧ p.Fits (-x) :=
  checked_exact ..

theorem mul_exact : p.mul s x y = .answer (.value z) ↔ x * y = z ∧ p.Fits (x * y) :=
  checked_exact ..

theorem div_exact (hy : 0 < y) :
    p.div s x y = .answer (.value z) ↔ x / y = z ∧ p.Fits (x / y) := by
  simp [div, Int.ne_of_gt hy, Int.not_lt.mpr (Int.le_of_lt hy), checked_exact]

theorem mod_exact (hy : 0 < y) :
    p.mod s x y = .answer (.value z) ↔ x % y = z ∧ p.Fits (x % y) := by
  simp [mod, hy, checked_exact]

theorem div_mod_laws (hx : p.Fits x) (hd : p.Fits y) (hy : 0 < y) :
    p.div s x y = .answer (.value (x / y)) ∧
    p.mod s x y = .answer (.value (x % y)) ∧
    x / y * y + x % y = x ∧ 0 ≤ x % y ∧ x % y < y ∧
    x / y * y ≤ x ∧ x < (x / y + 1) * y := by
  have low : p.lo ≤ 0 := by cases p <;> decide
  have high : 0 ≤ p.hi + 1 := by cases p <;> decide
  have one : 1 ≤ y := hy
  have lower : p.lo * y ≤ p.lo * 1 := Int.mul_le_mul_of_nonpos_left low one
  have upper : (p.hi + 1) * 1 ≤ (p.hi + 1) * y := Int.mul_le_mul_of_nonneg_left one high
  rw [Int.mul_one] at lower upper
  have hr := Int.emod_nonneg x (Int.ne_of_gt hy)
  have lt := Int.emod_lt_of_pos x hy
  refine ⟨(p.div_exact s x y _ hy).mpr ⟨rfl, ?_, ?_⟩,
    (p.mod_exact s x y _ hy).mpr ⟨rfl, Int.le_trans low hr,
      Int.le_trans (Int.le_of_lt lt) hd.2⟩, Int.ediv_mul_add_emod x y, hr, lt,
    Int.ediv_mul_le x (Int.ne_of_gt hy), (Int.ediv_lt_iff_lt_mul hy).mp (Int.lt_succ _)⟩
  · exact (Int.le_ediv_iff_mul_le hy).mpr (Int.le_trans lower hx.1)
  · exact Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul hy).mpr
      (Int.lt_of_lt_of_le (Int.lt_add_one_of_le hx.2) upper))

end IntPolicy

inductive Val where
  | bool (b : Bool)
  | int (n : Int)
  | atom (rank : Nat)
  | seq (elems : List Val)
  | record (fields : List (Nat × Val))
  | fn (entries : List (Val × Val))
  | set (members : List Val)
  deriving Repr

inductive EffectPhase where
  | init | initCheck | successor (number : Option Nat) | state
  deriving Repr

inductive EffectEvent where
  | print (phase : EffectPhase) (label value : Val)
  | printT (phase : EffectPhase) (value : Val)
  | writeRegister (phase : EffectPhase) (slot : Nat) (value : Val)
  deriving Repr

inductive Kind where
  | bool | int | atom | graph | set
  deriving DecidableEq

abbrev Token := Kind × Int

/- Size precedes the members of a set and all keys precede the values of a function. -/
mutual
  def Val.tokens : Val → List Token
    | .int n => [(.int, n)]
    | .atom r => [(.atom, r)]
    | .bool b => [(.bool, b.toNat)]
    | .set xs => (.set, xs.length) :: listTokens xs
    | .seq xs => (.graph, xs.length) ::
        ((List.range xs.length).map (fun (i : Nat) => (Kind.int, Int.ofNat (i + 1))) ++ listTokens xs)
    | .record kv => (.graph, kv.length) ::
        (kv.map (fun e => (Kind.atom, Int.ofNat e.1)) ++ fieldTokens kv)
    | .fn kv => (.graph, kv.length) :: (graphTokens true kv ++ graphTokens false kv)

  def listTokens : List Val → List Token
    | [] => []
    | x :: xs => x.tokens ++ listTokens xs

  def fieldTokens : List (Nat × Val) → List Token
    | [] => []
    | (_, v) :: xs => v.tokens ++ fieldTokens xs

  def graphTokens (keys : Bool) : List (Val × Val) → List Token
    | [] => []
    | (k, v) :: xs => (if keys then k.tokens else v.tokens) ++ graphTokens keys xs
end

def lexCmp : List Token → List Token → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => none
  | _ :: _, [] => none
  | a :: xs, b :: ys =>
      if a.1 ≠ b.1 then none else if a.2 = b.2 then lexCmp xs ys
      else if a.2 < b.2 then some .lt else some .gt

def tlcCmp (a b : Val) := lexCmp a.tokens b.tokens

private theorem lex_self (xs : List Token) : lexCmp xs xs = some .eq := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp [lexCmp, ih]

private theorem lex_lt {k l : Kind} {x y : Int} {xs ys : List Token} :
    lexCmp ((k, x) :: xs) ((l, y) :: ys) = some .lt ↔
      k = l ∧ (x < y ∨ x = y ∧ lexCmp xs ys = some .lt) := by
  by_cases h : k = l
  · by_cases e : x = y
    · subst y
      simp [lexCmp, h, Int.lt_irrefl]
    · simp [lexCmp, h, e]
  · simp [lexCmp, h]

private theorem lex_trans {xs ys zs : List Token}
    (h : lexCmp xs ys = some .lt) (g : lexCmp ys zs = some .lt) :
    lexCmp xs zs = some .lt := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      cases zs with
      | nil => contradiction
      | cons c zs =>
        obtain ⟨eq₁, ab⟩ := lex_lt.mp h
        obtain ⟨eq₂, bc⟩ := lex_lt.mp g
        apply lex_lt.mpr
        refine ⟨eq₁.trans eq₂, ?_⟩
        rcases ab with lt | ⟨e, h⟩ <;> rcases bc with lt' | ⟨e', g⟩
        · exact .inl (Int.lt_trans lt lt')
        · exact .inl (e' ▸ lt)
        · exact .inl (e.symm ▸ lt')
        · exact .inr ⟨e.trans e', ih h g⟩

theorem tlcCmp_irrefl (a : Val) : tlcCmp a a ≠ some .lt := by
  simp [tlcCmp, lex_self]

theorem tlcCmp_trans {a b c : Val} (h : tlcCmp a b = some .lt)
    (g : tlcCmp b c = some .lt) : tlcCmp a c = some .lt :=
  lex_trans h g

theorem tlcCmp_asymm {a b : Val} (h : tlcCmp a b = some .lt) :
    tlcCmp b a ≠ some .lt :=
  fun g => tlcCmp_irrefl a (tlcCmp_trans h g)

end WarpSpec.Compiled
