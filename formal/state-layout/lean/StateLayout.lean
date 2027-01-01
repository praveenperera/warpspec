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

/-- One low digit and the remaining higher digits fit in the product of their radices. -/
theorem join_lt {a b m n : Nat} (ha : a < m) (hb : b < n) :
    a + m * b < m * n := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha (m * b))
  rw [Nat.add_comm, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hb

theorem split_join {a m : Nat} (ha : a < m) (b : Nat) :
    (a + m * b) / m = b ∧ (a + m * b) % m = a :=
  (Nat.div_mod_unique (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).mpr ⟨rfl, ha⟩



structure Pos where
  word : Nat
  off : Nat
  width : Nat
  deriving DecidableEq, Repr

def Pos.inBounds (p : Pos) (n : Nat) := p.word < n ∧ p.off + p.width ≤ 64

def Pos.disjoint (p q : Pos) :=
  p.word ≠ q.word ∨ p.width = 0 ∨ q.width = 0 ∨
  p.off + p.width ≤ q.off ∨ q.off + q.width ≤ p.off

instance (p : Pos) (n : Nat) : Decidable (p.inBounds n) := by unfold Pos.inBounds; infer_instance
instance (p q : Pos) : Decidable (p.disjoint q) := by unfold Pos.disjoint; infer_instance

abbrev Word := BitVec 64
abbrev StateWords (n : Nat) := Fin n → Word

def blank : StateWords n := fun _ => 0

private def extract (x off width : Nat) := x / 2^off % 2^width

/-- Splice three base-two fields, retaining both sides of the write. -/
private def splice (x off width v : Nat) :=
  x % 2^off + 2^off * (v % 2^width + 2^width * (x / 2^(off + width)))

def readPos (s : StateWords n) (p : Pos) : Nat :=
  if h : p.word < n then extract (s ⟨p.word, h⟩).toNat p.off p.width else 0

def writePos (s : StateWords n) (p : Pos) (v : Nat) : StateWords n :=
  fun i => if i.val = p.word then BitVec.ofNat 64 (splice (s i).toNat p.off p.width v) else s i

private theorem splice_fits (w : Word) (o d v : Nat) (h : o + d ≤ 64) :
    splice w.toNat o d v < 2^64 := by
  have top : w.toNat / 2^(o+d) < 2^(64-(o+d)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
    exact w.isLt
  have fit := join_lt (Nat.mod_lt w.toNat (Nat.two_pow_pos o))
    (join_lt (Nat.mod_lt v (Nat.two_pow_pos d)) top)
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le h] at fit
  exact fit

private theorem low_extract (x o d : Nat) :
    extract x o d = x % 2^(o+d) / 2^o := by
  have h := Nat.mod_lt x (Nat.two_pow_pos (o+d))
  rw [Nat.pow_add] at h
  have lt : x % 2^(o+d) / 2^o < 2^d := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm, Nat.pow_add]
    exact h
  unfold extract
  conv => lhs; rw [← Nat.mod_add_div x (2^(o+d)), Nat.pow_add, Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  rw [Nat.pow_add] at lt ⊢
  exact Nat.mod_eq_of_lt lt

theorem pos_read_write_same (s : StateWords n) (p : Pos) (v : Nat)
    (hp : p.inBounds n) (hv : v < 2^p.width) :
    readPos (writePos s p v) p = v := by
  simp only [readPos, dite_eq_left hp.1, writePos, ite_true, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (splice_fits _ _ _ _ hp.2), extract, splice,
    (split_join (Nat.mod_lt _ (Nat.two_pow_pos _)) _).1, Nat.mod_eq_of_lt hv,
    (split_join hv _).2]

private theorem below_frame (x o d v a b : Nat) (h : a + b ≤ o) :
    extract (splice x o d v) a b = extract x a b := by
  rw [low_extract, low_extract x, ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
  unfold splice
  rw [(split_join (Nat.mod_lt _ (Nat.two_pow_pos _)) _).2,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

private theorem above_frame (x o d v a b : Nat) (h : o + d ≤ a) :
    extract (splice x o d v) a b = extract x a b := by
  have high : splice x o d v / 2^(o+d) = x / 2^(o+d) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, splice,
      (split_join (Nat.mod_lt _ (Nat.two_pow_pos _)) _).1,
      (split_join (Nat.mod_lt _ (Nat.two_pow_pos _)) _).1, Nat.pow_add]
  have e : 2^a = 2^(o+d) * 2^(a-(o+d)) := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
  unfold extract
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x, high]

theorem pos_non_overlapping_frame (s : StateWords n) (p q : Pos) (v : Nat)
    (hp : p.inBounds n) (h : p.disjoint q) :
    readPos (writePos s p v) q = readPos s q := by
  unfold readPos
  split
  · unfold writePos
    split
    · rename_i eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (splice_fits _ _ _ _ hp.2)]
      rcases h with ne | zero | zero | above | below
      · exact False.elim (ne eq.symm)
      · simp [splice, zero, Nat.mod_one, Nat.mod_add_div]
      · simp [extract, zero, Nat.mod_one]
      · exact above_frame _ _ _ _ _ _ above
      · exact below_frame _ _ _ _ _ _ below
    · rfl
  · rfl

def capacity : List Pos → Nat
  | [] => 1
  | p :: ps => 2^p.width * capacity ps

private def store (s : StateWords n) : List Pos → Nat → StateWords n
  | [], _ => s
  | p :: ps, x => writePos (store s ps (x / 2^p.width)) p (x % 2^p.width)

private def load (s : StateWords n) : List Pos → Nat
  | [] => 0
  | p :: ps => readPos s p + 2^p.width * load s ps

private theorem load_frame (s : StateWords n) (p : Pos) (ps : List Pos) (v : Nat)
    (hp : p.inBounds n) (clear : ∀ q ∈ ps, p.disjoint q) :
    load (writePos s p v) ps = load s ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [load, load, pos_non_overlapping_frame s p q v hp (clear q (.head _)),
      ih (fun r hr => clear r (.tail _ hr))]

private theorem load_store (s : StateWords n) (ps : List Pos) (x : Nat)
    (valid : ∀ p ∈ ps, p.inBounds n) (clear : ps.Pairwise Pos.disjoint)
    (fit : x < capacity ps) : load (store s ps x) ps = x := by
  induction ps generalizing x with
  | nil => exact (Nat.lt_one_iff.mp fit).symm
  | cons p ps ih =>
    have hp := valid p (.head _)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp clear
    have h : x / 2^p.width < capacity ps := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_comm]
      exact fit
    rw [store, load, pos_read_write_same _ _ _ hp (Nat.mod_lt _ (Nat.two_pow_pos _)),
      load_frame _ _ _ _ hp head, ih _ (fun r hr => valid r (.tail _ hr)) tail h,
      Nat.mod_add_div]

private def checkPositions (n : Nat) (free : Pos → Bool) : List Pos → Bool
  | [] => true
  | p :: ps => decide (p.inBounds n) && free p &&
      checkPositions n (fun q => free q && decide (p.disjoint q)) ps

private theorem check_positions_sound (n : Nat) (free : Pos → Bool) (ps : List Pos)
    (h : checkPositions n free ps = true) :
    (∀ p ∈ ps, p.inBounds n ∧ free p = true) ∧ ps.Pairwise Pos.disjoint := by
  induction ps generalizing free with
  | nil => exact ⟨(fun _ h => nomatch h), .nil⟩
  | cons p ps ih =>
    simp only [checkPositions, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨tail, pairs⟩ := ih _ h.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at tail
    refine ⟨?_, .cons (fun q hq => (tail q hq).2.2) pairs⟩
    intro q hq
    cases hq with
    | head => exact h.1
    | tail _ hq => exact ⟨(tail _ hq).1, (tail _ hq).2.1⟩

structure Ty (α : Type) where
  put : α → Option Nat
  get : Nat → Option α
  back : ∀ {v k}, put v = some k → get k = some v

namespace Ty

def raw : Ty Nat := ⟨some, some, fun h => h.symm⟩

def bool : Ty Bool where
  put b := some b.toNat
  get k := if k < 2 then some (k == 1) else none
  back := by
    intro b k h
    cases h
    cases b <;> rfl

def range (lo hi : Int) : Ty Int where
  put x := if lo ≤ x ∧ x ≤ hi then some (x - lo).toNat else none
  get k := if (k : Int) + lo ≤ hi then some ((k : Int) + lo) else none
  back := by
    intro x k h
    split at h
    · rename_i hx
      cases h
      simp [Int.toNat_of_nonneg (Int.sub_nonneg.mpr hx.1), Int.sub_add_cancel, hx.2]
    · contradiction

def restrict (t : Ty α) (accept : α → Bool) : Ty α where
  put x := if accept x then t.put x else none
  get k := (t.get k).filter accept
  back := by
    intro x k h
    split at h
    · rename_i hx
      simp [t.back h, hx]
    · contradiction

def rank (size : Nat) := raw.restrict (fun r => decide (r < size))

def adapt (t : Ty α) (toCode : β → Option α) (fromCode : α → β)
    (inverse : ∀ {v a}, toCode v = some a → fromCode a = v) : Ty β where
  put v := (toCode v).bind t.put
  get k := (t.get k).map fromCode
  back := by
    intro v k h
    obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.mp h
    rw [t.back hk, Option.map_some, inverse ha]

/-- The lower field selects the type of the remaining fields. -/
def dependent (radix : Nat) (a : Ty α) (b : α → Ty β) : Ty (α × β) where
  put v := (a.put v.1).bind fun x =>
    if x < radix then ((b v.1).put v.2).map (fun y => x + radix * y) else none
  get k := (a.get (k % radix)).bind fun x => ((b x).get (k / radix)).map (fun y => (x, y))
  back := by
    intro v k h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i small
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨div, rem⟩ := split_join small y
      rw [rem, div, a.back hx, Option.bind_some, (b _).back hy]
      rfl
    · contradiction

def atom (size : Nat) : Ty Val :=
  (rank size).adapt
    (fun v => match v with
      | .atom i => some i
      | .int _ | .bool _ | .seq _ | .record _ | .fn _ | .set _ => none) Val.atom
    (by intro v i h; cases v <;> cases h; rfl)

def empty : Ty (List α) where
  put xs := match xs with
    | [] => some 0
    | _ :: _ => none
  get k := if k = 0 then some [] else none
  back := by
    intro xs k h
    cases xs with
    | nil => cases h; rfl
    | cons => contradiction

def cons (radix : Nat) (a : Ty α) (tail : Ty (List α)) : Ty (List α) :=
  (dependent radix a (fun _ => tail)).adapt
    (fun xs => match xs with
      | [] => none
      | x :: xs => some (x, xs))
    (fun p => p.1 :: p.2) (by
      intro xs p h
      cases xs with
      | nil => contradiction
      | cons => cases h; rfl)

def skip (radix : Nat) (tail : Ty (List α)) : Ty (List α) :=
  (dependent radix (rank 1) (fun _ => tail)).adapt
    (fun xs => some (0, xs)) Prod.snd (by intro xs p h; cases h; rfl)

def counted (radix size : Nat) (body : Nat → Ty (List α)) : Ty (List α) :=
  let t := dependent radix (rank (size + 1)) body
  (t.restrict (fun p => p.1 == p.2.length)).adapt
    (fun xs => some (xs.length, xs)) Prod.snd (by intro xs p h; cases h; rfl)

end Ty

mutual
  inductive Lay : Type → Type 1 where
    | leaf (pos : Pos) (ty : Ty α) : Lay α
    | wide (parts : List Pos) (ty : Ty α) : Lay α
    | set (chunks : List Pos) (size : Nat) : Lay Nat
    | map (left : Lay α) (right : Lay β) : Lay (α × β)
    | sequence (len : Pos) (elems : Fields α) : Lay (List α)
    | members (count : Pos) (elems : Fields Val) : Lay (List Val)
    | sparse (count : Pos) (slots : List Pos) (key : Ty α) : Lay (List α)
    | tagged (tag : Pos) (shapes : List (List Bool)) (fields : Fields α) : Lay (Nat × List α)
    | dom (chunks : List Pos) (fields : Fields α) : Lay (Nat × List α)

  inductive Fields : Type → Type 1 where
    | nil : Fields α
    | cons (field : Lay α) (rest : Fields α) : Fields α
end

structure Plan (α : Type) where
  positions : List Pos
  ty : Ty α
  valid : Bool := true

private def slots (active : Nat → Bool) (i : Nat) : List (Plan α) → Ty (List α)
  | [] => Ty.empty
  | x :: xs =>
    let rest := slots active (i + 1) xs
    let radix := capacity x.positions
    if active i then Ty.cons radix x.ty rest else Ty.skip radix rest

private def countedPlan (len : Pos) (fields : List (Plan α)) : Plan (List α) :=
  ⟨len :: fields.flatMap Plan.positions,
   Ty.counted (2^len.width) fields.length (fun k => slots (fun i => decide (i < k)) 0 fields),
   fields.all Plan.valid⟩

private def ordered (lt : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (lt x) && ordered lt xs

private def chunkWidths : List Pos → Bool
  | [] => true
  | p :: ps => (ps.isEmpty || p.width == 64) && chunkWidths ps

mutual
  def Lay.plan : Lay α → Plan α
    | .leaf p ty => ⟨[p], ty, true⟩
    | .wide ps ty => ⟨ps, ty, decide (2 ≤ ps.length) && chunkWidths ps⟩
    | .set ps size => ⟨ps, Ty.rank (2^size), chunkWidths ps && decide (2^size ≤ capacity ps)⟩
    | .map l r =>
      let a := l.plan
      let b := r.plan
      ⟨a.positions ++ b.positions, Ty.dependent (capacity a.positions) a.ty (fun _ => b.ty),
        a.valid && b.valid⟩
    | .sequence len elems => countedPlan len elems.plans
    | .members count elems =>
      let p := countedPlan count elems.plans
      { p with ty := p.ty.restrict (ordered (fun a b => tlcCmp a b == some .lt)) }
    | .sparse count ps key =>
      let p := countedPlan count (ps.map fun pos => ⟨[pos], key, true⟩)
      let lt := fun a b => match key.put a, key.put b with
        | some x, some y => decide (x < y)
        | some _, none => false
        | none, _ => false
      { p with ty := p.ty.restrict (ordered lt) }
    | .tagged tag shapes fields =>
      let fs := fields.plans
      let body := fun k =>
        let mask := (shapes.drop k).head?.getD []
        slots (fun i => (mask.drop i).head?.getD false) 0 fs
      ⟨tag :: fs.flatMap Plan.positions, Ty.dependent (2^tag.width) (Ty.rank shapes.length) body,
       fs.all Plan.valid && shapes.all (fun mask => mask.length == fs.length)⟩
    | .dom ps fields =>
      let fs := fields.plans
      let body := fun k => slots (fun i => extract k i 1 == 1) 0 fs
      ⟨ps ++ fs.flatMap Plan.positions,
       Ty.dependent (capacity ps) (Ty.rank (2^fs.length)) body,
       chunkWidths ps && decide (2^fs.length ≤ capacity ps) && fs.all Plan.valid⟩

  def Fields.plans : Fields α → List (Plan α)
    | .nil => []
    | .cons a rest => a.plan :: rest.plans
end

def layoutChecked (n : Nat) (l : Lay α) : Bool :=
  decide (0 < n) && l.plan.valid && checkPositions n (fun _ => true) l.plan.positions

theorem layout_checked_implies_disjoint (l : Lay α) (h : layoutChecked n l = true) :
    (∀ p ∈ l.plan.positions, p.inBounds n) ∧ l.plan.positions.Pairwise Pos.disjoint := by
  obtain ⟨valid, pairs⟩ := check_positions_sound _ _ _ (Bool.and_eq_true_iff.mp h).2
  exact ⟨fun p hp => (valid p hp).1, pairs⟩

def fits (l : Lay α) (v : α) : Prop :=
  ∃ k, l.plan.ty.put v = some k ∧ k < capacity l.plan.positions

def encodeLay (l : Lay α) (s : StateWords n) (v : α) : Option (StateWords n) :=
  if layoutChecked n l then
    (l.plan.ty.put v).bind fun k =>
      if k < capacity l.plan.positions then some (store s l.plan.positions k) else none
  else none

def decodeLay (l : Lay α) (s : StateWords n) : Option α :=
  if layoutChecked n l then l.plan.ty.get (load s l.plan.positions) else none

theorem layout_encode_decode_roundtrip (l : Lay α) (s : StateWords n) (v : α)
    (h : layoutChecked n l = true) (hv : fits l v) :
    ∃ t, encodeLay l s v = some t ∧ decodeLay l t = some v := by
  obtain ⟨k, hk, fit⟩ := hv
  obtain ⟨bounds, pairs⟩ := layout_checked_implies_disjoint l h
  refine ⟨store s l.plan.positions k, ?_, ?_⟩
  · simp [encodeLay, h, hk, fit]
  · rw [decodeLay, ite_eq_left h, load_store _ _ _ bounds pairs fit, l.plan.ty.back hk]

theorem layout_fits_fail_closed (l : Lay α) (s : StateWords n) (v : α)
    (bad : ¬ fits l v) : encodeLay l s v = none := by
  unfold encodeLay
  split
  · cases e : l.plan.ty.put v with
    | none => rfl
    | some k =>
      exact ite_eq_right (fun fit => bad ⟨k, e, fit⟩)
  · rfl

theorem layout_width_overflow (l : Lay α) (s : StateWords n) (v : α) (k : Nat)
    (h : l.plan.ty.put v = some k) (large : capacity l.plan.positions ≤ k) :
    encodeLay l s v = none := by
  apply layout_fits_fail_closed
  rintro ⟨j, hj, small⟩
  cases Option.some.inj (h.symm.trans hj)
  exact Nat.not_lt_of_ge large small

theorem layout_canonical_unique (l : Lay α) (s t : StateWords n) (x y : α)
    (h : layoutChecked n l = true) (a : encodeLay l blank x = some s)
    (b : encodeLay l blank y = some t) (eq : decodeLay l s = decodeLay l t) : s = t := by
  have back : ∀ v w, encodeLay l (blank (n := n)) v = some w → decodeLay l w = some v := by
    intro v w hw
    have fit : fits l v := by
      rw [encodeLay, ite_eq_left h] at hw
      obtain ⟨k, hk, hw⟩ := Option.bind_eq_some_iff.mp hw
      split at hw
      · exact ⟨k, hk, by assumption⟩
      · contradiction
    obtain ⟨u, hu, hv⟩ := layout_encode_decode_roundtrip l blank v h fit
    rwa [Option.some.inj (hu.symm.trans hw)] at hv
  rw [back x s a, back y t b] at eq
  rw [Option.some.inj eq] at a
  exact Option.some.inj (a.symm.trans b)

def bitMembers (start : Nat) : List Bool → List Val
  | [] => []
  | false :: xs => bitMembers (start + 1) xs
  | true :: xs => .atom start :: bitMembers (start + 1) xs

/-- Membership bits are given least significant first. A present member sorts first. -/
def valToKey : List Bool → Nat
  | [] => 0
  | true :: xs => valToKey xs
  | false :: xs => 2^xs.length + valToKey xs

def keyToVal : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, k => decide (k < 2^w) :: keyToVal w (k % 2^w)

private theorem key_fit (xs : List Bool) : valToKey xs < 2^xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons b xs ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_two]
    cases b
    · exact Nat.add_lt_add_left ih _
    · exact Nat.lt_add_right _ ih

theorem sparse_keypart_inverse (xs : List Bool) :
    keyToVal xs.length (valToKey xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have fit := key_fit xs
    have ge := Nat.not_lt_of_ge (Nat.le_add_right (2^xs.length) (valToKey xs))
    cases b
    · simp [keyToVal, valToKey, ge, Nat.add_mod_left, Nat.mod_eq_of_lt fit, ih]
    · simp [keyToVal, valToKey, fit, Nat.mod_eq_of_lt fit, ih]

private theorem next_member (xs : List Bool) (i : Nat) (h : 0 < (bitMembers i xs).length) :
    ∃ j tail, bitMembers i xs = .atom j :: tail ∧ i ≤ j := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | cons b xs ih =>
    cases b
    · obtain ⟨j, tail, e, g⟩ := ih (i+1) h
      exact ⟨j, tail, e, Nat.le_trans (Nat.le_succ _) g⟩
    · exact ⟨i, _, rfl, Nat.le_refl _⟩

private theorem member_order (a b : List Bool) (i : Nat) (w : a.length = b.length)
    (card : (bitMembers i a).length = (bitMembers i b).length) :
    valToKey a < valToKey b ↔
      lexCmp (listTokens (bitMembers i a)) (listTokens (bitMembers i b)) = some .lt := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => simp [bitMembers, listTokens, valToKey, lexCmp]
    | cons => contradiction
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      have width := Nat.succ.inj w
      cases x <;> cases y
      · rw [valToKey, valToKey, width, Nat.add_lt_add_iff_left]
        exact ih b (i+1) width card
      · have pos : 0 < (bitMembers (i+1) a).length := by
          change 0 < (bitMembers i (false :: a)).length
          rw [card]
          exact Nat.succ_pos _
        obtain ⟨j, t, e, hj⟩ := next_member a _ pos
        have lt := Int.ofNat_lt.mpr (show i < j from hj)
        have no := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt (key_fit b))
          (Nat.le_add_right _ (valToKey a)))
        simp [valToKey, width, no, bitMembers, e, listTokens, Val.tokens, lexCmp,
          Int.ne_of_gt lt, Int.not_lt_of_ge (Int.le_of_lt lt)]
      · have pos : 0 < (bitMembers (i+1) b).length := by
          change 0 < (bitMembers i (false :: b)).length
          rw [← card]
          exact Nat.succ_pos _
        obtain ⟨j, t, e, hj⟩ := next_member b _ pos
        have lt := Int.ofNat_lt.mpr (show i < j from hj)
        have small := Nat.lt_add_right (valToKey b) (key_fit a)
        rw [width] at small
        simp [valToKey, small, bitMembers, e, listTokens, Val.tokens, lexCmp, Int.ne_of_lt lt, lt]
      · have rest := ih b (i+1) width (Nat.succ.inj card)
        simpa [bitMembers, valToKey, listTokens, Val.tokens, lexCmp] using rest

theorem sparse_keypart_order_iso (a b : List Bool) (w : a.length = b.length)
    (card : (bitMembers 0 a).length = (bitMembers 0 b).length) :
    valToKey a < valToKey b ↔
      tlcCmp (.set (bitMembers 0 a)) (.set (bitMembers 0 b)) = some .lt := by
  simpa [tlcCmp, Val.tokens, card, lexCmp] using member_order a b 0 w card

theorem sparse_scalar_order_iso (a b : Nat) :
    a < b ↔ tlcCmp (.atom a) (.atom b) = some .lt := by
  by_cases h : a = b
  · subst b
    simp [tlcCmp_irrefl]
  · have ne : (a : Int) ≠ (b : Int) := fun e => h (congrArg Int.toNat e)
    simp [tlcCmp, Val.tokens, lexCmp, ne]

def lowBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: lowBits w (n / 2)

def unsigned : List Bool → Nat
  | [] => 0
  | b :: xs => b.toNat + 2 * unsigned xs

private theorem low_bits_exact (w n : Nat) (h : n < 2^w) :
    (lowBits w n).length = w ∧ unsigned (lowBits w n) = n := by
  induction w generalizing n with
  | zero => exact ⟨rfl, (Nat.lt_one_iff.mp h).symm⟩
  | succ w ih =>
    have small : n / 2 < 2^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.pow_succ 2 w ▸ h)
    obtain ⟨len, back⟩ := ih _ small
    have bit : (n % 2 == 1).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with z | one
      · rw [z]; rfl
      · rw [one]; rfl
    exact ⟨congrArg Nat.succ len, by rw [lowBits, unsigned, bit, back, Nat.mod_add_div]⟩

inductive KeyKind where
  | scalar
  | bitset (cardinality : Nat)

structure KeyPart where
  keyOff : Nat
  off : Nat
  width : Nat
  kind : KeyKind

private def setKey (w card : Nat) : Ty Nat where
  put x := if x < 2^w ∧ (bitMembers 0 (lowBits w x)).length = card then
    some (valToKey (lowBits w x)) else none
  get k := if k < 2^w ∧ (bitMembers 0 (keyToVal w k)).length = card then
    some (unsigned (keyToVal w k)) else none
  back := by
    intro x k h
    split at h
    · rename_i fit
      cases h
      obtain ⟨len, back⟩ := low_bits_exact w x fit.1
      have lt := key_fit (lowBits w x)
      rw [len] at lt
      have inv := sparse_keypart_inverse (lowBits w x)
      rw [len] at inv
      simp [lt, inv, fit.2, back]
    · contradiction

/-- A single part with zero padding outside its source and destination slices. -/
def KeyPart.codec (p : KeyPart) : Ty Nat :=
  let part := match p.kind with
    | .scalar => Ty.rank (2^p.width)
    | .bitset card => setKey p.width card
  let shifted := Ty.dependent (2^p.keyOff) (Ty.rank 1) (fun _ => part)
  let valid := decide (p.off + p.width ≤ 64 ∧ p.keyOff + p.width ≤ 64)
  (shifted.restrict (fun _ => valid)).adapt
    (fun x => if x % 2^p.off = 0 then some (0, x / 2^p.off) else none)
    (fun pair => 2^p.off * pair.2) (by
      intro x a h
      split at h
      · rename_i ok
        cases h
        exact (Nat.add_zero _).symm.trans (by rw [← ok, Nat.div_add_mod])
      · contradiction)

structure Placement where
  positions : List Pos
  finish : Nat
  deriving DecidableEq, Repr

def Placement.shift (p : Placement) (words : Nat) : Placement :=
  ⟨p.positions.map (fun q => { q with word := q.word + words }), p.finish + 64 * words⟩

abbrev Body := List (Fin 65)

def aligned (start width : Nat) : Nat :=
  if start % 64 + width ≤ 64 then start else start + (64 - start % 64)

def place : Body → Nat → Placement
  | [], start => ⟨[], start⟩
  | w :: ws, start =>
    let base := aligned start w.val
    let tail := place ws (base + w.val)
    ⟨⟨base / 64, base % 64, w.val⟩ :: tail.positions, tail.finish⟩

private theorem place_shift (body : Body) (s k : Nat) :
    place body (s + 64*k) = (place body s).shift k := by
  induction body generalizing s with
  | nil => rfl
  | cons w ws ih =>
    have e : aligned (s + 64*k) w = aligned s w + 64*k := by
      unfold aligned
      rw [Nat.add_mul_mod_self_left]
      split
      · rfl
      · exact Nat.add_right_comm ..
    simp only [place, e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.add_right_comm (aligned s w) (64*k) w.val, ih]
    rfl

def startAt (body : Body) (s : Nat) : Nat → Nat
  | 0 => s
  | i + 1 => (place body (startAt body s i)).finish

private theorem start_add (body : Body) (s i j : Nat) :
    startAt body s (i + j) = startAt body (startAt body s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, startAt, ih, startAt]

private theorem start_shift (body : Body) (s k i : Nat) :
    startAt body (s + 64*k) i = startAt body s i + 64*k := by
  induction i with
  | zero => rfl
  | succ i ih => rw [startAt, ih, place_shift]; rfl

private theorem place_mono (body : Body) (s : Nat) : s ≤ (place body s).finish := by
  induction body generalizing s with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have ge : s ≤ aligned s w := by
      unfold aligned
      split
      · exact Nat.le_refl _
      · exact Nat.le_add_right ..
    exact Nat.le_trans ge (Nat.le_trans (Nat.le_add_right _ _) (ih _))

private theorem start_mono (body : Body) (s i : Nat) : s ≤ startAt body s i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (place_mono body _)

def Pos.start (p : Pos) := 64 * p.word + p.off

private theorem separated (p q : Pos) (h : p.start + p.width ≤ q.start) : p.disjoint q := by
  by_cases e : p.word = q.word
  · unfold Pos.start at h
    rw [e, Nat.add_assoc] at h
    exact .inr (.inr (.inr (.inl (Nat.le_of_add_le_add_left h))))
  · exact .inl e

theorem placement_geometry (body : Body) (s : Nat) :
    let out := place body s
    (∀ p ∈ out.positions, s ≤ p.start ∧ p.start + p.width ≤ out.finish ∧
      p.off + p.width ≤ 64) ∧ out.positions.Pairwise Pos.disjoint := by
  induction body generalizing s with
  | nil => exact ⟨(fun _ h => nomatch h), .nil⟩
  | cons w ws ih =>
    let base := aligned s w
    let p : Pos := ⟨base / 64, base % 64, w⟩
    have atBase : p.start = base := Nat.div_add_mod base 64
    have lo : s ≤ base := by
      unfold base aligned
      split
      · exact Nat.le_refl _
      · exact Nat.le_add_right ..
    have within : base % 64 + w.val ≤ 64 := by
      unfold base aligned
      split
      · assumption
      · rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide))),
          Nat.mod_self, Nat.zero_add]
        exact Nat.le_of_lt_succ w.isLt
    obtain ⟨tail, pairs⟩ := ih (base + w.val)
    let rest := place ws (base + w.val)
    change (∀ q ∈ p :: rest.positions, _) ∧ (p :: rest.positions).Pairwise Pos.disjoint
    refine ⟨?_, .cons (fun q hq => separated p q (by rw [atBase]; exact (tail q hq).1)) pairs⟩
    intro q hq
    cases hq with
    | head =>
      rw [atBase]
      exact ⟨lo, place_mono ws _, within⟩
    | tail _ hq =>
      have le := Nat.le_trans lo (Nat.le_add_right base w.val)
      exact ⟨Nat.le_trans le (tail _ hq).1, (tail _ hq).2⟩

theorem repetitions_disjoint (body : Body) (s i j : Nat) (h : i < j)
    {p q : Pos} (a : p ∈ (place body (startAt body s i)).positions)
    (b : q ∈ (place body (startAt body s j)).positions) : p.disjoint q := by
  have ge : startAt body s (i+1) ≤ startAt body s j := by
    obtain ⟨d, e⟩ := Nat.le.dest h
    rw [← e, start_add body s i.succ d]
    exact start_mono ..
  exact separated p q (Nat.le_trans (placement_geometry body _ |>.1 p a).2.1
    (Nat.le_trans ge (placement_geometry body _ |>.1 q b).1))

def strideWords (body : Body) (s first period : Nat) :=
  startAt body s (first + period) / 64 - startAt body s first / 64

def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nth xs i

private theorem nth_map (f : α → β) (xs : List α) (i : Nat) :
    nth (xs.map f) i = (nth xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem nth_range (i size : Nat) (h : i < size) :
    nth (List.range size) i = some i := by
  suffices ∀ s, nth (List.range' s size) i = some (s+i) by
    rw [List.range_eq_range', this, Nat.zero_add]
  induction size generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ size ih =>
    intro s
    rw [List.range'_succ]
    cases i with
    | zero => rfl
    | succ i =>
      rw [nth, ih _ (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 i]

def runSample (body : Body) (s first period index : Nat) : Option Placement :=
  if period = 0 ∨ startAt body s (first + period) % 64 ≠ startAt body s first % 64 then none
  else
    let samples := (List.range (first + period)).map (fun i => place body (startAt body s i))
    if index < first then nth samples index
    else
      let relative := index - first
      let sample := first + relative % period
      (nth samples sample).map (fun p => p.shift (strideWords body s first period * (relative / period)))

theorem run_compression_equiv (body : Body) (s first period : Nat) (hp : 0 < period)
    (cycle : startAt body s (first + period) % 64 = startAt body s first % 64)
    (index : Nat) :
    runSample body s first period index = some (place body (startAt body s index)) := by
  have ge : startAt body s first ≤ startAt body s (first + period) := by
    rw [start_add]
    exact start_mono ..
  let stride := strideWords body s first period
  have step : startAt body s (first + period) = startAt body s first + 64 * stride := by
    have h := Nat.add_sub_of_le (Nat.div_le_div_right (c := 64) ge)
    have left := Nat.mod_add_div (startAt body s (first + period)) 64
    rw [cycle] at left
    rw [← left]
    conv => rhs; lhs; rw [← Nat.mod_add_div (startAt body s first) 64]
    rw [Nat.add_assoc, ← Nat.mul_add, show startAt body s first / 64 + stride = _ from h]
  have cycles (n r : Nat) :
      startAt body s (first + (r + period*n)) = startAt body s (first + r) + 64*(stride*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc r, Nat.add_comm (r + period*n), ← Nat.add_assoc first,
        start_add _ _ (first + period), step, start_shift, ← start_add, ih, Nat.mul_succ,
        Nat.mul_add 64, Nat.add_assoc]
  simp only [runSample, cycle, Nat.ne_of_gt hp, ne_eq, not_true_eq_false, or_self, ite_false]
  split
  · rename_i h
    rw [nth_map, nth_range _ _ (Nat.lt_add_right _ h)]
    rfl
  · rename_i h
    have i := cycles ((index-first)/period) ((index-first)%period)
    rw [Nat.mod_add_div, Nat.add_sub_of_le (Nat.le_of_not_gt h)] at i
    rw [nth_map, nth_range _ _ (Nat.add_lt_add_left (Nat.mod_lt _ hp) first), i, place_shift]
    rfl

structure Axis where
  lo : Int
  hi : Int
  deriving Repr

def Axis.width (a : Axis) := (a.hi - a.lo + 1).toNat

def productSize : List Axis → Nat
  | [] => 1
  | a :: axes => productSize axes * a.width

def enumerateProduct : List Axis → List (List Int)
  | [] => [[]]
  | a :: axes => (enumerateProduct axes).flatMap fun tail =>
      (List.range a.width).map fun (d : Nat) => ((d : Int) + a.lo) :: tail

def seekProduct : List Axis → Nat → Option (List Int)
  | [], i => if i = 0 then some [] else none
  | a :: axes, i =>
    if a.width = 0 then none
    else (seekProduct axes (i / a.width)).map fun tail => (((i % a.width : Nat) : Int) + a.lo) :: tail

private def ordinal : List Axis → List Int → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: axes, x :: xs => (x - a.lo).toNat + a.width * ordinal axes xs

private theorem nth_append (xs ys : List α) (i : Nat) :
    nth (xs ++ ys) i = if i < xs.length then nth xs i else nth ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.cons_append, nth, List.length_cons,
        Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, ih]

private theorem nth_blocks (xs : List α) (size i : Nat) (f : α → Nat → β) (h : 0 < size) :
    nth (xs.flatMap fun x => (List.range size).map (f x)) i =
      (nth xs (i / size)).map (fun x => f x (i % size)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, nth_append, List.length_map, List.length_range]
    split
    · rename_i lt
      rw [nth_map, nth_range _ _ lt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
      rfl
    · rename_i g
      have ge := Nat.le_of_not_gt g
      rw [ih, Nat.div_eq_sub_div h ge, Nat.mod_eq_sub_mod ge, nth]

theorem seek_product_enumeration (axes : List Axis) (i : Nat) :
    seekProduct axes i = nth (enumerateProduct axes) i := by
  induction axes generalizing i with
  | nil => cases i <;> rfl
  | cons a axes ih =>
    rw [seekProduct, enumerateProduct]
    split
    · rename_i zero
      rw [zero]
      have empty (rows : List (List Int)) : rows.flatMap (fun _ => ([] : List (List Int))) = [] := by
        induction rows <;> simp_all only [List.flatMap_nil, List.flatMap_cons, List.nil_append]
      simp [empty, nth]
    · rename_i nz
      rw [ih, nth_blocks _ _ _ (fun tail (d : Nat) => ((d : Int) + a.lo) :: tail)
        (Nat.pos_of_ne_zero nz)]

theorem seek_product_domain (axes : List Axis) (i : Nat) :
    (seekProduct axes i).isSome = true ↔ i < productSize axes := by
  induction axes generalizing i with
  | nil => cases i <;> simp [seekProduct, productSize]
  | cons a axes ih =>
    rw [seekProduct, productSize]
    split
    · rename_i zero
      simp [zero]
    · rename_i nz
      rw [Option.isSome_map, ih, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero nz)]

private theorem recover_ordinal (axes : List Axis) (i : Nat) (xs : List Int)
    (h : seekProduct axes i = some xs) : ordinal axes xs = i := by
  induction axes generalizing i xs with
  | nil =>
    rw [seekProduct] at h
    split at h
    · exact Eq.symm (by assumption : i = 0)
    · contradiction
  | cons a axes ih =>
    rw [seekProduct] at h
    split at h
    · contradiction
    · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ordinal, Int.add_sub_cancel, Int.toNat_natCast, ih _ _ ht, Nat.mod_add_div]

theorem seek_product_bijection (axes : List Axis) (xs : List Int) :
    xs ∈ enumerateProduct axes ↔
      ∃ i, i < productSize axes ∧ seekProduct axes i = some xs ∧
        ∀ j, seekProduct axes j = some xs → j = i := by
  constructor
  · intro h
    obtain ⟨before, after, e⟩ := List.mem_iff_append.mp h
    have here : seekProduct axes before.length = some xs := by
      rw [seek_product_enumeration, e, nth_append, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]
      rfl
    refine ⟨_, (seek_product_domain _ _).mp (by rw [here]; rfl), here, ?_⟩
    exact fun j hj => (recover_ordinal _ _ _ hj).symm.trans (recover_ordinal _ _ _ here)
  · rintro ⟨i, -, h, -⟩
    rw [seek_product_enumeration] at h
    generalize enumerateProduct axes = rows at *
    induction rows generalizing i with
    | nil => contradiction
    | cons y rows ih =>
      cases i with
      | zero => cases h; exact .head _
      | succ i => exact .tail _ (ih _ h)

theorem full_width_digit (i : UInt64) :
    let a : Axis := ⟨IntPolicy.math64.lo, IntPolicy.math64.hi⟩
    i.toNat % a.width = i.toNat ∧ i.toNat / a.width = 0 :=
  ⟨Nat.mod_eq_of_lt i.toNat_lt, Nat.div_eq_of_lt i.toNat_lt⟩

/-! ## Worked examples

Expected results written by hand, so a wrong definition fails here even where its theorems hold -/

namespace Examples

def site : Site := ⟨.constraint, 7⟩
def overflow : Exit Int := .answer (.tlcFault site .overflow)
def value (v : Int) : Exit Int := .answer (.value v)
def math := IntPolicy.math64
def tlc := IntPolicy.tlc32

#guard [math.lo, math.hi, tlc.lo, tlc.hi] = [-2^63, 2^63 - 1, -2^31, 2^31 - 1]
#guard tlc.add site tlc.hi 1 = overflow
#guard math.sub site math.lo 1 = .stopped .arithmeticOverflow
#guard tlc.neg site tlc.lo = overflow
#guard math.mul site (-2147483648) 2 = value (-4294967296)
#guard math.mul site math.hi 2 = .stopped .arithmeticOverflow
#guard [tlc, math].all fun p =>
  p.div site (-7) 3 = value (-3) ∧ p.div site 7 (-3) = value (-3) ∧
  p.div site 6 (-3) = value (-2) ∧ p.mod site (-7) 3 = value 2 ∧
  p.div site 1 0 = .answer (.tlcFault site .divisionByZero) ∧
  p.mod site 1 (-2) = .answer (.tlcFault site .invalidModulo)
#guard math.div site math.lo (-1) = .stopped .arithmeticOverflow
#guard tlc.div site tlc.lo (-1) = overflow

#guard tlcCmp (.int 0) (.bool false) = none
#guard tlcCmp (.bool false) (.bool true) = some .lt
#guard tlcCmp (.set [.int 9]) (.set [.int 1, .int 2]) = some .lt
#guard tlcCmp (.seq [.bool true]) (.fn [(.int 1, .bool true)]) = some .eq
#guard tlcCmp (.record [(0, .int 4), (1, .int 9)]) (.record [(0, .int 2), (2, .int 1)]) = some .lt

def words (s : StateWords n) : List Nat := List.ofFn fun i => (s i).toNat
def ones : StateWords 2 := fun _ => 0xffffffffffffffff
def zero : StateWords 1 := blank

/-- `v` encodes to exactly `image`, which decodes to `v` -/
def holds [BEq α] (l : Lay α) (v : α) (image : List Nat) : Bool :=
  match encodeLay l (blank (n := image.length)) v with
  | some s => words s == image && decodeLay l s == some v
  | none => false

def refuses (l : Lay α) (v : α) : Bool := (encodeLay l ones v).isNone

/-- A word no encoding gives decodes to nothing -/
def rejects (l : Lay α) (word : Word) : Bool := (decodeLay l (fun _ : Fin 1 => word)).isNone

#guard words (writePos ones ⟨0, 60, 4⟩ 5) = [0x5fffffffffffffff, 0xffffffffffffffff]
#guard readPos (writePos ones ⟨0, 60, 4⟩ 5) ⟨0, 59, 1⟩ = 1
#guard readPos ones ⟨0, 64, 0⟩ = 0
#guard !layoutChecked 0 (.leaf ⟨0, 0, 1⟩ Ty.bool)
#guard !layoutChecked 1 (.leaf ⟨1, 0, 1⟩ Ty.bool)
#guard !layoutChecked 2 (.leaf ⟨0, 63, 2⟩ Ty.raw)
#guard !layoutChecked 1 (.map (.leaf ⟨0, 0, 8⟩ Ty.raw) (.leaf ⟨0, 7, 1⟩ Ty.bool))
#guard refuses (.leaf ⟨0, 0, 8⟩ Ty.raw) 256
#guard holds (.leaf ⟨0, 0, 64⟩ (Ty.range (-2^63) (2^63 - 1))) (2^63 - 1) [0xffffffffffffffff]

def bounded := Lay.leaf ⟨0, 3, 3⟩ (Ty.range (-3) 2)
#guard holds (.map bounded (.leaf ⟨0, 6, 1⟩ Ty.bool)) (-1, true) [80]
#guard refuses bounded (-4)
#guard rejects bounded 0xffffffffffffffff

def wideSequence := Lay.wide [⟨0, 0, 64⟩, ⟨1, 0, 2⟩] (Ty.counted 4 2 fun
  | 0 => Ty.empty
  | 1 => Ty.cons (2^32) (Ty.rank (2^32)) Ty.empty
  | _ => Ty.cons (2^32) (Ty.rank (2^32)) (Ty.cons (2^32) (Ty.rank (2^32)) Ty.empty))
#guard holds wideSequence [1, 0x80000000] [6, 2]
#guard holds (.set [⟨0, 0, 64⟩, ⟨1, 0, 3⟩] 67) (2^66 + 3) [3, 4]

def pair := Fields.cons (.leaf ⟨0, 2, 4⟩ Ty.raw) (.cons (.leaf ⟨0, 6, 4⟩ Ty.raw) .nil)
def sequence := Lay.sequence ⟨0, 0, 2⟩ pair
#guard holds sequence [9] [37]
#guard holds sequence [9, 4] [294]
#guard refuses sequence [1, 2, 3]
#guard refuses sequence [16]
#guard rejects sequence 101

def tagged := Lay.tagged ⟨0, 0, 2⟩ [[true, false], [false, true], [false, false]] pair
#guard holds tagged (1, [12]) [769]
#guard holds tagged (2, []) [2]
#guard refuses tagged (3, [])
#guard rejects tagged 773
#guard holds (.dom [⟨0, 0, 2⟩] pair) (2, [12]) [770]

def members := Lay.members ⟨0, 0, 2⟩
  (.cons (.leaf ⟨0, 2, 2⟩ (Ty.atom 3)) (.cons (.leaf ⟨0, 4, 2⟩ (Ty.atom 3)) .nil))
#guard (encodeLay members zero [.atom 0, .atom 2]).map words = some [34]
#guard rejects members 10
#guard refuses members [.atom 3]

def sparse := Lay.sparse ⟨0, 0, 2⟩ [⟨1, 62, 2⟩, ⟨2, 0, 2⟩] (Ty.range 1 3)
#guard holds sparse [1, 3] [2, 0, 2]
#guard (encodeLay sparse (blank (n := 3)) [1, 1]).isNone
#guard (encodeLay sparse (blank (n := 3)) [3, 1]).isNone

def setPart : KeyPart := ⟨2, 1, 4, .bitset 2⟩
#guard setPart.codec.put 10 = some 20
#guard setPart.codec.put 16 = none
#guard setPart.codec.get 21 = none
#guard holds (.sparse ⟨0, 0, 2⟩ [⟨0, 2, 6⟩, ⟨0, 8, 6⟩] setPart.codec) [10, 12] [0x2452]

/-- The smaller set sorts first although its key is larger -/
def ofBits (n : Nat) := Val.set (bitMembers 0 (lowBits 4 n))
#guard tlcCmp (ofBits 8) (ofBits 3) = some .lt
#guard [valToKey (lowBits 4 8), valToKey (lowBits 4 3)] = [14, 3]

#guard (runSample [20] 7 3 2 100).isNone
#guard (runSample [20] 7 3 0 100).isNone
#guard runSample [20] 7 3 3 2 = some ⟨[⟨1, 0, 20⟩], 84⟩
#guard runSample [20] 7 3 3 100 = some ⟨[⟨33, 40, 20⟩], 2172⟩
#guard runSample [0] 3 0 1 1000000 = some ⟨[⟨0, 3, 0⟩], 3⟩
#guard runSample [3] 32 11 21 4294967294 = some ⟨[⟨204522252, 39, 3⟩], 13089424170⟩

def axes : List Axis := [⟨-1, 1⟩, ⟨4, 5⟩]
def rows := [[-1, 4], [0, 4], [1, 4], [-1, 5], [0, 5], [1, 5]]
#guard enumerateProduct axes = rows
#guard (List.range 7).map (seekProduct axes) = rows.map some ++ [none]
#guard seekProduct [⟨1, 0⟩] 0 = none
#guard seekProduct [] 0 = some []
#guard seekProduct [⟨-2^63, 2^63 - 1⟩, ⟨7, 8⟩] (2^64 - 1) = some [2^63 - 1, 7]

end Examples

/-! ## Boundary vectors -/

namespace Vectors

def quoted (s : String) := "\"" ++ s ++ "\""
def number (v : Int) := quoted (toString v)
def object (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) => quoted k ++ ": " ++ v) ++ "}"
def array (rows : List String) : String := "[\n    " ++ ",\n    ".intercalate rows ++ "\n  ]"
def list (vs : List Int) := "[" ++ ", ".intercalate (vs.map number) ++ "]"

def outcome : Exit Int → String
  | .answer (.value v) => object [("value", number v)]
  | .answer (.tlcFault _ .overflow) => object [("fault", quoted "overflow")]
  | .answer (.tlcFault _ .divisionByZero) => object [("fault", quoted "division_by_zero")]
  | .answer (.tlcFault _ .invalidModulo) => object [("fault", quoted "invalid_modulo")]
  | .answer _ => "null"
  | .stopped .arithmeticOverflow => object [("stopped", quoted "arithmetic_overflow")]
  | .stopped _ | .internalFault _ => "null"

def policies : List (String × IntPolicy) := [("math64", .math64), ("tlc32", .tlc32)]

def policyRows : List String := policies.flatMap fun (name, p) =>
  let xs : List Int := [p.lo, -7, -1, 0, 1, 7, p.hi]
  let ys : List Int := [p.lo, -3, -1, 0, 1, 3, p.hi]
  let s : Site := ⟨.constraint, 0⟩
  xs.flatMap fun x => ys.map fun y =>
    object [("policy", quoted name), ("x", number x), ("y", number y),
      ("add", outcome (p.add s x y)), ("sub", outcome (p.sub s x y)),
      ("mul", outcome (p.mul s x y)), ("div", outcome (p.div s x y)),
      ("mod", outcome (p.mod s x y)), ("neg_x", outcome (p.neg s x))]

def fields : List (Pos × Nat) :=
  [(⟨0, 0, 1⟩, 1), (⟨0, 0, 64⟩, 2 ^ 64 - 1), (⟨0, 60, 4⟩, 5), (⟨1, 63, 1⟩, 0),
    (⟨1, 31, 33⟩, 2 ^ 32), (⟨0, 5, 7⟩, 127), (⟨1, 0, 32⟩, 0)]

/-- Each write starts from alternating bits, so a changed neighbor shows -/
def positionRows : List String := fields.map fun (p, v) =>
  let before : StateWords 2 := fun _ => 0xaaaaaaaaaaaaaaaa
  let after := writePos before p v
  object [("word", toString p.word), ("off", toString p.off), ("width", toString p.width),
    ("value", number v), ("before", list ((List.ofFn before).map (·.toNat))),
    ("after", list ((List.ofFn after).map (·.toNat))), ("read", number (readPos after p))]

def keyParts : List KeyPart :=
  [⟨0, 0, 3, .scalar⟩, ⟨2, 1, 3, .scalar⟩, ⟨0, 0, 2, .bitset 1⟩, ⟨2, 1, 4, .bitset 2⟩]

/-- A member's packed bits and the order key a sparse slot holds for it. `cardinality` is the
size every member of a set part shares, which the layout does not carry -/
def keyRows : List String := keyParts.flatMap fun p => (List.range (2 ^ p.width)).filterMap fun v =>
  let member := 2 ^ p.off * v
  (p.codec.put member).map fun key =>
    object [("key_off", toString p.keyOff), ("off", toString p.off),
      ("width", toString p.width),
      ("cardinality", match p.kind with | .scalar => "null" | .bitset c => toString c),
      ("member", toString member), ("key", toString key)]

def products : List (List Axis) :=
  [[], [⟨1, 0⟩], [⟨-1, 1⟩, ⟨4, 5⟩], [⟨0, 1⟩, ⟨1, 0⟩], [⟨-2, 0⟩, ⟨7, 7⟩, ⟨0, 1⟩]]

def productRows : List String := products.map fun axes =>
  object [("axes", "[" ++ ", ".intercalate (axes.map fun a => list [a.lo, a.hi]) ++ "]"),
    ("rows", "[" ++ ", ".intercalate ((List.range (productSize axes)).filterMap fun i =>
      (seekProduct axes i).map list) ++ "]")]

def all : String := "{\n" ++ ",\n".intercalate [
  "  \"int_policy\": " ++ array policyRows,
  "  \"position\": " ++ array positionRows,
  "  \"sparse_key_part\": " ++ array keyRows,
  "  \"product\": " ++ array productRows] ++ "\n}"

end Vectors

end WarpSpec.Compiled

def main : IO Unit := IO.println WarpSpec.Compiled.Vectors.all
