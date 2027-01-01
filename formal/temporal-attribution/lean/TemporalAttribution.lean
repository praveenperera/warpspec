/-! Temporal rewriting, Büchi expansion and attribution of a counterexample to its property -/
namespace TemporalAttribution

/-! ## Formulas in negation normal form -/

/-- `Tf` of `crates/tableau/src/tf.rs`. Atoms are numbered occurrences -/
inductive Tf where
  | bool (b : Bool)
  | state (a : Nat) (p : Bool)
  | step (a : Nat) (p : Bool)
  | and (xs : List Tf)
  | or (xs : List Tf)
  | always (x : Tf)
  | eventually (x : Tf)

namespace Tf

theorem ind {P : Tf → Prop} (bool : ∀ b, P (.bool b)) (state : ∀ a p, P (.state a p))
    (step : ∀ a p, P (.step a p)) (and : ∀ xs, (∀ x ∈ xs, P x) → P (.and xs))
    (or : ∀ xs, (∀ x ∈ xs, P x) → P (.or xs)) (always : ∀ x, P x → P (.always x))
    (eventually : ∀ x, P x → P (.eventually x)) : ∀ f, P f :=
  @Tf.rec P (fun xs => ∀ x ∈ xs, P x) bool state step and or always eventually
    (fun _ h => nomatch h) (fun _ _ hx hxs _ h => by
      cases h with
      | head => exact hx
      | tail _ h => exact hxs _ h)

mutual
def beq : Tf → Tf → Bool
  | .bool a, .bool b => a == b
  | .state a p, .state b q | .step a p, .step b q => a == b && p == q
  | .and xs, .and ys | .or xs, .or ys => beqs xs ys
  | .always x, .always y | .eventually x, .eventually y => beq x y
  | _, _ => false
def beqs : List Tf → List Tf → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqs xs ys
  | _, _ => false
end

theorem beqs_iff : ∀ xs ys : List Tf, (∀ x ∈ xs, ∀ y, beq x y = true ↔ x = y) →
    (beqs xs ys = true ↔ xs = ys)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [beqs]
  | x :: xs, y :: ys, h => by
    simp [beqs, h x (by simp), beqs_iff xs ys (fun z hz => h z (by simp [hz]))]

theorem beq_iff (x : Tf) : ∀ y, beq x y = true ↔ x = y := by
  induction x using ind with
  | bool | state | step => intro y; cases y <;> simp [beq]
  | and xs ih | or xs ih => intro y; cases y <;> simp [beq, beqs_iff xs _ ih]
  | always x ih | eventually x ih => intro y; cases y <;> simp [beq, ih]

instance : DecidableEq Tf := fun x y => decidable_of_iff _ (beq_iff x y)

mutual
def size : Tf → Nat
  | .bool _ | .state .. | .step .. => 1
  | .and xs | .or xs => 1 + sizes xs
  | .always x | .eventually x => 1 + size x
def sizes : List Tf → Nat
  | [] => 0
  | x :: xs => size x + sizes xs
end

end Tf

/-- The value of every atom at every position of an infinite behavior. A step atom reads the
step out of its position -/
structure Word where
  st : Nat → Nat → Bool
  sp : Nat → Nat → Bool

mutual
def sat (w : Word) : Tf → Nat → Prop
  | .bool b, _ => b = true
  | .state a p, i => w.st i a = p
  | .step a p, i => w.sp i a = p
  | .and xs, i => satAll w xs i
  | .or xs, i => satAny w xs i
  | .always x, i => ∀ j, i ≤ j → sat w x j
  | .eventually x, i => ∃ j, i ≤ j ∧ sat w x j
def satAll (w : Word) : List Tf → Nat → Prop
  | [], _ => True
  | x :: xs, i => sat w x i ∧ satAll w xs i
def satAny (w : Word) : List Tf → Nat → Prop
  | [], _ => False
  | x :: xs, i => sat w x i ∨ satAny w xs i
end

section Sat
variable {w : Word} {i : Nat}

theorem satAll_iff : ∀ {xs}, satAll w xs i ↔ ∀ x ∈ xs, sat w x i
  | [] => by simp [satAll]
  | x :: xs => by simp [satAll, satAll_iff (xs := xs)]
theorem satAny_iff : ∀ {xs}, satAny w xs i ↔ ∃ x ∈ xs, sat w x i
  | [] => by simp [satAny]
  | x :: xs => by simp [satAny, satAny_iff (xs := xs)]

@[simp] theorem sat_bool {b} : sat w (.bool b) i ↔ b = true := by simp [sat]
@[simp] theorem sat_state {a p} : sat w (.state a p) i ↔ w.st i a = p := by simp [sat]
@[simp] theorem sat_step {a p} : sat w (.step a p) i ↔ w.sp i a = p := by simp [sat]
@[simp] theorem sat_and {xs} : sat w (.and xs) i ↔ ∀ x ∈ xs, sat w x i := by
  simp [sat, satAll_iff]
@[simp] theorem sat_or {xs} : sat w (.or xs) i ↔ ∃ x ∈ xs, sat w x i := by
  simp [sat, satAny_iff]
@[simp] theorem sat_always {x} : sat w (.always x) i ↔ ∀ j, i ≤ j → sat w x j := by simp [sat]
@[simp] theorem sat_eventually {x} : sat w (.eventually x) i ↔ ∃ j, i ≤ j ∧ sat w x j := by
  simp [sat]
end Sat

/-! ## Rewrites -/

namespace Tf

/-- `push_uniq` -/
def push (out : List Tf) (x : Tf) : List Tf := if x ∈ out then out else out ++ [x]

/-- `Tf::junction`, with `out` the operands kept so far -/
def junction (conj : Bool) : List Tf → List Tf → Tf
  | [], [] => .bool conj
  | [], [x] => x
  | [], out => if conj then .and out else .or out
  | .bool b :: xs, out => if b = conj then junction conj xs out else .bool b
  | .and ys :: xs, out =>
    junction conj xs (if conj then ys.foldl push out else push out (.and ys))
  | .or ys :: xs, out =>
    junction conj xs (if conj then push out (.or ys) else ys.foldl push out)
  | x :: xs, out => junction conj xs (push out x)

def mkAnd (xs : List Tf) : Tf := junction true xs []
def mkOr (xs : List Tf) : Tf := junction false xs []

/-- `Tf::always`: only an adjacent box collapses -/
def mkAlways : Tf → Tf
  | .always x => .always x
  | x => .always x

def mkEventually : Tf → Tf
  | .eventually x => .eventually x
  | x => .eventually x

mutual
def simplified : Tf → Tf
  | .and xs => mkAnd (simplifiedAll xs)
  | .or xs => mkOr (simplifiedAll xs)
  | .always x => mkAlways (simplified x)
  | .eventually x => mkEventually (simplified x)
  | x => x
def simplifiedAll : List Tf → List Tf
  | [] => []
  | x :: xs => simplified x :: simplifiedAll xs
end

mutual
def neg : Tf → Tf
  | .bool b => .bool !b
  | .state a p => .state a !p
  | .step a p => .step a !p
  | .and xs => mkOr (negAll xs)
  | .or xs => mkAnd (negAll xs)
  | .always x => mkEventually (neg x)
  | .eventually x => mkAlways (neg x)
def negAll : List Tf → List Tf
  | [] => []
  | x :: xs => neg x :: negAll xs
end

mutual
/-- `Tf::ordered_neg` keeps every operand in evaluation order -/
def orderedNeg : Tf → Tf
  | .bool b => .bool !b
  | .state a p => .state a !p
  | .step a p => .step a !p
  | .and xs => .or (orderedNegAll xs)
  | .or xs => .and (orderedNegAll xs)
  | .always x => .eventually (orderedNeg x)
  | .eventually x => .always (orderedNeg x)
def orderedNegAll : List Tf → List Tf
  | [] => []
  | x :: xs => orderedNeg x :: orderedNegAll xs
end

mutual
/-- `Tf::fold` where every atom read has a new number -/
def renumber (st sp : Nat → Nat) : Tf → Tf
  | .bool b => .bool b
  | .state a p => .state (st a) p
  | .step a p => .step (sp a) p
  | .and xs => mkAnd (renumberAll st sp xs)
  | .or xs => mkOr (renumberAll st sp xs)
  | .always x => mkAlways (renumber st sp x)
  | .eventually x => mkEventually (renumber st sp x)
def renumberAll (st sp : Nat → Nat) : List Tf → List Tf
  | [] => []
  | x :: xs => renumber st sp x :: renumberAll st sp xs
end

theorem exists_map {g : Tf → Tf} {xs : List Tf} {P : Tf → Prop} :
    (∃ y ∈ xs.map g, P y) ↔ ∃ x ∈ xs, P (g x) := by
  simp only [List.mem_map]
  exact ⟨fun ⟨_, ⟨x, h, e⟩, p⟩ => ⟨x, h, e ▸ p⟩, fun ⟨x, h, p⟩ => ⟨_, ⟨x, h, rfl⟩, p⟩⟩

theorem simplifiedAll_eq : ∀ xs, simplifiedAll xs = xs.map simplified
  | [] => rfl
  | x :: xs => by simp [simplifiedAll, simplifiedAll_eq xs]
theorem negAll_eq : ∀ xs, negAll xs = xs.map neg
  | [] => rfl
  | x :: xs => by simp [negAll, negAll_eq xs]
theorem orderedNegAll_eq : ∀ xs, orderedNegAll xs = xs.map orderedNeg
  | [] => rfl
  | x :: xs => by simp [orderedNegAll, orderedNegAll_eq xs]
theorem renumberAll_eq (st sp) : ∀ xs, renumberAll st sp xs = xs.map (renumber st sp)
  | [] => rfl
  | x :: xs => by simp [renumberAll, renumberAll_eq st sp xs]

@[simp] theorem mem_push {out x y} : y ∈ push out x ↔ y ∈ out ∨ y = x := by
  unfold push; split
  · constructor
    · exact .inl
    · rintro (h | rfl) <;> assumption
  · simp

theorem mem_pushes {y} : ∀ {ys out : List Tf}, y ∈ ys.foldl push out ↔ y ∈ out ∨ y ∈ ys
  | [], out => by simp
  | x :: ys, out => by simp [mem_pushes (ys := ys), or_assoc]

theorem sat_junction_and {w i} : ∀ xs out,
    sat w (junction true xs out) i ↔ (∀ x ∈ out, sat w x i) ∧ ∀ x ∈ xs, sat w x i := by
  intro xs
  induction xs with
  | nil => intro out; match out with
    | [] | [_] | _ :: _ :: _ => simp [junction]
  | cons x xs ih =>
    intro out
    cases x with
    | bool b => cases b <;> simp [junction, ih]
    | and ys =>
      simp only [junction, ite_true, ih, mem_pushes, List.mem_cons, forall_eq_or_imp, sat_and]
      constructor
      · intro ⟨a, b⟩
        exact ⟨fun x h => a x (.inl h), fun x h => a x (.inr h), b⟩
      · intro ⟨a, b, c⟩
        exact ⟨fun x h => h.elim (a x) (b x), c⟩
    | _ =>
      simp only [junction, ite_true, ih, mem_push, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro ⟨a, b⟩
        exact ⟨fun x h => a x (.inl h), a _ (.inr rfl), b⟩
      · intro ⟨a, b, c⟩
        exact ⟨fun x h => h.elim (a x) (fun e => e ▸ b), c⟩

theorem sat_junction_or {w i} : ∀ xs out,
    sat w (junction false xs out) i ↔ (∃ x ∈ out, sat w x i) ∨ ∃ x ∈ xs, sat w x i := by
  intro xs
  induction xs with
  | nil => intro out; match out with
    | [] | [_] | _ :: _ :: _ => simp [junction]
  | cons x xs ih =>
    intro out
    cases x with
    | bool b => cases b <;> simp [junction, ih]
    | or ys =>
      simp only [junction, Bool.false_eq_true, ite_false, ih, mem_pushes, List.mem_cons,
        or_and_right, exists_or, exists_eq_left, sat_or, or_assoc]
    | _ =>
      simp only [junction, Bool.false_eq_true, ite_false, ih, mem_push, List.mem_cons,
        or_and_right, exists_or, exists_eq_left, or_assoc]

@[simp] theorem sat_mkAnd {w i xs} : sat w (mkAnd xs) i ↔ ∀ x ∈ xs, sat w x i := by
  simp [mkAnd, sat_junction_and]
@[simp] theorem sat_mkOr {w i xs} : sat w (mkOr xs) i ↔ ∃ x ∈ xs, sat w x i := by
  simp [mkOr, sat_junction_or]

/-- `[][]P` is `[]P` -/
theorem always_always {w x i} : sat w (.always (.always x)) i ↔ sat w (.always x) i := by
  simp only [sat_always]
  exact ⟨fun h j ij => h j ij j (Nat.le_refl _), fun h j ij k jk => h k (Nat.le_trans ij jk)⟩

/-- `<><>P` is `<>P` -/
theorem eventually_eventually {w x i} :
    sat w (.eventually (.eventually x)) i ↔ sat w (.eventually x) i := by
  simp only [sat_eventually]
  exact ⟨fun ⟨_, ij, k, jk, h⟩ => ⟨k, Nat.le_trans ij jk, h⟩,
    fun ⟨j, ij, h⟩ => ⟨j, ij, j, Nat.le_refl _, h⟩⟩

@[simp] theorem sat_mkAlways {w x i} : sat w (mkAlways x) i ↔ sat w (.always x) i := by
  cases x with
  | always x => exact always_always.symm
  | _ => rfl
@[simp] theorem sat_mkEventually {w x i} :
    sat w (mkEventually x) i ↔ sat w (.eventually x) i := by
  cases x with
  | eventually x => exact eventually_eventually.symm
  | _ => rfl

/-- Simplification keeps the language, at every position of every behavior -/
theorem sat_simplified (w : Word) (f : Tf) : ∀ i, sat w (simplified f) i ↔ sat w f i := by
  induction f using ind with
  | bool | state | step => intro i; rfl
  | and xs ih =>
    intro i
    simp only [simplified, simplifiedAll_eq, sat_mkAnd, List.forall_mem_map, sat_and]
    exact forall_congr' fun x => forall_congr' fun h => ih x h i
  | or xs ih =>
    intro i
    simp only [simplified, simplifiedAll_eq, sat_mkOr, exists_map, sat_or]
    exact exists_congr fun x => and_congr_right fun h => ih x h i
  | always x ih | eventually x ih => intro i; simp [simplified, ih]

theorem sat_neg (w : Word) (f : Tf) : ∀ i, sat w (neg f) i ↔ ¬ sat w f i := by
  induction f using ind with
  | bool b => intro i; cases b <;> simp [neg]
  | state a p => intro i; cases p <;> simp [neg]
  | step a p => intro i; cases p <;> simp [neg]
  | and xs ih =>
    intro i
    simp only [neg, negAll_eq, sat_mkOr, exists_map, sat_and, Classical.not_forall]
    exact exists_congr fun x =>
      ⟨fun ⟨h, s⟩ => ⟨h, (ih x h i).1 s⟩, fun ⟨h, s⟩ => ⟨h, (ih x h i).2 s⟩⟩
  | or xs ih =>
    intro i
    simp only [neg, negAll_eq, sat_mkAnd, List.forall_mem_map, sat_or, not_exists, not_and]
    exact forall_congr' fun x => forall_congr' fun h => ih x h i
  | always x ih | eventually x ih => intro i; simp [neg, ih]

theorem sat_orderedNeg (w : Word) (f : Tf) : ∀ i, sat w (orderedNeg f) i ↔ ¬ sat w f i := by
  induction f using ind with
  | bool b => intro i; cases b <;> simp [orderedNeg]
  | state a p => intro i; cases p <;> simp [orderedNeg]
  | step a p => intro i; cases p <;> simp [orderedNeg]
  | and xs ih =>
    intro i
    simp only [orderedNeg, orderedNegAll_eq, sat_or, exists_map, sat_and,
      Classical.not_forall]
    exact exists_congr fun x =>
      ⟨fun ⟨h, s⟩ => ⟨h, (ih x h i).1 s⟩, fun ⟨h, s⟩ => ⟨h, (ih x h i).2 s⟩⟩
  | or xs ih =>
    intro i
    simp only [orderedNeg, orderedNegAll_eq, sat_and, List.forall_mem_map, sat_or, not_exists,
      not_and]
    exact forall_congr' fun x => forall_congr' fun h => ih x h i
  | always x ih | eventually x ih => intro i; simp [orderedNeg, ih]

/-- The plan's numbering reads the same atoms as the translation's -/
theorem sat_renumber (w : Word) (st sp : Nat → Nat) (f : Tf) : ∀ i,
    sat w (renumber st sp f) i ↔ sat ⟨fun j a => w.st j (st a), fun j a => w.sp j (sp a)⟩ f i := by
  induction f using ind with
  | bool | state | step => intro i; simp [renumber]
  | and xs ih =>
    intro i
    simp only [renumber, renumberAll_eq, sat_mkAnd, List.forall_mem_map, sat_and]
    exact forall_congr' fun x => forall_congr' fun h => ih x h i
  | or xs ih =>
    intro i
    simp only [renumber, renumberAll_eq, sat_mkOr, exists_map, sat_or]
    exact exists_congr fun x => and_congr_right fun h => ih x h i
  | always x ih | eventually x ih => intro i; simp [renumber, ih]

end Tf

/-! ## Translation -/

/-- A PROPERTY after its names are unfolded and its atoms numbered -/
inductive Formula where
  | bool (b : Bool)
  | state (a : Nat)
  | step (a : Nat)
  | not (x : Formula)
  | and (x y : Formula)
  | or (x y : Formula)
  | always (x : Formula)
  | eventually (x : Formula)
  | leadsTo (x y : Formula)

namespace Formula

def holds (w : Word) : Formula → Nat → Prop
  | bool b, _ => b = true
  | state a, i => w.st i a = true
  | step a, i => w.sp i a = true
  | not x, i => ¬ x.holds w i
  | and x y, i => x.holds w i ∧ y.holds w i
  | or x y, i => x.holds w i ∨ y.holds w i
  | always x, i => ∀ j, i ≤ j → x.holds w j
  | eventually x, i => ∃ j, i ≤ j ∧ x.holds w j
  | leadsTo x y, i => ∀ j, i ≤ j → x.holds w j → ∃ k, j ≤ k ∧ y.holds w k

/-- `Translator::ordered_formula`, which pushes negations to the atoms -/
def ordered : Formula → Tf
  | bool b => .bool b
  | state a => .state a true
  | step a => .step a true
  | not x => x.ordered.orderedNeg
  | and x y => .and [x.ordered, y.ordered]
  | or x y => .or [x.ordered, y.ordered]
  | always x => .always x.ordered
  | eventually x => .eventually x.ordered
  | leadsTo x y => .always (.or [x.ordered.orderedNeg, .eventually y.ordered])

/-- `Translator::formula` -/
def translate (f : Formula) : Tf := f.ordered.simplified

theorem sat_ordered (w : Word) (f : Formula) : ∀ i, sat w f.ordered i ↔ f.holds w i := by
  induction f with
  | leadsTo x y hx hy =>
    intro i
    simp only [ordered, sat_always, sat_or, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, Tf.sat_orderedNeg, sat_eventually, hx, hy, holds]
    exact forall_congr' fun j => forall_congr' fun _ =>
      ⟨fun h p => h.resolve_left (fun n => n p), fun h => Classical.byCases (.inr ∘ h) .inl⟩
  | _ => intro i; simp_all [ordered, holds, Tf.sat_orderedNeg]

theorem sat_translate (w : Word) (f : Formula) (i : Nat) :
    sat w f.translate i ↔ f.holds w i :=
  (Tf.sat_simplified w _ i).trans (sat_ordered w f i)

end Formula

/-! ## Expansion into a generalized Büchi automaton -/

/-- `BTreeSet::insert`. The proofs use the members and the total size alone, so they hold for
every order in which the expansion can take its obligations -/
structure Insert where
  run : Tf → List Tf → List Tf
  mem : ∀ {x y l}, y ∈ run x l ↔ y = x ∨ y ∈ l
  sizes : ∀ x l, Tf.sizes (run x l) ≤ x.size + Tf.sizes l

instance : Inhabited Insert where
  default := {
    run := fun x l => if x ∈ l then l else x :: l
    mem := by intro x y l; split <;> simp_all
    sizes := by intro x l; split <;> simp [Tf.sizes] }

/-- The formulas that hold at a node's position, and those that hold from the next one on -/
structure Node where
  old : List Tf
  next : List Tf

section Expansion
variable (ins : Insert)

def insertNew (old xs new : List Tf) : List Tf :=
  xs.foldl (fun new x => if x ∈ old then new else ins.run x new) new

/-- The nodes that one worklist entry of `expansion` finishes as. A branch that the current
obligations already require is not split -/
def close : Nat → List Tf → List Tf → List Tf → List Node
  | 0, _, _, _ => []
  | _ + 1, [], old, next => [⟨old, next⟩]
  | n + 1, eta :: new, old, next =>
    if eta ∈ old then close n new old next else
    let old' := ins.run eta old
    match eta with
    | .bool b => if b then close n new old' next else []
    | .state a p => if .state a (!p) ∈ old then [] else close n new old' next
    | .step a p => if .step a (!p) ∈ old then [] else close n new old' next
    | .and xs => close n (insertNew ins old xs new) old' next
    | .or xs =>
      if ∃ x ∈ xs, x ∈ old ∨ x ∈ new then close n new old' next
      else xs.flatMap fun x => close n (ins.run x new) old' next
    | .always x =>
      close n (if x ∈ old then new else ins.run x new) old' (ins.run (.always x) next)
    | .eventually x =>
      if x ∈ old ∨ x ∈ new then close n new old' next
      else close n (ins.run x new) old' next ++ close n new old' (ins.run (.eventually x) next)

def expand (new : List Tf) : List Node := close ins (Tf.sizes new + 1) new [] []

/-- What a finished node must hold for each formula it requires -/
def Local (held : Tf → Prop) (next : List Tf) : Tf → Prop
  | .bool b => b = true
  | .state .. | .step .. => True
  | .and xs => ∀ x ∈ xs, held x
  | .or xs => ∃ x ∈ xs, held x
  | .always x => held x ∧ .always x ∈ next
  | .eventually x => held x ∨ .eventually x ∈ next

variable {ins}

theorem Local.mono {P Q : Tf → Prop} {n m : List Tf} (h : ∀ x, P x → Q x) (k : ∀ x ∈ n, x ∈ m) :
    ∀ {f}, Local P n f → Local Q m f
  | .bool _, l => l
  | .state .., _ | .step .., _ => trivial
  | .and _, l => fun x hx => h x (l x hx)
  | .or _, ⟨x, hx, l⟩ => ⟨x, hx, h x l⟩
  | .always _, l => ⟨h _ l.1, k _ l.2⟩
  | .eventually _, l => l.imp (h _) (k _)

theorem mem_insertNew {old y} : ∀ {xs new}, y ∈ insertNew ins old xs new ↔
    y ∈ new ∨ (y ∈ xs ∧ y ∉ old)
  | [], new => by simp [insertNew]
  | x :: xs, new => by
    have ih := mem_insertNew (old := old) (y := y) (xs := xs)
      (new := if x ∈ old then new else ins.run x new)
    unfold insertNew at ih ⊢
    rw [List.foldl_cons, ih, List.mem_cons]
    split
    · next h =>
      constructor
      · exact fun k => k.imp id (fun k => ⟨.inr k.1, k.2⟩)
      · rintro (k | ⟨rfl | k, no⟩)
        · exact .inl k
        · exact absurd h no
        · exact .inr ⟨k, no⟩
    · next h =>
      rw [ins.mem]
      constructor
      · rintro ((rfl | k) | k)
        · exact .inr ⟨.inl rfl, h⟩
        · exact .inl k
        · exact .inr ⟨.inr k.1, k.2⟩
      · rintro (k | ⟨rfl | k, no⟩)
        · exact .inl (.inr k)
        · exact .inl (.inl rfl)
        · exact .inr ⟨k, no⟩

theorem sizes_insertNew (old) : ∀ xs new,
    Tf.sizes (insertNew ins old xs new) ≤ Tf.sizes xs + Tf.sizes new
  | [], new => by simp [insertNew, Tf.sizes]
  | x :: xs, new => by
    have ih := sizes_insertNew old xs (if x ∈ old then new else ins.run x new)
    have := ins.sizes x new
    unfold insertNew at ih ⊢
    rw [List.foldl_cons, Tf.sizes]
    split at ih <;> simp_all <;> omega

/-- The properties of a finished node -/
structure Finished (new old next : List Tf) (q : Node) : Prop where
  held : ∀ g, g ∈ old ∨ g ∈ new → g ∈ q.old
  next : ∀ g ∈ next, g ∈ q.next
  closed : ∀ g ∈ q.old, Local (· ∈ q.old) q.next g

theorem close_finished : ∀ fuel new old next q, q ∈ close ins fuel new old next →
    (∀ g ∈ old, Local (fun x => x ∈ old ∨ x ∈ new) next g) → Finished new old next q := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [close] at h
  | succ fuel ih =>
    intro new old next q h inv
    cases new with
    | nil =>
      simp only [close, List.mem_singleton] at h
      subst h
      exact ⟨by simp, fun _ h => h, fun g hg => (inv g hg).mono (by simp) (fun _ h => h)⟩
    | cons eta new =>
      have go : ∀ new' next', q ∈ close ins fuel new' (ins.run eta old) next' →
          (∀ g ∈ new, g ∈ new' ∨ g ∈ old) → (∀ g ∈ next, g ∈ next') →
          Local (fun x => x ∈ ins.run eta old ∨ x ∈ new') next' eta →
          Finished (eta :: new) old next q := by
        intro new' next' h more later here
        have up : ∀ x, x ∈ old ∨ x ∈ eta :: new → x ∈ ins.run eta old ∨ x ∈ new' := by
          intro x hx
          rw [ins.mem]
          rcases hx with hx | hx
          · exact .inl (.inr hx)
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact .inl (.inl rfl)
            · exact (more x hx).elim .inr (fun h => .inl (.inr h))
        have done := ih new' _ next' q h (fun g hg => by
          rcases ins.mem.1 hg with rfl | hg
          · exact here
          · exact (inv g hg).mono up later)
        exact ⟨fun g hg => done.held g (up g hg), fun g hg => done.next g (later g hg),
          done.closed⟩
      have same : ∀ g ∈ new, g ∈ new ∨ g ∈ old := fun _ => .inl
      have grown : ∀ x, ∀ g ∈ new, g ∈ ins.run x new ∨ g ∈ old :=
        fun _ _ h => .inl (ins.mem.2 (.inr h))
      unfold close at h
      split at h
      · next seen =>
        have done := ih new old next q h (fun g hg => (inv g hg).mono (fun x hx => by
          rcases hx with hx | hx
          · exact .inl hx
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact .inl seen
            · exact .inr hx) (fun _ h => h))
        exact ⟨fun g hg => done.held g (hg.elim .inl fun hg => by
          rcases List.mem_cons.1 hg with rfl | hg
          · exact .inl seen
          · exact .inr hg), done.next, done.closed⟩
      · cases eta with
        | bool b =>
          cases b <;> simp at h
          exact go _ _ h same (fun _ h => h) rfl
        | state a p | step a p =>
          simp only at h
          split at h
          · simp at h
          · exact go _ _ h same (fun _ h => h) trivial
        | and xs =>
          refine go _ _ h (fun g hg => .inl (mem_insertNew.2 (.inl hg))) (fun _ h => h) ?_
          intro x hx
          by_cases seen : x ∈ old
          · exact .inl (ins.mem.2 (.inr seen))
          · exact .inr (mem_insertNew.2 (.inr ⟨hx, seen⟩))
        | or xs =>
          simp only at h
          split at h
          · next req =>
            obtain ⟨x, hx, req⟩ := req
            exact go _ _ h same (fun _ h => h) ⟨x, hx, req.imp (ins.mem.2 ∘ .inr) id⟩
          · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
            exact go _ _ h (grown x) (fun _ h => h) ⟨x, hx, .inr (ins.mem.2 (.inl rfl))⟩
        | always x =>
          refine go _ _ h ?_ (fun _ h => ins.mem.2 (.inr h)) ⟨?_, ins.mem.2 (.inl rfl)⟩
          · split
            · exact same
            · exact grown x
          · split
            · next seen => exact .inl (ins.mem.2 (.inr seen))
            · exact .inr (ins.mem.2 (.inl rfl))
        | eventually x =>
          simp only at h
          split at h
          · next req =>
            exact go _ _ h same (fun _ h => h) (.inl (req.imp (ins.mem.2 ∘ .inr) id))
          · rcases List.mem_append.1 h with h | h
            · exact go _ _ h (grown x) (fun _ h => h) (.inl (.inr (ins.mem.2 (.inl rfl))))
            · exact go _ _ h same (fun _ h => ins.mem.2 (.inr h)) (.inr (ins.mem.2 (.inl rfl)))

/-- A predicate that passes from a formula to its operands -/
structure Inherits (Q : Tf → Prop) : Prop where
  and : ∀ {xs}, Q (.and xs) → ∀ x ∈ xs, Q x
  or : ∀ {xs}, Q (.or xs) → ∀ x ∈ xs, Q x
  always : ∀ {x}, Q (.always x) → Q x
  eventually : ∀ {x}, Q (.eventually x) → Q x

theorem close_inherits {Q} (K : Inherits Q) : ∀ fuel new old next q,
    q ∈ close ins fuel new old next → (∀ g, g ∈ new ∨ g ∈ old ∨ g ∈ next → Q g) →
    ∀ g, g ∈ q.old ∨ g ∈ q.next → Q g := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [close] at h
  | succ fuel ih =>
    intro new old next q h all
    cases new with
    | nil =>
      simp only [close, List.mem_singleton] at h
      subst h
      exact fun g hg => all g (.inr hg)
    | cons eta new =>
      have qe : Q eta := all eta (by simp)
      have qn : ∀ g ∈ new, Q g := fun g hg => all g (by simp [hg])
      have qo : ∀ g ∈ ins.run eta old, Q g := fun g hg => by
        rcases ins.mem.1 hg with rfl | hg
        · exact qe
        · exact all g (by simp [hg])
      have qx : ∀ g ∈ next, Q g := fun g hg => all g (by simp [hg])
      have qi : ∀ x l, Q x → (∀ g ∈ l, Q g) → ∀ g ∈ ins.run x l, Q g := by
        intro x l hx hl g hg
        rcases ins.mem.1 hg with rfl | hg
        · exact hx
        · exact hl g hg
      have go : ∀ new' old' next', q ∈ close ins fuel new' old' next' → (∀ g ∈ new', Q g) →
          (∀ g ∈ old', Q g) → (∀ g ∈ next', Q g) → ∀ g, g ∈ q.old ∨ g ∈ q.next → Q g :=
        fun new' old' next' h a b c => ih new' old' next' q h
          (fun g hg => hg.elim (a g) (fun hg => hg.elim (b g) (c g)))
      unfold close at h
      split at h
      · exact go _ _ _ h qn (fun g hg => all g (by simp [hg])) qx
      · cases eta with
        | bool b => cases b <;> simp at h; exact go _ _ _ h qn qo qx
        | state a p | step a p =>
          simp only at h
          split at h
          · simp at h
          · exact go _ _ _ h qn qo qx
        | and xs =>
          refine go _ _ _ h (fun g hg => ?_) qo qx
          rcases mem_insertNew.1 hg with hg | hg
          · exact qn g hg
          · exact K.and qe g hg.1
        | or xs =>
          simp only at h
          split at h
          · exact go _ _ _ h qn qo qx
          · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
            exact go _ _ _ h (qi x new (K.or qe x hx) qn) qo qx
        | always x =>
          refine go _ _ _ h ?_ qo (qi _ _ qe qx)
          split
          · exact qn
          · exact qi x new (K.always qe) qn
        | eventually x =>
          simp only at h
          split at h
          · exact go _ _ _ h qn qo qx
          · rcases List.mem_append.1 h with h | h
            · exact go _ _ _ h (qi x new (K.eventually qe) qn) qo qx
            · exact go _ _ _ h qn qo (qi _ _ qe qx)

/-- A node that a behavior satisfies at position `i`, which keeps each promise the position
fulfills -/
structure Fits (w : Word) (i : Nat) (q : Node) : Prop where
  old : ∀ g ∈ q.old, sat w g i
  next : ∀ g ∈ q.next, sat w g (i + 1)
  promise : ∀ x, .eventually x ∈ q.old → sat w x i → x ∈ q.old

theorem Tf.size_pos : ∀ f : Tf, 0 < f.size
  | .bool _ | .state .. | .step .. => Nat.one_pos
  | .and _ | .or _ | .always _ | .eventually _ => by simp only [Tf.size]; omega

theorem Tf.size_le {x : Tf} : ∀ {xs}, x ∈ xs → x.size ≤ Tf.sizes xs
  | y :: ys, h => by
    simp only [Tf.sizes]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := Tf.size_le h; omega

theorem close_fits {w : Word} {i : Nat} : ∀ fuel new old next, Tf.sizes new < fuel →
    (∀ g ∈ new, sat w g i) → (∀ g ∈ old, sat w g i) → (∀ g ∈ next, sat w g (i + 1)) →
    (∀ x, .eventually x ∈ old → sat w x i → x ∈ old ∨ x ∈ new) →
    ∃ q ∈ close ins fuel new old next, Fits w i q := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro new old next room hn ho hx promise
    cases new with
    | nil => exact ⟨⟨old, next⟩, by simp [close], ho, hx, by simpa using promise⟩
    | cons eta new =>
      have he : sat w eta i := hn eta (by simp)
      have hn' : ∀ g ∈ new, sat w g i := fun g hg => hn g (by simp [hg])
      have ho' : ∀ g ∈ ins.run eta old, sat w g i := fun g hg => by
        rcases ins.mem.1 hg with rfl | hg
        · exact he
        · exact ho g hg
      have pos := eta.size_pos
      simp only [Tf.sizes] at room
      -- the obligations left over still hold every fulfilled promise
      have keep : ∀ new' : List Tf, (∀ g ∈ new, g ∈ new' ∨ g ∈ old) →
          (∀ x, eta = .eventually x → sat w x i → x ∈ ins.run eta old ∨ x ∈ new') →
          ∀ x, .eventually x ∈ ins.run eta old → sat w x i → x ∈ ins.run eta old ∨ x ∈ new' := by
        intro new' more here x hev sx
        rcases ins.mem.1 hev with e | hev
        · exact here x e.symm sx
        · rcases promise x hev sx with h | h
          · exact .inl (ins.mem.2 (.inr h))
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inl (ins.mem.2 (.inl rfl))
            · exact (more x h).elim .inr (fun h => .inl (ins.mem.2 (.inr h)))
      have same : ∀ g ∈ new, g ∈ new ∨ g ∈ old := fun _ => .inl
      have grown : ∀ x, ∀ g ∈ new, g ∈ ins.run x new ∨ g ∈ old :=
        fun _ _ h => .inl (ins.mem.2 (.inr h))
      have hi : ∀ x, sat w x i → ∀ g ∈ ins.run x new, sat w g i := by
        intro x sx g hg
        rcases ins.mem.1 hg with rfl | hg
        · exact sx
        · exact hn' g hg
      unfold close
      split
      · next seen =>
        refine ih _ _ _ (by omega) hn' ho hx (fun x hev sx => ?_)
        rcases promise x hev sx with h | h
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl seen
          · exact .inr h
      · cases eta with
        | bool b =>
          simp only [sat_bool] at he; subst he
          exact ih _ _ _ (by omega) hn' ho' hx (keep _ same (by simp))
        | state a p | step a p =>
          simp only
          split
          · next no =>
            exact absurd (ho _ no) (by simp only [sat_state, sat_step] at he ⊢; simp [he])
          · exact ih _ _ _ (by omega) hn' ho' hx (keep _ same (by simp))
        | and xs =>
          have := sizes_insertNew (ins := ins) old xs new
          simp only [Tf.size] at room
          refine ih _ _ _ (by omega) (fun g hg => ?_) ho' hx
            (keep _ (fun g hg => .inl (mem_insertNew.2 (.inl hg))) (by simp))
          rcases mem_insertNew.1 hg with hg | hg
          · exact hn' g hg
          · exact sat_and.1 he g hg.1
        | or xs =>
          simp only
          split
          · exact ih _ _ _ (by omega) hn' ho' hx (keep _ same (by simp))
          · obtain ⟨x, hx', sx⟩ := sat_or.1 he
            have small := Tf.size_le hx'
            have := ins.sizes x new
            simp only [Tf.size] at room
            obtain ⟨q, hq, fit⟩ := ih (ins.run x new) _ next (by omega) (hi x sx) ho' hx
              (keep _ (grown x) (by simp))
            exact ⟨q, List.mem_flatMap.2 ⟨x, hx', hq⟩, fit⟩
        | always x =>
          have now := sat_always.1 he i (Nat.le_refl _)
          have := ins.sizes x new
          simp only [Tf.size] at room
          refine ih _ _ _ ?_ ?_ ho' (fun g hg => ?_) (keep _ ?_ (by simp))
          · split <;> omega
          · split
            · exact hn'
            · exact hi x now
          · rcases ins.mem.1 hg with rfl | hg
            · exact sat_always.2 fun j ij => sat_always.1 he j (by omega)
            · exact hx g hg
          · split
            · exact same
            · exact grown x
        | eventually x =>
          simp only
          split
          · next req =>
            refine ih _ _ _ (by omega) hn' ho' hx (keep _ same (fun y e _ => ?_))
            cases e
            exact req.imp (ins.mem.2 ∘ .inr) id
          · have := ins.sizes x new
            simp only [Tf.size] at room
            by_cases sx : sat w x i
            · obtain ⟨q, hq, fit⟩ := ih (ins.run x new) _ next (by omega) (hi x sx) ho' hx
                (keep _ (grown x) (fun y e _ => by cases e; exact .inr (ins.mem.2 (.inl rfl))))
              exact ⟨q, List.mem_append.2 (.inl hq), fit⟩
            · obtain ⟨q, hq, fit⟩ := ih new _ (ins.run (.eventually x) next) (by omega) hn' ho'
                (fun g hg => by
                  rcases ins.mem.1 hg with rfl | hg
                  · obtain ⟨j, ij, sj⟩ := sat_eventually.1 he
                    refine sat_eventually.2 ⟨j, ?_, sj⟩
                    rcases Nat.lt_or_ge i j with h | h
                    · exact h
                    · exact absurd (Nat.le_antisymm ij h ▸ sj) sx
                  · exact hx g hg)
                (keep _ same (fun y e sy => by cases e; exact absurd sy sx))
              exact ⟨q, List.mem_append.2 (.inr hq), fit⟩

mutual
/-- `Tf::eventualities` -/
def evs : Tf → List Tf
  | .eventually x => .eventually x :: evs x
  | .always x => evs x
  | .and xs | .or xs => evsAll xs
  | _ => []
def evsAll : List Tf → List Tf
  | [] => []
  | x :: xs => evs x ++ evsAll xs
end

theorem mem_evsAll {e} : ∀ {xs}, e ∈ evsAll xs ↔ ∃ x ∈ xs, e ∈ evs x
  | [] => by simp [evsAll]
  | x :: xs => by simp [evsAll, mem_evsAll (xs := xs)]

theorem evs_inherits (f : Tf) : Inherits (fun g => ∀ e ∈ evs g, e ∈ evs f) where
  and h x hx e he := h e (by simpa [evs] using mem_evsAll.2 ⟨x, hx, he⟩)
  or h x hx e he := h e (by simpa [evs] using mem_evsAll.2 ⟨x, hx, he⟩)
  always h e he := h e (by simpa [evs] using he)
  eventually h e he := h e (by simp [evs, he])

/-- The nodes in the acceptance set of the promise `<>x` -/
def Node.keeps (q : Node) (x : Tf) : Prop := .eventually x ∉ q.old ∨ x ∈ q.old

/-- An accepting run of `expansion f` over a behavior -/
structure Run (ins : Insert) (f : Tf) (w : Word) (q : Nat → Node) : Prop where
  init : q 0 ∈ expand ins [f]
  succ : ∀ i, q (i + 1) ∈ expand ins (q i).next
  state : ∀ i a p, .state a p ∈ (q i).old → w.st i a = p
  step : ∀ i a p, .step a p ∈ (q i).old → w.sp i a = p
  accept : ∀ x, .eventually x ∈ evs f → ∀ i, ∃ j, i ≤ j ∧ (q j).keeps x

theorem Run.sound {f w q} (r : Run ins f w q) : sat w f 0 := by
  have fin : ∀ i, ∃ new, (∀ g ∈ new, g ∈ (q i).old) ∧
      (∀ g ∈ (q i).old, Local (· ∈ (q i).old) (q i).next g) ∧ (i = 0 → f ∈ new) ∧
      (∀ j, i = j + 1 → new = (q j).next) := by
    intro i
    cases i with
    | zero =>
      have h := close_finished _ _ _ _ _ r.init (by simp)
      exact ⟨[f], fun g hg => h.held g (.inr hg), h.closed, by simp, by simp⟩
    | succ i =>
      have h := close_finished _ _ _ _ _ (r.succ i) (by simp)
      exact ⟨_, fun g hg => h.held g (.inr hg), h.closed, by simp, by simp⟩
  have here : ∀ i, ∀ g ∈ (q i).old, Local (· ∈ (q i).old) (q i).next g := fun i =>
    let ⟨_, _, h, _⟩ := fin i; h
  have move : ∀ i, ∀ g ∈ (q i).next, g ∈ (q (i + 1)).old := fun i g hg =>
    let ⟨_, h, _, _, e⟩ := fin (i + 1); h g (e i rfl ▸ hg)
  have promised : ∀ i, ∀ g, g ∈ (q i).old ∨ g ∈ (q i).next → ∀ e ∈ evs g, e ∈ evs f := by
    intro i
    induction i with
    | zero => exact close_inherits (evs_inherits f) _ _ _ _ _ r.init (by simp)
    | succ i ih =>
      refine close_inherits (evs_inherits f) _ _ _ _ _ (r.succ i) (fun g hg => ?_)
      simp only [List.not_mem_nil, or_false] at hg
      exact ih g (.inr hg)
  have truth : ∀ g : Tf, ∀ i, g ∈ (q i).old → sat w g i := by
    intro g
    induction g using Tf.ind with
    | bool b => intro i h; exact sat_bool.2 (here i _ h)
    | state a p => intro i h; exact sat_state.2 (r.state i a p h)
    | step a p => intro i h; exact sat_step.2 (r.step i a p h)
    | and xs ih => intro i h; exact sat_and.2 fun x hx => ih x hx i (here i _ h x hx)
    | or xs ih =>
      intro i h
      obtain ⟨x, hx, k⟩ := here i _ h
      exact sat_or.2 ⟨x, hx, ih x hx i k⟩
    | always x ih =>
      intro i h
      have stay : ∀ k, .always x ∈ (q (i + k)).old := by
        intro k
        induction k with
        | zero => exact h
        | succ k ih => exact move _ _ (here _ _ ih).2
      refine sat_always.2 fun j ij => ih j ?_
      have := (here _ _ (stay (j - i))).1
      rwa [Nat.add_sub_cancel' ij] at this
    | eventually x ih =>
      intro i h
      apply Classical.byContradiction
      intro no
      have never : ∀ j, i ≤ j → x ∉ (q j).old := fun j ij hx =>
        no (sat_eventually.2 ⟨j, ij, ih j hx⟩)
      have stay : ∀ k, .eventually x ∈ (q (i + k)).old := by
        intro k
        induction k with
        | zero => exact h
        | succ k ih => exact move _ _ ((here _ _ ih).resolve_left (never _ (by omega)))
      obtain ⟨j, ij, k⟩ := r.accept x (promised i _ (.inl h) _ (by simp [evs])) i
      have ev := stay (j - i)
      rw [Nat.add_sub_cancel' ij] at ev
      exact k.elim (· ev) (never j ij)
  obtain ⟨_, h, _, e, _⟩ := fin 0
  exact truth f 0 (h f (e rfl))

theorem Run.complete {f w} (h : sat w f 0) : ∃ q, Run ins f w q := by
  obtain ⟨q0, m0, f0⟩ := close_fits (ins := ins) (w := w) (i := 0) (Tf.sizes [f] + 1) [f] [] []
    (by omega) (by simpa using h) (by simp) (by simp) (by simp)
  have step : ∀ i (q : {q // Fits w i q}), ∃ r : {r // Fits w (i + 1) r},
      r.1 ∈ expand ins q.1.next := by
    intro i q
    obtain ⟨r, m, f⟩ := close_fits (ins := ins) (Tf.sizes q.1.next + 1) q.1.next [] []
      (by omega) q.2.next (by simp) (by simp) (by simp)
    exact ⟨⟨r, f⟩, m⟩
  let run : (i : Nat) → {q // Fits w i q} := fun i =>
    Nat.rec ⟨q0, f0⟩ (fun i q => Classical.choose (step i q)) i
  refine ⟨fun i => (run i).1, m0, fun i => Classical.choose_spec (step i (run i)), ?_, ?_, ?_⟩
  · exact fun i a p h => sat_state.1 ((run i).2.old _ h)
  · exact fun i a p h => sat_step.1 ((run i).2.old _ h)
  · intro x _ i
    by_cases ev : .eventually x ∈ (run i).1.old
    · obtain ⟨j, ij, sx⟩ := sat_eventually.1 ((run i).2.old _ ev)
      refine ⟨j, ij, ?_⟩
      by_cases ev : .eventually x ∈ (run j).1.old
      · exact .inr ((run j).2.promise x ev sx)
      · exact .inl ev
    · exact ⟨i, Nat.le_refl _, .inl ev⟩

/-- The expansion accepts the behaviors of its formula and no others -/
theorem expansion_iff (ins : Insert) (f : Tf) (w : Word) : (∃ q, Run ins f w q) ↔ sat w f 0 :=
  ⟨fun ⟨_, r⟩ => r.sound, Run.complete⟩

end Expansion

/-! ## Acceptance sets -/

/-- `Tableau::accept` over nodes `0..n`: a set of every node and a repeated set are left out -/
def acceptSets (n : Nat) (keeps : Tf → Nat → Bool) : List Tf → List (List Nat)
  | [] => []
  | e :: es =>
    let set := (List.range n).filter (keeps e)
    let rest := acceptSets n keeps es
    if set.length < n ∧ set ∉ rest then set :: rest else rest

theorem acceptSets_wellFormed {n keeps} : ∀ {es set}, set ∈ acceptSets n keeps es →
    ∀ q ∈ set, q < n
  | e :: es, set, h, q, hq => by
    unfold acceptSets at h
    simp only at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_range.1 (List.mem_filter.1 hq).1
      · exact acceptSets_wellFormed h q hq
    · exact acceptSets_wellFormed h q hq

/-- Leaving those sets out changes no run's acceptance -/
theorem acceptSets_iff {n keeps} {q : Nat → Nat} (bound : ∀ i, q i < n) : ∀ es,
    (∀ set ∈ acceptSets n keeps es, ∀ i, ∃ j, i ≤ j ∧ q j ∈ set) ↔
      ∀ e ∈ es, ∀ i, ∃ j, i ≤ j ∧ keeps e (q j) = true
  | [] => by simp [acceptSets]
  | e :: es => by
    have ih := acceptSets_iff (keeps := keeps) bound es
    have set : ∀ j, q j ∈ (List.range n).filter (keeps e) ↔ keeps e (q j) = true := fun j => by
      simp [List.mem_filter, bound j]
    unfold acceptSets
    simp only [List.mem_cons, forall_eq_or_imp]
    split
    · simp only [List.mem_cons, forall_eq_or_imp, ih, set]
    · next h =>
      rw [ih]
      refine ⟨fun k => ⟨?_, k⟩, fun k => k.2⟩
      by_cases dup : (List.range n).filter (keeps e) ∈ acceptSets n keeps es
      · simpa only [set] using ih.2 k _ dup
      · have full : ((List.range n).filter (keeps e)).length = (List.range n).length := by
          have := List.length_filter_le (keeps e) (List.range n)
          simp only [List.length_range] at this ⊢
          have : ¬ _ < n := fun lt => h ⟨lt, dup⟩
          omega
        have all := List.length_filter_eq_length_iff.1 full
        exact fun i => ⟨i, Nat.le_refl _, all _ (List.mem_range.2 (bound i))⟩

/-! ## The automaton of `[]<>` and `<>[]` terms -/

namespace Tf

mutual
/-- `to_dnf`: a temporal part is a leaf -/
def dnf : Tf → List (List Tf)
  | .bool b => if b then [[]] else []
  | .or xs => dnfAny xs
  | .and xs => dnfAll xs [[]]
  | x => [[x]]
def dnfAny : List Tf → List (List Tf)
  | [] => []
  | x :: xs => dnf x ++ dnfAny xs
def dnfAll : List Tf → List (List Tf) → List (List Tf)
  | [], acc => acc
  | x :: xs, acc => dnfAll xs (acc.flatMap fun a => (dnf x).map fun b => b.foldl push a)
end

def cubesHold (w : Word) (i : Nat) (cubes : List (List Tf)) : Prop :=
  ∃ c ∈ cubes, ∀ t ∈ c, sat w t i

theorem dnfAny_iff {w i} : ∀ {xs}, (∀ x ∈ xs, cubesHold w i (dnf x) ↔ sat w x i) →
    (cubesHold w i (dnfAny xs) ↔ ∃ x ∈ xs, sat w x i)
  | [], _ => by simp [cubesHold, dnfAny]
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs := dnfAny_iff (fun y hy => h y (by simp [hy]) : ∀ y ∈ xs, _)
    simp only [List.mem_cons, exists_eq_or_imp, ← hx, ← hxs]
    simp only [cubesHold, dnfAny, List.mem_append, or_and_right, exists_or]

theorem dnfAll_iff {w i} : ∀ {xs acc}, (∀ x ∈ xs, cubesHold w i (dnf x) ↔ sat w x i) →
    (cubesHold w i (dnfAll xs acc) ↔ cubesHold w i acc ∧ ∀ x ∈ xs, sat w x i)
  | [], acc, _ => by simp [dnfAll]
  | x :: xs, acc, h => by
    have hx := h x (by simp)
    rw [dnfAll, dnfAll_iff (fun y hy => h y (by simp [hy]))]
    simp only [List.mem_cons, forall_eq_or_imp, ← and_assoc, ← hx]
    refine and_congr_left fun _ => ?_
    simp only [cubesHold, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, s⟩
      exact ⟨⟨a, ha, fun t ht => s t (mem_pushes.2 (.inl ht))⟩,
        ⟨b, hb, fun t ht => s t (mem_pushes.2 (.inr ht))⟩⟩
    · rintro ⟨⟨a, ha, sa⟩, ⟨b, hb, sb⟩⟩
      exact ⟨_, ⟨a, ha, b, hb, rfl⟩, fun t ht => (mem_pushes.1 ht).elim (sa t) (sb t)⟩

theorem dnf_iff (w : Word) (i : Nat) (f : Tf) : cubesHold w i (dnf f) ↔ sat w f i := by
  induction f using ind with
  | bool b => cases b <;> simp [cubesHold, dnf]
  | state | step | always | eventually => simp [cubesHold, dnf]
  | and xs ih => rw [dnf, dnfAll_iff ih, sat_and]; simp [cubesHold]
  | or xs ih => rw [dnf, dnfAny_iff ih, sat_or]

end Tf

/-- One disjunct of a formula that `Tf::tableau_free` accepts: each `[]<>A` and each `<>[]B` -/
structure Term where
  often : List Tf
  settle : List Tf

def Term.formula (t : Term) : Tf :=
  .and (t.often.map (.always ∘ .eventually) ++ t.settle.map (.eventually ∘ .always))

/-- `lits` is a cube of the kept promise joined, once settled, with one of every `<>[]B` -/
structure PromiseNode where
  lits : List Tf
  keeps : Option Tf
  settled : Bool

namespace Term
variable (t : Term)

/-- The nodes with no literal, then those of the cubes of each A -/
def free : List PromiseNode :=
  ⟨[], none, false⟩ :: t.often.flatMap fun a => (a.dnf).map fun c => ⟨c, some a, false⟩

def settledNodes : List PromiseNode :=
  (Tf.mkAnd t.settle).dnf.flatMap fun b => t.free.map fun n => ⟨b ++ n.lits, n.keeps, true⟩

/-- `literals` drops a node that holds a literal and its negation. No behavior reads one, so
the model keeps it -/
def nodes : List PromiseNode :=
  t.free ++ if t.settle.isEmpty then [] else t.settledNodes

structure Run (w : Word) (q : Nat → PromiseNode) : Prop where
  node : ∀ i, q i ∈ t.nodes
  succ : ∀ i, (q i).settled = true → (q (i + 1)).settled = true
  reads : ∀ i, ∀ l ∈ (q i).lits, sat w l i
  often : ∀ a ∈ t.often, ∀ i, ∃ j, i ≤ j ∧ (q j).keeps = some a
  settle : t.settle ≠ [] → ∀ i, ∃ j, i ≤ j ∧ (q j).settled = true

variable {t}

theorem sat_formula {w : Word} : sat w t.formula 0 ↔
    (∀ a ∈ t.often, ∀ i, ∃ j, i ≤ j ∧ sat w a j) ∧
      ∀ b ∈ t.settle, ∃ n, ∀ j, n ≤ j → sat w b j := by
  simp only [formula, sat_and, List.mem_append, List.mem_map, or_imp, forall_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp, sat_always,
    sat_eventually, Nat.zero_le, true_and, forall_const]

theorem free_keeps {w : Word} {i : Nat} {n : PromiseNode} (h : n ∈ t.free) {a : Tf}
    (k : n.keeps = some a) (s : ∀ l ∈ n.lits, sat w l i) : sat w a i := by
  rcases List.mem_cons.1 h with rfl | h
  · cases k
  · obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    cases k
    exact (Tf.dnf_iff w i _).1 ⟨c, hc, s⟩

theorem free_unsettled {n : PromiseNode} (h : n ∈ t.free) : n.settled = false := by
  rcases List.mem_cons.1 h with rfl | h
  · rfl
  · obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    rfl

theorem node_keeps {w : Word} {i : Nat} {n : PromiseNode} (h : n ∈ t.nodes) {a : Tf}
    (k : n.keeps = some a) (s : ∀ l ∈ n.lits, sat w l i) : sat w a i := by
  rcases List.mem_append.1 h with h | h
  · exact free_keeps h k s
  · split at h
    · simp at h
    · obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
      exact free_keeps hm k fun l hl => s l (by simp [hl])

theorem node_settled {w : Word} {i : Nat} {n : PromiseNode} (h : n ∈ t.nodes)
    (k : n.settled = true) (s : ∀ l ∈ n.lits, sat w l i) : ∀ b ∈ t.settle, sat w b i := by
  rcases List.mem_append.1 h with h | h
  · rw [free_unsettled h] at k; cases k
  · split at h
    · simp at h
    · obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
      obtain ⟨m, _, rfl⟩ := List.mem_map.1 h
      exact Tf.sat_mkAnd.1 ((Tf.dnf_iff w i _).1 ⟨b, hb, fun l hl => s l (by simp [hl])⟩)

theorem Run.sound {w q} (r : t.Run w q) : sat w t.formula 0 := by
  refine sat_formula.2 ⟨fun a ha i => ?_, fun b hb => ?_⟩
  · obtain ⟨j, ij, k⟩ := r.often a ha i
    exact ⟨j, ij, node_keeps (r.node j) k (r.reads j)⟩
  · obtain ⟨n, _, k⟩ := r.settle (List.ne_nil_of_mem hb) 0
    have stay : ∀ d, (q (n + d)).settled = true := by
      intro d
      induction d with
      | zero => exact k
      | succ d ih => exact r.succ _ ih
    refine ⟨n, fun j nj => ?_⟩
    have := stay (j - n)
    rw [Nat.add_sub_cancel' nj] at this
    exact node_settled (r.node j) this (r.reads j) b hb

/-- One node keeps one promise, so a run serves the promises in turn. The pointer moves past a
promise when the behavior fulfills it -/
noncomputable def turn (w : Word) (often : List Tf) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    open Classical in
    if ∃ a, often[turn w often i % often.length]? = some a ∧ sat w a i then turn w often i + 1
    else turn w often i

theorem turn_serves {w : Word} {often : List Tf} (pos : 0 < often.length)
    (h : ∀ a ∈ often, ∀ i, ∃ j, i ≤ j ∧ sat w a j) : ∀ d i, ∃ j, i ≤ j ∧
      turn w often j = turn w often i + d ∧
      ∃ a, often[turn w often j % often.length]? = some a ∧ sat w a j := by
  have first : ∀ gap i j, j = i + gap →
      (∃ a, often[turn w often i % often.length]? = some a ∧ sat w a j) →
      ∃ k, i ≤ k ∧ turn w often k = turn w often i ∧
        ∃ a, often[turn w often k % often.length]? = some a ∧ sat w a k := by
    intro gap
    induction gap with
    | zero => intro i j e s; cases e; exact ⟨i, Nat.le_refl _, rfl, s⟩
    | succ gap ih =>
      intro i j e s
      by_cases now : ∃ a, often[turn w often i % often.length]? = some a ∧ sat w a i
      · exact ⟨i, Nat.le_refl _, rfl, now⟩
      · have eq : turn w often (i + 1) = turn w often i := by rw [turn, ite_eq_right now]
        obtain ⟨k, ik, tk, sk⟩ := ih (i + 1) j (by omega) (by rwa [eq])
        exact ⟨k, by omega, tk.trans eq, sk⟩
  have next : ∀ i, ∃ j, i ≤ j ∧ turn w often j = turn w often i ∧
      ∃ a, often[turn w often j % often.length]? = some a ∧ sat w a j := by
    intro i
    have lt := Nat.mod_lt (turn w often i) pos
    obtain ⟨j, ij, s⟩ := h _ (List.getElem_mem lt) i
    exact first (j - i) i j (by omega) ⟨_, List.getElem?_eq_getElem lt, s⟩
  intro d
  induction d with
  | zero => exact next
  | succ d ih =>
    intro i
    obtain ⟨j, ij, tj, sj⟩ := next i
    have eq : turn w often (j + 1) = turn w often j + 1 := by rw [turn, ite_eq_left sj]
    obtain ⟨k, jk, tk, sk⟩ := ih (j + 1)
    exact ⟨k, by omega, by omega, sk⟩

theorem Run.complete {w : Word} (h : sat w t.formula 0) : ∃ q, t.Run w q := by
  obtain ⟨often, settle⟩ := sat_formula.1 h
  -- one bound past which every `<>[]B` has settled
  have bound : ∀ bs : List Tf, (∀ b ∈ bs, ∃ n, ∀ j, n ≤ j → sat w b j) →
      ∃ n, ∀ j, n ≤ j → ∀ b ∈ bs, sat w b j := by
    intro bs
    induction bs with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons b bs ih =>
      intro h
      obtain ⟨n, hn⟩ := h b (by simp)
      obtain ⟨m, hm⟩ := ih fun c hc => h c (by simp [hc])
      refine ⟨n + m, fun j nj c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hn j (by omega)
      · exact hm j (by omega) c hc
  obtain ⟨n, settled⟩ := bound t.settle settle
  -- the free node of position i, which keeps the promise whose turn it is
  have pick : ∀ i, ∃ m ∈ t.free, (∀ l ∈ m.lits, sat w l i) ∧
      ∀ a, t.often[turn w t.often i % t.often.length]? = some a → sat w a i →
        m.keeps = some a := by
    intro i
    by_cases now : ∃ a, t.often[turn w t.often i % t.often.length]? = some a ∧ sat w a i
    · obtain ⟨a, ha, sa⟩ := now
      obtain ⟨c, hc, sc⟩ := (Tf.dnf_iff w i a).2 sa
      refine ⟨⟨c, some a, false⟩, List.mem_cons_of_mem _ (List.mem_flatMap.2
        ⟨a, List.mem_of_getElem? ha, List.mem_map.2 ⟨c, hc, rfl⟩⟩), sc, ?_⟩
      intro b hb _
      rw [ha] at hb; exact hb
    · exact ⟨⟨[], none, false⟩, List.mem_cons_self, by simp,
        fun a ha sa => absurd ⟨a, ha, sa⟩ now⟩
  have node : ∀ i, ∃ m ∈ t.nodes, (∀ l ∈ m.lits, sat w l i) ∧
      (∀ a, t.often[turn w t.often i % t.often.length]? = some a → sat w a i →
        m.keeps = some a) ∧ (m.settled = true ↔ t.settle ≠ [] ∧ n ≤ i) := by
    intro i
    obtain ⟨m, hm, sm, km⟩ := pick i
    by_cases late : t.settle ≠ [] ∧ n ≤ i
    · obtain ⟨c, hc, sc⟩ := (Tf.dnf_iff w i _).2 (Tf.sat_mkAnd.2 (settled i late.2))
      refine ⟨⟨c ++ m.lits, m.keeps, true⟩, ?_, ?_, km, by simp [late]⟩
      · refine List.mem_append.2 (.inr ?_)
        rw [ite_eq_right (by simpa using late.1)]
        exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨m, hm, rfl⟩⟩
      · exact fun l hl => (List.mem_append.1 hl).elim (sc l) (sm l)
    · exact ⟨m, List.mem_append.2 (.inl hm), sm, km, by simp [free_unsettled hm, late]⟩
  refine ⟨fun i => Classical.choose (node i), fun i => (Classical.choose_spec (node i)).1,
    ?_, fun i => (Classical.choose_spec (node i)).2.1, ?_, ?_⟩
  · intro i s
    have := ((Classical.choose_spec (node i)).2.2.2).1 s
    exact ((Classical.choose_spec (node (i + 1))).2.2.2).2 ⟨this.1, by omega⟩
  · intro a ha i
    obtain ⟨k, hk, ek⟩ := List.getElem_of_mem ha
    have pos : 0 < t.often.length := by omega
    -- go on until the turn is k's
    have reach : ∃ d, (turn w t.often i + d) % t.often.length = k := by
      refine ⟨(t.often.length - turn w t.often i % t.often.length) + k, ?_⟩
      have lt := Nat.mod_lt (turn w t.often i) pos
      have split := Nat.div_add_mod (turn w t.often i) t.often.length
      have : turn w t.often i + ((t.often.length - turn w t.often i % t.often.length) + k) =
          k + t.often.length * (turn w t.often i / t.often.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    obtain ⟨d, hd⟩ := reach
    obtain ⟨j, ij, tj, b, hb, sb⟩ := turn_serves pos often d i
    refine ⟨j, ij, (Classical.choose_spec (node j)).2.2.1 a ?_ ?_⟩
    · rw [tj, hd, List.getElem?_eq_getElem hk, ek]
    · rw [tj, hd, List.getElem?_eq_getElem hk, ek] at hb
      cases hb; exact sb
  · intro some i
    exact ⟨n + i, by omega, ((Classical.choose_spec (node (n + i))).2.2.2).2 ⟨some, by omega⟩⟩

/-- A run stays in the nodes of one term, so the automaton accepts the disjunction -/
theorem promise_iff (terms : List Term) (w : Word) :
    (∃ t ∈ terms, ∃ q, Run t w q) ↔ sat w (.or (terms.map Term.formula)) 0 := by
  simp only [sat_or, List.mem_map]
  constructor
  · rintro ⟨t, ht, _, r⟩
    exact ⟨_, ⟨t, ht, rfl⟩, r.sound⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, s⟩
    exact ⟨t, ht, Run.complete s⟩

end Term

namespace Tf

/-- A conjunct that `promise_automaton` reads -/
def Promise : Tf → Prop
  | .always (.eventually _) | .eventually (.always _) => True
  | _ => False

mutual
/-- `Tf::tableau_free`, less its bound on what `<>` and `[]` may hold inside a promise -/
def TableauFree : Tf → Prop
  | .bool _ => True
  | .and xs | .or xs => TableauFreeAll xs
  | x => Promise x
def TableauFreeAll : List Tf → Prop
  | [] => True
  | x :: xs => TableauFree x ∧ TableauFreeAll xs
end

theorem tableauFreeAll_iff : ∀ {xs}, TableauFreeAll xs ↔ ∀ x ∈ xs, TableauFree x
  | [] => by simp [TableauFreeAll]
  | x :: xs => by simp [TableauFreeAll, tableauFreeAll_iff (xs := xs)]

theorem dnf_promises (f : Tf) : TableauFree f → ∀ c ∈ dnf f, ∀ t ∈ c, Promise t := by
  induction f using ind with
  | bool b => cases b <;> simp [dnf]
  | state | step => intro h; simp [TableauFree, Promise] at h
  | always | eventually => intro h; simpa [dnf, TableauFree] using h
  | or xs ih =>
    intro h
    replace h := tableauFreeAll_iff.1 (by simpa [TableauFree] using h)
    rw [dnf]
    induction xs with
    | nil => simp [dnfAny]
    | cons x xs k =>
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact ih x (by simp) (h x (by simp)) c hc
      · exact k (fun y hy => ih y (by simp [hy])) (fun y hy => h y (by simp [hy])) c hc
  | and xs ih =>
    intro h
    replace h := tableauFreeAll_iff.1 (by simpa [TableauFree] using h)
    rw [dnf]
    suffices ∀ acc : List (List Tf), (∀ c ∈ acc, ∀ t ∈ c, Promise t) →
        ∀ c ∈ dnfAll xs acc, ∀ t ∈ c, Promise t from this [[]] (by simp)
    induction xs with
    | nil => intro acc ha; exact ha
    | cons x xs k =>
      intro acc ha
      refine k (fun y hy => ih y (by simp [hy])) (fun y hy => h y (by simp [hy])) _ ?_
      intro c hc t ht
      obtain ⟨a, ma, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 hc
      rcases mem_pushes.1 ht with ht | ht
      · exact ha a ma t ht
      · exact ih x (by simp) (h x (by simp)) b mb t ht

def often : Tf → Option Tf
  | .always (.eventually a) => some a
  | _ => none
def settle : Tf → Option Tf
  | .eventually (.always b) => some b
  | _ => none

/-- The terms of a formula's disjunctive normal form -/
def terms (f : Tf) : List Term :=
  f.dnf.map fun c => ⟨c.filterMap often, c.filterMap settle⟩

theorem sat_term {w : Word} : ∀ {c : List Tf}, (∀ t ∈ c, Promise t) →
    (sat w (Term.formula ⟨c.filterMap often, c.filterMap settle⟩) 0 ↔ ∀ t ∈ c, sat w t 0) := by
  intro c h
  simp only [Term.formula, sat_and, List.mem_append, List.mem_map, List.mem_filterMap]
  constructor
  · intro s t ht
    have p := h t ht
    match t with
    | .always (.eventually a) => exact s _ (.inl ⟨a, ⟨_, ht, rfl⟩, rfl⟩)
    | .eventually (.always b) => exact s _ (.inr ⟨b, ⟨_, ht, rfl⟩, rfl⟩)
  · rintro s _ (⟨a, ⟨t, ht, e⟩, rfl⟩ | ⟨a, ⟨t, ht, e⟩, rfl⟩)
    · match t with
      | .always (.eventually _) => cases e; exact s _ ht
    · match t with
      | .eventually (.always _) => cases e; exact s _ ht

/-- `promise_automaton` accepts the behaviors of its formula and no others -/
theorem promise_automaton_iff {f : Tf} (h : TableauFree f) (w : Word) :
    (∃ t ∈ f.terms, ∃ q, Term.Run t w q) ↔ sat w f 0 := by
  rw [Term.promise_iff, ← dnf_iff w 0 f, sat_or]
  simp only [terms, List.map_map, cubesHold]
  constructor
  · rintro ⟨_, hx, s⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact ⟨c, hc, (sat_term (dnf_promises f h c hc)).1 s⟩
  · rintro ⟨c, hc, s⟩
    exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, (sat_term (dnf_promises f h c hc)).2 s⟩

end Tf

/-! ## Atoms -/

inductive Val where
  | bool (b : Bool)
  | num (n : Nat)
  deriving DecidableEq

inductive Fault where
  /-- A primed variable read where the state has no successor -/
  | noSuccessor
  | notBoolean
  | raised
  deriving DecidableEq

/-- A TLA+ expression read on a state, and on its successor where it has one. TLC reads a
subscript on each state alone (`TLCState.Empty`) -/
abbrev Expr (S : Type) := S → Option S → Except Fault Val

def asBool : Val → Except Fault Bool
  | .bool b => .ok b
  | .num _ => .error .notBoolean

inductive AtomKind (S : Type) where
  | statePred (p : Expr S)
  | square (act sub : Expr S)
  | angle (act sub : Expr S)
  | bareAction (act : Expr S)

variable {S : Type}

/-- `state_value` and `step_value` of `crates/interp/src/live/graph.rs`, in their order: `[A]_v`
reads A first and `<<A>>_v` reads v first -/
def AtomKind.eval (s t : S) : AtomKind S → Except Fault Bool
  | statePred p => do asBool (← p s none)
  | square act sub => do
    if ← asBool (← act s (some t)) then return true
    return (← sub s none) == (← sub t none)
  | angle act sub => do
    if (← sub s none) == (← sub t none) then return false
    asBool (← act s (some t))
  | bareAction act => do asBool (← act s (some t))

/-- TLC's `LNAction` -/
structure LNAction (S : Type) where
  body : Expr S
  subscript : Option (Expr S)
  isBox : Bool

/-- `LNAction.eval`, line by line -/
def LNAction.eval (a : LNAction S) (s1 s2 : S) : Except Fault Bool := do
  if let some sub := a.subscript then
    let v1 ← sub s1 none
    let v2 ← sub s2 none
    let isStut := v1 == v2
    if a.isBox then
      if isStut then return true
    else
      if isStut then return false
  asBool (← a.body s1 (some s2))

/-- `Tool.eval` on `[A]_v` -/
def squareExpr (act sub : Expr S) : Expr S := fun s t => do
  if ← asBool (← act s t) then return .bool true
  let v0 ← sub s none
  match t with
  | none => .error .noSuccessor
  | some t => return .bool (v0 == (← sub t none))

/-- The node `Liveness.astToLive` builds: an action, `[A]_v` included, keeps no subscript, and
only `<<A>>_v` has one -/
def AtomKind.toTLC : AtomKind S → Option (LNAction S)
  | statePred _ => none
  | square act sub => some ⟨squareExpr act sub, none, false⟩
  | angle act sub => some ⟨act, some sub, false⟩
  | bareAction act => some ⟨act, none, false⟩

/-- Every step atom has the value or the fault that TLC computes -/
theorem AtomKind.eval_eq_tlc (k : AtomKind S) {a} (h : k.toTLC = some a) (s t : S) :
    k.eval s t = a.eval s t := by
  cases k with
  | statePred => cases h
  | bareAction act => cases h; rfl
  | angle act sub =>
    cases h
    simp only [eval, LNAction.eval]
    cases sub s none with
    | error => rfl
    | ok => cases sub t none <;> rfl
  | square act sub =>
    cases h
    simp only [eval, LNAction.eval, squareExpr]
    cases act s (some t) with
    | error => rfl
    | ok v =>
      cases v with
      | num => rfl
      | bool b =>
        cases b with
        | true => rfl
        | false =>
          cases sub s none with
          | error => rfl
          | ok => cases sub t none <;> rfl

/-- `[A]_v` is `A \/ v' = v` -/
theorem square_value {act sub : Expr S} {s t : S} {a u v}
    (ha : act s (some t) = .ok (.bool a)) (hu : sub s none = .ok u) (hv : sub t none = .ok v) :
    (AtomKind.square act sub).eval s t = .ok (a || v == u) := by
  cases a <;> simp [AtomKind.eval, ha, hu, hv, asBool, bind, Except.bind, pure, Except.pure,
    BEq.comm (a := u)]

/-- `<<A>>_v` is `A /\ v' # v` -/
theorem angle_value {act sub : Expr S} {s t : S} {a u v}
    (ha : act s (some t) = .ok (.bool a)) (hu : sub s none = .ok u) (hv : sub t none = .ok v) :
    (AtomKind.angle act sub).eval s t = .ok (a && v != u) := by
  by_cases e : u = v
  · subst e; simp [AtomKind.eval, hu, hv, bind, Except.bind, pure, Except.pure]
  · have e' : ¬ v = u := fun h => e h.symm
    simp [AtomKind.eval, ha, hu, hv, asBool, bind, Except.bind, bne, beq_eq_false_iff_ne.2 e,
      beq_eq_false_iff_ne.2 e']

/-- A bare action is read on steps alone -/
theorem bareAction_reads_steps {act act' : Expr S} (h : ∀ s t, act s (some t) = act' s (some t))
    (s t : S) : (AtomKind.bareAction act).eval s t = (AtomKind.bareAction act').eval s t := by
  simp [AtomKind.eval, h]

/-- On a stuttering step where A is false, no subscript makes `[A]_v` stand for A -/
theorem square_is_no_bareAction {act : Expr S} {s : S} (h : act s (some s) = .ok (.bool false))
    (sub : Expr S) : (AtomKind.square act sub).eval s s ≠ (AtomKind.bareAction act).eval s s := by
  simp only [AtomKind.eval, h, asBool, bind, Except.bind]
  cases sub s none <;> simp [pure, Except.pure]

/-! ## Lassos -/

/-- A walk of `len` states whose last steps back to position `loop` -/
structure Lasso (S : Type) where
  at_ : Nat → S
  len : Nat
  loop : Nat
  closes : loop < len

namespace Lasso
variable (l : Lasso S)

def succ (i : Nat) : Nat := if i + 1 = l.len then l.loop else i + 1

/-- The walk's position after `n` steps -/
def pos (n : Nat) : Nat := if n < l.len then n else l.loop + (n - l.loop) % (l.len - l.loop)

theorem pos_period {n : Nat} (h : l.loop ≤ n) : l.pos (n + (l.len - l.loop)) = l.pos n := by
  have c := l.closes
  have wrap : (n + (l.len - l.loop) - l.loop) % (l.len - l.loop) =
      (n - l.loop) % (l.len - l.loop) := by
    rw [show n + (l.len - l.loop) - l.loop = n - l.loop + (l.len - l.loop) by omega,
      Nat.add_mod_right]
  unfold pos
  rw [ite_eq_right (by omega), wrap]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rfl

theorem pos_succ (n : Nat) : l.pos (n + 1) = l.succ (l.pos n) := by
  have c := l.closes
  unfold pos succ
  by_cases h : n < l.len
  · rw [ite_eq_left h]
    split
    · split <;> omega
    · rw [ite_eq_left (by omega), show n + 1 - l.loop = l.len - l.loop by omega, Nat.mod_self]
      rfl
  · rw [ite_eq_right h, ite_eq_right (by omega),
      show n + 1 - l.loop = n - l.loop + 1 by omega, Nat.add_mod]
    have lt := Nat.mod_lt (n - l.loop) (show 0 < l.len - l.loop by omega)
    by_cases one : l.len - l.loop = 1
    · rw [one] at lt ⊢
      simp only [Nat.mod_one, ite_eq_left (show l.loop + 0 + 1 = l.len by omega)]
      rfl
    · rw [Nat.mod_eq_of_lt (show 1 < l.len - l.loop by omega)]
      split
      · rw [show (n - l.loop) % (l.len - l.loop) + 1 = l.len - l.loop by omega, Nat.mod_self]
        rfl
      · rw [Nat.mod_eq_of_lt (by omega)]; omega

end Lasso

/-- The atoms of a translation by number -/
structure Atoms (S : Type) where
  state : Nat → AtomKind S
  step : Nat → AtomKind S

def Atoms.read (A : Atoms S) (l : Lasso S) (step : Bool) (a i : Nat) : Except Fault Bool :=
  (if step then A.step a else A.state a).eval (l.at_ i) (l.at_ (l.succ i))

def valueOf : Except Fault Bool → Bool
  | .ok b => b
  | .error _ => false

def Atoms.word (A : Atoms S) (l : Lasso S) : Word where
  st n a := valueOf (A.read l false a (l.pos n))
  sp n a := valueOf (A.read l true a (l.pos n))

def Lasso.from_ (l : Lasso S) (i : Nat) : List Nat :=
  List.range' (min i l.loop) (l.len - min i l.loop)

theorem Lasso.mem_from {l : Lasso S} {i j} : j ∈ l.from_ i ↔ min i l.loop ≤ j ∧ j < l.len := by
  have := l.closes
  simp only [from_, List.mem_range'_1]; omega

section Evaluation
variable (A : Atoms S) (l : Lasso S)

mutual
/-- `on_lasso`, TLC's `evalOnLasso`: operands in order, and `[]` and `<>` over the stem that is
left and then the whole cycle, up to the first value or fault that decides -/
def onLasso : Tf → Nat → Except Fault Bool
  | .bool b, _ => .ok b
  | .state a p, i => do return (← A.read l false a i) == p
  | .step a p, i => do return (← A.read l true a i) == p
  | .and xs, i => onAll xs i
  | .or xs, i => onAny xs i
  | .always x, i => (l.from_ i).allM fun j => onLasso x j
  | .eventually x, i => (l.from_ i).anyM fun j => onLasso x j
def onAll : List Tf → Nat → Except Fault Bool
  | [], _ => .ok true
  | x :: xs, i => do if ← onLasso x i then onAll xs i else return false
def onAny : List Tf → Nat → Except Fault Bool
  | [], _ => .ok false
  | x :: xs, i => do if ← onLasso x i then return true else onAny xs i
end

variable {A l}

theorem allM_ok {α} {f : α → Except Fault Bool} {P : α → Prop} : ∀ {xs : List α} {b},
    (∀ x ∈ xs, ∀ b, f x = .ok b → (b = true ↔ P x)) → xs.allM f = .ok b →
    (b = true ↔ ∀ x ∈ xs, P x)
  | [], b, _, h => by cases h; simp
  | x :: xs, b, k, h => by
    rw [List.allM] at h
    cases e : f x with
    | error => simp [e, bind, Except.bind] at h
    | ok v =>
      have kx := k x (by simp) v e
      cases v with
      | true =>
        have := allM_ok (xs := xs) (fun y hy => k y (by simp [hy]))
          (by simpa [e, bind, Except.bind] using h)
        simp [this, ← kx]
      | false =>
        simp [e, bind, Except.bind, pure, Except.pure] at h
        subst h
        simp [← kx]

theorem anyM_ok {α} {f : α → Except Fault Bool} {P : α → Prop} : ∀ {xs : List α} {b},
    (∀ x ∈ xs, ∀ b, f x = .ok b → (b = true ↔ P x)) → xs.anyM f = .ok b →
    (b = true ↔ ∃ x ∈ xs, P x)
  | [], b, _, h => by cases h; simp
  | x :: xs, b, k, h => by
    rw [List.anyM] at h
    cases e : f x with
    | error => simp [e, bind, Except.bind] at h
    | ok v =>
      have kx := k x (by simp) v e
      cases v with
      | false =>
        have := anyM_ok (xs := xs) (fun y hy => k y (by simp [hy]))
          (by simpa [e, bind, Except.bind] using h)
        simp [this, ← kx]
      | true =>
        simp [e, bind, Except.bind, pure, Except.pure] at h
        subst h
        simp [← kx]

theorem onAll_eq : ∀ xs i, onAll A l xs i = xs.allM fun x => onLasso A l x i
  | [], _ => rfl
  | x :: xs, i => by
    simp only [onAll, List.allM, onAll_eq xs i]
    cases onLasso A l x i with
    | error => rfl
    | ok b => cases b <;> rfl
theorem onAny_eq : ∀ xs i, onAny A l xs i = xs.anyM fun x => onLasso A l x i
  | [], _ => rfl
  | x :: xs, i => by
    simp only [onAny, List.anyM, onAny_eq xs i]
    cases onLasso A l x i with
    | error => rfl
    | ok b => cases b <;> rfl

/-- One more turn of the cycle changes nothing -/
theorem sat_period (f : Tf) : ∀ n, l.loop ≤ n →
    (sat (A.word l) f (n + (l.len - l.loop)) ↔ sat (A.word l) f n) := by
  induction f using Tf.ind with
  | bool => intro n _; simp
  | state | step => intro n h; simp [Atoms.word, l.pos_period h]
  | and xs ih =>
    intro n h
    simp only [sat_and]
    exact forall_congr' fun x => forall_congr' fun hx => ih x hx n h
  | or xs ih =>
    intro n h
    simp only [sat_or]
    exact exists_congr fun x => and_congr_right fun hx => ih x hx n h
  | always x ih =>
    intro n h
    simp only [sat_always]
    refine ⟨fun s j nj => (ih j (by omega)).1 (s _ (by omega)), fun s j nj => ?_⟩
    have := (ih (j - (l.len - l.loop)) (by omega)).2 (s _ (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  | eventually x ih =>
    intro n h
    simp only [sat_eventually]
    refine ⟨fun ⟨j, nj, s⟩ => ⟨j - (l.len - l.loop), by omega, (ih _ (by omega)).1 ?_⟩,
      fun ⟨j, nj, s⟩ => ⟨j + (l.len - l.loop), by omega, (ih j (by omega)).2 s⟩⟩
    rwa [Nat.sub_add_cancel (by omega)]

/-- The positions `on_lasso` scans stand for every later position -/
theorem later_iff (f : Tf) {i : Nat} (hi : i < l.len) :
    (∀ j, i ≤ j → sat (A.word l) f j) ↔ ∀ j ∈ l.from_ i, sat (A.word l) f j := by
  have c := l.closes
  constructor
  · intro h j hj
    have := Lasso.mem_from.1 hj
    by_cases ij : i ≤ j
    · exact h j ij
    · exact (sat_period f j (by omega)).1 (h _ (by omega))
  · intro h j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro ij
      by_cases lt : j < l.len
      · exact h j (Lasso.mem_from.2 (by omega))
      · by_cases back : i ≤ j - (l.len - l.loop)
        · have := (sat_period (A := A) f (j - (l.len - l.loop)) (by omega)).2
            (ih _ (by omega) back)
          rwa [Nat.sub_add_cancel (by omega)] at this
        · have := (sat_period (A := A) f (j - (l.len - l.loop)) (by omega)).2
            (h _ (Lasso.mem_from.2 (by omega)))
          rwa [Nat.sub_add_cancel (by omega)] at this

/-- A value `on_lasso` computes is the formula's on the infinite behavior -/
theorem onLasso_ok (f : Tf) : ∀ i b, i < l.len → onLasso A l f i = .ok b →
    (b = true ↔ sat (A.word l) f i) := by
  induction f using Tf.ind with
  | bool => intro i b _ h; cases h; simp
  | state a p | step a p =>
    intro i b hi h
    simp only [onLasso, bind, Except.bind] at h
    split at h
    · cases h
    · next e =>
      cases h
      simp [Atoms.word, Lasso.pos, hi, e, valueOf]
  | and xs ih =>
    intro i b hi h
    rw [onLasso, onAll_eq] at h
    exact (allM_ok (fun x hx b e => ih x hx i b hi e) h).trans sat_and.symm
  | or xs ih =>
    intro i b hi h
    rw [onLasso, onAny_eq] at h
    exact (anyM_ok (fun x hx b e => ih x hx i b hi e) h).trans sat_or.symm
  | always x ih =>
    intro i b hi h
    rw [onLasso] at h
    rw [allM_ok (fun j hj b e => ih j b (Lasso.mem_from.1 hj).2 e) h, sat_always, later_iff x hi]
  | eventually x ih =>
    intro i b hi h
    rw [onLasso] at h
    rw [anyM_ok (fun j hj b e => ih j b (Lasso.mem_from.1 hj).2 e) h, sat_eventually]
    have := not_congr (later_iff (A := A) x.orderedNeg hi)
    simpa [Tf.sat_orderedNeg] using this.symm

end Evaluation

/-! ## Checks -/

/-- `Tf::disjuncts` -/
def Tf.disjuncts : Tf → List Tf
  | .or xs => xs
  | .bool false => []
  | x => [x]

theorem Tf.sat_disjuncts {w i} (f : Tf) : (∃ d ∈ f.disjuncts, sat w d i) ↔ sat w f i := by
  cases f with
  | bool b => cases b <;> simp [disjuncts]
  | _ => simp [disjuncts]

/-- One liveness check, a disjunct of a conjunct's negation, under the PROPERTY it is of -/
structure Check where
  property : String
  formula : Tf

section Assemble
variable (assume : List Tf) (temporal : List (String × Tf))

/-- The conjuncts `assemble` checks: the first that folds to FALSE alone, else all -/
def chosen : List (String × Tf) :=
  match temporal.find? fun p => p.2.neg = .bool true with
  | some p => [p]
  | none => temporal

/-- The checks of `assemble`, less those `skip` finds that no behavior can satisfy -/
def checks (skip : Tf → Bool) : List Check :=
  ((chosen temporal).flatMap fun p =>
    p.2.neg.disjuncts.map fun d => ⟨p.1, Tf.mkAnd (assume ++ [d])⟩).filter
      fun c => !skip c.formula

def tautology : Prop :=
  Tf.mkAnd assume = .bool false ∨ ∀ p ∈ temporal, p.2.neg = .bool false

variable {assume temporal} {skip : Tf → Bool} {w : Word}

theorem chosen_sub {p} (h : p ∈ chosen temporal) : p ∈ temporal := by
  unfold chosen at h
  split at h
  · next e => rw [List.mem_singleton.1 h]; exact List.mem_of_find?_eq_some e
  · exact h

/-- A behavior that a check accepts violates a conjunct of the PROPERTY the check names -/
theorem check_sound {c} (h : c ∈ checks assume temporal skip) (s : sat w c.formula 0) :
    (∀ a ∈ assume, sat w a 0) ∧ ∃ f, (c.property, f) ∈ temporal ∧ ¬ sat w f 0 := by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 (List.mem_filter.1 h).1
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  have s := Tf.sat_mkAnd.1 s
  exact ⟨fun a ha => s a (by simp [ha]), p.2, chosen_sub hp,
    (Tf.sat_neg w _ 0).1 ((Tf.sat_disjuncts _).1 ⟨d, hd, s d (by simp)⟩)⟩

/-- Every violation the assumptions allow satisfies some check -/
theorem check_complete (idle : ∀ f, skip f = true → ¬ sat w f 0)
    (ha : ∀ a ∈ assume, sat w a 0) {p} (hp : p ∈ temporal) (no : ¬ sat w p.2 0) :
    ∃ c ∈ checks assume temporal skip, sat w c.formula 0 := by
  have : ∃ p ∈ chosen temporal, ¬ sat w p.2 0 := by
    unfold chosen
    split
    · next r e =>
      refine ⟨r, by simp, (Tf.sat_neg w _ 0).1 ?_⟩
      have := List.find?_some e
      rw [of_decide_eq_true this]; simp
    · exact ⟨p, hp, no⟩
  obtain ⟨p, hp, no⟩ := this
  obtain ⟨d, hd, sd⟩ := (Tf.sat_disjuncts _).2 ((Tf.sat_neg w _ 0).2 no)
  have s : sat w (Tf.mkAnd (assume ++ [d])) 0 := by
    refine Tf.sat_mkAnd.2 fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · exact ha x hx
    · rw [List.mem_singleton.1 hx]; exact sd
  refine ⟨⟨p.1, _⟩, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨d, hd, rfl⟩⟩,
    ?_⟩, s⟩
  cases k : skip (Tf.mkAnd (assume ++ [d])) with
  | false => rfl
  | true => exact absurd s (idle _ k)

/-- An automaton with no initial node lets `assemble` skip its check -/
theorem empty_unsat {ins f} (h : expand ins [f] = []) : ¬ sat w f 0 := fun s => by
  obtain ⟨q, r⟩ := (expansion_iff ins f w).2 s
  have := r.init
  simp [h] at this

theorem tautology_sound (h : tautology assume temporal) (ha : ∀ a ∈ assume, sat w a 0) :
    ∀ p ∈ temporal, sat w p.2 0 := by
  intro p hp
  rcases h with h | h
  · have := Tf.sat_mkAnd.2 ha
    rw [h] at this; simp at this
  · apply Classical.byContradiction
    intro no
    have := (Tf.sat_neg w _ 0).2 no
    rw [h p hp] at this; simp at this
end Assemble

/-! ## Attribution -/

section Attribution
variable (A : Atoms S) (l : Lasso S)

/-- TLC's second reading of each PROPERTY conjunct on the counterexample, in order, which names
those that are false. A fault ends it, and `Plan::attribute` then publishes no lasso -/
def named : List (String × Formula) → Except Fault (List String)
  | [] => .ok []
  | (name, f) :: rest => do
    let holds ← onLasso A l f.ordered 0
    let names ← named rest
    return if holds then names else name :: names

variable {A l}

/-- Attribution names a PROPERTY exactly where the behavior violates one of its conjuncts -/
theorem attribute_iff : ∀ {props names}, named A l props = .ok names → ∀ name,
    name ∈ names ↔ ∃ f, (name, f) ∈ props ∧ ¬ f.holds (A.word l) 0
  | [], names, h, name => by cases h; simp
  | (n, f) :: rest, names, h, name => by
    simp only [named, bind, Except.bind] at h
    split at h
    · cases h
    · next b e =>
      split at h
      · cases h
      · next more e' =>
        have ih := attribute_iff e' name
        have here := (onLasso_ok f.ordered 0 b (by have := l.closes; omega) e).trans
          (Formula.sat_ordered _ f 0)
        cases h
        simp only [List.mem_cons, Prod.mk.injEq, or_and_right, exists_or, and_assoc,
          exists_and_left, exists_eq_left]
        rw [← ih, ← here]
        cases b <;> simp

/-- The PROPERTY of an accepted check is among those attribution names, and attribution names no
PROPERTY that the behavior satisfies -/
theorem attribution_sound {ins : Insert} {assume : List Tf} {props : List (String × Formula)}
    {skip c q names} (hc : c ∈ checks assume (props.map fun p => (p.1, p.2.translate)) skip)
    (run : Run ins c.formula (A.word l) q) (h : named A l props = .ok names) :
    c.property ∈ names ∧
      ∀ name, (∀ f, (name, f) ∈ props → f.holds (A.word l) 0) → name ∉ names := by
  refine ⟨?_, fun name all hn => ?_⟩
  · obtain ⟨_, f, hf, no⟩ := check_sound hc run.sound
    obtain ⟨⟨n, g⟩, hg, e⟩ := List.mem_map.1 hf
    cases e
    exact (attribute_iff h _).2 ⟨g, hg, fun h => no ((Formula.sat_translate _ g 0).2 h)⟩
  · obtain ⟨f, hf, no⟩ := (attribute_iff h name).1 hn
    exact no (all f hf)

theorem allM_congr {α} {f g : α → Except Fault Bool} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) →
    xs.allM f = xs.allM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.allM, List.allM, h x (by simp), allM_congr fun y hy => h y (by simp [hy])]
theorem anyM_congr {α} {f g : α → Except Fault Bool} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) →
    xs.anyM f = xs.anyM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.anyM, List.anyM, h x (by simp), anyM_congr fun y hy => h y (by simp [hy])]

/-- A lasso violates a PROPERTY exactly where the expansion of its negation accepts it -/
theorem violation_iff_run (ins : Insert) (f : Formula) :
    (∃ q, Run ins f.translate.neg (A.word l) q) ↔ ¬ f.holds (A.word l) 0 := by
  rw [expansion_iff, Tf.sat_neg, Formula.sat_translate]

/-- Two atoms that agree wherever attribution may read them. A bare action is free on a state
that has no successor -/
inductive SameReads : AtomKind S → AtomKind S → Prop
  | refl k : SameReads k k
  | bare {act act'} (h : ∀ s t, act s (some t) = act' s (some t)) :
    SameReads (.bareAction act) (.bareAction act')

/-- Attribution never reads a bare action as a subscript: what the action would give on one
state alone changes neither a name nor a fault -/
theorem attribute_reads_steps {B : Atoms S} (state : ∀ a, SameReads (A.state a) (B.state a))
    (step : ∀ a, SameReads (A.step a) (B.step a)) (props) :
    named A l props = named B l props := by
  have eval : ∀ {k k' : AtomKind S}, SameReads k k' → ∀ s t, k.eval s t = k'.eval s t := by
    intro k k' h s t
    cases h with
    | refl => rfl
    | bare h => exact bareAction_reads_steps h s t
  have read : ∀ b a i, A.read l b a i = B.read l b a i := by
    intro b a i
    cases b
    · exact eval (state a) _ _
    · exact eval (step a) _ _
  have on : ∀ f i, onLasso A l f i = onLasso B l f i := by
    intro f
    induction f using Tf.ind with
    | bool => intro i; rfl
    | state | step => intro i; simp only [onLasso, read]
    | and xs ih =>
      intro i
      rw [onLasso, onLasso, onAll_eq, onAll_eq]
      exact allM_congr fun x hx => ih x hx i
    | or xs ih =>
      intro i
      rw [onLasso, onLasso, onAny_eq, onAny_eq]
      exact anyM_congr fun x hx => ih x hx i
    | always x ih | eventually x ih => intro i; simp only [onLasso, ih]
  induction props with
  | nil => rfl
  | cons p rest ih => simp only [named, on, ih]

/-- The plan's numbering gives each check the atoms its formula was translated over -/
theorem sat_plan {B : Atoms S} {st sp : Nat → Nat} (state : ∀ a, B.state (st a) = A.state a)
    (step : ∀ a, B.step (sp a) = A.step a) (f : Tf) (i : Nat) :
    sat (B.word l) (f.renumber st sp) i ↔ sat (A.word l) f i := by
  rw [Tf.sat_renumber]
  have : (⟨fun j a => (B.word l).st j (st a), fun j a => (B.word l).sp j (sp a)⟩ : Word) =
      A.word l := by
    simp only [Atoms.word, Atoms.read, Bool.false_eq_true, ite_false, ite_true, state, step]
  rw [this]
end Attribution

/-! ## Numbering the atoms a plan reads -/

namespace Tf

mutual
/-- `Tf::atoms`, for the state atoms (`step = false`) or the step atoms -/
def atoms (step : Bool) : Tf → List Nat
  | .bool _ => []
  | .state a _ => if step then [] else [a]
  | .step a _ => if step then [a] else []
  | .and xs | .or xs => atomsAll step xs
  | .always x | .eventually x => atoms step x
def atomsAll (step : Bool) : List Tf → List Nat
  | [] => []
  | x :: xs => atoms step x ++ atomsAll step xs
end

theorem mem_atomsAll {step a} : ∀ {xs}, a ∈ atomsAll step xs ↔ ∃ x ∈ xs, a ∈ atoms step x
  | [] => by simp [atomsAll]
  | x :: xs => by simp [atomsAll, mem_atomsAll (xs := xs)]

/-- A formula reads only its own atoms -/
theorem sat_congr {w v : Word} (f : Tf)
    (st : ∀ a ∈ atoms false f, ∀ i, w.st i a = v.st i a)
    (sp : ∀ a ∈ atoms true f, ∀ i, w.sp i a = v.sp i a) : ∀ i, sat w f i ↔ sat v f i := by
  induction f using ind with
  | bool => simp
  | state a p => intro i; simp [st a (by simp [atoms])]
  | step a p => intro i; simp [sp a (by simp [atoms])]
  | and xs ih =>
    intro i
    simp only [sat_and]
    exact ⟨fun h x hx => (ih x hx (fun a ha => st a (mem_atomsAll.2 ⟨x, hx, ha⟩))
        (fun a ha => sp a (mem_atomsAll.2 ⟨x, hx, ha⟩)) i).1 (h x hx),
      fun h x hx => (ih x hx (fun a ha => st a (mem_atomsAll.2 ⟨x, hx, ha⟩))
        (fun a ha => sp a (mem_atomsAll.2 ⟨x, hx, ha⟩)) i).2 (h x hx)⟩
  | or xs ih =>
    intro i
    simp only [sat_or]
    exact exists_congr fun x => and_congr_right fun hx =>
      ih x hx (fun a ha => st a (mem_atomsAll.2 ⟨x, hx, ha⟩))
        (fun a ha => sp a (mem_atomsAll.2 ⟨x, hx, ha⟩)) i
  | always x ih => intro i; simp only [sat_always, ih st sp]
  | eventually x ih => intro i; simp only [sat_eventually, ih st sp]

end Tf

section Numbering

/-- `push_uniq` over a list of numbers -/
def pushUniq (out : List Nat) (k : Nat) : List Nat := if k ∈ out then out else out ++ [k]

/-- `assemble`'s order of the atoms a plan reads: the leading ones in the cfg's order, then the
rest ascending. `used` is already ascending, as a `BTreeSet` lists it. A step order leads with
none -/
def atomOrder (leading used : List Nat) : List Nat := (leading ++ used).foldl pushUniq []

/-- The plan's number of an atom -/
def number (order : List Nat) (k : Nat) : Nat := order.idxOf k

theorem pushes {ks : List Nat} : ∀ {out : List Nat}, out.Nodup →
    (ks.foldl pushUniq out).Nodup ∧ (∀ k, k ∈ ks.foldl pushUniq out ↔ k ∈ out ∨ k ∈ ks) ∧
      out <+: ks.foldl pushUniq out := by
  induction ks with
  | nil => intro out h; exact ⟨h, by simp, List.prefix_refl _⟩
  | cons k ks ih =>
    intro out h
    by_cases hk : k ∈ out
    · simp only [List.foldl_cons, pushUniq, hk, ite_true]
      obtain ⟨d, m, p⟩ := ih h
      refine ⟨d, fun j => ?_, p⟩
      rw [m, List.mem_cons]
      exact ⟨Or.imp_right .inr, fun o => o.elim .inl (Or.elim · (· ▸ .inl hk) .inr)⟩
    · simp only [List.foldl_cons, pushUniq, hk, ite_false]
      obtain ⟨d, m, p⟩ := ih (out := out ++ [k])
        (List.nodup_append.2 ⟨h, by simp, fun a ha b hb e => by
          rw [List.mem_singleton] at hb; subst e; subst hb; exact hk ha⟩)
      refine ⟨d, fun j => ?_, (List.prefix_append _ _).trans p⟩
      rw [m, List.mem_append, List.mem_singleton, List.mem_cons, or_assoc]

/-- The order lists every atom the plan reads once, and nothing else -/
theorem atomOrder_exact (leading used : List Nat) :
    (atomOrder leading used).Nodup ∧
      ∀ k, k ∈ atomOrder leading used ↔ k ∈ leading ∨ k ∈ used := by
  obtain ⟨d, m, _⟩ := pushes (ks := leading ++ used) (out := []) .nil
  exact ⟨d, fun k => by rw [atomOrder, m]; simp⟩

/-- The leading atoms come first, so the cfg's initial predicates keep their places whatever the
checks read -/
theorem atomOrder_leads (leading used : List Nat) :
    atomOrder leading [] <+: atomOrder leading used := by
  rw [atomOrder, atomOrder, List.append_nil, List.foldl_append]
  exact (pushes (pushes .nil).1).2.2

/-- The plan's number names the atom it was given to, within the plan -/
theorem number_names {order : List Nat} {k : Nat} (h : k ∈ order) :
    number order k < order.length ∧ order[number order k]? = some k := by
  have lt := List.idxOf_lt_length_iff.2 h
  exact ⟨lt, by rw [number, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]⟩

/-- Two atoms never share a number -/
theorem number_injective {order : List Nat} {j k : Nat} (hj : j ∈ order) (hk : k ∈ order)
    (e : number order j = number order k) : j = k := by
  have a := (number_names hj).2
  rw [e, (number_names hk).2] at a
  exact (Option.some.inj a).symm

/-- `step_guards`: the plan's number of each step's ENABLED guard. `guard` is `AtomKind::guard`
of the translation's atoms -/
def stepGuards (states steps : List Nat) (guard : Nat → Option Nat) : List (Option Nat) :=
  steps.map fun k => (guard k).map (number states)

/-- A step of the plan has a guard exactly where its own source atom has one, and the guard names
that atom. No other step's guard moves onto it -/
theorem stepGuards_exact {states steps : List Nat} {guard : Nat → Option Nat}
    (paired : ∀ k ∈ steps, ∀ e, guard k = some e → e ∈ states) {k : Nat} (hk : k ∈ steps) :
    ∃ g, (stepGuards states steps guard)[number steps k]? = some g ∧
      g.bind (states[·]?) = guard k ∧ (g = none ↔ guard k = none) := by
  refine ⟨(guard k).map (number states), ?_, ?_, by simp⟩
  · rw [stepGuards, List.getElem?_map, (number_names hk).2]; rfl
  · cases e : guard k with
    | none => rfl
    | some e' => exact (number_names (paired k hk e' e)).2

/-- The atoms of a plan, numbered by its orders -/
def Atoms.planned (A : Atoms S) (states steps : List Nat) : Atoms S :=
  ⟨fun i => A.state (states[i]?.getD 0), fun i => A.step (steps[i]?.getD 0)⟩

/-- A renumbered check means what the translated formula means, from the atoms the plan kept
alone. `sat_plan` asks this of every atom, which a plan that drops some cannot give -/
theorem sat_numbered {A : Atoms S} {l : Lasso S} {states steps : List Nat} (f : Tf)
    (st : ∀ a ∈ f.atoms false, a ∈ states) (sp : ∀ a ∈ f.atoms true, a ∈ steps) (i : Nat) :
    sat ((A.planned states steps).word l) (f.renumber (number states) (number steps)) i ↔
      sat (A.word l) f i := by
  rw [Tf.sat_renumber]
  refine Tf.sat_congr f (fun a ha j => ?_) (fun a ha j => ?_) i
  · simp [Atoms.word, Atoms.read, Atoms.planned, (number_names (st a ha)).2]
  · simp [Atoms.word, Atoms.read, Atoms.planned, (number_names (sp a ha)).2]

/-- `ActionCheck::Wf`: `ENABLED A /\ ~A`, which reads the step only where the guard is true -/
def weakCheck (enabled step : Except Fault Bool) : Except Fault Bool := do
  if ← enabled then return !(← step)
  return false

/-- The guard never changes a value, and it removes only the faults of a step its state disables -/
theorem weakCheck_exact (enabled step : Except Fault Bool) :
    (∀ e a, enabled = .ok e → step = .ok a → weakCheck enabled step = .ok (e && !a)) ∧
      (enabled = .ok false → weakCheck enabled step = .ok false) ∧
      ∀ f, weakCheck enabled step = .error f ↔
        enabled = .error f ∨ (enabled = .ok true ∧ step = .error f) := by
  refine ⟨?_, ?_, fun f => ?_⟩
  · rintro e a rfl rfl; cases e <;> rfl
  · rintro rfl; rfl
  · rcases enabled with _ | _ | _ <;> rcases step with _ | _ <;>
      simp [weakCheck, bind, Except.bind, pure, Except.pure]

end Numbering

/-! ## A bare action is no subscripted square -/

namespace Counter

/-- `x' = x + 1` -/
def incr : Expr Nat := fun s t => match t with
  | some t => .ok (.bool (t == s + 1))
  | none => .error .noSuccessor

/-- `x`, and `x = 1` -/
def var : Expr Nat := fun s _ => .ok (.num s)
def one : Expr Nat := fun s _ => .ok (.bool (s == 1))

/-- `x = 0` forever -/
def still : Lasso Nat := ⟨fun _ => 0, 1, 0, by decide⟩

def atoms (k : AtomKind Nat) : Atoms Nat := ⟨fun _ => .statePred one, fun _ => k⟩

/-- `Pauses == []<>~(x' = x + 1)` holds on `still`. `Reaches == <>(x = 1)` does not -/
def props : List (String × Formula) :=
  [("Pauses", .always (.eventually (.not (.step 0)))), ("Reaches", .eventually (.state 0))]

theorem bare : named (atoms (.bareAction incr)) still props = .ok ["Reaches"] := rfl

/-- With the action as its own subscript, a stuttering step reads `x'` on a state that has no
successor. The fault hides the violation of `Reaches` -/
theorem self_subscript :
    (AtomKind.square incr incr).eval 0 0 = .error .noSuccessor ∧
      (AtomKind.bareAction incr).eval 0 0 = .ok false ∧
      named (atoms (.square incr incr)) still props = .error .noSuccessor := ⟨rfl, rfl, rfl⟩

/-- A subscript that evaluates makes the step true, so the satisfied `Pauses` is named too -/
theorem any_subscript :
    (AtomKind.square incr var).eval 0 0 = .ok true ∧
      named (atoms (.square incr var)) still props = .ok ["Pauses", "Reaches"] := ⟨rfl, rfl⟩

/-- `<<A>>_A` faults on every step -/
theorem self_angle (s t : Nat) :
    (AtomKind.angle incr incr).eval s t = .error .noSuccessor := rfl

end Counter

/-! ## Boundary vectors -/

namespace Vectors

structure Case where
  name : String
  leading : List Nat
  states : List Nat
  steps : List Nat
  /-- `AtomKind::guard` of each translated step atom -/
  guards : List (Option Nat)

def Case.guard (c : Case) (k : Nat) : Option Nat := c.guards[k]?.join

def cases : List Case := [
  ⟨"nothing read", [], [], [], [some 0, none]⟩,
  ⟨"folded fairness leaves no guard", [], [1, 2], [1, 2], [some 0, some 1, none]⟩,
  ⟨"leading atoms first, in cfg order", [5, 0, 5], [0, 1, 2, 7], [3], [none, none, none, some 7]⟩,
  ⟨"dropped atoms shift every number", [], [9], [4], [none, none, none, none, some 9]⟩,
  ⟨"two steps share a guard", [], [0, 3], [0, 1, 2], [some 3, none, some 3]⟩,
  ⟨"a guard that is also a leading atom", [6], [2, 6], [0, 1], [some 2, some 6]⟩]

def nat (o : Option Nat) : String := match o with
  | none => "null"
  | some n => toString n
def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
def Case.render (c : Case) : String :=
  let states := atomOrder c.leading c.states
  let steps := atomOrder [] c.steps
  "{\"name\": \"" ++ c.name ++ "\", \"leading_state\": " ++ toString c.leading ++
    ", \"used_state\": " ++ toString c.states ++ ", \"used_step\": " ++ toString c.steps ++
    ", \"atom_guard\": " ++ list (c.guards.map nat) ++ ", \"state_order\": " ++ toString states ++
    ", \"step_order\": " ++ toString steps ++ ", \"step_guards\": " ++
    list ((stepGuards states steps c.guard).map nat) ++ "}"

def outcome : Except Fault Bool → String
  | .ok b => toString b
  | .error _ => "\"fault\""
def readings : List (Except Fault Bool) := [.ok false, .ok true, .error .raised]
def weakRows : List String := readings.flatMap fun e => readings.map fun a =>
  "{\"enabled\": " ++ outcome e ++ ", \"step\": " ++ outcome a ++ ", \"check\": " ++
    outcome (weakCheck e a) ++ "}"

/-- The case `folded_fairness_leaves_no_guard_on_an_unrelated_step` tests in frontend.rs -/
theorem folded : atomOrder [] [1, 2] = [1, 2] ∧
    stepGuards [1, 2] [1, 2] ([some 0, some 1, none][·]?.join) = [some 0, none] := by decide

def rows (xs : List String) := "[\n    " ++ ",\n    ".intercalate xs ++ "\n  ]"
def all : String := "{\n  \"numbering\": " ++ rows (cases.map Case.render) ++
  ",\n  \"weak_fairness_check\": " ++ rows weakRows ++ "\n}"

end Vectors

end TemporalAttribution

def main : IO Unit := IO.println TemporalAttribution.Vectors.all
