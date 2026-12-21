prelude
import Init.Data.List.Impl
import Init.Data.List.Pairwise
import Init.Data.Fin.Lemmas
import Init.Data.Option.Lemmas

namespace RankedBfs
variable {S : Type} [DecidableEq S]

/-- Stable first occurrence within one batch -/
def unique : List S → List S
  | [] => []
  | x :: xs => x :: (unique xs).filter (fun y => decide (y ≠ x))

@[simp] theorem mem_unique {x : S} {xs : List S} : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    by_cases e : x = y <;> simp [unique, ih, e]

theorem unique_nodup (xs : List S) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique, List.nodup_cons]
    exact ⟨by simp, ih.filter _⟩

/-- Lists preserve the order and multiplicity of raw emissions -/
structure Graph (S : Type) where
  seeds : List S
  next : S → List S
  keepInit : S → Bool := fun _ => true
  keep : S → S → Bool := fun _ _ => true
  canon : S → S := id
  bad : S → Bool := fun _ => false

namespace Graph
variable (g : Graph S)

def roots := unique ((g.seeds.filter g.keepInit).map g.canon)
def row (p : S) := ((g.next p).filter (g.keep p)).map g.canon
def expand (xs : List S) := unique (xs.flatMap g.row)

def layer : Nat → List S
  | 0 => g.roots
  | d+1 => g.expand (layer d)

/-- The reference search carries all prior admissions, including its current frontier -/
def global : Nat → List S × List S
  | 0 => (g.roots, g.roots)
  | d+1 =>
    let (front, seen) := global d
    let fresh := (g.expand front).filter (fun x => decide (x ∉ seen))
    (fresh, seen ++ fresh)

/-- Proof history only, never read by layer -/
def history : Nat → List S
  | 0 => g.roots
  | d+1 => history d ++ g.layer (d+1)

inductive Reach : Nat → S → Prop
  | root {x} : x ∈ g.roots → Reach 0 x
  | edge {d p x} : Reach d p → x ∈ g.row p → Reach (d+1) x

theorem path_iff {d x} : g.Reach d x ↔ x ∈ g.layer d := by
  induction d generalizing x with
  | zero =>
    exact ⟨fun h => by cases h with | root h => exact h, Reach.root⟩
  | succ d ih =>
    simp only [layer, expand, mem_unique, List.mem_flatMap]
    constructor
    · intro h
      cases h with | edge hp hx => exact ⟨_, ih.mp hp, hx⟩
    · rintro ⟨p, hp, hx⟩
      exact .edge (ih.mpr hp) hx

structure Ranked (r : S → Nat) (base : Nat) : Prop where
  initial : ∀ x ∈ g.roots, r x = base
  step : ∀ p, ∀ x ∈ g.row p, r x = r p + 1

variable {g} {r : S → Nat} {base : Nat} (h : g.Ranked r base)
include h

theorem exact_rank {d x} (hx : g.Reach d x) : r x = base + d := by
  induction hx with
  | root hx => exact h.initial _ hx
  | edge _ hx ih => rw [h.step _ _ hx, ih, Nat.add_assoc]

theorem disjoint {i j : Nat} (ne : i ≠ j) {x} (hi : x ∈ g.layer i) (hj : x ∈ g.layer j) :
    False :=
  ne (Nat.add_left_cancel ((exact_rank h (path_iff g |>.mpr hi)).symm.trans
    (exact_rank h (path_iff g |>.mpr hj))))

omit h in
theorem union_iff {d x} : x ∈ g.history d ↔ ∃ i ≤ d, x ∈ g.layer i := by
  induction d with
  | zero => simp [history, layer]
  | succ d ih =>
    rw [history, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨_, Nat.le_refl _, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases e : i = d+1
      · exact .inr (e ▸ hx)
      · exact .inl ⟨i, by omega, hx⟩

theorem fresh {d x} (hx : x ∈ g.layer (d+1)) : x ∉ g.history d := by
  intro old
  obtain ⟨i, hi, mem⟩ := union_iff.mp old
  exact disjoint h (by omega : i ≠ d+1) mem hx

theorem exact_bfs (d : Nat) : g.global d = (g.layer d, g.history d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [global, ih, history]
    have eq : ((g.layer (d+1)).filter (fun x => decide (x ∉ g.history d))) =
        g.layer (d+1) := List.filter_eq_self.mpr fun _ hx => decide_eq_true (fresh h hx)
    exact congrArg (fun xs => (xs, g.history d ++ xs)) eq

theorem distinct_union (d : Nat) : (g.history d).Nodup := by
  induction d with
  | zero => exact unique_nodup _
  | succ d ih =>
    rw [history, List.nodup_append]
    refine ⟨ih, unique_nodup _, ?_⟩
    rintro a ha b hb rfl
    exact fresh h hb ha

omit h in
def total (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | d+1 => total f d + f (d+1)

theorem counts (d : Nat) :
    (g.global d).1.length = (g.layer d).length ∧
    (g.global d).2.length = total (fun i => (g.layer i).length) d := by
  rw [exact_bfs h]
  refine ⟨rfl, ?_⟩
  change (g.history d).length = _
  induction d with
  | zero => rfl
  | succ d ih => rw [history, List.length_append, ih, total]

omit h in
def emissions (g : Graph S) (front : Nat → List S) : Nat → List S
  | 0 => g.seeds
  | d+1 => (front d).flatMap g.next

omit h in
def firstBad (g : Graph S) (front : Nat → List S) (d : Nat) : Prop :=
  (g.emissions front d).any g.bad = true ∧
  ∀ i, i < d → (g.emissions front i).any g.bad = false

/-- Equality before filtering includes every duplicate and every pruned witness -/
theorem observation (d : Nat) :
    let ref := fun i => (g.global i).1
    g.emissions ref d = g.emissions g.layer d ∧
    total (fun i => (g.emissions ref i).length) d =
      total (fun i => (g.emissions g.layer i).length) d ∧
    (g.firstBad ref d ↔ g.firstBad g.layer d) := by
  have eq : (fun i => (g.global i).1) = g.layer :=
    funext fun i => congrArg Prod.fst (exact_bfs h i)
  dsimp only
  rw [eq]
  exact ⟨rfl, rfl, Iff.rfl⟩

omit h in
theorem quotient_ranked
    (init : ∀ x ∈ g.seeds, g.keepInit x = true → r x = base ∧ r (g.canon x) = r x)
    (step : ∀ p, ∀ x ∈ g.next p, g.keep p x = true →
      r x = r p + 1 ∧ r (g.canon x) = r x) : g.Ranked r base := by
  constructor
  · intro y hy
    simp only [roots, mem_unique, List.mem_map, List.mem_filter] at hy
    obtain ⟨x, ⟨hx, ok⟩, rfl⟩ := hy
    obtain ⟨a,b⟩ := init x hx ok
    exact b.trans a
  · intro p y hy
    simp only [row, List.mem_map, List.mem_filter] at hy
    obtain ⟨x, ⟨hx, ok⟩, rfl⟩ := hy
    obtain ⟨a,b⟩ := step p x hx ok
    exact b.trans a

omit h in
theorem symmetry_bfs
    (init : ∀ x ∈ g.seeds, g.keepInit x = true → r x = base ∧ r (g.canon x) = r x)
    (step : ∀ p, ∀ x ∈ g.next p, g.keep p x = true →
      r x = r p + 1 ∧ r (g.canon x) = r x) (d : Nat) :
    g.global d = (g.layer d, g.history d) :=
  exact_bfs (quotient_ranked init step) d

end Graph

/-- Lookup by depth and child returns a parent only after integrity checks -/
abbrev Log (S : Type) := Nat → S → Option S

namespace Trace
variable (g : Graph S) (read : Log S)

/-- Decoded fields of a nonroot record -/
structure Record (S : Type) where
  depth : Nat
  child : S
  parent : S

/-- The storage adapter supplies integrity evidence for the decoded record -/
def checkedLog (load : Nat → S → Option (Record S)) (intact : Record S → Bool) : Log S :=
  fun d x => do
    let row ← load d x
    if intact row ∧ row.depth = d ∧ row.child = x then some row.parent else none

/-- An absent, damaged or misaddressed record cannot return a parent -/
theorem checked_read {load : Nat → S → Option (Record S)} {intact : Record S → Bool}
    {d x p} (ok : checkedLog load intact d x = some p) :
    ∃ row, load d x = some row ∧ intact row = true ∧ row.depth = d ∧
      row.child = x ∧ row.parent = p := by
  cases h : load d x with
  | none => simp [checkedLog, h] at ok
  | some row =>
    simp [checkedLog, h] at ok
    exact ⟨row,rfl,ok.1.1,ok.1.2.1,ok.1.2.2,ok.2⟩

/-- A path includes every vertex, including the checked root -/
inductive Path : Nat → S → List S → Prop
  | root {x} : x ∈ g.seeds → g.keepInit x = true → Path 0 x [x]
  | step {d x p xs} : Path d p xs → x ∈ g.next p → g.keep p x = true →
      Path (d+1) x (xs ++ [x])

omit [DecidableEq S] in
theorem path_length {d x xs} (h : Path g d x xs) : xs.length = d+1 := by
  induction h with
  | root => rfl
  | step _ _ _ ih => simp [ih]

/-- The independent seal check precedes the semantic edge checks -/
def recover : Nat → S → Option (List S)
  | 0, x => if x ∈ g.seeds ∧ g.keepInit x then some [x] else none
  | d+1, x => do
    let p ← read (d+1) x
    if x ∈ g.next p ∧ g.keep p x then
      let xs ← recover d p
      return xs ++ [x]
    else none

/-- The entire chain must be readable, down to a valid initial state -/
def Complete : Nat → S → Prop
  | 0, x => x ∈ g.seeds ∧ g.keepInit x = true
  | d+1, x => ∃ p, read (d+1) x = some p ∧ x ∈ g.next p ∧
      g.keep p x = true ∧ Complete d p

theorem recovery {d x xs} (ok : recover g read d x = some xs) :
    Path g d x xs ∧ Complete g read d x := by
  induction d generalizing x xs with
  | zero =>
    simp [recover] at ok
    obtain ⟨⟨a,b⟩, rfl⟩ := ok
    exact ⟨.root a b, a, b⟩
  | succ d ih =>
    cases h : read (d+1) x with
    | none => simp [recover, h] at ok
    | some p =>
      by_cases e : x ∈ g.next p ∧ g.keep p x = true
      · cases prev : recover g read d p with
        | none => simp [recover, h, e, prev] at ok
        | some ys =>
          simp [recover, h, e, prev] at ok
          subst xs
          obtain ⟨path, chain⟩ := ih prev
          exact ⟨.step path e.1 e.2, p, h, e.1, e.2, chain⟩
      · simp [recover, h, e] at ok

theorem fail_closed {d x} : recover g read d x = none ↔ ¬Complete g read d x := by
  constructor
  · intro fail chain
    induction d generalizing x with
    | zero => simp [recover, show x ∈ g.seeds ∧ g.keepInit x = true from chain] at fail
    | succ d ih =>
      obtain ⟨p, hp, he, hk, rest⟩ := chain
      cases prev : recover g read d p with
      | none => exact ih prev rest
      | some ys => simp [recover, hp, he, hk, prev] at fail
  · intro bad
    cases h : recover g read d x with
    | none => rfl
    | some xs => exact False.elim (bad (recovery g read h).2)

/-- A writer must choose an actual previous-layer parent for every concrete admission -/
def Covers : Prop :=
  ∀ d, ∀ x ∈ g.layer (d+1), ∃ p ∈ g.layer d, read (d+1) x = some p ∧
    x ∈ g.next p ∧ g.keep p x = true

theorem total_recovery (concrete : g.canon = id) (written : Covers g read)
    {d x} (hx : x ∈ g.layer d) :
    ∃ xs, recover g read d x = some xs ∧ Path g d x xs ∧ xs.length = d+1 := by
  have chain : Complete g read d x := by
    induction d generalizing x with
    | zero => simpa [Graph.layer, Graph.roots, concrete, Complete] using hx
    | succ d ih =>
      obtain ⟨p,hp,ok,edge,keep⟩ := written d x hx
      exact ⟨p,ok,edge,keep,ih hp⟩
  cases h : recover g read d x with
  | none => exact False.elim ((fail_closed g read).mp h chain)
  | some xs =>
    have path := (recovery g read h).1
    exact ⟨xs, rfl, path, path_length g path⟩

theorem admitted (concrete : g.canon = id) {d x xs} (h : Path g d x xs) :
    x ∈ g.layer d := by
  induction h with
  | root a b => simp [Graph.layer, Graph.roots, concrete, a, b]
  | @step d x p ys _ edge keep ih =>
    simp only [Graph.layer, Graph.expand, mem_unique, List.mem_flatMap]
    exact ⟨p, ih, by simp [Graph.row, concrete, edge, keep]⟩

theorem shortest (concrete : g.canon = id) {r base} (h : g.Ranked r base)
    {d x xs} (ok : recover g read d x = some xs) {i ys} (other : Path g i x ys) : d = i := by
  apply Decidable.byContradiction
  intro ne
  exact Graph.disjoint h ne (admitted g concrete (recovery g read ok).1)
    (admitted g concrete other)

/-- A failed invariant may end on a raw edge excluded from the admitted graph -/
def witness (d : Nat) (p x : S) : Option (List S) := do
  if x ∈ g.next p ∧ g.bad x then
    let xs ← recover g read d p
    return xs ++ [x]
  else none

theorem witness_sound {d p x xs} (ok : witness g read d p x = some xs) :
    ∃ ys, Path g d p ys ∧ xs = ys ++ [x] ∧ x ∈ g.next p ∧
      g.bad x = true ∧ xs.length = d+2 := by
  by_cases e : x ∈ g.next p ∧ g.bad x = true
  · cases h : recover g read d p with
    | none => simp [witness, e, h] at ok
    | some ys =>
      simp [witness, e, h] at ok
      subst xs
      have path := (recovery g read h).1
      exact ⟨ys, path, rfl, e.1, e.2, by simp [path_length g path]⟩
  · simp [witness, e] at ok

theorem no_earlier_witness (concrete : g.canon = id) {d}
    (first : g.firstBad g.layer d) {i p ys x} (earlier : i+1 < d)
    (path : Path g i p ys) (edge : x ∈ g.next p) : g.bad x ≠ true := by
  intro bad
  have found : (g.emissions g.layer (i+1)).any g.bad = true :=
    List.any_eq_true.mpr ⟨x, List.mem_flatMap.mpr ⟨p, admitted g concrete path, edge⟩, bad⟩
  rw [first.2 _ earlier] at found
  contradiction

/-- The first failing emission has a reconstructible shortest witness even when pruned -/
theorem first_failure (concrete : g.canon = id) (written : Covers g read)
    {d} (first : g.firstBad g.layer (d+1)) :
    ∃ p x xs, witness g read d p x = some xs ∧ xs.length = d+2 ∧
      (∀ y ∈ g.seeds, g.bad y ≠ true) ∧
      ∀ i q ys z, i < d → Path g i q ys → z ∈ g.next q → g.bad z ≠ true := by
  obtain ⟨x,hx,bad⟩ := List.any_eq_true.mp first.1
  obtain ⟨p,hp,edge⟩ := List.mem_flatMap.mp hx
  obtain ⟨ys,ok,_,len⟩ := total_recovery g read concrete written hp
  refine ⟨p,x,ys ++ [x],by simp [witness, edge, bad, ok],by simp [len],?_,?_⟩
  · intro y hy fail
    have hit : (g.emissions g.layer 0).any g.bad = true := List.any_eq_true.mpr ⟨y,hy,fail⟩
    rw [first.2 0 (Nat.zero_lt_succ _)] at hit
    contradiction
  · intro i q zs z lt path step
    exact no_earlier_witness g concrete first (Nat.succ_lt_succ lt) path step

/-- A raw Init failure needs no parent record, including a pruned seed -/
theorem initial_failure (first : g.firstBad g.layer 0) :
    ∃ x ∈ g.seeds, g.bad x = true := List.any_eq_true.mp first.1

/-- Each admitted edge from a representative can be transported into its orbit -/
def Transport : Prop :=
  ∀ p q x, g.canon q = p → x ∈ g.next p → g.keep p x = true →
    ∃ y ∈ g.next q, g.keep q y = true ∧ g.canon y = g.canon x

/-- A quotient layer has concrete witnesses if the action preserves admitted transitions -/
theorem lift_path (move : Transport g) {d k} (h : g.Reach d k) :
    ∃ x xs, Path g d x xs ∧ g.canon x = k := by
  induction h with
  | root h =>
    simp only [Graph.roots, mem_unique, List.mem_map, List.mem_filter] at h
    obtain ⟨x,⟨seed,keep⟩,rfl⟩ := h
    exact ⟨x,[x],.root seed keep,rfl⟩
  | edge _ edge ih =>
    obtain ⟨q,ys,path,key⟩ := ih
    simp only [Graph.row, List.mem_map, List.mem_filter] at edge
    obtain ⟨x,⟨step,keep⟩,rfl⟩ := edge
    obtain ⟨y,raw,ok,same⟩ := move _ _ _ key step keep
    exact ⟨y,ys ++ [y],.step path raw ok,same⟩

end Trace

namespace Examples

/-- A shortcut reaches c twice, so its outgoing edge is also repeated -/
inductive V where | a | b | c | d deriving DecidableEq
open V

def diamond : Graph V where
  seeds := [a]
  next
    | a => [b,c]
    | b => [c]
    | c => [d]
    | d => []

def height : V → Nat
  | a => 0
  | b => 1
  | c => 2
  | d => 3

theorem acyclic_shortcut :
    (∀ p, ∀ x ∈ diamond.next p, height p < height x) ∧
    c ∈ diamond.next a ∧ height c = height a + 2 ∧
    (diamond.history 2).length > (diamond.global 2).2.length ∧
    (diamond.emissions diamond.layer 3).length >
      (diamond.emissions (fun i => (diamond.global i).1) 3).length := by
  constructor
  · intro p x
    cases p <;> cases x <;> decide
  · decide

def mixed : Graph V where
  seeds := [a,b]
  next x := if x = a then [b] else []

theorem mixed_initial :
    (∀ p, ∀ x ∈ mixed.next p, height x = height p + 1) ∧
    height a ≠ height b ∧ b ∈ mixed.layer 0 ∧ b ∈ mixed.layer 1 ∧
    (mixed.history 1).length > (mixed.global 1).2.length := by
  constructor
  · intro p x
    cases p <;> cases x <;> decide
  · decide

def swap : V → V
  | a => c
  | b => d
  | c => a
  | d => b

def orbit : Graph V where
  seeds := [a,d]
  next
    | a => [b]
    | c => [d]
    | _ => []
  canon
    | a | c => a
    | b | d => d

def asym : V → Nat
  | a | d => 1
  | b => 2
  | c => 0

/-- The graph commutes with a genuine involution, but the seeds are not orbit closed -/
theorem asymmetric_rank :
    (∀ p, swap (swap p) = p ∧ orbit.canon (swap p) = orbit.canon p ∧
      orbit.next (swap p) = (orbit.next p).map swap) ∧
    (∀ p, ∀ x ∈ orbit.next p, asym x = asym p + 1) ∧
    (∀ x ∈ orbit.seeds, asym x = 1) ∧ asym (orbit.canon b) ≠ asym b ∧
    (orbit.history 1).length > (orbit.global 1).2.length := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro p
    cases p <;> decide
  · intro p x
    cases p <;> cases x <;> decide
  · intro x
    cases x <;> decide

/-- Two disjoint branches merge after three large or six small steps -/
def bounded : Graph (Fin 9) where
  seeds := [0]
  next x := match x.val with
    | 0 => [1,7]
    | 1 => [2]
    | 2 => [3]
    | 3 => [4]
    | 4 => [5]
    | 5 => [6]
    | 7 => [8]
    | 8 => [6]
    | _ => []

def grade (x : Fin 9) := if x = 7 then 2 else if x = 8 then 4 else x.val

def windowTwo (g : Graph S) : Nat → List S × List S
  | 0 => ([], g.roots)
  | n+1 =>
    let (prev, now) := windowTwo g n
    (now, (g.expand now).filter (fun x => decide (x ∉ prev ++ now)))

theorem bounded_steps_insufficient :
    (∀ p, ∀ x ∈ bounded.next p, grade p + 1 ≤ grade x ∧ grade x ≤ grade p + 2) ∧
    6 ∈ (windowTwo bounded 3).2 ∧ 6 ∈ (windowTwo bounded 6).2 ∧
    6 ∉ (bounded.global 6).1 := by decide

end Examples
end RankedBfs
