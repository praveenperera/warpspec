prelude
import Init

namespace Orbit

/-- S can include a tableau node. O records the observations on the selected
edge, including source acceptance, enabledness and the actions actually taken. -/
structure Graph (S O : Type) where
  states : List S
  total : ∀ s, s ∈ states
  Init : S → Prop
  Step : S → O → S → Prop

variable {S O K : Type} {T : Graph S O}

/-- A subgroup of permutations acting by evaluation. Keeping O fixed requires
the monitored predicates to be invariant under every allowed renaming. -/
structure Symmetry (T : Graph S O) where
  perm : (S → S) → Prop
  unit : perm id
  comp : ∀ {f g}, perm f → perm g → perm (f ∘ g)
  inverse : ∀ {f}, perm f → ∃ g, perm g ∧ (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x)
  initial : ∀ {f}, perm f → ∀ x, T.Init (f x) ↔ T.Init x
  step : ∀ {f}, perm f → ∀ x o y, T.Step (f x) o (f y) ↔ T.Step x o y
  canon : S → S
  rep : ∀ x, ∃ f, perm f ∧ f x = canon x
  constant : ∀ {f}, perm f → ∀ x, canon (f x) = canon x

inductive Walk (T : Graph S O) : S → List O → S → Prop
  | nil (x) : Walk T x [] x
  | cons {x y z o os} : T.Step x o y → Walk T y os z → Walk T x (o :: os) z

theorem Walk.append {x y z a b} (p : Walk T x a y) (q : Walk T y b z) :
    Walk T x (a ++ b) z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

inductive Reachable (T : Graph S O) : S → Prop
  | initial {x} : T.Init x → Reachable T x
  | step {x y o} : Reachable T x → T.Step x o y → Reachable T y

def Seen (p : O → Prop) (os : List O) := ∃ o ∈ os, p o

/-- Each generalized Büchi set must be visited. A weak obligation requires
a disabled position or a firing. A strong one responds to any enablement. -/
structure Monitor (O : Type) where
  accept : List (O → Prop)
  weak : List ((O → Prop) × (O → Prop))
  strong : List ((O → Prop) × (O → Prop))

def Fair (m : Monitor O) (os : List O) : Prop :=
  (∀ p ∈ m.accept, Seen p os) ∧
  (∀ r ∈ m.weak, Seen (fun o => ¬r.1 o) os ∨ Seen r.2 os) ∧
  (∀ r ∈ m.strong, Seen r.1 os → Seen r.2 os)

def Lasso (T : Graph S O) (m : Monitor O) (stem loop : List O) : Prop :=
  ∃ x y, T.Init x ∧ Walk T x stem y ∧ Walk T y loop y ∧ loop ≠ [] ∧ Fair m loop

def laps (os : List O) : Nat → List O
  | 0 => []
  | n+1 => os ++ laps os n

theorem mem_laps (os : List O) (o : O) {n : Nat} (pos : 0 < n) :
    o ∈ laps os n ↔ o ∈ os := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => simp [laps]
    | succ k => rw [laps, List.mem_append, ih (Nat.succ_pos k), or_self]

theorem Fair.laps {m : Monitor O} {os : List O} (h : Fair m os) {n : Nat} (pos : 0 < n) :
    Fair m (Orbit.laps os n) := by
  simpa only [Fair, Seen, mem_laps _ _ pos] using h

namespace Symmetry
variable (a : Symmetry T)

def Same (x y : S) := ∃ f, a.perm f ∧ f x = y

theorem same_iff (x y : S) : a.Same x y ↔ a.canon x = a.canon y := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (a.constant hf x).symm
  · intro eq
    obtain ⟨f, hf, fx⟩ := a.rep x
    obtain ⟨g, hg, gy⟩ := a.rep y
    obtain ⟨i, hi, undo, _⟩ := a.inverse hg
    refine ⟨i ∘ f, a.comp hi hf, ?_⟩
    rw [Function.comp_apply, fx, eq, ← gy, undo]

theorem rename {f} (hf : a.perm f) {x y os} (p : Walk T x os y) :
    Walk T (f x) os (f y) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ((a.step hf _ _ _).mpr e) ih

/-- Only canonical vertices have incoming or outgoing edges. Parallel edges
with different observations remain separate. -/
def quotient : Graph S O where
  states := T.states
  total := T.total
  Init u := ∃ x, T.Init x ∧ a.canon x = u
  Step u o v := ∃ x y, T.Step x o y ∧ a.canon x = u ∧ a.canon y = v

theorem liftWalk {u v os} (p : Walk a.quotient u os v) {x} (hx : a.canon x = u) :
    ∃ y, Walk T x os y ∧ a.canon y = v := by
  induction p generalizing x with
  | nil => exact ⟨x, .nil _, hx⟩
  | cons e _ ih =>
    obtain ⟨s, t, edge, src, dst⟩ := e
    obtain ⟨f, hf, rfl⟩ := (a.same_iff s x).mpr (src.trans hx.symm)
    obtain ⟨y, rest, hy⟩ := ih ((a.constant hf t).trans dst)
    exact ⟨y, .cons ((a.step hf _ _ _).mpr edge) rest, hy⟩

private def iter (f : S → S) (x : S) : Nat → S
  | 0 => x
  | n+1 => f (iter f x n)

/-- A repeated state in a finite permutation orbit implies a return to x.
Cancel the common prefix using the inverse permutation. -/
private theorem period {f} (hf : a.perm f) (x : S) :
    ∃ n, 0 < n ∧ iter f x n = x := by
  obtain ⟨g, _, undo, _⟩ := a.inverse hf
  have cancel : ∀ i j, i < j → iter f x i = iter f x j →
      ∃ n, 0 < n ∧ iter f x n = x := by
    intro i
    induction i with
    | zero => exact fun j lt eq => ⟨j, lt, eq.symm⟩
    | succ i ih =>
      intro j lt eq
      cases j with
      | zero => contradiction
      | succ j =>
        have h := congrArg g eq
        rw [iter, iter, undo, undo] at h
        exact ih j (Nat.lt_of_succ_lt_succ lt) h
  apply Classical.byContradiction
  intro no
  have distinct : ((List.range (T.states.length + 1)).map (iter f x)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun {i j} lt eq => no (cancel i j lt eq)) List.pairwise_lt_range
  have bad := distinct.length_le_of_subset (l₂ := T.states) (fun {y} _ => T.total y)
  rw [List.length_map, List.length_range] at bad
  exact Nat.not_succ_le_self _ bad

private theorem repeatWalk {f} (hf : a.perm f) {x os} (p : Walk T x os (f x)) (n : Nat) :
    Walk T x (laps os n) (iter f x n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact p.append (a.rename hf ih)

/-- The same stem observations suffice. The cycle may require multiple laps
because the first lift can end at a permutation of its starting state. -/
theorem lift_fair_lasso {m : Monitor O} {stem loop} (h : Lasso a.quotient m stem loop) :
    ∃ n, 0 < n ∧ Lasso T m stem (laps loop n) := by
  obtain ⟨_, _, ⟨x, init, hx⟩, path, cycle, ne, fair⟩ := h
  obtain ⟨y, concrete, hy⟩ := a.liftWalk path hx
  obtain ⟨z, lap, hz⟩ := a.liftWalk cycle hy
  obtain ⟨f, hf, rfl⟩ := (a.same_iff y z).mpr (hy.trans hz.symm)
  obtain ⟨n, pos, close⟩ := a.period hf y
  have closed := a.repeatWalk hf lap n
  rw [close] at closed
  refine ⟨n, pos, x, y, init, concrete, closed, ?_, fair.laps pos⟩
  cases n with
  | zero => contradiction
  | succ n => simp [laps, ne]

theorem reachable_rename {f} (hf : a.perm f) {x} (h : Reachable T x) :
    Reachable T (f x) := by
  induction h with
  | initial i => exact .initial ((a.initial hf _).mpr i)
  | step _ e ih => exact .step ih ((a.step hf _ _ _).mpr e)

theorem reachable_canon {x} (h : Reachable T x) : Reachable T (a.canon x) := by
  obtain ⟨f, hf, eq⟩ := a.rep x
  rw [← eq]
  exact a.reachable_rename hf h

/-- Checking a predicate on a representative gives the right truth value
for each reachable state exactly when it is constant on reachable orbits. -/
theorem representative_iff (P : S → Prop) :
    (∀ x, Reachable T x → (P (a.canon x) ↔ P x)) ↔
    (∀ f, a.perm f → ∀ x, Reachable T x → (P (f x) ↔ P x)) := by
  constructor
  · intro h f hf x hx
    have eq := h (f x) (a.reachable_rename hf hx)
    rw [a.constant hf] at eq
    exact eq.symm.trans (h x hx)
  · intro h x hx
    obtain ⟨f, hf, eq⟩ := a.rep x
    rw [← eq]
    exact h f hf x hx

/-- The fingerprint is collision-free only on reachable states. Key
canonicalization must agree with fingerprinting the representative. -/
structure Compact (a : Symmetry T) (K : Type) where
  fp : S → K
  normalize : K → K
  injective : ∀ {x y}, Reachable T x → Reachable T y → fp x = fp y → x = y
  commutes : ∀ x, Reachable T x → normalize (fp x) = fp (a.canon x)

namespace Compact
variable {a} (c : Compact a K)

def key (x : S) := c.normalize (c.fp x)

theorem key_iff {x y} (hx : Reachable T x) (hy : Reachable T y) :
    c.key x = c.key y ↔ a.Same x y := by
  rw [key, key, c.commutes x hx, c.commutes y hy, a.same_iff]
  exact ⟨c.injective (a.reachable_canon hx) (a.reachable_canon hy), congrArg c.fp⟩

/-- A completed search keeps one concrete state per inserted key. Closure
is required only at retained states, so discarded duplicates need no expansion. -/
structure Finished (kept : List S) : Prop where
  sound : ∀ x ∈ kept, Reachable T x
  distinct : (kept.map c.key).Nodup
  roots : ∀ x, T.Init x → c.key x ∈ kept.map c.key
  closed : ∀ x ∈ kept, ∀ o y, T.Step x o y → c.key y ∈ kept.map c.key

variable {c} {kept : List S}

theorem Finished.covers (h : c.Finished kept) {x} (hx : Reachable T x) :
    ∃ y ∈ kept, a.Same x y := by
  have find : ∀ z, Reachable T z → c.key z ∈ kept.map c.key → ∃ y ∈ kept, a.Same z y := by
    intro z hz mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    exact ⟨y, hy, (c.key_iff hz (h.sound y hy)).mp eq.symm⟩
  induction hx with
  | initial i => exact find _ (.initial i) (h.roots _ i)
  | @step s t o hs e ih =>
    obtain ⟨_, hy, f, hf, rfl⟩ := ih
    have edge := (a.step hf _ _ _).mpr e
    have ht : Reachable T t := .step hs e
    have mem := h.closed _ hy o _ edge
    rw [← (c.key_iff ht (a.reachable_rename hf ht)).mpr ⟨f, hf, rfl⟩] at mem
    exact find t ht mem

theorem Finished.keys (h : c.Finished kept) (k : K) :
    k ∈ kept.map c.key ↔ ∃ x, Reachable T x ∧ c.fp (a.canon x) = k := by
  constructor
  · intro mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact ⟨x, h.sound x hx, (c.commutes x (h.sound x hx)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, same⟩ := h.covers hx
    exact List.mem_map.mpr ⟨y, hy,
      ((c.key_iff hx (h.sound y hy)).mpr same).symm.trans (c.commutes x hx)⟩

/-- Even queries for unreachable states are exact at the level of orbits.
A raw fingerprint query outside the reachable domain has no such guarantee. -/
theorem Finished.exact (h : c.Finished kept) (x : S) :
    a.canon x ∈ kept.map a.canon ↔ Reachable T x := by
  constructor
  · intro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    obtain ⟨f, hf, rfl⟩ := (a.same_iff y x).mpr eq
    exact a.reachable_rename hf (h.sound y hy)
  · intro hx
    obtain ⟨y, hy, same⟩ := h.covers hx
    exact List.mem_map.mpr ⟨y, hy, ((a.same_iff x y).mp same).symm⟩

theorem Finished.distinct_orbits (h : c.Finished kept) : (kept.map a.canon).Nodup := by
  have eq : kept.map c.key = (kept.map a.canon).map c.fp := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => c.commutes x (h.sound x hx))
  have d := h.distinct
  rw [eq] at d
  exact d.of_map c.fp (fun _ _ ne eq => ne (congrArg c.fp eq))

end Compact
end Symmetry

namespace Example

/-- The swap identifies both initial states. Each concrete step flips the bit. -/
def flip : Graph Bool Unit where
  states := [false, true]
  total := by decide
  Init _ := True
  Step x _ y := y = !x

def swap : Symmetry flip where
  perm f := f = id ∨ f = Bool.not
  unit := .inl rfl
  comp := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl (by funext b; cases b <;> rfl)
  inverse := by
    rintro _ (rfl | rfl)
    · exact ⟨id, .inl rfl, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨Bool.not, .inr rfl, Bool.not_not, Bool.not_not⟩
  initial := by intros; rfl
  step := by
    rintro _ (rfl | rfl) x _ y
    · rfl
    · simp [flip]
  canon _ := false
  rep := by
    intro x
    cases x
    · exact ⟨id, .inl rfl, rfl⟩
    · exact ⟨Bool.not, .inr rfl, rfl⟩
  constant := by intros; rfl

theorem asymmetric_miss :
    (∀ x, Reachable flip x → swap.canon x = false) ∧
    (∃ x, Reachable flip x ∧ x ≠ false) :=
  ⟨fun _ _ => rfl, true, .initial trivial, by decide⟩

theorem one_lap_fails :
    Walk swap.quotient false [()] false ∧ ¬ Walk flip false [()] false ∧
    Walk flip false (laps [()] 2) false := by
  refine ⟨.cons ⟨false, true, rfl, rfl, rfl⟩ (.nil _), ?_,
    .cons (y := true) rfl (.cons rfl (.nil _))⟩
  intro h
  cases h with
  | cons e rest =>
    cases rest
    exact Bool.false_ne_true e

end Example
end Orbit
