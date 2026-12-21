prelude
import Init.Data.List.Nat.Range
import Init.Data.List.Perm

/- Composition applies the right factor first. A frame sends local names to concrete names. -/
namespace Sym

structure Group (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left : ∀ x, mul one x = x
  right : ∀ x, mul x one = x
  cancelL : ∀ x, mul (inv x) x = one
  cancelR : ∀ x, mul x (inv x) = one
  elems : List G
  total : ∀ g, g ∈ elems

variable {G S A : Type}

namespace Group
variable (F : Group G)

def pow (g : G) : Nat → G
  | 0 => F.one
  | i+1 => F.mul g (pow g i)

theorem pow_add (g : G) (i j : Nat) :
    F.pow g (i+j) = F.mul (F.pow g i) (F.pow g j) := by
  induction i with
  | zero => rw [Nat.zero_add, pow, F.left]
  | succ i ih => rw [Nat.succ_add, pow, ih, ← F.assoc, ← pow]

/-- More powers than elements force a positive return to the identity -/
theorem period (g : G) : ∃ m, 0 < m ∧ F.pow g m = F.one := by
  apply Classical.byContradiction
  intro no
  have distinct : ((List.range (F.elems.length + 1)).map (F.pow g)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro i j lt eq
    apply no
    refine ⟨j-i, Nat.sub_pos_of_lt lt, ?_⟩
    have h := F.pow_add g i (j-i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt lt), ← eq] at h
    have k := congrArg (F.mul (F.inv (F.pow g i))) h
    rw [← F.assoc, F.cancelL, F.left] at k
    exact k.symm
  have bad := distinct.length_le_of_subset (l₂ := F.elems) (fun {x} _ => F.total x)
  rw [List.length_map, List.length_range] at bad
  exact Nat.not_succ_le_self _ bad
end Group

structure Action (F : Group G) (X : Type) where
  act : G → X → X
  unit : ∀ x, act F.one x = x
  comp : ∀ g h x, act (F.mul g h) x = act g (act h x)

variable {F : Group G}

theorem Action.undo (a : Action F S) (g : G) (x : S) :
    a.act (F.inv g) (a.act g x) = x := by
  rw [← a.comp, F.cancelL, a.unit]

theorem Action.redo (a : Action F S) (g : G) (x : S) :
    a.act g (a.act (F.inv g) x) = x := by
  rw [← a.comp, F.cancelR, a.unit]

structure System (F : Group G) (S A : Type) where
  st : Action F S
  lab : Action F A
  canon : S → S
  repPerm : S → G
  rep : ∀ s, st.act (repPerm s) s = canon s
  invariant : ∀ g s, canon (st.act g s) = canon s
  Init : S → Prop
  Step : S → A → S → Prop
  initial : ∀ g s, Init (st.act g s) ↔ Init s
  step : ∀ g s a t, Step (st.act g s) (lab.act g a) (st.act g t) ↔ Step s a t

/-- The endpoint of a concrete event is the next source or the path endpoint -/
abbrev Event (S A : Type) := S × A

structure Arc (S A G : Type) where
  src : S
  label : A
  perm : G
  dst : S

inductive Walk {E : Type} (R : S → E → S → Prop) : S → List E → S → Prop where
  | nil (s) : Walk R s [] s
  | cons {s e t xs u} : R s e t → Walk R t xs u → Walk R s (e :: xs) u

theorem Walk.join {E : Type} {R : S → E → S → Prop} {s t u : S} {x y : List E}
    (l : Walk R s x t) (r : Walk R t y u) : Walk R s (x ++ y) u := by
  induction l with
  | nil => exact r
  | cons e _ ih => exact .cons e (ih r)

namespace System
variable (T : System F S A)

def Enabled (s : S) (a : A) := ∃ t, T.Step s a t

theorem enabled_eq (g : G) (s : S) (a : A) :
    T.Enabled (T.st.act g s) (T.lab.act g a) ↔ T.Enabled s a := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨T.st.act (F.inv g) t, (T.step g s a _).mp (by rwa [T.st.redo])⟩
  · rintro ⟨t, h⟩
    exact ⟨_, (T.step g s a t).mpr h⟩

def Vertex (u : S) := T.canon u = u

theorem vertex_canon (s : S) : T.Vertex (T.canon s) := by
  unfold Vertex
  exact (congrArg T.canon (T.rep s).symm).trans (T.invariant _ _)

def Concrete (s : S) (e : Event S A) (t : S) := e.1 = s ∧ T.Step s e.2 t

inductive SymQuotient : S → Arc S A G → S → Prop where
  | edge {u a t} : T.Vertex u → T.Step u a t →
      SymQuotient u ⟨u, a, T.repPerm t, T.canon t⟩ (T.canon t)

def net (F : Group G) : List (Arc S A G) → G
  | [] => F.one
  | e :: es => F.mul (F.inv e.perm) (net F es)

def lift (h : G) : List (Arc S A G) → List (Event S A)
  | [] => []
  | e :: es => (T.st.act h e.src, T.lab.act h e.label) ::
      lift (F.mul h (F.inv e.perm)) es

theorem lift_length (h : G) (q : List (Arc S A G)) : (T.lift h q).length = q.length := by
  induction q generalizing h with
  | nil => rfl
  | cons _ _ ih => rw [lift, List.length_cons, ih, List.length_cons]

theorem path_lift {u v : S} {q : List (Arc S A G)}
    (w : Walk T.SymQuotient u q v) (h : G) :
    Walk T.Concrete (T.st.act h u) (T.lift h q) (T.st.act (F.mul h (net F q)) v) := by
  induction w generalizing h with
  | nil => rw [net, F.right]; exact .nil _
  | cons e _ ih =>
    cases e with
    | @edge a t _ step =>
      rw [lift, net, ← F.assoc]
      refine .cons ⟨rfl, ?_⟩ (ih _)
      change T.Step _ (T.lab.act h a) (T.st.act (F.mul h (F.inv (T.repPerm t))) (T.canon t))
      rw [T.st.comp, ← T.rep, T.st.undo]
      exact (T.step ..).mpr step

/-- Relational replay requires the given annotations at each step, including the last frame -/
inductive Replay : G → List (Arc S A G) → List (Event S A) → G → Prop where
  | nil (h) : Replay h [] [] h
  | cons {h k es xs} (e : Arc S A G) : Replay (F.mul h (F.inv e.perm)) es xs k →
      Replay h (e :: es) ((T.st.act h e.src, T.lab.act h e.label) :: xs) k

theorem replay_iff {h k : G} {q : List (Arc S A G)} {x : List (Event S A)} :
    T.Replay h q x k ↔ x = T.lift h q ∧ k = F.mul h (net F q) := by
  constructor
  · intro r
    induction r with
    | nil => rw [net, F.right]; exact ⟨rfl, rfl⟩
    | cons _ _ ih => rw [lift, net, ih.1, ih.2, F.assoc]; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    induction q generalizing h with
    | nil => rw [net, F.right]; exact .nil _
    | cons e _ ih => rw [net, ← F.assoc]; exact .cons e ih

/-- Project in the incoming frame, even when the source has a nontrivial stabilizer -/
theorem project {s t : S} {xs : List (Event S A)} (w : Walk T.Concrete s xs t)
    (h : G) (start : T.st.act h (T.canon s) = s) :
    ∃ q, Walk T.SymQuotient (T.canon s) q (T.canon t) ∧ T.lift h q = xs ∧
      T.st.act (F.mul h (net F q)) (T.canon t) = t := by
  induction w generalizing h with
  | nil => exact ⟨[], .nil _, rfl, by rw [net, F.right]; exact start⟩
  | @cons s e t xs u edge _ ih =>
    let a := T.lab.act (F.inv h) e.2
    let y := T.st.act (F.inv h) t
    have src : T.st.act (F.inv h) s = T.canon s :=
      (congrArg (T.st.act (F.inv h)) start.symm).trans (T.st.undo ..)
    have step : T.Step (T.canon s) a y := by
      rw [← src]
      exact (T.step ..).mpr edge.2
    have dst : T.canon y = T.canon t := T.invariant _ _
    have next : T.st.act (F.mul h (F.inv (T.repPerm y))) (T.canon t) = t := by
      rw [T.st.comp, ← dst, ← T.rep, T.st.undo]
      exact T.st.redo _ _
    obtain ⟨q, path, eq, last⟩ := ih _ next
    rw [← dst] at path
    refine ⟨_, .cons (.edge (T.vertex_canon s) step) path, ?_, by rw [net, ← F.assoc]; exact last⟩
    rw [lift]
    change (T.st.act h (T.canon s), T.lab.act h (T.lab.act (F.inv h) e.2)) ::
      T.lift (F.mul h (F.inv (T.repPerm y))) q = e :: xs
    rw [eq, start, T.lab.redo, ← edge.1]

def rounds (h : G) (c : List (Arc S A G)) : Nat → List (Event S A)
  | 0 => []
  | n+1 => rounds h c n ++ T.lift (F.mul h (F.pow (net F c) n)) c

theorem rounds_length (h : G) (c : List (Arc S A G)) (n : Nat) :
    (T.rounds h c n).length = n * c.length := by
  induction n with
  | zero => rw [rounds, Nat.zero_mul]; rfl
  | succ n ih => rw [rounds, List.length_append, ih, lift_length, Nat.succ_mul]

theorem walk_rounds {v : S} {c : List (Arc S A G)} (w : Walk T.SymQuotient v c v)
    (h : G) (n : Nat) :
    Walk T.Concrete (T.st.act h v) (T.rounds h c n)
      (T.st.act (F.mul h (F.pow (net F c) n)) v) := by
  induction n with
  | zero => rw [Group.pow, F.right]; exact .nil _
  | succ n ih =>
    have endFrame := F.pow_add (net F c) n 1
    have one : F.pow (net F c) 1 = net F c := F.right _
    rw [one] at endFrame
    rw [rounds, endFrame, ← F.assoc]
    exact ih.join (T.path_lift w _)

structure Lasso {E : Type} (I : S → Prop) (R : S → E → S → Prop)
    (s v : S) (stem cycle : List E) : Prop where
  init : I s
  reach : Walk R s stem v
  loop : Walk R v cycle v
  nonempty : 0 < cycle.length

theorem twist {s v : S} {b c : List (Arc S A G)}
    (l : Lasso T.Init T.SymQuotient s v b c) (h : G) {m : Nat}
    (pos : 0 < m) (order : F.pow (net F c) m = F.one) :
    Lasso T.Init T.Concrete (T.st.act h s) (T.st.act (F.mul h (net F b)) v)
      (T.lift h b) (T.rounds (F.mul h (net F b)) c m) := by
  refine ⟨(T.initial ..).mpr l.init, T.path_lift l.reach h, ?_, ?_⟩
  · have w := T.walk_rounds l.loop (F.mul h (net F b)) m
    rw [order, F.right] at w
    exact w
  · rw [rounds_length]
    exact Nat.mul_pos pos l.nonempty

theorem project_lasso {s v : S} {b c : List (Event S A)}
    (l : Lasso T.Init T.Concrete s v b c) :
    ∃ h p q, Lasso T.Init T.SymQuotient (T.canon s) (T.canon v) p q ∧
      T.lift h p = b ∧ T.lift (F.mul h (net F p)) q = c := by
  let h := F.inv (T.repPerm s)
  have start : T.st.act h (T.canon s) = s := by rw [← T.rep]; exact T.st.undo _ _
  obtain ⟨p, reach, ep, middle⟩ := T.project l.reach h start
  obtain ⟨q, loop, eq, _⟩ := T.project l.loop (F.mul h (net F p)) middle
  refine ⟨h, p, q, ⟨(T.initial h _).mp (start.symm ▸ l.init), reach, loop, ?_⟩, ep, eq⟩
  rw [← T.lift_length (F.mul h (net F p)), eq]
  exact l.nonempty

def rename (g : G) (e : Event S A) : Event S A := (T.st.act g e.1, T.lab.act g e.2)

theorem lift_mul (g h : G) (q : List (Arc S A G)) :
    T.lift (F.mul g h) q = (T.lift h q).map (T.rename g) := by
  induction q generalizing h with
  | nil => rfl
  | cons e es ih =>
    rw [lift, lift, List.map_cons, F.assoc, ih, T.st.comp, T.lab.comp]
    rfl

def Seen (B : Event S A → Prop) (xs : List (Event S A)) := ∃ e, e ∈ xs ∧ B e

theorem seen_rounds (B : Event S A → Prop) (h : G) (q : List (Arc S A G)) (m : Nat) :
    Seen B (T.rounds h q m) ↔
      ∃ i, i < m ∧ Seen B (T.lift (F.mul h (F.pow (net F q) i)) q) := by
  induction m with
  | zero =>
    constructor
    · rintro ⟨e, mem, _⟩; cases mem
    · rintro ⟨i, lt, _⟩; exact False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    rw [rounds]
    constructor
    · rintro ⟨e, mem, hit⟩
      cases List.mem_append.mp mem with
      | inl prev =>
        obtain ⟨i, lt, seen⟩ := ih.mp ⟨e, prev, hit⟩
        exact ⟨i, Nat.lt_succ_of_lt lt, seen⟩
      | inr last => exact ⟨n, Nat.lt_succ_self _, e, last, hit⟩
    · rintro ⟨i, lt, seen⟩
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
      | inl eq =>
        subst i
        obtain ⟨e, mem, hit⟩ := seen
        exact ⟨e, List.mem_append.mpr (.inr mem), hit⟩
      | inr prev =>
        obtain ⟨e, mem, hit⟩ := ih.mpr ⟨i, prev, seen⟩
        exact ⟨e, List.mem_append.mpr (.inl mem), hit⟩

/-- Each additional lap is a single global renaming of the first concrete lap -/
theorem lap (h k : G) (q : List (Arc S A G)) :
    T.lift k q = (T.lift h q).map (T.rename (F.mul k (F.inv h))) := by
  rw [← lift_mul, F.assoc, F.cancelL, F.right]

theorem seen_map (B : Event S A → Prop) (g : G) (x : List (Event S A)) :
    Seen B (x.map (T.rename g)) ↔ Seen (fun e => B (T.rename g e)) x := by
  constructor
  · rintro ⟨e, mem, hit⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    exact ⟨a, ha, hit⟩
  · rintro ⟨a, ha, hit⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, hit⟩

/-- Instantiating B with membership in any diagonal orbit gives equality of orbit sets -/
theorem orbit_exact (B : Event S A → Prop) (symm : ∀ g e, B (T.rename g e) ↔ B e)
    (h : G) (q : List (Arc S A G)) {m : Nat} (pos : 0 < m) :
    Seen B (T.rounds h q m) ↔ Seen B (T.lift h q) := by
  rw [seen_rounds]
  constructor
  · rintro ⟨i, _, hit⟩
    rw [T.lap h, T.seen_map] at hit
    obtain ⟨e, mem, ok⟩ := hit
    exact ⟨e, mem, (symm _ _).mp ok⟩
  · intro hit
    exact ⟨0, pos, by rw [Group.pow, F.right]; exact hit⟩

/-- A state observation for invariant Büchi acceptance -/
structure Atom where
  holds : S → Prop
  equiv : ∀ g s, holds (T.st.act g s) ↔ holds s

theorem buchi (B : T.Atom) (h : G) (q : List (Arc S A G)) {m : Nat} (pos : 0 < m) :
    Seen (fun e => B.holds e.1) (T.rounds h q m) ↔ Seen (fun e => B.holds e.1) (T.lift h q) :=
  T.orbit_exact _ (fun g e => B.equiv g e.1) h q pos

def InOrbit (x e : Event S A) := ∃ g, T.rename g x = e

theorem pair_orbits (x : Event S A) (h : G) (q : List (Arc S A G)) {m : Nat} (pos : 0 < m) :
    Seen (T.InOrbit x) (T.rounds h q m) ↔ Seen (T.InOrbit x) (T.lift h q) := by
  apply T.orbit_exact _ _ h q pos
  intro g e
  constructor
  · rintro ⟨k, eq⟩
    refine ⟨F.mul (F.inv g) k, ?_⟩
    have mapped := congrArg (T.rename (F.inv g)) eq
    unfold rename at mapped ⊢
    rw [T.st.comp, T.lab.comp]
    simp only [Action.undo] at mapped
    exact mapped
  · rintro ⟨k, rfl⟩
    exact ⟨F.mul g k, by unfold rename; rw [T.st.comp, T.lab.comp]⟩

theorem state_orbits (s : S) (h : G) (q : List (Arc S A G)) {m : Nat} (pos : 0 < m) :
    Seen (fun e => T.canon e.1 = T.canon s) (T.rounds h q m) ↔
    Seen (fun e => T.canon e.1 = T.canon s) (T.lift h q) := by
  apply T.orbit_exact _ _ h q pos
  intro g e
  change T.canon (T.st.act g e.1) = _ ↔ _
  rw [T.invariant]

end System
end Sym
