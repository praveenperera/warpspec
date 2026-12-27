import Init

namespace CompilerSoundness

inductive Policy where
  | stopOnViolation
  | continueSearch

variable {S : Type}

/-- The search checks a candidate before deciding whether to expand it -/
def expands (inv : S → Prop) : Policy → S → Prop
  | .stopOnViolation => inv
  | .continueSearch => fun _ => True

/-- A path can end in a rejected or violating candidate. Only its parents must pass -/
inductive Reach (root : S → Prop) (step : S → S → Prop) (keep : S → Prop)
    (action : S → S → Prop) (expand : S → Prop) : S → Prop where
  | init {s} : root s → Reach root step keep action expand s
  | next {s t} : Reach root step keep action expand s → keep s → expand s →
      step s t → action s t → Reach root step keep action expand t

variable {root keep inv : S → Prop} {step action : S → S → Prop}

/-- A range assumption need only hold where a parent can actually be expanded -/
theorem preserve {expand bound : S → Prop}
    (safe : ∀ s, keep s → expand s → bound s) {t}
    (path : Reach root step keep action expand t) :
    Reach root step keep action (fun s => expand s ∧ bound s) t := by
  induction path with
  | init h => exact .init h
  | next _ k e edge a ih => exact .next ih k ⟨e, safe _ k e⟩ edge a

theorem until_violation {t}
    (path : Reach root step keep action (expands inv .stopOnViolation) t) :
    Reach root step keep action (fun s => inv s ∧ (keep s ∧ inv s)) t :=
  preserve (expand := inv) (bound := fun s => keep s ∧ inv s) (fun _ k i => ⟨k, i⟩) path

theorem continued {t}
    (path : Reach root step keep action (expands inv .continueSearch) t) :
    Reach root step keep action (fun s => True ∧ keep s) t :=
  preserve (expand := fun _ => True) (bound := keep) (fun _ k _ => k) path

/-- The only path to 3 crosses the state excluded by the invariant -/
def grid (expand : Nat → Prop) :=
  Reach (fun x => x = 0) (fun x y => x < 3 ∧ y = x + 1)
    (fun _ => True) (fun _ _ => True) expand

theorem clipped_range :
    grid (expands (fun x => x ≠ 2) .continueSearch) 3 ∧
    ¬ grid (fun x => x ≠ 2) 3 := by
  constructor
  · have start : grid (expands (fun x => x ≠ 2) .continueSearch) 0 := .init rfl
    have one := Reach.next (t := 1) start trivial trivial ⟨by decide, rfl⟩ trivial
    have two := Reach.next (t := 2) one trivial trivial ⟨by decide, rfl⟩ trivial
    exact .next two trivial trivial ⟨by decide, rfl⟩ trivial
  · intro path
    cases path with
    | init h => contradiction
    | next _ _ ne edge _ => omega

/-- A check for x ≤ 2 passes on the clipped graph but cannot encode the real next state -/
theorem false_bound :
    (∀ x, grid (fun n => n ≠ 2) x → x ≤ 2) ∧
    (∃ x, grid (expands (fun n => n ≠ 2) .continueSearch) x ∧ ¬ x ≤ 2) := by
  refine ⟨?_, 3, clipped_range.left, by decide⟩
  intro x path
  cases path with
  | init h => omega
  | next _ _ ne edge _ => omega

inductive Visit where
  | miss
  | witness
  | fault
  deriving DecidableEq

/-- The first witness ends the walk before a later evaluation error -/
def first : List Visit → Option Visit
  | [] => none
  | .miss :: rest => first rest
  | x :: _ => some x

def orderedPlan (left right : List Visit) := left ++ right

/-- Equal membership does not imply equal first outcomes or equal generation counts -/
theorem union_counterexample :
    let plan := orderedPlan [.witness, .witness] [.fault]
    let canonicalSet := [Visit.fault, .witness]
    (∀ x, x ∈ plan ↔ x ∈ canonicalSet) ∧
    first plan = some .witness ∧ first canonicalSet = some .fault ∧
    plan.length = 3 ∧ canonicalSet.length = 2 := by
  refine ⟨?_, by decide⟩
  intro x
  cases x <;> decide

theorem same_walk {xs ys : List Visit} (copies : xs.length = ys.length)
    (order : ∀ i h k, xs.get ⟨i, h⟩ = ys.get ⟨i, k⟩) :
    first xs = first ys ∧ xs.length = ys.length := by
  exact ⟨congrArg first (List.ext_get copies order), copies⟩

/-- One pass over the remaining ordinals of a bounded family -/
def walk (cursor remaining : Nat) := List.range' cursor remaining

theorem cursor_step (cursor remaining : Nat) :
    walk cursor (remaining + 1) = cursor :: walk (cursor + 1) remaining ∧
    (∀ i ∈ walk (cursor + 1) remaining, cursor < i) := by
  constructor
  · exact List.range'_succ
  · intro i h
    obtain ⟨offset, _, eq⟩ := List.mem_range'.mp h
    omega

theorem once_per_ordinal (cursor remaining : Nat) :
    (walk cursor remaining).Nodup ∧ (walk cursor remaining).length = remaining :=
  ⟨List.nodup_range', List.length_range'⟩

def cap : Nat := 1073741824
def advance (copies choices : Nat) := min (copies * choices) cap

/-- A u32-sized factor fits the lowering's wide intermediate before the next cap -/
theorem fits_wide {copies choices : Nat} (c : copies ≤ cap) (n : choices ≤ 4294967295) :
    copies * choices < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul c n) (by decide)

/-- Capping each factor is exact, even when a later factor has no successes -/
theorem capped_product (copies choices : Nat) :
    advance (min copies cap) choices = min (copies * choices) cap := by
  unfold advance
  by_cases h : copies ≤ cap
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
    cases choices with
    | zero => simp
    | succ n =>
      rw [Nat.mul_succ, Nat.mul_succ]
      omega

/-- Zero choices disable a slot; only positive counts use the packed count field -/
def packedCount (n : Nat) := if n < cap then n else 0

theorem checked_sentinel (n : Nat) (tag : Nat) (ht : tag < 4) :
    let raw := 4 * packedCount (min n cap) + tag
    raw < 4294967296 ∧ raw % 4 = tag ∧
    (n < cap → raw / 4 = n) ∧ (cap ≤ n → raw / 4 = 0) := by
  unfold packedCount cap
  split <;> omega

/-- An enabled build returns its next cursor and its raw packed count field -/
def buildStep (cursor n : Nat) : Nat × Nat :=
  let total := min n cap
  let next := if cursor + 1 < total ∧ total ≠ cap then cursor + 1 else 0
  (next, packedCount (if total = cap then cap else 1))

theorem single_draw {cursor n : Nat} (enabled : cursor < n) (fits : n < cap) :
    buildStep cursor n = (if cursor + 1 < n then cursor + 1 else 0, 1) ∧
    cursor + 1 < 4294967296 := by
  have one : packedCount 1 = 1 := by decide
  simp [buildStep, Nat.min_eq_left (Nat.le_of_lt fits), Nat.ne_of_lt fits, one]
  unfold cap at fits
  omega

theorem wide_fork {n : Nat} (wide : cap ≤ n) : buildStep 0 n = (0, 0) := by
  simp [buildStep, Nat.min_eq_right wide, packedCount]

inductive StreamEvent where
  | kept
  | overflow

/-- A buffered search consumes the emitted candidates before the optional fork stop -/
def stream (n : Nat) : List StreamEvent :=
  let copies := min n cap
  let count := if copies = cap then 1 else copies
  List.replicate count .kept ++ (if copies = cap then [.overflow] else [])

theorem stream_exact {n : Nat} (fits : n < cap) :
    stream n = List.replicate n .kept := by
  simp [stream, Nat.min_eq_left (Nat.le_of_lt fits), Nat.ne_of_lt fits]

theorem stream_wide {n : Nat} (wide : cap ≤ n) :
    stream n = [.kept, .overflow] := by
  simp [stream, Nat.min_eq_right wide]

theorem six_filters : stream (1024 ^ 6) = [.kept, .overflow] :=
  stream_wide (by decide)

end CompilerSoundness
