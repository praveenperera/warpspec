import Init

namespace LirGrowth

-- a select adds its root and condition to two complete copies of the prior value
def expanded : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * expanded n + 2

theorem exponential (n : Nat) : 2 ^ n ≤ expanded n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, expanded]
    omega

-- the same recurrence applies to two distinct continuations even with local operands
theorem branchCounterexample : expanded 5 > 1 + 5 * 5 := by decide

-- each step emits one let, a select, a condition and two local reads
def shared : Nat → Nat
  | 0 => 1
  | n + 1 => shared n + 5

theorem linear (n : Nat) : shared n = 1 + 5 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shared, ih, Nat.mul_succ, Nat.add_assoc]

inductive Stop where
  | budgetExceeded

def charge (limit used cost : Nat) : Except Stop Nat :=
  if used + cost ≤ limit then .ok (used + cost) else .error .budgetExceeded

theorem cutoff (limit used cost : Nat) (h : limit < used + cost) :
    charge limit used cost = .error .budgetExceeded := by
  simp [charge, Nat.not_le.mpr h]

def run (limit used : Nat) : List Nat → Except Stop Nat
  | [] => .ok used
  | cost :: rest => match charge limit used cost with
    | .error e => .error e
    | .ok next => run limit next rest

theorem reject (limit used cost : Nat) (rest : List Nat) (h : limit < used + cost) :
    run limit used (cost :: rest) = .error .budgetExceeded := by
  rw [run, cutoff limit used cost h]

theorem bounded (limit used total : Nat) (costs : List Nat) (h : used ≤ limit)
    (ok : run limit used costs = .ok total) : used ≤ total ∧ total ≤ limit := by
  induction costs generalizing used with
  | nil =>
    simp [run] at ok
    omega
  | cons cost rest ih =>
    by_cases fits : used + cost ≤ limit
    · simp [run, charge, fits] at ok
      have next := ih (used + cost) fits ok
      omega
    · rw [reject _ _ _ _ (Nat.lt_of_not_ge fits)] at ok
      contradiction

#print axioms exponential
#print axioms branchCounterexample
#print axioms linear
#print axioms cutoff
#print axioms reject
#print axioms bounded

end LirGrowth
