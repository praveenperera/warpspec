prelude
import Init

namespace Safety

/-- The verifier supplies the expected identity and semantics together. -/
structure Claim where
  model : String
  config : String
  invariant : String
  tlcInts : Bool
  deriving DecidableEq

/-- Full states, before any display aliases or symmetry reduction. -/
structure System (S : Type) where
  states : List S
  total : ∀ s, s ∈ states
  claim : Claim
  init : S → Bool
  next : S → S → Bool
  allowed : S → Bool
  actionConstraint : S → S → Bool
  safe : S → Bool

structure OrderedPath (S : Type) where
  claim : Claim
  states : List S

variable {S : Type} (sys : System S)

def root (s : S) := sys.init s && sys.allowed s

def edge (s t : S) := sys.next s t && sys.actionConstraint s t && sys.allowed t

/-- Consume each successor once. A singleton path can fail at Init. -/
def checkTail (s : S) : List S → Bool
  | [] => !sys.safe s
  | t :: ts => edge sys s t && checkTail t ts

def checkSafetyCert (cert : OrderedPath S) : Bool :=
  decide (cert.claim = sys.claim) &&
    match cert.states with
    | [] => false
    | s :: ts => root sys s && checkTail sys s ts

inductive Reachable : S → Prop
  | initial {s} : root sys s = true → Reachable s
  | step {s t} : Reachable s → edge sys s t = true → Reachable t

/-- The indices tie the endpoint to the exact supplied sequence. -/
inductive Path : S → List S → S → Prop
  | nil (s) : Path s [] s
  | cons {s t ts z} : edge sys s t = true → Path t ts z → Path s (t :: ts) z

def Counterexample (cert : OrderedPath S) : Prop :=
  cert.claim = sys.claim ∧ ∃ s ts z, cert.states = s :: ts ∧
    root sys s = true ∧ Path sys s ts z ∧ sys.safe z = false

theorem Path.reachable {s ts z} (p : Path sys s ts z) (h : Reachable sys s) :
    Reachable sys z := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (.step h e)

theorem tail_iff (s : S) (ts : List S) :
    checkTail sys s ts = true ↔ ∃ z, Path sys s ts z ∧ sys.safe z = false := by
  induction ts generalizing s with
  | nil =>
    simp only [checkTail, Bool.not_eq_true']
    constructor
    · exact fun h => ⟨s, .nil s, h⟩
    · rintro ⟨z, p, bad⟩
      cases p
      exact bad
  | cons t ts ih =>
    rw [checkTail, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨e, z, p, bad⟩
      exact ⟨z, .cons e p, bad⟩
    · rintro ⟨z, p, bad⟩
      cases p with
      | cons e rest => exact ⟨e, z, rest, bad⟩

theorem check_iff (cert : OrderedPath S) :
    checkSafetyCert sys cert = true ↔ Counterexample sys cert := by
  unfold checkSafetyCert Counterexample
  rw [Bool.and_eq_true, decide_eq_true_eq]
  cases cert.states with
  | nil => simp
  | cons s ts =>
    simp only [Bool.and_eq_true, tail_iff, List.cons.injEq]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨h, z, p, bad⟩
      exact ⟨s, ts, z, ⟨rfl, rfl⟩, h, p, bad⟩
    · rintro ⟨_, _, z, ⟨rfl, rfl⟩, h, p, bad⟩
      exact ⟨h, z, p, bad⟩

theorem checkSafetyCert_sound {cert : OrderedPath S} (h : checkSafetyCert sys cert = true) :
    Counterexample sys cert ∧ ∃ z, Reachable sys z ∧ sys.safe z = false := by
  have valid := (check_iff sys cert).mp h
  refine ⟨valid, ?_⟩
  obtain ⟨_, s, ts, z, _, start, p, bad⟩ := valid
  exact ⟨z, p.reachable sys (.initial start), bad⟩

theorem checkSafetyCert_complete {cert : OrderedPath S} (h : Counterexample sys cert) :
    checkSafetyCert sys cert = true :=
  (check_iff sys cert).mpr h

theorem Path.snoc {x ts y z} (p : Path sys x ts y) (e : edge sys y z = true) :
    Path sys x (ts ++ [z]) z := by
  induction p with
  | nil => exact .cons e (.nil _)
  | cons first _ ih => exact .cons first (ih e)

/-- Every reachable violation has a certificate ending at that very state. -/
theorem exists_certificate {z} (hz : Reachable sys z) (bad : sys.safe z = false) :
    ∃ s ts, Path sys s ts z ∧ checkSafetyCert sys ⟨sys.claim, s :: ts⟩ = true := by
  have path : ∃ s ts, root sys s = true ∧ Path sys s ts z := by
    clear bad
    induction hz with
    | initial h => exact ⟨_, [], h, .nil _⟩
    | step _ e ih =>
      obtain ⟨s, ts, start, p⟩ := ih
      exact ⟨s, _, start, p.snoc sys e⟩
  obtain ⟨s, ts, start, p⟩ := path
  exact ⟨s, ts, p, checkSafetyCert_complete sys ⟨rfl, s, ts, z, rfl, start, p, bad⟩⟩

/-- WarpSpec checks invariants even on generated states pruned by a constraint.
The second component records permission to expand. Replay recomputes this bit
from the incoming edge, since an action constraint can depend on the parent. -/
def replay : System (S × Bool) where
  states := sys.states.flatMap fun s => [(s, false), (s, true)]
  total := by
    rintro ⟨s, b⟩
    apply List.mem_flatMap.mpr
    exact ⟨s, sys.total s, by cases b <;> simp⟩
  claim := sys.claim
  init x := sys.init x.1 && (x.2 == sys.allowed x.1)
  next x y := x.2 && sys.next x.1 y.1 &&
    (y.2 == (sys.actionConstraint x.1 y.1 && sys.allowed y.1))
  allowed _ := true
  actionConstraint _ _ := true
  safe x := sys.safe x.1

def Generated (z : S) := sys.init z = true ∨ ∃ s, Reachable sys s ∧ sys.next s z = true

theorem replay_reachable {x} (h : Reachable (replay sys) x) :
    Generated sys x.1 ∧ (x.2 = true → Reachable sys x.1) := by
  induction h with
  | initial i =>
    simp [root, replay] at i
    exact ⟨.inl i.1, fun kept => .initial (by simp [root, i.1, i.2.symm.trans kept])⟩
  | @step s t _ e ih =>
    simp [edge, replay] at e
    have parent := ih.2 e.1.1
    refine ⟨.inr ⟨s.1, parent, e.1.2⟩, fun kept => .step parent ?_⟩
    have constraints := e.2.symm.trans kept
    rw [Bool.and_eq_true] at constraints
    simp [edge, e.1.2, constraints.1, constraints.2]

theorem replay_sound {cert} (h : checkSafetyCert (replay sys) cert = true) :
    ∃ z, Generated sys z ∧ sys.safe z = false := by
  obtain ⟨z, hz, bad⟩ := (checkSafetyCert_sound _ h).2
  exact ⟨z.1, (replay_reachable sys hz).1, bad⟩

namespace Examples

def counter : System (Fin 3) where
  states := [0, 1, 2]
  total := by decide
  claim := ⟨"counter", "limit=2", "belowTwo", false⟩
  init s := s == 0
  next s t := s.val < t.val
  allowed _ := true
  actionConstraint s t := t.val == s.val + 1
  safe s := s != 2

def cert : OrderedPath (Fin 3) := ⟨counter.claim, [0, 1, 2]⟩

example : checkSafetyCert counter cert = true := by decide
example : checkSafetyCert counter { cert with states := [] } = false := by decide
example : checkSafetyCert counter { cert with states := [1, 2] } = false := by decide
example : checkSafetyCert counter { cert with states := [0, 2] } = false := by decide
example : checkSafetyCert counter { cert with states := [0, 1, 1, 2] } = false := by decide
example : checkSafetyCert counter { cert with states := [0, 1] } = false := by decide
example : checkSafetyCert { counter with allowed := (· != 1) } cert = false := by decide
example : checkSafetyCert { counter with safe := fun _ => true } cert = false := by decide
example : checkSafetyCert counter { cert with claim.model := "other" } = false := by decide
example : checkSafetyCert counter { cert with claim.invariant := "other" } = false := by decide
example : checkSafetyCert counter { cert with claim.tlcInts := true } = false := by decide
example : checkSafetyCert { counter with safe := fun _ => false }
    { cert with states := [0] } = true := by decide

example : checkSafetyCert counter { cert with claim.config := "other" } = false := by decide

def pruned : OrderedPath (Fin 3 × Bool) := ⟨counter.claim, [(0, true), (2, false)]⟩

example : checkSafetyCert (replay counter) pruned = true := by decide
example : checkSafetyCert (replay counter)
    { pruned with states := [(0, true), (2, true)] } = false := by decide
example : checkSafetyCert (replay { counter with allowed := (· != 1) })
    { pruned with states := [(0, true), (1, false), (2, true)] } = false := by decide

end Examples
end Safety
