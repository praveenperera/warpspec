prelude
import Fairness

namespace Sym.Examples
open Sym.System

def swap : Group Bool where
  one := false
  mul := Bool.xor
  inv := id
  assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  left := by intro x; cases x <;> rfl
  right := by intro x; cases x <;> rfl
  cancelL := by intro x; cases x <;> rfl
  cancelR := by intro x; cases x <;> rfl
  elems := [false, true]
  total := by intro x; cases x <;> simp

def bits : Action swap Bool := ⟨Bool.xor, swap.left, swap.assoc⟩

/- Both labels are enabled at both states. Each step flips the state. -/
def flip : System swap Bool Bool where
  st := bits
  lab := bits
  canon := fun _ => false
  repPerm := id
  rep := swap.cancelL
  invariant := by intros; rfl
  Init := fun _ => True
  Step := fun s _ t => t = !s
  initial := by intros; rfl
  step := by intro g s a t; cases g <;> cases s <;> cases t <;> decide

def serve : flip.Family Bool where
  index := bits
  kind := .strong
  matchesAction := Eq
  equiv := by intro g p a; cases g <;> cases p <;> cases a <;> decide

def loop : List (Arc Bool Bool Bool) := [⟨false, false, true, false⟩]

theorem twist_missed :
    Lasso flip.Init flip.SymQuotient false false [] loop ∧
    ¬ Walk flip.Concrete false (flip.lift false loop) false ∧
    ¬ serve.Fair (flip.lift false loop) ∧
    Lasso flip.Init flip.Concrete false false [] (flip.rounds false loop 2) ∧
    serve.Fair (flip.rounds false loop 2) := by
  have l : Lasso flip.Init flip.SymQuotient false false [] loop :=
    ⟨trivial, .nil _, .cons (.edge (t := true) rfl rfl) (.nil _), Nat.zero_lt_succ _⟩
  refine ⟨l, ?_, ?_, flip.twist l false (m := 2) (by decide) rfl, ?_⟩
  · intro w
    cases w with
    | cons e rest =>
      cases rest
      exact Bool.false_ne_true e.2
  · intro fair
    have hit : Seen (serve.fires true) [(false, false)] :=
      fair true ⟨(false, false), .head _, true, ⟨true, rfl⟩, rfl⟩
    obtain ⟨e, mem, fire⟩ := hit
    rw [List.mem_singleton.mp mem] at fire
    exact Bool.false_ne_true (Eq.symm fire)
  · intro p
    change Seen (serve.enabled p) _ → Seen (serve.fires p) [(false, false), (true, true)]
    intro _
    cases p with
    | false => exact ⟨_, .head _, rfl⟩
    | true => exact ⟨_, .tail _ (.head _), rfl⟩

/- An idle edge preserves the owner. Only the owner's exit can change it. -/
def exitSystem : System swap Bool (Option Bool) where
  st := bits
  lab := {
    act := fun g => Option.map (bits.act g)
    unit := by intro x; cases x <;> simp [bits.unit]
    comp := by intro g h x; cases x <;> simp [bits.comp] }
  canon := fun _ => false
  repPerm := id
  rep := swap.cancelL
  invariant := by intros; rfl
  Init := fun _ => True
  Step := fun s a t => match a with
    | none => t = s
    | some p => p = s ∧ t = !s
  initial := by intros; rfl
  step := by
    intro g s a t
    cases a with
    | none => cases g <;> cases s <;> cases t <;> simp [bits]
    | some p => cases g <;> cases s <;> cases t <;> cases p <;> simp [bits]

def exitWF : exitSystem.Family Bool where
  index := bits
  kind := .weak
  matchesAction := fun p a => a = some p
  equiv := by
    intro g p a
    cases a with
    | none => cases g <;> cases p <;> decide
    | some a => cases g <;> cases p <;> cases a <;> decide

def idleArc : Arc Bool (Option Bool) Bool := ⟨false, none, false, false⟩

theorem spliced_exit :
    Walk exitSystem.SymQuotient false [idleArc, idleArc] false ∧
    (∀ h, exitSystem.lift h [idleArc, idleArc] = [(h, none), (h, none)]) ∧
    exitWF.Fair [(false, none), (true, none)] ∧
    ¬ Walk exitSystem.Concrete false [(false, none), (true, none)] false ∧
    ∀ x, ¬ exitWF.Fair [(x, none)] := by
  have idle : exitSystem.SymQuotient false idleArc false :=
    .edge (t := false) (a := none) rfl rfl
  refine ⟨.cons idle (.cons idle (.nil _)), ?_, ?_, ?_, ?_⟩
  · intro h; cases h <;> rfl
  · intro p
    have disabled : ¬ exitWF.enabled p (!p, none) := by
      rintro ⟨a, ⟨t, step⟩, hit⟩
      change a = some p at hit
      subst a
      have bad : p = !p := step.1
      cases p <;> contradiction
    exact Or.inl ⟨(!p, none), by cases p <;> simp, disabled⟩
  · intro w
    cases w with
    | cons e rest =>
      cases rest with
      | cons e' _ => exact Bool.false_ne_true (Eq.symm (e'.1.trans e.2))
  · intro x fair
    have bad : Seen (fun e => ¬exitWF.enabled x e) [(x, none)] ∨
        Seen (exitWF.fires x) [(x, none)] := fair x
    rcases bad with ⟨e, mem, off⟩ | ⟨e, mem, fire⟩
    · rw [List.mem_singleton.mp mem] at off
      exact off ⟨some x, ⟨!x, rfl, rfl⟩, rfl⟩
    · rw [List.mem_singleton.mp mem] at fire
      cases fire
end Sym.Examples
