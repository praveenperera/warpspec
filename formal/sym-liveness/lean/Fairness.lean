prelude
import SymLiveness

namespace Sym.System
variable {G S A P : Type} {F : Group G} (T : System F S A)

inductive Strength where
  | weak
  | strong

/-- Labels record all matching nonstuttering actions, including overlaps -/
structure Family (P : Type) where
  index : Action F P
  kind : Strength
  matchesAction : P → A → Prop
  equiv : ∀ g p a, matchesAction (index.act g p) (T.lab.act g a) ↔ matchesAction p a

namespace Family
variable {T} (f : T.Family P)

def fires (p : P) (e : Event S A) := f.matchesAction p e.2

def enabled (p : P) (e : Event S A) :=
  ∃ a, T.Enabled e.1 a ∧ f.matchesAction p a

theorem enabled_equiv (g : G) (p : P) (e : Event S A) :
    f.enabled (f.index.act g p) (T.rename g e) ↔ f.enabled p e := by
  constructor
  · rintro ⟨a, en, hit⟩
    refine ⟨T.lab.act (F.inv g) a, (T.enabled_eq g _ _).mp ?_, (f.equiv g _ _).mp ?_⟩
    · rw [T.lab.redo]; exact en
    · rw [T.lab.redo]; exact hit
  · rintro ⟨a, en, hit⟩
    exact ⟨_, (T.enabled_eq g _ _).mpr en, (f.equiv g _ _).mpr hit⟩

/-- Weak fairness needs a disabled position or a firing. Strong fairness reacts to any enable -/
def obligation (p : P) (occurs : (Event S A → Prop) → Prop) :=
  match f.kind with
  | .weak => occurs (fun e => ¬f.enabled p e) ∨ occurs (f.fires p)
  | .strong => occurs (f.enabled p) → occurs (f.fires p)

def Fair (xs : List (Event S A)) := ∀ p, f.obligation p (fun B => Seen B xs)

/-- Pull a fixed concrete process back through the frame of each lap -/
def orbit (h : G) (q : List (Arc S A G)) (m : Nat) (p : P)
    (B : P → Event S A → Prop) :=
  ∃ i, i < m ∧ Seen (B (f.index.act (F.inv (F.mul h (F.pow (net F q) i))) p)) (T.lift F.one q)

def Check (h : G) (q : List (Arc S A G)) (m : Nat) (p : P) :=
  match f.kind with
  | .weak => f.orbit h q m p (fun r e => ¬f.enabled r e) ∨ f.orbit h q m p f.fires
  | .strong => f.orbit h q m p f.enabled → f.orbit h q m p f.fires

theorem transport (B : P → Event S A → Prop)
    (equiv : ∀ g p e, B (f.index.act g p) (T.rename g e) ↔ B p e)
    (g : G) (p : P) (xs : List (Event S A)) :
    Seen (B p) (xs.map (T.rename g)) ↔ Seen (B (f.index.act (F.inv g) p)) xs := by
  rw [T.seen_map]
  have same (e : Event S A) : B p (T.rename g e) ↔ B (f.index.act (F.inv g) p) e := by
    have h := equiv g (f.index.act (F.inv g) p) e
    rw [f.index.redo] at h
    exact h
  exact exists_congr fun e => and_congr_right fun _ => same e

theorem orbit_iff (B : P → Event S A → Prop)
    (equiv : ∀ g p e, B (f.index.act g p) (T.rename g e) ↔ B p e)
    (h : G) (q : List (Arc S A G)) (m : Nat) (p : P) :
    f.orbit h q m p B ↔ Seen (B p) (T.rounds h q m) := by
  rw [seen_rounds]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  have eq := T.lift_mul (F.mul h (F.pow (net F q) i)) F.one q
  rw [F.right] at eq
  rw [eq, f.transport B equiv]

theorem check_iff (h : G) (q : List (Arc S A G)) (m : Nat) (p : P) :
    f.Check h q m p ↔ f.obligation p (fun B => Seen B (T.rounds h q m)) := by
  have fired := f.orbit_iff f.fires (fun g r e => f.equiv g r e.2) h q m p
  have enabled := f.orbit_iff f.enabled f.enabled_equiv h q m p
  have disabled := f.orbit_iff (fun r e => ¬f.enabled r e)
    (fun g r e => not_congr (f.enabled_equiv g r e)) h q m p
  unfold Check obligation
  cases f.kind with
  | weak => exact or_congr disabled fired
  | strong => exact imp_congr enabled fired

theorem fair_iff (h : G) (q : List (Arc S A G)) (m : Nat) :
    (∀ p, f.Check h q m p) ↔ f.Fair (T.rounds h q m) :=
  forall_congr' (f.check_iff h q m)

/-- A fair first lap suffices for a whole equivariant family, even with stabilizers -/
theorem fair_project (h : G) (q : List (Arc S A G)) {m : Nat} (pos : 0 < m)
    (fair : f.Fair (T.lift h q)) : ∀ p, f.Check h q m p := by
  apply (f.fair_iff ..).mpr
  intro p
  have first := fair p
  unfold obligation at first ⊢
  cases k : f.kind with
  | weak =>
    rw [k] at first
    have keep (B : Event S A → Prop) (hit : Seen B (T.lift h q)) : Seen B (T.rounds h q m) :=
      (T.seen_rounds ..).mpr ⟨0, pos, by rw [Group.pow, F.right]; exact hit⟩
    exact Or.imp (keep _) (keep _) first
  | strong =>
    intro en
    obtain ⟨i, lt, hit⟩ := (T.seen_rounds ..).mp en
    refine (T.seen_rounds ..).mpr ⟨i, lt, ?_⟩
    let g := F.mul (F.mul h (F.pow (net F q) i)) (F.inv h)
    rw [T.lap h, f.transport f.enabled f.enabled_equiv] at hit
    rw [T.lap h, f.transport f.fires (fun a r e => f.equiv a r e.2)]
    have lapFair := fair (f.index.act (F.inv g) p)
    unfold obligation at lapFair
    rw [k] at lapFair
    exact lapFair hit
end Family

theorem accepting_twist (f : T.Family P) (B : T.Atom) {s v : S}
    {b c : List (Arc S A G)} (l : Lasso T.Init T.SymQuotient s v b c)
    (h : G) {m : Nat} (pos : 0 < m) (order : F.pow (net F c) m = F.one)
    (accept : Seen (fun e => B.holds e.1) (T.lift (F.mul h (net F b)) c))
    (fair : ∀ p, f.Check (F.mul h (net F b)) c m p) :
    let k := F.mul h (net F b)
    Lasso T.Init T.Concrete (T.st.act h s) (T.st.act k v) (T.lift h b) (T.rounds k c m) ∧
      Seen (fun e => B.holds e.1) (T.rounds k c m) ∧ f.Fair (T.rounds k c m) :=
  ⟨T.twist l h pos order, (T.buchi B _ _ pos).mpr accept, (f.fair_iff ..).mp fair⟩

/-- Existence in both directions for invariant Büchi and a conjunction of WF and SF families -/
theorem accepting_iff (rules : List (T.Family P)) (B : T.Atom) :
    (∃ s v b c, Lasso T.Init T.Concrete s v b c ∧ Seen (fun e => B.holds e.1) c ∧
      ∀ f ∈ rules, f.Fair c) ↔
    (∃ s v b c h m, Lasso T.Init T.SymQuotient s v b c ∧
      0 < m ∧ F.pow (net F c) m = F.one ∧
      Seen (fun e => B.holds e.1) (T.lift (F.mul h (net F b)) c) ∧
      ∀ f ∈ rules, ∀ p, f.Check (F.mul h (net F b)) c m p) := by
  constructor
  · rintro ⟨s, v, b, c, l, acc, fair⟩
    obtain ⟨h, stem, cycle, walk, _, lapEq⟩ := T.project_lasso l
    obtain ⟨m, pos, order⟩ := F.period (net F cycle)
    rw [← lapEq] at acc fair
    exact ⟨_, _, _, _, h, m, walk, pos, order, acc,
      fun f hf => f.fair_project _ _ pos (fair f hf)⟩
  · rintro ⟨s, v, b, c, h, m, l, pos, order, acc, fair⟩
    exact ⟨_, _, _, _, T.twist l h pos order, (T.buchi B _ _ pos).mpr acc,
      fun f hf => (f.fair_iff ..).mp (fair f hf)⟩

end Sym.System
