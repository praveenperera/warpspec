prelude
import SymLiveness
import Init.Data.List.Find

namespace Witness

inductive Proc where
  | a | b | c
  deriving BEq, Repr, Inhabited
open Proc

inductive Perm where
  | unit | ab | bc | ac | abc | acb
  deriving BEq, Repr, Inhabited
open Perm

def Perm.act : Perm → Proc → Proc
  | unit, p => p
  | ab, a | bc, c | acb, c | abc, a => b
  | ab, b | ac, c | abc, c | acb, b => a
  | bc, b | ac, a | abc, b | acb, a => c
  | _, p => p

def Perm.inv : Perm → Perm
  | abc => acb
  | acb => abc
  | g => g

def Perm.mul (g h : Perm) : Perm :=
  match g.act (h.act a), g.act (h.act b) with
  | a, b => unit
  | b, a => ab
  | a, c => bc
  | c, b => ac
  | b, c => abc
  | _, _ => acb

inductive Label where
  | idle | up | down (p : Proc) | enterL | enterR | toggle | exit (p : Proc)
  | cross | flip | hold | change | want (p : Proc) | take (p : Proc) | leave (p : Proc)
  deriving BEq, Repr, Inhabited
open Label

def Label.act (g : Perm) : Label → Label
  | down p => down (g.act p)
  | exit p => exit (g.act p)
  | want p => want (g.act p)
  | take p => take (g.act p)
  | leave p => leave (g.act p)
  | l => l

inductive Test where
  | action (label : Label)
  | enter
  | next
  deriving BEq, Inhabited

def Test.act (g : Perm) : Test → Test
  | .action l => .action (l.act g)
  | t => t

def Test.hit (l : Label) : Test → Bool
  | .action k => l == k
  | .enter => l == enterL || l == enterR
  | .next => l != idle

inductive Rule where
  | wf (t : Test)
  | sf (t : Test)
open Rule Test

structure Model (S : Type) where
  name : String
  group : List Perm
  roots : List S
  act : Perm → S → S
  rank : S → Nat
  next : S → List (Label × S)
  fair : List Rule
  marks : List (Option Proc) := [none]
  allowed : S → Option Proc → Bool := fun _ _ => true
  buchi : S → Bool := fun _ => true

inductive Phase where
  | start | loop | left | right | done
  deriving BEq, Inhabited
open Phase

abbrev PairState := Phase × Proc

def pairModel (name : String) (step : PairState → List (Label × PairState))
    (fair : List Rule) : Model PairState where
  name := name
  group := [unit, ab]
  roots := [(start, a), (start, b)]
  act := fun g s => (s.1, g.act s.2)
  rank := fun s => if s.2 == a then 0 else 1
  next := step
  fair := fair

def edges : Model PairState :=
  { pairModel "SymEdges" (fun
      | (start, x) => [(up, loop, x)]
      | (loop, _) => [(down a, start, a), (down b, start, b)]
      | _ => []) [wf (action up), sf (action (down a)), sf (action (down b))] with
    buchi := fun s => s.1 == loop }

def other (p : Phase) := if p == left then right else left

def fairExit : Model PairState :=
  { pairModel "SymFairExit" (fun
      | (start, x) => [(enterL, left, x), (enterR, right, ab.act x)]
      | (p, x) => if p == done then [] else [(toggle, other p, x), (exit x, done, x)])
      [wf enter, wf (action (exit a)), wf (action (exit b))] with
    allowed := fun s _ => s.1 != done }

def twist : Model PairState :=
  { pairModel "SymTwist" (fun
      | (start, x) => [(enterL, left, x)]
      | (left, x) => [(cross, right, x)]
      | (right, x) => [(flip, left, ab.act x)]
      | _ => []) [wf next] with
    allowed := fun s _ => s.1 != start }

def replay : Model PairState :=
  { pairModel "SymReplay" (fun
      | (start, x) => [(enterL, left, x)]
      | (p, x) => [(hold, other p, x), (change, other p, ab.act x)])
      [wf enter, wf (action change)] with
    allowed := fun s _ => s.1 != start }

inductive PC where
  | rest | wait | cs
  deriving BEq, Inhabited

structure Mutex where
  x : PC
  y : PC
  z : PC
  served : Fin 3
  deriving BEq, Inhabited

def Mutex.get (s : Mutex) : Proc → PC
  | a => s.x
  | b => s.y
  | c => s.z

def Mutex.put (s : Mutex) (p : Proc) (v : PC) : Mutex :=
  match p with
  | a => {s with x := v}
  | b => {s with y := v}
  | c => {s with z := v}

def procs := [a, b, c]

def mutexStep (s : Mutex) (p : Proc) : List (Label × Mutex) :=
  match s.get p with
  | .rest => [(want p, s.put p .wait)]
  | .wait =>
    if procs.any (fun r => s.get r == .cs) then []
    else [(take p, { s.put p .cs with served := s.served + 1 })]
  | .cs => [(leave p, s.put p .rest)]

def digit : PC → Nat
  | .rest => 0
  | .wait => 1
  | .cs => 2

def mutex : Model Mutex where
  name := "SymMutexSFStarve"
  group := [unit, ab, bc, ac, abc, acb]
  roots := [⟨.rest, .rest, .rest, 0⟩]
  act := fun g s => ⟨s.get (g.inv.act a), s.get (g.inv.act b), s.get (g.inv.act c), s.served⟩
  rank := fun s => digit s.x * 9 + digit s.y * 3 + digit s.z
  next := fun s => procs.flatMap (mutexStep s)
  fair := procs.flatMap fun p => [sf (action (take p)), wf (action (leave p))]
  marks := procs.map some
  -- once waiting, only Take can end the wait, so a bad suffix stays in wait
  allowed := fun s mark => mark.any (fun p => s.get p == .wait)
end Witness
