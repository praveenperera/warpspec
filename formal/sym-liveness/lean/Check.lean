prelude
import Search
import Init.System.IO

namespace Witness
open Sym

variable {S : Type} [BEq S]

structure Step (S : Type) where
  src : S
  label : Label
  dst : S

def unfoldPath (m : Model S) (h : Perm) (path : Path S) : List (Step S) :=
  match path with
  | [] => []
  | e :: es =>
    let k := h.mul e.perm.inv
    ⟨m.act h e.src, e.label.act h, m.act k e.dst⟩ :: unfoldPath m k es

def follows (m : Model S) (s t : S) : List (Step S) → Bool
  | [] => s == t
  | e :: es => s == e.src && (m.steps s).contains (e.label, e.dst) && follows m e.dst t es

def fairLoop (m : Model S) (xs : List (Step S)) : Bool :=
  let enabled := fun (t : Test) (e : Step S) => (m.next e.src).any (fun a => t.hit a.1)
  let fired := fun (t : Test) => xs.any (fun e => t.hit e.label)
  m.fair.all fun
    | .wf t => !(xs.all (enabled t)) || fired t
    | .sf t => !(xs.any (enabled t)) || fired t

def valid (m : Model S) (v : S) (mark : Option Proc) (stem cycle : List (Step S)) : Bool :=
  let start := stem.head?.map Step.src |>.getD v
  m.roots.contains start && follows m start v stem && !cycle.isEmpty && follows m v v cycle &&
    cycle.all (fun e => m.allowed e.src mark) && cycle.any (fun e => m.buchi e.src) &&
    fairLoop m cycle

def order (group : List Perm) (g : Perm) : Option Nat :=
  ((List.range group.length).map (· + 1)).find? fun n =>
    (List.replicate n g).foldl Perm.mul .unit == .unit

def verify (m : Model S) (graph : Graph S) (r : Route S) : IO String := do
  let ((u, mark), cycle) := r
  let some (_, stem) := graph.stems.find? (fun x => x.1 == u)
    | throw (IO.userError "unreachable cycle")
  let h := frame stem
  let some n := order m.group (frame cycle) | throw (IO.userError "invalid permutation")
  let steps := unfoldPath m .unit stem
  let loop := unfoldPath m h (List.replicate n cycle).flatten
  unless loop.length == n * cycle.length && valid m (m.act h u) (mark.map h.act) steps loop do
    throw (IO.userError s!"{m.name} failed concrete replay")
  return s!"{stem.length}+{cycle.length}x{n}"

/-- Check all concrete successors, including their labels, against expansions from representatives -/
def covers (m : Model S) (full reduced : Graph S) : Bool :=
  let canonical := full.stems.all fun (s, _) =>
    let (g, u) := m.canon s
    m.act g.inv u == s && reduced.stems.any (fun r => r.1 == u)
  canonical && reduced.stems.all fun (u, _) => m.group.all fun h =>
    let s := m.act h u
    let actual := m.steps s
    let lifted := (reduced.arcs.filter (fun e => e.src == u)).map fun e =>
      (e.label.act h, m.act (h.mul e.perm.inv) e.dst)
    (m.canon s).2 == u && full.stems.any (fun r => r.1 == s) &&
      actual.length == lifted.length && actual.all lifted.contains && lifted.all actual.contains

def runModel (m : Model S) (expected : Bool) (fullCount smallCount : Nat) : IO Unit := do
  let concrete := {m with group := [.unit]}
  let full := build concrete
  let small := build m
  unless full.stems.length == fullCount && small.stems.length == smallCount && covers m full small do
    throw (IO.userError s!"{m.name} graph mismatch")
  let a ← IO.ofExcept (full.find concrete)
  let b ← IO.ofExcept (small.find m)
  let check := fun graph result => match result with
    | none => pure "holds"
    | some r => verify m graph r
  let x ← check full a
  let y ← check small b
  unless a.isSome == expected && b.isSome == expected do
    throw (IO.userError s!"{m.name} verdict mismatch: {x}, {y}")
  IO.println s!"{m.name} {full.stems.length}/{full.arcs.length} {small.stems.length}/{small.arcs.length} {x} {y}"

def controls : IO Unit := do
  unless mutex.group.all (fun g => mutex.group.all fun h => procs.all fun p =>
    g.inv.act (g.act p) == p && (g.mul h).act p == g.act (h.act p)) do
    throw (IO.userError "permutation table mismatch")
  -- a Hold-only replay closes and still fails WF(Change)
  let s := (Phase.left, Proc.a)
  let t := (Phase.right, Proc.a)
  let hold := [Step.mk s .hold t, Step.mk t .hold s]
  unless follows replay s s hold && !fairLoop replay hold do
    throw (IO.userError "Hold-only replay accepted")
  -- one quotient lap cannot close after Flip
  let twistLap := [Step.mk s .cross t, Step.mk t .flip (Phase.left, Proc.b)]
  unless !follows twist s s twistLap do throw (IO.userError "open twist accepted")
  let lost := build twist
  let plain := {lost with arcs := lost.arcs.map (fun e => {e with perm := .unit})}
  if covers twist (build {twist with group := [.unit]}) plain then
    throw (IO.userError "dropped permutation accepted")
  -- weakening Take to WF admits an actual starvation cycle
  let weak := {mutex with name := "SymMutexWF", fair := mutex.fair.map (fun
    | .sf t => .wf t
    | .wf t => .wf t)}
  runModel weak true 60 21

end Witness

open Witness
def main : IO Unit := do
  IO.println "model full(V/E) quotient(V/E) full(stem+lap x order) quotient(stem+lap x order)"
  runModel edges true 4 2
  runModel fairExit false 8 4
  runModel twist true 6 3
  runModel replay true 6 3
  runModel mutex false 60 21
  controls
  IO.println "PASS: edge coverage, verdicts, concrete replay and controls"
