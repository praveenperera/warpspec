prelude
import Models

namespace Witness
open Sym

abbrev Edge (S : Type) := Arc S Label Perm
abbrev Path (S : Type) := List (Edge S)
abbrev Node (S : Type) := S × Option Proc
abbrev Route (S : Type) := Node S × Path S

variable {S X E : Type}

/-- One shortest route to each reachable vertex. All graphs supplied here are finite -/
partial def paths [BEq X] (out : X → List (E × X)) (todo : List (X × List E))
    (seen : List (X × List E) := []) : List (X × List E) :=
  match todo with
  | [] => seen.reverse
  | (v, rev) :: rest =>
    if seen.any (fun r => r.1 == v) then paths out rest seen
    else
      let more := (out v).map fun (e, w) => (w, e :: rev)
      paths out (rest ++ more) ((v, rev.reverse) :: seen)

def Model.canon (m : Model S) (s : S) : Perm × S :=
  m.group.foldl (fun best g =>
    let t := m.act g s
    if m.rank t < m.rank best.2 then (g, t) else best) (.unit, s)

def Model.steps (m : Model S) (s : S) := m.next s ++ [(.idle, s)]

def Model.expand (m : Model S) (s : S) : List (Edge S × S) :=
  (m.steps s).map fun (l, t) =>
    let (g, v) := m.canon t
    (⟨s, l, g, v⟩, v)

structure Graph (S : Type) where
  stems : List (S × Path S)
  arcs : Path S

variable [BEq S]

def build (m : Model S) : Graph S :=
  let reach := paths m.expand (m.roots.map fun s => ((m.canon s).2, []))
  ⟨reach, reach.flatMap fun (s, _) => (m.expand s).map Prod.fst⟩

def advance (v : Node S) (e : Edge S) : Node S := (e.dst, v.2.map e.perm.act)

def outgoing (arcs : Path S) (nodes : List (Node S)) (v : Node S) : List (Edge S × Node S) :=
  arcs.filterMap fun e =>
    let w := advance v e
    if e.src == v.1 && nodes.contains w then some (e, w) else none

def frame (path : Path S) := path.foldl (fun h e => h.mul e.perm.inv) Perm.unit

inductive Decision (S : Type) where
  | extend (route : Route S)
  | remove (node : Node S)
  | reject
  | inconsistent

/-- Follow the same concrete obligation through all possible routes in this component -/
def satisfy (m : Model S) (out : Node S → List (Edge S × Node S)) (r : Route S)
    (rule : Rule) : Decision S := Id.run do
  let (strong, t) := match rule with
    | .sf t => (true, t)
    | .wf t => (false, t)
  let localTest := t.act (frame r.2).inv
  let follow := fun (v, f) => (out v).map fun (e, w) => (e, w, Test.act e.perm f)
  let routes := paths follow [((r.1, localTest), [])]
  let mut enabledAt := none
  for ((v, f), p) in routes do
    let en := (m.next v.1).any fun (l, _) => f.hit l
    if en then enabledAt := some v
    if !strong && !en then return .extend (v, r.2 ++ p)
    if let some (e, w) := (out v).find? (fun (e, _) => f.hit e.label) then
      return .extend (w, r.2 ++ p ++ [e])
  -- a missing SF firing rules out this source because other subcycles can avoid it
  if !strong then return .reject
  match enabledAt with
  | some v => return .remove v
  | none => return .extend r

def tour (m : Model S) (arcs : Path S) (part : List (Node S)) (root : Node S) :
    Decision S := Id.run do
  let out := outgoing arcs part
  let some (e, w) := (out root).head? | return .reject
  let mut r := (w, [e])
  for rule in m.fair do
    match satisfy m out r rule with
    | .extend next => r := next
    | .reject => return .reject
    | .remove v => return .remove v
    | .inconsistent => return .inconsistent
  let some (_, back) := (paths out [(r.1, [])]).find? (fun x => x.1 == root)
    | return .inconsistent
  return .extend (root, r.2 ++ back)

/-- Split by mutual reachability. Every recursion removes at least one vertex -/
partial def search (m : Model S) (arcs : Path S) (nodes : List (Node S)) : Except String (Option (Route S)) := do
  let some seed := nodes.head? | return none
  let out := outgoing arcs nodes
  let reach := (paths out [(seed, [])]).map Prod.fst
  let part := reach.filter fun u => (paths out [(u, [])]).any (fun x => x.1 == seed)
  if let some root := part.find? (fun v => m.buchi v.1) then
    match tour m arcs part root with
    | .extend cycle => return some cycle
    | .inconsistent => throw "missing return path inside component"
    | .remove v => return ← search m arcs (nodes.filter (· != v))
    | .reject => pure ()
  search m arcs (nodes.filter fun v => !part.contains v)

def Graph.find (g : Graph S) (m : Model S) : Except String (Option (Route S)) :=
  let nodes := g.stems.flatMap fun (s, _) =>
    (m.marks.filter (m.allowed s)).map fun mark => (s, mark)
  search m g.arcs nodes

end Witness
