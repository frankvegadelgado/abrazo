module

public import Abrazo.Strategies

@[expose] public section

namespace Abrazo

/-- The degree reductions of reducing-peeling. A fold reuses its centre as the
representative of the three vertices until the recursive cover is lifted. -/
inductive DegreeReduction (V : Type) where
  | reject (vertex : V) (select : List V)
  | fold (centre left right : V) (cost : ℕ)

section

variable {V : Type} [DecidableEq V]

def degreeReduction (adj : V → V → Bool) (neighbours : V → List V)
    (foldBudget : ℕ) (v : V) : Option (DegreeReduction V) :=
  match neighbours v with
  | [] => some (.reject v [])
  | [a] => some (.reject v [a])
  | [a, b] =>
    if adj a b then some (.reject v [a, b])
    else
      let cost := (neighbours a).length + (neighbours b).length
      if cost ≤ foldBudget then some (.fold v a b cost) else none
  | _ => none

/-- Edges incident to the fold representative come from either former neighbour.
The caller removes the two former neighbours from the active list. -/
def foldAdjacency (adj : V → V → Bool) (centre a b : V) (u v : V) : Bool :=
  if u = centre then
    if v = centre then false else adj a v || adj b v
  else if v = centre then adj u a || adj u b
  else adj u v

def liftFold (centre a b : V) (C : Finset V) : Finset V :=
  if centre ∈ C then insert a (insert b (C.erase centre)) else insert centre C

/-- Reference-guided peeling, with the maximum residual degree as tie criterion
within the reference. List order breaks ties between equal scores. -/
def peelVertex (adj : V → V → Bool) (active : List V) (reference : Finset V) : Option V :=
  let score := fun v => (active.filter (adj v)).length +
    if v ∈ reference then active.length + 1 else 0
  active.foldl (fun best v =>
    match best with
    | none => some v
    | some w => if score w < score v then some v else best) none

/-- Reducing-peeling with a separate budget for degree-two folds. The active
vertex list represents the current residual graph. -/
def reductionPass (adj : V → V → Bool) (active : List V) (reference : Finset V)
    (foldBudget : ℕ) : ℕ → Finset V
  | 0 => active.toFinset
  | fuel + 1 =>
    let neighbours := fun v => active.filter (adj v)
    match active.findSome? (degreeReduction adj neighbours foldBudget) with
    | some (.reject v selected) =>
      let rest := active.filter fun w => w != v && !selected.contains w
      selected.toFinset ∪ reductionPass adj rest reference foldBudget fuel
    | some (.fold v a b cost) =>
      let rest := active.filter fun w => w != a && w != b
      let ref := if a ∈ reference ∧ b ∈ reference then insert v reference else reference.erase v
      liftFold v a b (reductionPass (foldAdjacency adj v a b) rest ref (foldBudget - cost) fuel)
    | none =>
      match peelVertex adj active reference with
      | none => ∅
      | some v =>
        insert v (reductionPass adj (active.filter (· != v)) reference foldBudget fuel)

end

variable {V : Type} [Fintype V] [DecidableEq V]

def reductionCandidate (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (foldBudget : ℕ) (reference : Finset V) : Finset V :=
  prune G vertices (reductionPass (fun u v => decide (G.Adj u v)) vertices.dedup reference
    foldBudget vertices.length)

end Abrazo
