module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Abrazo

/-- Satisfied clauses among `¬x_u ∨ x_v` and `¬x_v ∨ x_u` for the edge `e = (u, v)`. -/
def edgeClauses {V : Type} (a : V → Bool) (e : V × V) : ℕ :=
  (!a e.1 || a e.2).toNat + (!a e.2 || a e.1).toNat

/-- Satisfied clauses of the 2-MINSAT instance of the edge list `E`. -/
def minsatScore {V : Type} (E : List (V × V)) (a : V → Bool) : ℕ :=
  (E.map (edgeClauses a)).sum

/-- Edges whose endpoints receive the same truth value. -/
def uncutEdges {V : Type} (E : List (V × V)) (a : V → Bool) : ℕ :=
  E.countP fun e => a e.1 == a e.2

def IsCover {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

/-- A cover each of whose vertices has a neighbour outside the cover. -/
def IsMinimalCover {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  IsCover G C ∧ ∀ v ∈ C, ∃ w, G.Adj v w ∧ w ∉ C

/-- Remove `v` when all its neighbours are in `C`. -/
def pruneStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (v : V) : Finset V :=
  if ∀ w, G.Adj v w → w ∈ C then C.erase v else C

/-- One pass of redundant-vertex removal in the order of the list `l`. -/
def prune {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (C : Finset V) : Finset V :=
  l.foldl (pruneStep G) C

/-- The Varela cover: the true side `S`, the repair set `R`, then one pruning pass. -/
def varelaCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (S R : Finset V) : Finset V :=
  prune G l (S ∪ R)

theorem minsat_score {V : Type} (E : List (V × V)) (a : V → Bool) :
    minsatScore E a = E.length + uncutEdges E a := by
  sorry

theorem repair_cover {V : Type} [DecidableEq V] (G : SimpleGraph V) (S R : Finset V)
    (hR : ∀ u v, G.Adj u v → u ∉ S → v ∉ S → u ∈ R ∨ v ∈ R) :
    IsCover G (S ∪ R) := by
  sorry

theorem cover_compl_independent {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsCover G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) : ¬ G.Adj u v := by
  sorry

theorem prune_minimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C)
    (hl : ∀ v ∈ C, v ∈ l) :
    prune G l C ⊆ C ∧ IsMinimalCover G (prune G l C) := by
  sorry

theorem minimal_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C D : Finset V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    C.card ≤ Δ * D.card := by
  sorry

theorem thm_main {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (S R D : Finset V) (Δ : ℕ)
    (hl : ∀ v, v ∈ l) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hR : ∀ u v, G.Adj u v → u ∉ S → v ∉ S → u ∈ R ∨ v ∈ R) (hD : IsCover G D) :
    IsMinimalCover G (varelaCover G l S R) ∧ (varelaCover G l S R).card ≤ Δ * D.card := by
  sorry

end Abrazo
