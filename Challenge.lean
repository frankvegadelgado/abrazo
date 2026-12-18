module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Abrazo

def IsCover {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

def IsMinimalCover {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  IsCover G C ∧ ∀ v ∈ C, ∃ w, G.Adj v w ∧ w ∉ C

def pruneStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (v : V) : Finset V :=
  if ∀ w, G.Adj v w → w ∈ C then C.erase v else C

def prune {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (C : Finset V) : Finset V :=
  l.foldl (pruneStep G) C

def varelaCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (C0 : Finset V) : Finset V :=
  prune G l C0

theorem cover_compl_independent {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsCover G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) : ¬ G.Adj u v := by
  sorry

theorem prune_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) : prune G l C ⊆ C := by
  sorry

theorem prune_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C) :
    IsCover G (prune G l C) := by
  sorry

theorem minimal_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C D : Finset V)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    (C.card : ℝ) ≤ (1999999 / 1000000 : ℝ) * (D.card : ℝ) := by
  sorry

theorem varela_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C0 D : Finset V)
    (hl : ∀ v ∈ C0, v ∈ l)
    (hC0 : IsCover G C0) (hD : IsCover G D) :
    IsCover G (varelaCover G l C0) ∧ (varelaCover G l C0) ⊆ C0 := by
  sorry

end Abrazo
