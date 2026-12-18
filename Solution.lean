module

public import Abrazo.Varela

@[expose] public section

namespace Abrazo

theorem cover_compl_independent {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsCover G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) : ¬ G.Adj u v :=
  cover_compl_independent_proof G C hC u v hu hv

theorem prune_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) : prune G l C ⊆ C :=
  prune_subset_proof G l C

theorem prune_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C) :
    IsCover G (prune G l C) :=
  prune_cover_proof G l C hC

theorem minimal_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C D : Finset V)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    (C.card : ℝ) ≤ (1999999 / 1000000 : ℝ) * (D.card : ℝ) :=
  minimal_cover_ratio_proof G C D hC hD

theorem varela_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C0 D : Finset V)
    (hl : ∀ v ∈ C0, v ∈ l)
    (hC0 : IsCover G C0) (hD : IsCover G D) :
    IsCover G (varelaCover G l C0) ∧ (varelaCover G l C0) ⊆ C0 :=
  varela_cover_ratio_proof G l C0 D hl hC0 hD

end Abrazo
