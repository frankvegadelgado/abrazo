module

public import Abrazo

public section

namespace Abrazo

theorem minsat_score {V : Type} (E : List (V × V)) (a : V → Bool) :
    minsatScore E a = E.length + uncutEdges E a :=
  minsat_score_proof E a

theorem repair_cover {V : Type} [DecidableEq V] (G : SimpleGraph V) (S R : Finset V)
    (hR : ∀ u v, G.Adj u v → u ∉ S → v ∉ S → u ∈ R ∨ v ∈ R) :
    IsCover G (S ∪ R) :=
  repair_cover_proof G S R hR

theorem cover_compl_independent {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsCover G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) : ¬ G.Adj u v :=
  cover_compl_independent_proof G C hC u v hu hv

theorem prune_minimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C)
    (hl : ∀ v ∈ C, v ∈ l) :
    prune G l C ⊆ C ∧ IsMinimalCover G (prune G l C) :=
  prune_minimal_proof G l C hC hl

theorem minimal_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C D : Finset V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    C.card ≤ Δ * D.card :=
  minimal_cover_ratio_proof G C D Δ hΔ hC hD

theorem thm_main {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (S R D : Finset V) (Δ : ℕ)
    (hl : ∀ v, v ∈ l) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hR : ∀ u v, G.Adj u v → u ∉ S → v ∉ S → u ∈ R ∨ v ∈ R) (hD : IsCover G D) :
    IsMinimalCover G (varelaCover G l S R) ∧ (varelaCover G l S R).card ≤ Δ * D.card :=
  thm_main_proof G l S R D Δ hl hΔ hR hD

end Abrazo
