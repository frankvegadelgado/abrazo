module

public import Abrazo.Varela
public import Abrazo.Hitting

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
    [DecidableRel G.Adj] (C D : Finset V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    C.card ≤ Δ * D.card :=
  minimal_cover_ratio_proof G C D Δ hΔ hC hD

theorem varela_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C0 D : Finset V) (Δ : ℕ)
    (hl : ∀ v ∈ C0, v ∈ l) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC0 : IsCover G C0) (hD : IsCover G D) :
    IsCover G (varelaCover G l C0) ∧ (varelaCover G l C0) ⊆ C0 :=
  varela_cover_ratio_proof G l C0 D Δ hl hΔ hC0 hD

theorem idx_mem_hittingSet_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Indexing V) (u : V) :
    I.idx u ∈ hittingSet G I ↔ u ∈ hittingSelected G :=
  idx_mem_hittingSet_iff_proof G I u

theorem hittingSet_exact {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Indexing V) : IsExactHitting G I (hittingSet G I) :=
  hittingSet_exact_proof G I

theorem hittingSet_optimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Indexing V) (H : Finset ℕ) (hH : IsExactHitting G I H) :
    hitWeight G I (hittingSet G I) ≤ hitWeight G I H :=
  hittingSet_optimal_proof G I H hH

theorem leafWeight_regular {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (u : V) :
    leafWeight G u = 1 :=
  leafWeight_regular_proof G hd hreg u

theorem hittingSelected_regular {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) :
    hittingSelected G = Finset.univ :=
  hittingSelected_regular_proof G hd hreg

theorem hittingSelected_completeBipartite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ)
    (hadj : ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (ha : 1 ≤ A.card) (hab : A.card < B.card) :
    hittingSelected G = A :=
  hittingSelected_completeBipartite_proof G A B hdisj hcov hadj ha hab

end Abrazo
