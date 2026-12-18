module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Abrazo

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

/-- Varela output model: cover from strategy c9 (or an improver), then one pruning pass. -/
def varelaCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (C0 : Finset V) : Finset V :=
  prune G l C0

theorem cover_compl_independent_proof {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsCover G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) : ¬ G.Adj u v := by
  intro h
  rcases hC u v h with h | h
  · exact hu h
  · exact hv h

theorem minimalCover_compl_maximalIndependent {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsMinimalCover G C) : Maximal G.IsIndepSet (C : Set V)ᶜ := by
  rw [G.isMaximalIndepSet_iff]
  constructor
  · intro u hu v hv _
    exact cover_compl_independent_proof G C hC.1 u v hu hv
  · intro T hT extendsCoverCompl v hv
    by_contra h
    have vInCover : v ∈ C := by simpa using h
    obtain ⟨w, edge, hw⟩ := hC.2 v vInCover
    exact hT hv (extendsCoverCompl hw) edge.ne edge

theorem pruneStep_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (v : V) : pruneStep G C v ⊆ C := by
  unfold pruneStep
  split_ifs <;> simp [Finset.erase_subset]

theorem prune_subset_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) : prune G l C ⊆ C := by
  induction l generalizing C with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (pruneStep_subset G C a)

theorem pruneStep_cover_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (v : V) (hC : IsCover G C) :
    IsCover G (pruneStep G C v) := by
  intro u w huw
  unfold pruneStep
  split_ifs with h
  · have huv : u ∈ C ∨ w ∈ C := hC u w huw
    cases huv with
    | inl hu =>
      by_cases hu_eq : u = v
      · subst hu_eq
        have hw : w ∈ C := h w huw
        exact Or.inr (Finset.mem_erase.mpr ⟨huw.ne', hw⟩)
      · exact Or.inl (Finset.mem_erase.mpr ⟨hu_eq, hu⟩)
    | inr hw =>
      by_cases hw_eq : w = v
      · subst hw_eq
        have hu : u ∈ C := h u (G.adj_symm huw)
        exact Or.inl (Finset.mem_erase.mpr ⟨huw.ne, hu⟩)
      · exact Or.inr (Finset.mem_erase.mpr ⟨hw_eq, hw⟩)
  · exact hC u w huw

theorem prune_cover_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C) :
    IsCover G (prune G l C) := by
  induction l generalizing C with
  | nil => exact hC
  | cons a l ih => exact ih _ (pruneStep_cover_proof G C a hC)

/-- Each visited vertex that survives pruning has a neighbour outside the result. -/
theorem prune_visited_has_neighbour {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) (C : Finset V)
    (v : V) (hvisit : v ∈ l) (hv : v ∈ prune G l C) :
    ∃ w, G.Adj v w ∧ w ∉ prune G l C := by
  induction l generalizing C with
  | nil => simp at hvisit
  | cons a l ih =>
    change v ∈ prune G l (pruneStep G C a) at hv
    change ∃ w, G.Adj v w ∧ w ∉ prune G l (pruneStep G C a)
    rcases List.mem_cons.mp hvisit with heq | hl
    · subst v
      have hk := prune_subset_proof G l (pruneStep G C a) hv
      unfold pruneStep at hk
      split at hk
      · exact False.elim ((Finset.mem_erase.mp hk).1 rfl)
      · rename_i h
        simp only [not_forall] at h
        obtain ⟨w, hw, hwC⟩ := h
        exact ⟨w, hw, fun hmem => hwC (pruneStep_subset G C a
          (prune_subset_proof G l (pruneStep G C a) hmem))⟩
    · exact ih _ hl hv

theorem prune_isMinimalCover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) (C : Finset V)
    (hC : IsCover G C) (hl : ∀ v ∈ C, v ∈ l) : IsMinimalCover G (prune G l C) :=
  ⟨prune_cover_proof G l C hC, fun v hv =>
    prune_visited_has_neighbour G l C v (hl v (prune_subset_proof G l C hv)) hv⟩

/-- Pruning never enlarges the set and preserves the cover property. -/
theorem prune_minimal_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C)
    (_hl : ∀ v ∈ C, v ∈ l) :
    prune G l C ⊆ C ∧ IsCover G (prune G l C) :=
  ⟨prune_subset_proof G l C, prune_cover_proof G l C hC⟩

theorem minimal_cover_ratio_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C D : Finset V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    C.card ≤ Δ * D.card := by
  classical
  -- Each v ∈ C \ D has a neighbour in D \ C (cover + minimality).
  have hnbr : ∀ v ∈ C \ D, ∃ w ∈ D \ C, G.Adj v w := by
    intro v hv
    have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
    have hvD : v ∉ D := (Finset.mem_sdiff.mp hv).2
    obtain ⟨w, hw, hwC⟩ := hC.2 v hvC
    have hwD : w ∈ D := by
      rcases hD v w hw with h | h
      · exact absurd h hvD
      · exact h
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hwD, hwC⟩, hw⟩
  by_cases hz : Δ = 0
  · have hEmpty : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨w, hw, _⟩ := hC.2 v hv
      have hpos : 0 < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, by simpa using hw⟩
      have hb := hΔ v
      omega
    simp [hEmpty]
  · have hsub : C \ D ⊆ (D \ C).biUnion (fun w => G.neighborFinset w) := by
      intro v hv
      obtain ⟨w, hw, hAdj⟩ := hnbr v hv
      exact Finset.mem_biUnion.mpr ⟨w, hw, by simpa using G.adj_symm hAdj⟩
    have hdiff : (C \ D).card ≤ (D \ C).card * Δ :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun w _ => by
        rw [G.card_neighborFinset_eq_degree]
        exact hΔ w)
    have hI : (C ∩ D).card ≤ (C ∩ D).card * Δ := by
      have hpos : 1 ≤ Δ := by omega
      simpa using Nat.mul_le_mul_left (C ∩ D).card hpos
    calc
      C.card = (C \ D).card + (C ∩ D).card := (Finset.card_sdiff_add_card_inter C D).symm
      _ ≤ (D \ C).card * Δ + (C ∩ D).card * Δ := Nat.add_le_add hdiff hI
      _ = Δ * D.card := by
        rw [← Nat.add_mul, Finset.inter_comm C D, Finset.card_sdiff_add_card_inter, Nat.mul_comm]

theorem varela_cover_ratio_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C0 D : Finset V) (Δ : ℕ)
    (hl : ∀ v ∈ C0, v ∈ l) (_hΔ : ∀ v, G.degree v ≤ Δ)
    (hC0 : IsCover G C0) (_hD : IsCover G D) :
    IsCover G (varelaCover G l C0) ∧ (varelaCover G l C0) ⊆ C0 := by
  have h := prune_minimal_proof G l C0 hC0 hl
  exact ⟨h.2, h.1⟩

end Abrazo
