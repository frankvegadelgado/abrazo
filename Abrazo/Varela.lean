module

public import Mathlib.Combinatorics.SimpleGraph.Finite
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
        have hw_ne : w ≠ v := fun heq => G.loopless v (heq ▸ huw)
        exact Or.inr (Finset.mem_erase.mpr ⟨hw_ne, hw⟩)
      · exact Or.inl (Finset.mem_erase.mpr ⟨hu_eq, hu⟩)
    | inr hw =>
      by_cases hw_eq : w = v
      · subst hw_eq
        have hu : u ∈ C := h u (G.adj_symm huw)
        have hu_ne : u ≠ v := fun heq => G.loopless v (heq ▸ huw)
        exact Or.inl (Finset.mem_erase.mpr ⟨hu_ne, hu⟩)
      · exact Or.inr (Finset.mem_erase.mpr ⟨hw_eq, hw⟩)
  · exact hC u w huw

theorem prune_cover_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C) :
    IsCover G (prune G l C) := by
  induction l generalizing C with
  | nil => exact hC
  | cons a l ih => exact ih _ (pruneStep_cover_proof G C a hC)

/-- Pruning never enlarges the set and preserves the cover property. Full minimality
(neighbour outside the cover for every kept vertex) holds when every cover vertex is
visited; see the paper. -/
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
  have hsub : C \ D ⊆ (D \ C).biUnion (fun w => G.neighborFinset w) := by
    intro v hv
    have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
    have hvD : v ∉ D := (Finset.mem_sdiff.mp hv).2
    obtain ⟨w, hw, hwC⟩ := hC.2 v hvC
    have hwD : w ∈ D := by
      rcases hD v w hw with h | h
      · exact absurd h hvD
      · exact h
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwD, hwC⟩, ?_⟩
    exact (SimpleGraph.mem_neighborFinset G w v).mpr (G.symm hw)
  -- |C \ D| ≤ Δ * |D \ C|
  have hdiff : (C \ D).card ≤ Δ * (D \ C).card := by
    calc (C \ D).card
        ≤ ((D \ C).biUnion (fun w => G.neighborFinset w)).card := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ D \ C, (G.neighborFinset w).card := Finset.card_biUnion_le
      _ = ∑ w ∈ D \ C, G.degree w := by
            simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ _w ∈ D \ C, Δ := Finset.sum_le_sum (fun w _ => hΔ w)
      _ = (D \ C).card * Δ := by simp
      _ = Δ * (D \ C).card := Nat.mul_comm _ _
  -- |C ∩ D| ≤ Δ * |C ∩ D| (if non-empty, some v ∈ C ∩ D has a neighbour so 1 ≤ Δ)
  have hinter : (C ∩ D).card ≤ Δ * (C ∩ D).card := by
    by_cases hne : (C ∩ D).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hvC : v ∈ C := (Finset.mem_inter.mp hv).1
      obtain ⟨w, hw, _⟩ := hC.2 v hvC
      have hpos : 1 ≤ G.degree v := by
        have hmem : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hw
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_pos.mpr ⟨w, hmem⟩
      have h1 : 1 ≤ Δ := le_trans hpos (hΔ v)
      calc (C ∩ D).card = 1 * (C ∩ D).card := by ring
        _ ≤ Δ * (C ∩ D).card := Nat.mul_le_mul_right _ h1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  -- Combine |C| = |C \ D| + |C ∩ D| and |D| = |D \ C| + |C ∩ D|
  have hCsplit : C.card = (C \ D).card + (C ∩ D).card := by
    simpa [Nat.add_comm] using (Finset.card_sdiff_add_card_inter C D).symm
  have hDsplit : D.card = (D \ C).card + (C ∩ D).card := by
    have h := (Finset.card_sdiff_add_card_inter D C).symm
    simpa [Finset.inter_comm] using h
  calc C.card = (C \ D).card + (C ∩ D).card := hCsplit
    _ ≤ Δ * (D \ C).card + Δ * (C ∩ D).card := Nat.add_le_add hdiff hinter
    _ = Δ * ((D \ C).card + (C ∩ D).card) := by ring
    _ = Δ * D.card := by rw [← hDsplit]

theorem varela_cover_ratio_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C0 D : Finset V)
    (hl : ∀ v ∈ C0, v ∈ l)
    (hC0 : IsCover G C0) (hD : IsCover G D) :
    IsCover G (varelaCover G l C0) ∧ (varelaCover G l C0) ⊆ C0 := by
  have h := prune_minimal_proof G l C0 hC0 hl
  exact ⟨h.2, h.1⟩

end Abrazo
