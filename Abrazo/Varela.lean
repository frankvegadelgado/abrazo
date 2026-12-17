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

theorem edge_clauses {V : Type} (a : V → Bool) (e : V × V) :
    edgeClauses a e = 1 + if a e.1 == a e.2 then 1 else 0 := by
  unfold edgeClauses
  cases a e.1 <;> cases a e.2 <;> rfl

theorem minsat_score_proof {V : Type} (E : List (V × V)) (a : V → Bool) :
    minsatScore E a = E.length + uncutEdges E a := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have h := edge_clauses a e
    simp only [minsatScore, uncutEdges, List.map_cons, List.sum_cons, List.length_cons,
      List.countP_cons] at ih ⊢
    rw [ih, h]
    omega

theorem repair_cover_proof {V : Type} [DecidableEq V] (G : SimpleGraph V) (S R : Finset V)
    (hR : ∀ u v, G.Adj u v → u ∉ S → v ∉ S → u ∈ R ∨ v ∈ R) :
    IsCover G (S ∪ R) := by
  intro u v huv
  by_cases hu : u ∈ S
  · exact Or.inl (Finset.mem_union_left _ hu)
  by_cases hv : v ∈ S
  · exact Or.inr (Finset.mem_union_left _ hv)
  rcases hR u v huv hu hv with h | h
  · exact Or.inl (Finset.mem_union_right _ h)
  · exact Or.inr (Finset.mem_union_right _ h)

theorem cover_compl_independent_proof {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsCover G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) : ¬ G.Adj u v := by
  intro h
  rcases hC u v h with h | h
  · exact hu h
  · exact hv h

theorem pruneStep_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (v : V) : pruneStep G C v ⊆ C := by
  unfold pruneStep
  split
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.refl _

theorem pruneStep_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (v : V) (hC : IsCover G C) :
    IsCover G (pruneStep G C v) := by
  unfold pruneStep
  split
  · rename_i h
    intro x y hxy
    by_cases hx : x = v
    · subst hx
      refine Or.inr (Finset.mem_erase.mpr ⟨?_, h y hxy⟩)
      rintro rfl
      exact G.loopless.irrefl _ hxy
    by_cases hy : y = v
    · subst hy
      exact Or.inl (Finset.mem_erase.mpr ⟨hx, h x hxy.symm⟩)
    rcases hC x y hxy with h' | h'
    · exact Or.inl (Finset.mem_erase.mpr ⟨hx, h'⟩)
    · exact Or.inr (Finset.mem_erase.mpr ⟨hy, h'⟩)
  · exact hC

theorem prune_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) : prune G l C ⊆ C := by
  induction l generalizing C with
  | nil => exact Finset.Subset.refl _
  | cons v l ih =>
    exact (ih (pruneStep G C v)).trans (pruneStep_subset G C v)

theorem prune_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C) :
    IsCover G (prune G l C) := by
  induction l generalizing C with
  | nil => exact hC
  | cons v l ih => exact ih (pruneStep G C v) (pruneStep_cover G C v hC)

theorem prune_witness {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (v : V) (hv : v ∈ l)
    (hmem : v ∈ prune G l C) : ∃ w, G.Adj v w ∧ w ∉ prune G l C := by
  induction l generalizing C with
  | nil => cases hv
  | cons x l ih =>
    by_cases hx : v ∈ l
    · exact ih (pruneStep G C x) hx hmem
    · have hvx : v = x := by
        rcases List.mem_cons.mp hv with h | h
        · exact h
        · exact absurd h hx
      subst hvx
      have hsub : prune G (v :: l) C ⊆ pruneStep G C v := prune_subset G l _
      by_cases hall : ∀ w, G.Adj v w → w ∈ C
      · have : v ∈ pruneStep G C v := hsub hmem
        have hstep : pruneStep G C v = C.erase v := by
          unfold pruneStep
          split
          · rfl
          · contradiction
        rw [hstep] at this
        exact absurd rfl (Finset.mem_erase.mp this).1
      · obtain ⟨w, hw⟩ := not_forall.mp hall
        obtain ⟨hw, hwC⟩ := Classical.not_imp.mp hw
        exact ⟨w, hw, fun h => hwC (prune_subset G _ C h)⟩

theorem prune_minimal_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C)
    (hl : ∀ v ∈ C, v ∈ l) :
    prune G l C ⊆ C ∧ IsMinimalCover G (prune G l C) :=
  ⟨prune_subset G l C, prune_cover G l C hC,
    fun v hv => prune_witness G l C v (hl v (prune_subset G l C hv)) hv⟩

theorem minimal_cover_ratio_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C D : Finset V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    C.card ≤ Δ * D.card := by
  have hsub : C \ D ⊆ (D \ C).biUnion fun w => G.neighborFinset w := by
    intro v hv
    obtain ⟨hvC, hvD⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨w, hw, hwC⟩ := hC.2 v hvC
    have hwD : w ∈ D := by
      rcases hD v w hw with h | h
      · exact absurd h hvD
      · exact h
    exact Finset.mem_biUnion.mpr
      ⟨w, Finset.mem_sdiff.mpr ⟨hwD, hwC⟩, (G.mem_neighborFinset w v).mpr hw.symm⟩
  have h1 : (C \ D).card ≤ (D \ C).card * Δ := by
    calc (C \ D).card ≤ ((D \ C).biUnion fun w => G.neighborFinset w).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ D \ C, (G.neighborFinset w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ D \ C, Δ := Finset.sum_le_sum fun w _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ w
      _ = (D \ C).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : (C \ D).card + (C ∩ D).card = C.card := Finset.card_sdiff_add_card_inter C D
  have h3 : (D \ C).card + (D ∩ C).card = D.card := Finset.card_sdiff_add_card_inter D C
  rw [Finset.inter_comm D C] at h3
  have h4 : (C ∩ D).card ≤ (C ∩ D).card * Δ := by
    rcases Finset.eq_empty_or_nonempty (C ∩ D) with h | ⟨v, hv⟩
    · simp [h]
    · obtain ⟨w, hw, -⟩ := hC.2 v (Finset.mem_inter.mp hv).1
      have hpos : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨w, hw⟩
      exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hpos (hΔ v))
  calc C.card = (C \ D).card + (C ∩ D).card := h2.symm
    _ ≤ (D \ C).card * Δ + (C ∩ D).card * Δ := Nat.add_le_add h1 h4
    _ = Δ * D.card := by rw [← h3]; ring

theorem thm_main_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (S R D : Finset V) (Δ : ℕ)
    (hl : ∀ v, v ∈ l) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hR : ∀ u v, G.Adj u v → u ∉ S → v ∉ S → u ∈ R ∨ v ∈ R) (hD : IsCover G D) :
    IsMinimalCover G (varelaCover G l S R) ∧ (varelaCover G l S R).card ≤ Δ * D.card := by
  have h := (prune_minimal_proof G l (S ∪ R) (repair_cover_proof G S R hR) fun v _ => hl v).2
  exact ⟨h, minimal_cover_ratio_proof G _ D Δ hΔ h hD⟩

end Abrazo
