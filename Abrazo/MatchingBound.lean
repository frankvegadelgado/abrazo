module

public import Abrazo.Strategies
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace Abrazo

open scoped BigOperators

variable {V : Type} [DecidableEq V]

def matchingEndpoints (M : Finset (V × V)) : Finset V :=
  M.image Prod.fst ∪ M.image Prod.snd

theorem mem_matchingEndpoints {M : Finset (V × V)} {v : V} :
    v ∈ matchingEndpoints M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  simp only [matchingEndpoints, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

theorem matchingEndpoints_insert (M : Finset (V × V)) (u v : V) :
    matchingEndpoints (insert (u, v) M) = insert u (insert v (matchingEndpoints M)) := by
  ext x
  simp [matchingEndpoints, or_left_comm, or_comm]

theorem isMatching_insert (G : SimpleGraph V) (M : Finset (V × V)) (u v : V)
    (hM : IsMatching G M) (edge : G.Adj u v)
    (hu : u ∉ matchingEndpoints M) (hv : v ∉ matchingEndpoints M) :
    IsMatching G (insert (u, v) M) := by
  have conflict (e : V × V) (he : e ∈ M) (w : V)
      (old : w = e.1 ∨ w = e.2) (fresh : w = u ∨ w = v) : False := by
    have h := mem_matchingEndpoints.mpr ⟨e, he, old⟩
    rcases fresh with rfl | rfl
    · exact hu h
    · exact hv h
  constructor
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact edge
    · exact hM.1 e he
  · intro e he f hf w hwe hwf
    rcases Finset.mem_insert.mp he with rfl | he <;>
      rcases Finset.mem_insert.mp hf with rfl | hf
    · rfl
    · exact (conflict f hf w hwf hwe).elim
    · exact (conflict e he w hwe hwf).elim
    · exact hM.2 e he f hf w hwe hwf

/-- Minimality saves a vertex even when the matching lower bound is tight. -/
theorem minimalMatchingCover_lt_two (G : SimpleGraph V) (M : Finset (V × V))
    (C D : Finset V) (hM : IsMatching G M) (hC : IsMinimalCover G C)
    (hsub : C ⊆ matchingEndpoints M) (hD : IsCover G D) (positive : 0 < D.card) :
    C.card + 1 ≤ 2 * D.card := by
  let endpoints := matchingEndpoints M
  have hsize : endpoints.card ≤ 2 * M.card := by
    unfold endpoints matchingEndpoints
    exact (Finset.card_union_le _ _).trans (by
      have h₁ := Finset.card_image_le (s := M) (f := Prod.fst)
      have h₂ := Finset.card_image_le (s := M) (f := Prod.snd)
      omega)
  have hbound := matching_lower_bound G M D hM hD
  have hcard : C.card ≤ endpoints.card := Finset.card_le_card hsub
  by_contra h
  have heq : M.card = D.card := by omega
  have hCeq : C = endpoints := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsmall : M.card ≤ (D ∩ endpoints).card := by
    apply matching_hit_bound G M _ hM
    intro e he
    rcases hD e.1 e.2 (hM.1 e he) with hf | hs
    · exact Or.inl (Finset.mem_inter.mpr ⟨hf, mem_matchingEndpoints.mpr ⟨e, he, Or.inl rfl⟩⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨hs, mem_matchingEndpoints.mpr ⟨e, he, Or.inr rfl⟩⟩)
  have hDeq : D ∩ endpoints = D :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hDsub : D ⊆ C := by
    intro v hv
    have hi : v ∈ D ∩ endpoints := by simpa only [hDeq] using hv
    rw [hCeq]
    exact (Finset.mem_inter.mp hi).2
  have hlt : D.card < C.card := by omega
  obtain ⟨v, hv, hvD⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨w, hadj, hw⟩ := hC.2 v hv
  exact (hD v w hadj).elim hvD (fun hwD => hw (hDsub hwD))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The edges of the graph in one class of a partition respected by adjacency. -/
def graphOnClass (G : SimpleGraph V) (part : V → I) (i : I) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ part u = i ∧ part v = i
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Count the classes that contain an edge. For the component partition this
is exactly the number of nontrivial connected components. -/
noncomputable def edgeClassCount (G : SimpleGraph V) (part : V → I) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => ∃ u v, (graphOnClass G part i).Adj u v).card

theorem minimalMatchingCover_class_bound (G : SimpleGraph V) (M : Finset (V × V))
    (C D : Finset V) (hM : IsMatching G M) (hC : IsMinimalCover G C)
    (hsub : C ⊆ matchingEndpoints M) (hD : IsCover G D) (part : V → I)
    (respects : ∀ u v, G.Adj u v → part u = part v) :
    C.card + edgeClassCount G part ≤ 2 * D.card := by
  classical
  let cut := fun (S : Finset V) i => S.filter (fun v => part v = i)
  let counted := Finset.univ.filter fun i => ∃ u v, (graphOnClass G part i).Adj u v
  have perClass (i : I) :
      (cut C i).card + (if i ∈ counted then 1 else 0) ≤ 2 * (cut D i).card := by
    by_cases hi : i ∈ counted
    · rw [ite_eq_left hi]
      let G' := graphOnClass G part i
      let M' := M.filter fun e => part e.1 = i
      have hm' : IsMatching G' M' := by
        refine ⟨?_, fun e he f hf v hv hv' =>
          hM.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 v hv hv'⟩
        intro e he
        let ⟨heM, hp⟩ := Finset.mem_filter.mp he
        have h := hM.1 e heM
        exact ⟨h, hp, (respects _ _ h).symm.trans hp⟩
      have cover' (S : Finset V) (hs : IsCover G S) : IsCover G' (cut S i) := by
        intro u v edge
        exact (hs u v edge.1).imp
          (fun hu => Finset.mem_filter.mpr ⟨hu, edge.2.1⟩)
          (fun hv => Finset.mem_filter.mpr ⟨hv, edge.2.2⟩)
      have hc' : IsMinimalCover G' (cut C i) := by
        refine ⟨cover' C hC.1, ?_⟩
        intro v hv
        obtain ⟨w, hw, hwC⟩ := hC.2 v (Finset.mem_filter.mp hv).1
        have hvp := (Finset.mem_filter.mp hv).2
        exact ⟨w, ⟨hw, hvp, (respects _ _ hw).symm.trans hvp⟩,
          fun h => hwC (Finset.mem_filter.mp h).1⟩
      have hsub' : cut C i ⊆ matchingEndpoints M' := by
        intro v hv
        obtain ⟨e, he, h⟩ := mem_matchingEndpoints.mp (hsub (Finset.mem_filter.mp hv).1)
        have hp := (Finset.mem_filter.mp hv).2
        have he' : part e.1 = i := by
          rcases h with h | h
          · exact h ▸ hp
          · exact (respects _ _ (hM.1 e he)).trans (h ▸ hp)
        exact mem_matchingEndpoints.mpr ⟨e, Finset.mem_filter.mpr ⟨he, he'⟩, h⟩
      have hd' := cover' D hD
      obtain ⟨u, v, edge⟩ := (Finset.mem_filter.mp hi).2
      have positive : 0 < (cut D i).card := Finset.card_pos.mpr
        ((hd' u v edge).elim (fun h => ⟨u, h⟩) (fun h => ⟨v, h⟩))
      exact minimalMatchingCover_lt_two G' M' _ _ hm' hc' hsub' hd' positive
    · have hempty : cut C i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨w, hw, _⟩ := hC.2 v (Finset.mem_filter.mp hv).1
        have hvp := (Finset.mem_filter.mp hv).2
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, w,
          hw, hvp, (respects _ _ hw).symm.trans hvp⟩)
      simp [hi, hempty]
  have counts (S : Finset V) : S.card = ∑ i : I, (cut S i).card :=
    Finset.card_eq_sum_card_fiberwise (f := part) (fun _ _ => Finset.mem_univ _)
  have rcount : (∑ i : I, if i ∈ counted then 1 else 0) = counted.card := by
    rw [← Finset.sum_filter]
    simp
  have total := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => perClass i)
  change C.card + counted.card ≤ 2 * D.card
  simpa only [two_mul, Finset.sum_add_distrib, ← counts, rcount] using total

/-- The number of connected components containing at least one edge. -/
noncomputable def edgeComponentCount [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact edgeClassCount G G.connectedComponentMk

theorem target_ratio_of_class_bound {c d r : ℕ}
    (bound : c + r ≤ 2 * d) (size : d ≤ 1000000000 * r) :
    1000000000 * c ≤ 1999999999 * d := by omega

/-- The component bound by itself can exceed the target once the optimum
per component crosses one billion. -/
theorem class_bound_alone_insufficient :
    ∃ c d r : ℕ, 0 < r ∧ c + r ≤ 2 * d ∧ 1999999999 * d < 1000000000 * c := by
  exact ⟨2000000001, 1000000001, 1, by decide, by decide, by decide⟩

end Abrazo
