module

public import Abrazo.MatchingBound
public import Abrazo.Varela
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Abrazo

variable {V : Type} [DecidableEq V]

def IsMinimumCover (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsCover G D ∧ ∀ S, IsCover G S → D.card ≤ S.card

theorem edgeless_minimumCover_card (G : SimpleGraph V) (D : Finset V)
    (edgeless : ∀ u v, ¬ G.Adj u v) (opt : IsMinimumCover G D) : D.card = 0 := by
  exact Nat.eq_zero_of_le_zero (opt.2 ∅ fun u v edge => (edgeless u v edge).elim)

def NoTriangle (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

def StarAt (G : SimpleGraph V) (a : V) : Prop :=
  ∀ u v, G.Adj u v ↔ (u = a ∧ v ≠ a) ∨ (v = a ∧ u ≠ a)

def DoubleStarAt (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ IsCover G {a, b} ∧
    (∀ x ∉ ({a, b} : Finset V), (G.Adj a x ↔ ¬ G.Adj b x)) ∧
    (∃ x ∉ ({a, b} : Finset V), G.Adj a x) ∧
    (∃ x ∉ ({a, b} : Finset V), G.Adj b x)

/-- The two omitted endpoints have precisely the same single outside neighbour. -/
def CommonOutsideNeighbour (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b ∧
    ∃ w ∉ S, (∀ x ∉ S, G.Adj a x ↔ x = w) ∧ (∀ x ∉ S, G.Adj b x ↔ x = w)

noncomputable def unprunedBit (G : SimpleGraph V) (M : Finset (V × V)) : ℕ := by
  classical
  exact if IsMinimalCover G (matchingEndpoints M) then 1 else 0

private theorem target_iff_small (t : ℕ) (b : Bool) :
    (2 - Real.sqrt 2) * (t : ℝ) ≤ (if b then 2 else 1) ↔
      t ≤ (if b then 3 else 1) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs₀ := Real.sqrt_nonneg (2 : ℝ)
  have hlo : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
    by_contra h
    have h' : Real.sqrt 2 < (4 : ℝ) / 3 := lt_of_not_ge h
    nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr h'.le)]
  have hhi : Real.sqrt 2 < (3 : ℝ) / 2 := by
    by_contra h
    have h' : (3 : ℝ) / 2 ≤ Real.sqrt 2 := le_of_not_gt h
    nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr h')]
  have ep : 0 ≤ (2 - Real.sqrt 2) := by linarith
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · intro h
      by_contra ht
      have ht' : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
      have hh := mul_le_mul_of_nonneg_left ht' ep
      linarith
    · intro h
      have ht : (t : ℝ) ≤ 1 := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_left ht ep
      linarith
  · constructor
    · intro h
      by_contra ht
      have ht' : (4 : ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
      have hh := mul_le_mul_of_nonneg_left ht' ep
      linarith
    · intro h
      have ht : (t : ℝ) ≤ 3 := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_left ht ep
      linarith

omit [DecidableEq V] in
private theorem star_of_singleton_cover (G : SimpleGraph V)
    (noIsolates : ∀ v, ∃ w, G.Adj v w) (a : V) (cover : IsCover G {a}) :
    StarAt G a := by
  have attach (u : V) (hu : u ≠ a) : G.Adj a u := by
    obtain ⟨w, hw⟩ := noIsolates u
    rcases cover u w hw with hu' | hw'
    · exact (hu (Finset.mem_singleton.mp hu')).elim
    · have he := Finset.mem_singleton.mp hw'
      exact G.adj_symm (he ▸ hw)
  intro u v
  constructor
  · intro h
    rcases cover u v h with hu | hv
    · exact Or.inl ⟨Finset.mem_singleton.mp hu, fun e => h.ne' (e.trans (Finset.mem_singleton.mp hu).symm)⟩
    · exact Or.inr ⟨Finset.mem_singleton.mp hv, fun e => h.ne (e.trans (Finset.mem_singleton.mp hv).symm)⟩
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact attach v hv
    · exact G.adj_symm (attach u hu)

private theorem doubleStar_of_pair (G : SimpleGraph V) (triangleFree : NoTriangle G)
    (noIsolates : ∀ v, ∃ w, G.Adj v w) (a b : V)
    (edge : G.Adj a b) (h : IsMinimalCover G {a, b}) : DoubleStarAt G a b := by
  obtain ⟨l, hl, hlout⟩ := h.2 a (by simp)
  obtain ⟨r, hr, hrout⟩ := h.2 b (by simp)
  refine ⟨edge, h.1, ?_, ⟨l, hlout, hl⟩, ⟨r, hrout, hr⟩⟩
  intro x hx
  constructor
  · intro ha hb
    exact triangleFree a b x edge hb (G.adj_symm ha)
  · intro hb
    obtain ⟨y, hy⟩ := noIsolates x
    have ey := (h.1 x y hy).resolve_left hx
    rcases Finset.mem_insert.mp ey with rfl | ey
    · exact G.adj_symm hy
    · have hyb := Finset.mem_singleton.mp ey
      exact (hb (G.adj_symm (hyb ▸ hy))).elim

private theorem omissions_of_cover_three (G : SimpleGraph V) (M : Finset (V × V)) (D : Finset V)
    (hM : IsMatching G M) (hm : M.card = 2) (hD : IsCover G D) (hd : D.card = 3)
    (full : IsMinimalCover G (matchingEndpoints M)) :
    CommonOutsideNeighbour G (matchingEndpoints M) := by
  let S := matchingEndpoints M
  have hs : S.card = 4 := by
    change (matchingEndpoints M).card = 4
    rw [card_matchingEndpoints_eq G M hM, hm]
  have hi : 2 ≤ (D ∩ S).card := by
    rw [← hm]
    apply matching_hit_bound G M _ hM
    intro e he
    exact (hD e.1 e.2 (hM.1 e he)).imp
      (fun h => Finset.mem_inter.mpr ⟨h, mem_matchingEndpoints.mpr ⟨e, he, Or.inl rfl⟩⟩)
      (fun h => Finset.mem_inter.mpr ⟨h, mem_matchingEndpoints.mpr ⟨e, he, Or.inr rfl⟩⟩)
  have ht : (D ∩ S).card < D.card := by
    by_contra hn
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (Nat.le_of_not_gt hn)
    obtain ⟨v, hv, hvD⟩ := Finset.exists_mem_notMem_of_card_lt_card (show D.card < S.card by omega)
    obtain ⟨w, edge, hw⟩ := full.2 v hv
    have hwD := (hD v w edge).resolve_left hvD
    exact hw (Finset.mem_inter.mp (show w ∈ D ∩ S by rwa [he])).2
  have hc : (D ∩ S).card = 2 := by omega
  have hrev : (S ∩ D).card = 2 := by rw [Finset.inter_comm, hc]
  have houtside : (D \ S).card = 1 := by rw [Finset.card_sdiff, hrev, hd]
  have homit : (S \ D).card = 2 := by rw [Finset.card_sdiff, hc, hs]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp houtside
  obtain ⟨a, b, hab, hs'⟩ := Finset.card_eq_two.mp homit
  have ha : a ∈ S \ D := by simp [hs']
  have hb : b ∈ S \ D := by simp [hs']
  have hw' : w ∈ D \ S := by simp [hw]
  have outside (v : V) (hv : v ∈ S \ D) :
      ∀ x ∉ S, G.Adj v x ↔ x = w := by
    intro x hx
    have to_w (y : V) (hy : y ∉ S) (edge : G.Adj v y) : y = w := by
      have hyD := (hD v y edge).resolve_left (Finset.mem_sdiff.mp hv).2
      have : y ∈ D \ S := Finset.mem_sdiff.mpr ⟨hyD, hy⟩
      simpa [hw] using this
    refine ⟨to_w x hx, ?_⟩
    obtain ⟨y, edge, hy⟩ := full.2 v (Finset.mem_sdiff.mp hv).1
    intro eq
    rwa [eq, ← to_w y hy edge]
  exact ⟨a, (Finset.mem_sdiff.mp ha).1, b, (Finset.mem_sdiff.mp hb).1, hab,
    fun edge => (hD a b edge).elim (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).2,
    w, (Finset.mem_sdiff.mp hw').2, outside a ha, outside b hb⟩

private theorem cover_three_of_omissions (G : SimpleGraph V) (S : Finset V) (hS : IsCover G S)
    (hs : S.card = 4) (omitPair : CommonOutsideNeighbour G S) :
    ∃ D, IsCover G D ∧ D.card = 3 := by
  obtain ⟨a, ha, b, hb, hab, hno, w, hw, hA, hB⟩ := omitPair
  let D := insert w (S \ {a, b})
  have coverFrom (u v : V) (edge : G.Adj u v) (hu : u ∈ S) : u ∈ D ∨ v ∈ D := by
    by_cases retain : u ∉ ({a, b} : Finset V)
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hu, retain⟩))
    · have hu' : u = a ∨ u = b := by simpa using not_not.mp retain
      apply Or.inr
      by_cases hv : v ∈ S
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_sdiff.mpr ⟨hv, ?_⟩
        intro bad
        have hv' : v = a ∨ v = b := by simpa using bad
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact G.irrefl edge
        · exact hno edge
        · exact hno (G.adj_symm edge)
        · exact G.irrefl edge
      · rcases hu' with rfl | rfl
        · rw [(hA v hv).mp edge]
          exact Finset.mem_insert_self _ _
        · rw [(hB v hv).mp edge]
          exact Finset.mem_insert_self _ _
  refine ⟨D, fun u v edge => (hS u v edge).elim (coverFrom u v edge)
    (fun hv => (coverFrom v u (G.adj_symm edge) hv).symm), ?_⟩
  have hpair : ({a, b} : Finset V) ⊆ S := by
    intro v hv
    have hv' : v = a ∨ v = b := by simpa using hv
    exact hv'.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  have hw' : w ∉ S \ ({a, b} : Finset V) := fun h => hw (Finset.mem_sdiff.mp h).1
  change (insert w (S \ {a, b})).card = 3
  rw [Finset.card_insert_of_notMem hw', Finset.card_sdiff_of_subset hpair, hs, Finset.card_pair hab]

/-- The exhaustive connected triangle-free classification for the component
certificate. Connectivity is used through the absence of isolated vertices. -/
theorem triangleFree_sqrtTwo_component_iff (G : SimpleGraph V) (M : Finset (V × V))
    (D : Finset V) (triangleFree : NoTriangle G) (noIsolates : ∀ v, ∃ w, G.Adj v w)
    (edgeExists : ∃ u v, G.Adj u v) (hM : IsMatching G M)
    (maximal : IsCover G (matchingEndpoints M)) (opt : IsMinimumCover G D) :
    (2 - Real.sqrt 2) * (D.card : ℝ) ≤ (1 + unprunedBit G M : ℕ) ↔
      (∃ a, StarAt G a) ∨
      (∃ a b, M = {(a, b)} ∧ DoubleStarAt G a b) ∨
      (M.card = 2 ∧ IsMinimalCover G (matchingEndpoints M) ∧
        CommonOutsideNeighbour G (matchingEndpoints M)) := by
  classical
  obtain ⟨u, v, edge⟩ := edgeExists
  have positive : 0 < D.card :=
    (opt.1 u v edge).elim (fun h => Finset.card_pos.mpr ⟨u, h⟩)
      (fun h => Finset.card_pos.mpr ⟨v, h⟩)
  have endpointsSize := card_matchingEndpoints_eq G M hM
  have upper := opt.2 _ maximal
  rw [endpointsSize] at upper
  constructor
  · intro target
    by_cases full : IsMinimalCover G (matchingEndpoints M)
    · have hτ : D.card ≤ 3 := (target_iff_small D.card true).mp (by
        simpa [unprunedBit, full, Nat.reduceAdd] using target)
      have saving := minimalMatchingCover_lt_two G M _ D hM full (fun _ h => h) opt.1 positive
      rw [endpointsSize] at saving
      by_cases hm : M.card = 1
      · obtain ⟨⟨a, b⟩, hM₁⟩ := Finset.card_eq_one.mp hm
        have hab := hM.1 (a, b) (by simp [hM₁])
        exact Or.inr (Or.inl ⟨a, b, hM₁, doubleStar_of_pair G triangleFree noIsolates a b hab
          (by simpa [hM₁, matchingEndpoints] using full)⟩)
      · have hm₂ : M.card = 2 := by omega
        have hd : D.card = 3 := by omega
        exact Or.inr (Or.inr ⟨hm₂, full, omissions_of_cover_three G M D hM hm₂ opt.1 hd full⟩)
    · have hτ : D.card ≤ 1 := (target_iff_small D.card false).mp (by
        simpa [unprunedBit, full] using target)
      obtain ⟨a, hD⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
      exact Or.inl ⟨a, star_of_singleton_cover G noIsolates a (hD ▸ opt.1)⟩
  · rintro (⟨a, star⟩ | ⟨a, b, hMatch, doubleStar⟩ | ⟨hcard, full, common⟩)
    · have hτ : D.card ≤ 1 := by
        have := opt.2 {a} (fun u v h => ((star u v).mp h).imp
          (fun h => Finset.mem_singleton.mpr h.1) (fun h => Finset.mem_singleton.mpr h.1))
        simpa using this
      have target := (target_iff_small D.card false).mpr hτ
      by_cases full : IsMinimalCover G (matchingEndpoints M)
      · simp [unprunedBit, full]
        exact target.trans (by norm_num)
      · simpa [unprunedBit, full] using target
    · have full : IsMinimalCover G (matchingEndpoints M) := by
        have endpoints : matchingEndpoints M = {a, b} := by simp [hMatch, matchingEndpoints]
        rw [endpoints]
        refine ⟨doubleStar.2.1, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · obtain ⟨v, hv, edge⟩ := doubleStar.2.2.2.1
          exact ⟨v, edge, hv⟩
        · have eq := Finset.mem_singleton.mp hx
          subst x
          obtain ⟨v, hv, edge⟩ := doubleStar.2.2.2.2
          exact ⟨v, edge, hv⟩
      have hτ : D.card ≤ 3 := by
        have := opt.2 {a, b} doubleStar.2.1
        exact this.trans (by rw [Finset.card_pair doubleStar.1.ne]; decide)
      simpa [unprunedBit, full, Nat.reduceAdd] using (target_iff_small D.card true).mpr hτ
    · have hs : (matchingEndpoints M).card = 4 := by rw [endpointsSize, hcard]
      obtain ⟨D', hD', hd'⟩ := cover_three_of_omissions G _ maximal hs common
      have hτ := (opt.2 D' hD').trans_eq hd'
      simpa [unprunedBit, full, Nat.reduceAdd] using (target_iff_small D.card true).mpr hτ

theorem unprunedBit_eq_prune_test [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (V × V)) (l : List V) (complete : ∀ v, v ∈ l)
    (maximal : IsCover G (matchingEndpoints M)) :
    unprunedBit G M = if prune G l (matchingEndpoints M) = matchingEndpoints M then 1 else 0 := by
  classical
  let S := matchingEndpoints M
  have same : IsMinimalCover G S ↔ prune G l S = S := by
    constructor
    · intro minimal
      apply Finset.Subset.antisymm (prune_subset_proof G l S)
      intro v hv
      obtain ⟨w, edge, hw⟩ := minimal.2 v hv
      exact (prune_cover_proof G l S maximal v w edge).resolve_right
        (fun h => hw (prune_subset_proof G l S h))
    · intro h
      rw [← h]
      exact prune_isMinimalCover G l S maximal (fun v _ => complete v)
  change (if IsMinimalCover G S then 1 else 0) = _
  by_cases h : prune G l S = S
  · rw [ite_eq_left (same.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun minimal => h (same.mp minimal)), ite_eq_right h]

/-- Classification stated directly with the pruning test on a connected input. -/
theorem connected_triangleFree_sqrtTwo_component_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset (V × V)) (D : Finset V) (l : List V)
    (complete : ∀ v, v ∈ l) (connected : G.Connected) (triangleFree : NoTriangle G)
    (edgeExists : ∃ u v, G.Adj u v) (hM : IsMatching G M)
    (maximal : IsCover G (matchingEndpoints M)) (opt : IsMinimumCover G D) :
    (2 - Real.sqrt 2) * (D.card : ℝ) ≤
        (1 + (if prune G l (matchingEndpoints M) = matchingEndpoints M then 1 else 0) : ℕ) ↔
      (∃ a, StarAt G a) ∨
      (∃ a b, M = {(a, b)} ∧ DoubleStarAt G a b) ∨
      (M.card = 2 ∧ IsMinimalCover G (matchingEndpoints M) ∧
        CommonOutsideNeighbour G (matchingEndpoints M)) := by
  obtain ⟨u, v, edge⟩ := edgeExists
  let : Nontrivial V := edge.nontrivial
  rw [← unprunedBit_eq_prune_test G M l complete maximal]
  exact triangleFree_sqrtTwo_component_iff G M D triangleFree
    (fun w => SimpleGraph.exists_adj_iff_not_isIsolated.mpr (connected.preconnected.not_isIsolated w))
    ⟨u, v, edge⟩ hM maximal opt

end Abrazo
