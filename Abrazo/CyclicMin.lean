module

public import Abrazo.SharedNAE

@[expose] public section

namespace Abrazo

def negateLiteral {V : Type} (l : Literal V) : Literal V :=
  (l.1, !l.2)

def NAEClause.cyclic {V : Type} (c : NAEClause V) : List (Clause2 V) :=
  [.binary (negateLiteral c.first) c.second,
   .binary (negateLiteral c.second) c.third,
   .binary (negateLiteral c.third) c.first]

def naeTotalWeight {V : Type} (F : List (NAEClause V × ℚ)) : ℚ :=
  (F.map Prod.snd).sum

def cyclicMinScore {V : Type} (F : List (NAEClause V × ℚ)) (a : V → Bool) : ℚ :=
  weightedClause2Score (F.flatMap fun (c, w) => c.cyclic.map fun d => (d, w)) a

def sharedNAEBlockWeight {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) : ℚ :=
  ∑ i, naeTotalWeight ((G i).map fun c => (c.sharedNAE, W i / 2))

def cyclicMinBlocksScore {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (a : Option V → Bool) : ℚ :=
  ∑ i, cyclicMinScore ((G i).map fun c => (c.sharedNAE, W i / 2)) a

def HasMinimum {V : Type} (score : (V → Bool) → ℚ) (k : ℚ) : Prop :=
  (∃ a, score a = k) ∧ ∀ a, k ≤ score a

private theorem literalValue_negated {V : Type} (a : V → Bool) (l : Literal V) :
    literalValue a (negateLiteral l) = !(literalValue a l) := by
  rcases l with ⟨v, p⟩
  cases p <;> simp [negateLiteral, literalValue]

theorem cyclic_clause_count_proof {V : Type} (c : NAEClause V) (a : V → Bool) :
    blockScore a c.cyclic + (c.eval a).toNat = 3 := by
  cases hx : literalValue a c.first <;> cases hy : literalValue a c.second <;>
    cases hz : literalValue a c.third <;>
    simp [NAEClause.cyclic, NAEClause.eval, blockScore, Clause2.eval, literalValue_negated,
      hx, hy, hz]

private theorem weightedClause2Score_append {V : Type} (F G : List (Clause2 V × ℚ))
    (a : V → Bool) :
    weightedClause2Score (F ++ G) a = weightedClause2Score F a + weightedClause2Score G a := by
  simp [weightedClause2Score]

private theorem weightedClause2Score_uniform {V : Type} (G : List (Clause2 V)) (a : V → Bool)
    (w : ℚ) : weightedClause2Score (G.map fun c => (c, w)) a = w * blockScore a G := by
  simp only [weightedClause2Score, blockScore, List.map_map, Function.comp_def,
    Nat.cast_list_sum, List.sum_map_mul_left]

theorem cyclic_min_score_proof {V : Type} (F : List (NAEClause V × ℚ)) (a : V → Bool) :
    cyclicMinScore F a = 3 * naeTotalWeight F - weightedNAEScore F a := by
  induction F with
  | nil => simp [cyclicMinScore, naeTotalWeight, weightedNAEScore, weightedClause2Score]
  | cons entry F ih =>
    rcases entry with ⟨c, w⟩
    have hc : (blockScore a c.cyclic : ℚ) + ((c.eval a).toNat : ℚ) = 3 := by
      exact_mod_cast cyclic_clause_count_proof c a
    have hblock : (blockScore a c.cyclic : ℚ) = 3 - ((c.eval a).toNat : ℚ) := by
      linarith only [hc]
    simp only [cyclicMinScore, List.flatMap_cons, weightedClause2Score_append,
      weightedClause2Score_uniform] at *
    rw [ih, hblock]
    simp only [naeTotalWeight, weightedNAEScore, List.map_cons, List.sum_cons]
    ring

private theorem cyclic_blocks_score {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (a : Option V → Bool) :
    cyclicMinBlocksScore G W a = 3 * sharedNAEBlockWeight G W - sharedNAEBlocksScore G W a := by
  unfold cyclicMinBlocksScore sharedNAEBlockWeight sharedNAEBlocksScore
  simp only [cyclic_min_score_proof, Finset.sum_sub_distrib, Finset.mul_sum]

theorem cyclic_blocks_minimum_proof {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (k : ℚ) :
    HasOptimum (sharedNAEBlocksScore G W) k →
      HasMinimum (cyclicMinBlocksScore G W) (3 * sharedNAEBlockWeight G W - k) := by
  rintro ⟨⟨a, ha⟩, hmax⟩
  refine ⟨⟨a, by rw [cyclic_blocks_score, ha]⟩, fun a => ?_⟩
  rw [cyclic_blocks_score]
  exact sub_le_sub_left (hmax a) _

private theorem shared_nae_weight_of_length {V : Type} {m : ℕ}
    (G : Fin m → List (Clause2 V)) (W : Fin m → ℚ) (n : ℕ)
    (hG : ∀ i, (G i).length = n) :
    sharedNAEBlockWeight G W = ((n : ℚ) / 2) * (∑ i, W i) := by
  unfold sharedNAEBlockWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [naeTotalWeight, List.map_map, Function.comp_def]
  simp [hG i, nsmul_eq_mul]
  ring

theorem cyclic_min_from_three_proof {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasMinimum (cyclicMinBlocksScore (fun i => generalBlock (F i) i) W)
        ((19 / 2) * (∑ i, W i) - k) ∧
      HasMinimum (cyclicMinBlocksScore (fun i => weightedBlock (F i) i) W)
        ((23 / 2) * (∑ i, W i) - k) := by
  obtain ⟨hg, hm⟩ := shared_nae_from_three_proof F W hW k h
  have wg := shared_nae_weight_of_length (fun i => generalBlock (F i) i) W 8 (fun _ => rfl)
  have wm := shared_nae_weight_of_length (fun i => weightedBlock (F i) i) W 10 (fun _ => rfl)
  have hgMin := cyclic_blocks_minimum_proof _ W _ hg
  have hmMin := cyclic_blocks_minimum_proof _ W _ hm
  rw [wg] at hgMin
  rw [wm] at hmMin
  constructor
  · convert hgMin using 1
    ring
  · convert hmMin using 1
    ring

theorem cyclic_min_ratio_proof (Q k s ρ : ℚ) (hk : k ≤ Q) (hρ : ρ ≤ 1) (hs : ρ * k ≤ s) :
    3 * Q - s ≤ (1 + (1 - ρ) / 2) * (3 * Q - k) := by
  have hproduct := mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hk)
  nlinarith only [hproduct, hs]

theorem cyclic_nae_ratio_proof (Q k s α : ℚ) (hk : 3 * Q / 4 ≤ k)
    (hα : 1 ≤ α) (hs : 3 * Q - s ≤ α * (3 * Q - k)) :
    (4 - 3 * α) * k ≤ s := by
  have hproduct := mul_nonneg (sub_nonneg.mpr hα) (show 0 ≤ 4 * k - 3 * Q by linarith)
  nlinarith only [hproduct, hs]

theorem cyclic_min_gap_proof (α : ℚ) (hα : α < 69 / 68) :
    ∃ ε : ℚ, 0 < ε ∧ α * (17 / 2) < 69 / 8 - ε := by
  refine ⟨(69 / 8 - α * (17 / 2)) / 2, ?_, ?_⟩ <;> linarith

theorem cyclic_monotone_min_gap_proof (α : ℚ) (hα : α < 85 / 84) :
    ∃ ε : ℚ, 0 < ε ∧ α * (21 / 2) < 85 / 8 - ε := by
  refine ⟨(85 / 8 - α * (21 / 2)) / 2, ?_, ?_⟩ <;> linarith

end Abrazo
