module

public import Abrazo

public section

namespace Abrazo

theorem raw_monotone {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (rawBlock c i).all Clause2.monotone = true :=
  raw_block_monotone c i

theorem raw_not_horn {V : Type} {m : ℕ} (c : Clause3 V) (i : Fin m) :
    (rawBlock c i).all Clause2.horn = false :=
  raw_block_not_horn c i

theorem raw_optimum {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (k : ℕ)
    (h : HasOptimum (sourceScore F) k) :
    (∀ i, (rawBlock (F i) i).all Clause2.monotone = true) ∧
      HasOptimum (targetScore fun i => rawBlock (F i) i) (6 * m + k) :=
  ⟨fun i => raw_block_monotone (F i) i, raw_optimum_proof F k h⟩

theorem monotone_optimum {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    (∀ i, (weightedBlock (F i) i).all Clause2.monotone = true) ∧
      HasOptimum (weightedTargetScore F W) ((7 / 2) * (∑ i, W i) + k) :=
  weighted_optimum_proof F W hW k h

theorem thm_main {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasOptimum (generalTargetScore F W) ((5 / 2) * (∑ i, W i) + k) :=
  general_optimum_proof F W hW k h

theorem horn_optimum {V : Type} {m : ℕ} (F : Fin m → Clause3 V) (k : ℕ)
    (h : HasOptimum (sourceScore F) k) :
    (∀ i, (hornBlock (F i) i).all Clause2.horn = true) ∧
      HasOptimum (targetScore fun i => hornBlock (F i) i) (6 * m + k) :=
  horn_optimum_proof F k h

theorem monotone_gap_separation (ρ : ℚ) (hρ : 35 / 36 < ρ) :
    ∃ ε : ℚ, 0 < ε ∧ 7 / 2 + (7 / 8 + ε) < (9 / 2) * ρ :=
  monotone_gap_separation_proof ρ hρ

theorem gap_separation (ρ : ℚ) (hρ : 27 / 28 < ρ) :
    ∃ ε : ℚ, 0 < ε ∧ 5 / 2 + (7 / 8 + ε) < (7 / 2) * ρ :=
  gap_separation_proof ρ hρ

theorem shared_nae_clause {V : Type} (c : Clause2 V) (a : Option V → Bool) :
    c.sharedNAE.eval a = c.eval (decodeSharedNAE a) :=
  shared_nae_clause_proof c a

theorem shared_nae_weighted_score {V : Type} (F : List (Clause2 V × ℚ))
    (a : Option V → Bool) :
    weightedNAEScore (F.map fun (c, w) => (c.sharedNAE, w)) a =
      weightedClause2Score F (decodeSharedNAE a) :=
  shared_nae_weighted_score_proof F a

theorem shared_nae_optimum {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (k : ℚ) :
    HasOptimum (sharedNAEBlocksScore G W) k ↔ HasOptimum (weightedBlocksScore G W) k :=
  shared_nae_optimum_proof G W k

theorem shared_nae_from_three {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasOptimum (sharedNAEBlocksScore (fun i => generalBlock (F i) i) W)
        ((5 / 2) * (∑ i, W i) + k) ∧
      HasOptimum (sharedNAEBlocksScore (fun i => weightedBlock (F i) i) W)
        ((7 / 2) * (∑ i, W i) + k) :=
  shared_nae_from_three_proof F W hW k h

theorem cyclic_min_score {V : Type} (F : List (NAEClause V × ℚ)) (a : V → Bool) :
    cyclicMinScore F a = 3 * naeTotalWeight F - weightedNAEScore F a :=
  cyclic_min_score_proof F a

theorem cyclic_min_from_three {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasMinimum (cyclicMinBlocksScore (fun i => generalBlock (F i) i) W)
        ((19 / 2) * (∑ i, W i) - k) ∧
      HasMinimum (cyclicMinBlocksScore (fun i => weightedBlock (F i) i) W)
        ((23 / 2) * (∑ i, W i) - k) :=
  cyclic_min_from_three_proof F W hW k h

theorem cyclic_min_ratio (Q k s ρ : ℚ) (hk : k ≤ Q) (hρ : ρ ≤ 1) (hs : ρ * k ≤ s) :
    3 * Q - s ≤ (1 + (1 - ρ) / 2) * (3 * Q - k) :=
  cyclic_min_ratio_proof Q k s ρ hk hρ hs

theorem cyclic_nae_ratio (Q k s α : ℚ) (hk : 3 * Q / 4 ≤ k)
    (hα : 1 ≤ α) (hs : 3 * Q - s ≤ α * (3 * Q - k)) :
    (4 - 3 * α) * k ≤ s :=
  cyclic_nae_ratio_proof Q k s α hk hα hs

theorem cyclic_min_gap (α : ℚ) (hα : α < 69 / 68) :
    ∃ ε : ℚ, 0 < ε ∧ α * (17 / 2) < 69 / 8 - ε :=
  cyclic_min_gap_proof α hα

theorem cyclic_monotone_min_gap (α : ℚ) (hα : α < 85 / 84) :
    ∃ ε : ℚ, 0 < ε ∧ α * (21 / 2) < 85 / 8 - ε :=
  cyclic_monotone_min_gap_proof α hα

end Abrazo
