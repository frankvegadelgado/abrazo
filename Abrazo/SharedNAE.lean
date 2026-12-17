module

public import Abrazo.Reduction
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

namespace Abrazo

structure NAEClause (V : Type) where
  first : Literal V
  second : Literal V
  third : Literal V

def NAEClause.eval {V : Type} (a : V → Bool) (c : NAEClause V) : Bool :=
  let x := literalValue a c.first
  let y := literalValue a c.second
  let z := literalValue a c.third
  (x || y || z) && (!x || !y || !z)

/-- The single shared anchor is the variable none. -/
def Clause2.sharedNAE {V : Type} : Clause2 V → NAEClause (Option V)
  | .unit (v, p) => ⟨(none, true), (some v, p), (some v, p)⟩
  | .binary (u, p) (v, q) => ⟨(none, true), (some u, p), (some v, q)⟩

def decodeSharedNAE {V : Type} (a : Option V → Bool) : V → Bool :=
  fun v => if a none then !(a (some v)) else a (some v)

def weightedClause2Score {V : Type} (F : List (Clause2 V × ℚ)) (a : V → Bool) : ℚ :=
  (F.map fun (c, w) => w * (c.eval a).toNat).sum

def weightedNAEScore {V : Type} (F : List (NAEClause V × ℚ)) (a : V → Bool) : ℚ :=
  (F.map fun (c, w) => w * (c.eval a).toNat).sum

def sharedNAEBlocksScore {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V)) (W : Fin m → ℚ)
    (a : Option V → Bool) : ℚ :=
  ∑ i, weightedNAEScore ((G i).map fun c => (c.sharedNAE, W i / 2)) a

theorem shared_nae_clause_proof {V : Type} (c : Clause2 V) (a : Option V → Bool) :
    c.sharedNAE.eval a = c.eval (decodeSharedNAE a) := by
  cases c with
  | unit l =>
    rcases l with ⟨v, p⟩
    cases h : a none <;> cases hv : a (some v) <;> cases p <;>
      simp [Clause2.sharedNAE, NAEClause.eval, Clause2.eval, decodeSharedNAE, literalValue, h, hv]
  | binary l r =>
    rcases l with ⟨v, p⟩
    rcases r with ⟨w, q⟩
    cases h : a none <;> cases hv : a (some v) <;> cases hw : a (some w) <;>
      cases p <;> cases q <;>
      simp [Clause2.sharedNAE, NAEClause.eval, Clause2.eval, decodeSharedNAE,
        literalValue, h, hv, hw]

theorem shared_nae_weighted_score_proof {V : Type} (F : List (Clause2 V × ℚ))
    (a : Option V → Bool) :
    weightedNAEScore (F.map fun (c, w) => (c.sharedNAE, w)) a =
      weightedClause2Score F (decodeSharedNAE a) := by
  simp only [weightedNAEScore, weightedClause2Score, List.map_map, Function.comp_def,
    shared_nae_clause_proof]

private theorem shared_nae_blocks_decode {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (a : Option V → Bool) :
    sharedNAEBlocksScore G W a = weightedBlocksScore G W (decodeSharedNAE a) := by
  unfold sharedNAEBlocksScore weightedBlocksScore
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightedNAEScore, blockScore, List.map_map, Function.comp_def,
    shared_nae_clause_proof, Nat.cast_list_sum, List.sum_map_mul_left]

private theorem decode_anchor_false {V : Type} (a : V → Bool) :
    decodeSharedNAE (fun v => v.elim false a) = a := by
  funext v
  rfl

theorem shared_nae_optimum_proof {V : Type} {m : ℕ} (G : Fin m → List (Clause2 V))
    (W : Fin m → ℚ) (k : ℚ) :
    HasOptimum (sharedNAEBlocksScore G W) k ↔ HasOptimum (weightedBlocksScore G W) k := by
  constructor
  · rintro ⟨⟨a, ha⟩, hmax⟩
    refine ⟨⟨decodeSharedNAE a, (shared_nae_blocks_decode G W a).symm.trans ha⟩, ?_⟩
    intro f
    simpa only [shared_nae_blocks_decode, decode_anchor_false] using
      hmax (fun v => v.elim false f)
  · rintro ⟨⟨f, hf⟩, hmax⟩
    refine ⟨⟨fun v => v.elim false f, ?_⟩, ?_⟩
    · simpa only [shared_nae_blocks_decode, decode_anchor_false] using hf
    · intro a
      rw [shared_nae_blocks_decode]
      exact hmax (decodeSharedNAE a)

theorem shared_nae_from_three_proof {V : Type} {m : ℕ} (F : Fin m → Clause3 V)
    (W : Fin m → ℚ) (hW : ∀ i, 0 ≤ W i) (k : ℚ)
    (h : HasOptimum (weightedSourceScore F W) k) :
    HasOptimum (sharedNAEBlocksScore (fun i => generalBlock (F i) i) W)
        ((5 / 2) * (∑ i, W i) + k) ∧
      HasOptimum (sharedNAEBlocksScore (fun i => weightedBlock (F i) i) W)
        ((7 / 2) * (∑ i, W i) + k) :=
  ⟨(shared_nae_optimum_proof _ W _).mpr (general_optimum_proof F W hW k h),
    (shared_nae_optimum_proof _ W _).mpr (weighted_optimum_proof F W hW k h).2⟩

end Abrazo
