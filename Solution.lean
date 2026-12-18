module

public import Abrazo.Hardness
public import Abrazo.Sat

@[expose] public section

namespace Abrazo

theorem ugc_implies_np_subexp (UGC SizeBlowup NPSubexp : Prop) {Solver : Type}
    (SubexpUG : Solver → Prop)
    (hardness : UGC → SizeBlowup → ∀ s, SubexpUG s → NPSubexp)
    (solver : ∃ s, SubexpUG s) :
    UGC → SizeBlowup → NPSubexp :=
  ugc_implies_np_subexp_proof UGC SizeBlowup NPSubexp SubexpUG hardness solver

theorem ugc_implies_sparse_3sat_subexp (UGC SizeBlowup NPSubexp Sparse3SatSubexp : Prop)
    (consequence : NPSubexp → Sparse3SatSubexp)
    (h : UGC → SizeBlowup → NPSubexp) :
    UGC → SizeBlowup → Sparse3SatSubexp :=
  ugc_implies_sparse_3sat_subexp_proof UGC SizeBlowup NPSubexp Sparse3SatSubexp consequence h

theorem output_above_threshold {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hC : IsCover G C) (k : ℕ) (hno : ∀ D, IsCover G D → k < D.card) : k < C.card :=
  output_above_threshold_proof G C hC k hno

theorem satisfiable_iff_cover {n m : ℕ} (φ : Formula n m) :
    Satisfiable φ ↔
      ∃ C : Finset (Fin m × Fin 3), IsCover (clauseGraph φ) C ∧ C.card ≤ 2 * m :=
  satisfiable_iff_cover_proof φ

end Abrazo
