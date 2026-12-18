module

public import Abrazo.Hardness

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

end Abrazo
