module

@[expose] public section

namespace Abrazo

/-- Composition of the hardness reduction with a subexponential Unique Games solver
(Arora–Barak–Steurer). The reduction-size hypothesis `SizeBlowup` and the existence of the
solver are premises; the conclusion is subexponential time for SAT. -/
theorem ugc_implies_np_subexp (UGC SizeBlowup NPSubexp : Prop) {Solver : Type}
    (SubexpUG : Solver → Prop)
    (hardness : UGC → SizeBlowup → ∀ s, SubexpUG s → NPSubexp)
    (solver : ∃ s, SubexpUG s) :
    UGC → SizeBlowup → NPSubexp := by
  sorry

/-- The conclusion for sparse 3-SAT (formulas with a linear number of clauses), given that the
subexponential bound for SAT yields it. -/
theorem ugc_implies_sparse_3sat_subexp (UGC SizeBlowup NPSubexp Sparse3SatSubexp : Prop)
    (consequence : NPSubexp → Sparse3SatSubexp)
    (h : UGC → SizeBlowup → NPSubexp) :
    UGC → SizeBlowup → Sparse3SatSubexp := by
  sorry

end Abrazo
