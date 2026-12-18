module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace Abrazo

def IsCover {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

/-- A literal: a variable and its sign (`true` for a positive literal). -/
abbrev Literal (n : ℕ) := Fin n × Bool

/-- A 3-CNF formula with `n` variables and `m` clauses: the `i`-th literal of clause `c`. -/
abbrev Formula (n m : ℕ) := Fin m → Fin 3 → Literal n

/-- The assignment `σ` makes some literal of every clause true. -/
def Satisfies {n m : ℕ} (φ : Formula n m) (σ : Fin n → Bool) : Prop :=
  ∀ c, ∃ i, σ (φ c i).1 = (φ c i).2

def Satisfiable {n m : ℕ} (φ : Formula n m) : Prop :=
  ∃ σ, Satisfies φ σ

/-- Two vertices are related when they lie in the same clause, or when their literals are on the
same variable with opposite signs. -/
abbrev conflictRel {n m : ℕ} (φ : Formula n m) (u v : Fin m × Fin 3) : Prop :=
  u.1 = v.1 ∨ ((φ u.1 u.2).1 = (φ v.1 v.2).1 ∧ (φ u.1 u.2).2 ≠ (φ v.1 v.2).2)

/-- The graph of the reduction: a triangle per clause, and an edge between every two occurrences
of opposite literals. The vertex `(c, i)` is the occurrence of the `i`-th literal of clause `c`. -/
def clauseGraph {n m : ℕ} (φ : Formula n m) : SimpleGraph (Fin m × Fin 3) :=
  SimpleGraph.fromRel (conflictRel φ)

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

/-- A vertex cover is above the threshold `k` whenever every vertex cover is. -/
theorem output_above_threshold {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hC : IsCover G C) (k : ℕ) (hno : ∀ D, IsCover G D → k < D.card) : k < C.card := by
  sorry

/-- The reduction from 3-SAT to vertex cover: the formula is satisfiable if and only if the graph
has a vertex cover with at most `2m` vertices. -/
theorem satisfiable_iff_cover {n m : ℕ} (φ : Formula n m) :
    Satisfiable φ ↔
      ∃ C : Finset (Fin m × Fin 3), IsCover (clauseGraph φ) C ∧ C.card ≤ 2 * m := by
  sorry

end Abrazo
