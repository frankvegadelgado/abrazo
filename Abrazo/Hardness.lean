module

public import Abrazo.Algorithm

@[expose] public section

namespace Abrazo

abbrev VertexCoverAlgorithm := (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n)

/-- Composition of the hardness reduction with a subexponential Unique Games solver
(Arora–Barak–Steurer). The reduction-size hypothesis `SizeBlowup` and the existence of the
solver are premises; the conclusion is subexponential time for SAT. -/
theorem ugc_implies_np_subexp_proof (UGC SizeBlowup NPSubexp : Prop) {Solver : Type}
    (SubexpUG : Solver → Prop)
    (hardness : UGC → SizeBlowup → ∀ s, SubexpUG s → NPSubexp)
    (solver : ∃ s, SubexpUG s) :
    UGC → SizeBlowup → NPSubexp := by
  intro ugc blowup
  obtain ⟨s, hs⟩ := solver
  exact hardness ugc blowup s hs

/-- The conclusion for sparse 3-SAT (formulas with a linear number of clauses), given that the
subexponential bound for SAT yields it. -/
theorem ugc_implies_sparse_3sat_subexp_proof (UGC SizeBlowup NPSubexp Sparse3SatSubexp : Prop)
    (consequence : NPSubexp → Sparse3SatSubexp)
    (h : UGC → SizeBlowup → NPSubexp) :
    UGC → SizeBlowup → Sparse3SatSubexp :=
  fun ugc blowup => consequence (h ugc blowup)

/-- A vertex cover is above the threshold `k` whenever every vertex cover is. -/
theorem output_above_threshold_proof {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hC : IsCover G C) (k : ℕ) (hno : ∀ D, IsCover G D → k < D.card) : k < C.card :=
  hno C hC

/-- Varela as a function on graphs on `Fin n`: the reference pipeline with the c11 candidate
and the canonical vertex enumeration. -/
noncomputable def varelaAlgorithm (swapBudget foldBudget : ℕ → ℕ) : VertexCoverAlgorithm := by
  classical
  exact fun n G => referenceVarelaC11 G (List.finRange n) (swapBudget n) (foldBudget n)

/-- Varela returns a minimal vertex cover. -/
theorem varelaAlgorithm_minimal (swapBudget foldBudget : ℕ → ℕ) (n : ℕ)
    (G : SimpleGraph (Fin n)) : IsMinimalCover G (varelaAlgorithm swapBudget foldBudget n G) := by
  classical
  exact (referenceVarelaC11_spec G (List.finRange n) (fun v => List.mem_finRange v)
    (swapBudget n) (foldBudget n)).1

/-- Varela satisfies `|C| + r ≤ 2 |D|` for every vertex cover `D`, where `r` is the number of
connected components containing an edge. -/
theorem varelaAlgorithm_bound (swapBudget foldBudget : ℕ → ℕ) (n : ℕ)
    (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (hD : IsCover G D) :
    (varelaAlgorithm swapBudget foldBudget n G).card + edgeComponentCount G ≤ 2 * D.card := by
  classical
  have h := referenceVarelaC11_spec G (List.finRange n) (fun v => List.mem_finRange v)
    (swapBudget n) (foldBudget n)
  have h2 := referenceVarela_component_bound G (List.finRange n) (fun v => List.mem_finRange v)
    (swapBudget n) (foldBudget n) D hD
  exact (Nat.add_le_add_right h.2.1 _).trans h2

/-- On the images of a reduction, Varela's output exceeds the threshold `k x` whenever every
cover of the image does. -/
theorem varela_above_threshold_on_images {Instance : Type} (Yes : Instance → Prop)
    (size : Instance → ℕ) (graph : (x : Instance) → SimpleGraph (Fin (size x)))
    (k : Instance → ℕ) (swapBudget foldBudget : ℕ → ℕ)
    (hno : ∀ x, ¬ Yes x → ∀ D, IsCover (graph x) D → k x < D.card) :
    ∀ x, ¬ Yes x → k x < (varelaAlgorithm swapBudget foldBudget (size x) (graph x)).card :=
  fun x hx =>
    output_above_threshold_proof (graph x) _
      (varelaAlgorithm_minimal swapBudget foldBudget (size x) (graph x)).1 (k x) (hno x hx)

end Abrazo
