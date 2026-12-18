module

public import Abrazo.Varela

@[expose] public section

namespace Abrazo

abbrev VertexCoverAlgorithm := (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n)

/-- The guarantee compares against every cover, equivalently against an optimum. -/
def HasApproximationRatio (solve : VertexCoverAlgorithm) (numerator denominator : ℕ) : Prop :=
  ∀ n G, IsCover G (solve n G) ∧
    ∀ D, IsCover G D → denominator * (solve n G).card ≤ numerator * D.card

/-- Specialize the Khot–Regev hardness implication to 1999999999/1000000000.
The complexity predicates and the hardness implication are premises. -/
theorem ugc_implication (UGC PEqualsNP : Prop) (PolynomialTime : VertexCoverAlgorithm → Prop)
    (hardness : UGC → ∀ (solve : VertexCoverAlgorithm) (p q : ℕ),
      0 < q → p < 2 * q → PolynomialTime solve → HasApproximationRatio solve p q → PEqualsNP)
    (solve : VertexCoverAlgorithm) (fast : PolynomialTime solve)
    (guarantee : HasApproximationRatio solve 1999999999 1000000000) :
    UGC → PEqualsNP := by
  intro ugc
  exact hardness ugc solve 1999999999 1000000000 (by decide) (by decide) fast guarantee

/-- The size bound `|C| ≤ min(|A|,|B|) + 2|X|` for every pair of disjoint independent
sets `A`, `B`, with `X` the remaining vertices. -/
def AlmostBipartiteBound (solve : VertexCoverAlgorithm) : Prop :=
  ∀ n (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)), Disjoint A B →
    (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
    (solve n G).card ≤ min A.card B.card + 2 * (n - A.card - B.card)

/-- The bound `|C| ≤ min(|A|,|B|) + 2|X|` implies `|C| ≤ 3n/4` whenever `|X| ≤ n/20`. -/
theorem threeQuarters_of_almostBipartiteBound (solve : VertexCoverAlgorithm)
    (h : AlmostBipartiteBound solve) (n : ℕ) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (hdisj : Disjoint A B) (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) (hX : 20 * (n - A.card - B.card) ≤ n) :
    4 * (solve n G).card ≤ 3 * n := by
  have h1 := h n G A B hdisj hA hB
  have h2 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have h3 : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
  have h4 := min_le_left A.card B.card
  have h5 := min_le_right A.card B.card
  omega

/-- Conditional on the Bansal–Khot hardness for almost-bipartite graphs (a premise), a
polynomial-time algorithm that returns covers obeying the size bound on every such graph
gives `PEqualsNP` from UGC. -/
theorem ugc_implication_almostBipartite (UGC PEqualsNP : Prop)
    (PolynomialTime : VertexCoverAlgorithm → Prop)
    (hardness : UGC → ∀ solve : VertexCoverAlgorithm, PolynomialTime solve →
      (∀ n G, IsCover G (solve n G)) → AlmostBipartiteBound solve → PEqualsNP)
    (solve : VertexCoverAlgorithm) (fast : PolynomialTime solve)
    (valid : ∀ n G, IsCover G (solve n G)) (bound : AlmostBipartiteBound solve) :
    UGC → PEqualsNP :=
  fun ugc => hardness ugc solve fast valid bound

end Abrazo
