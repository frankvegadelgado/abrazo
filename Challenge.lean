module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

namespace Abrazo

def IsCover {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

def IsMinimalCover {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  IsCover G C ∧ ∀ v ∈ C, ∃ w, G.Adj v w ∧ w ∉ C

def pruneStep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (v : V) : Finset V :=
  if ∀ w, G.Adj v w → w ∈ C then C.erase v else C

def prune {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (C : Finset V) : Finset V :=
  l.foldl (pruneStep G) C

def varelaCover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (C0 : Finset V) : Finset V :=
  prune G l C0

theorem cover_compl_independent {V : Type} (G : SimpleGraph V) (C : Finset V)
    (hC : IsCover G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) : ¬ G.Adj u v := by
  sorry

theorem prune_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) : prune G l C ⊆ C := by
  sorry

theorem prune_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C : Finset V) (hC : IsCover G C) :
    IsCover G (prune G l C) := by
  sorry

theorem minimal_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C D : Finset V) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC : IsMinimalCover G C) (hD : IsCover G D) :
    C.card ≤ Δ * D.card := by
  sorry

theorem varela_cover_ratio {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List V) (C0 D : Finset V) (Δ : ℕ)
    (hl : ∀ v ∈ C0, v ∈ l) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hC0 : IsCover G C0) (hD : IsCover G D) :
    IsCover G (varelaCover G l C0) ∧ (varelaCover G l C0) ⊆ C0 := by
  sorry

/-- An indexing of the vertices by distinct positive integers `i_u ≤ n`, where `n` is the
number of vertices. -/
structure Indexing (V : Type) [Fintype V] where
  idx : V → ℕ
  inj : Function.Injective idx
  pos : ∀ v, 1 ≤ idx v
  le : ∀ v, idx v ≤ Fintype.card V

/-- The integer `(n + 1) * a + b` of the pair `(a, b)` of indices. -/
def pairElem (n a b : ℕ) : ℕ := (n + 1) * a + b

section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The integer `(n + 1) * i_u + i_v` of the ordered pair `(u, v)`. -/
def Indexing.pair (I : Indexing V) (u v : V) : ℕ :=
  pairElem (Fintype.card V) (I.idx u) (I.idx v)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (I : Indexing V)

/-- Total weight `∑ 1 / degree v` of the pair integers `(n + 1) * i_u + i_v`, `v` a neighbour of `u`. -/
def leafWeight (u : V) : ℚ :=
  ∑ v ∈ G.neighborFinset u, 1 / (G.degree v : ℚ)

/-- The vertices whose element `i_u` is chosen: `i_u` weighs `1` and the pair integers of `u`
weigh `leafWeight G u`; a tie keeps `i_u`. -/
def hittingSelected : Finset V :=
  Finset.univ.filter fun u => 1 ≤ leafWeight G u

/-- `H` meets `{a, b}` in exactly one element. -/
def ExactlyOne (H : Finset ℕ) (a b : ℕ) : Prop :=
  (a ∈ H ∧ b ∉ H) ∨ (a ∉ H ∧ b ∈ H)

/-- `H` meets every set `{(n + 1) * i_u + i_v, i_u}` with `(u, v)` an ordered edge in exactly one
element. -/
def IsExactHitting (H : Finset ℕ) : Prop :=
  ∀ u v, G.Adj u v → ExactlyOne H (I.pair u v) (I.idx u)

/-- The weight of `H` that falls on the set of elements of `u`: `1` for `i_u` and `1 / degree v` for
each pair integer `(n + 1) * i_u + i_v`. -/
def starWeight (H : Finset ℕ) (u : V) : ℚ :=
  (if I.idx u ∈ H then 1 else 0) +
    ∑ v ∈ G.neighborFinset u, if I.pair u v ∈ H then 1 / (G.degree v : ℚ) else 0

/-- The weight of `H`. -/
def hitWeight (H : Finset ℕ) : ℚ :=
  ∑ u, starWeight G I H u

/-- The exact hitting set built from the selected vertices: `i_u` for `u` selected, and the pair
integers of the vertices that are not selected. -/
def hittingSet : Finset ℕ :=
  (hittingSelected G).image I.idx ∪
    ((Finset.univ : Finset (V × V)).filter
      fun p => G.Adj p.1 p.2 ∧ p.1 ∉ hittingSelected G).image fun p => I.pair p.1 p.2

end

theorem idx_mem_hittingSet_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Indexing V) (u : V) :
    I.idx u ∈ hittingSet G I ↔ u ∈ hittingSelected G := by
  sorry

theorem hittingSet_exact {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Indexing V) : IsExactHitting G I (hittingSet G I) := by
  sorry

theorem hittingSet_optimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Indexing V) (H : Finset ℕ) (hH : IsExactHitting G I H) :
    hitWeight G I (hittingSet G I) ≤ hitWeight G I H := by
  sorry

theorem leafWeight_regular {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (u : V) :
    leafWeight G u = 1 := by
  sorry

theorem hittingSelected_regular {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) :
    hittingSelected G = Finset.univ := by
  sorry

theorem hittingSelected_completeBipartite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ)
    (hadj : ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (ha : 1 ≤ A.card) (hab : A.card < B.card) :
    hittingSelected G = A := by
  sorry

end Abrazo
