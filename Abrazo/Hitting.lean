module

public import Abrazo.Varela
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Abrazo

/-- An indexing of the vertices by distinct positive integers `i_u ≤ n`, where `n` is the
number of vertices. -/
structure Indexing (V : Type) [Fintype V] where
  idx : V → ℕ
  inj : Function.Injective idx
  pos : ∀ v, 1 ≤ idx v
  le : ∀ v, idx v ≤ Fintype.card V

/-- The integer `(n + 1) * a + b` of the pair `(a, b)` of indices. -/
def pairElem (n a b : ℕ) : ℕ := (n + 1) * a + b

theorem pairElem_inj {n a b a' b' : ℕ} (hb : b < n + 1) (hb' : b' < n + 1)
    (h : pairElem n a b = pairElem n a' b') : a = a' ∧ b = b' := by
  have key : ∀ a a' b b' : ℕ, b < n + 1 → b' < n + 1 →
      (n + 1) * a + b = (n + 1) * a' + b' → a ≤ a' := by
    intro a a' b b' hb hb' h
    by_contra hlt
    have h1 : a' + 1 ≤ a := by omega
    have h2 : (n + 1) * (a' + 1) ≤ (n + 1) * a := Nat.mul_le_mul_left _ h1
    nlinarith
  simp only [pairElem] at h
  have e : a = a' := le_antisymm (key a a' b b' hb hb' h) (key a' a b' b hb' hb h.symm)
  subst e
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem lt_pairElem {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : n < pairElem n a b := by
  simp only [pairElem]
  nlinarith [Nat.mul_le_mul_left (n + 1) ha]

section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The integer `(n + 1) * i_u + i_v` of the ordered pair `(u, v)`. -/
def Indexing.pair (I : Indexing V) (u v : V) : ℕ :=
  pairElem (Fintype.card V) (I.idx u) (I.idx v)

theorem Indexing.pair_inj (I : Indexing V) {u v u' v' : V}
    (h : I.pair u v = I.pair u' v') : u = u' ∧ v = v' := by
  have := pairElem_inj (Nat.lt_succ_of_le (I.le v)) (Nat.lt_succ_of_le (I.le v')) h
  exact ⟨I.inj this.1, I.inj this.2⟩

theorem Indexing.idx_lt_pair (I : Indexing V) (w u v : V) : I.idx w < I.pair u v :=
  lt_of_le_of_lt (I.le w) (lt_pairElem (I.pos u) (I.pos v))

/-- An indexing exists for every finite vertex type. -/
noncomputable def Indexing.standard (V : Type) [Fintype V] : Indexing V where
  idx v := (Fintype.equivFin V v).val + 1
  inj a b h := (Fintype.equivFin V).injective (Fin.ext (Nat.add_right_cancel h))
  pos v := by omega
  le v := Nat.succ_le_of_lt (Fintype.equivFin V v).isLt

variable (G : SimpleGraph V) [DecidableRel G.Adj] (I : Indexing V)

/-- Total weight `∑ 1 / degree v` of the pair integers `(n + 1) * i_u + i_v`, `v` a neighbour of `u`. -/
def leafWeight (u : V) : ℚ :=
  ∑ v ∈ G.neighborFinset u, 1 / (G.degree v : ℚ)

/-- The vertices whose element `i_u` is chosen: `i_u` weighs `1` and the pair integers of `u`
weigh `leafWeight G u`; a tie keeps `i_u`. -/
def hittingSelected : Finset V :=
  Finset.univ.filter fun u => 1 ≤ leafWeight G u

theorem mem_hittingSelected (u : V) : u ∈ hittingSelected G ↔ 1 ≤ leafWeight G u := by
  simp [hittingSelected]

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

theorem idx_mem_hittingSet_iff_proof (u : V) :
    I.idx u ∈ hittingSet G I ↔ u ∈ hittingSelected G := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨w, hw, e⟩ := Finset.mem_image.mp h
      rw [I.inj e] at hw
      exact hw
    · obtain ⟨p, _, e⟩ := Finset.mem_image.mp h
      exact absurd e (I.idx_lt_pair u p.1 p.2).ne'
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, h, rfl⟩)

theorem pair_mem_hittingSet_iff (u v : V) (h : G.Adj u v) :
    I.pair u v ∈ hittingSet G I ↔ u ∉ hittingSelected G := by
  constructor
  · intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨w, _, e⟩ := Finset.mem_image.mp hm
      exact absurd e (I.idx_lt_pair w u v).ne
    · obtain ⟨p, hp, e⟩ := Finset.mem_image.mp hm
      have e1 : p.1 = u := (I.pair_inj e).1
      have h2 : p.1 ∉ hittingSelected G := (Finset.mem_filter.mp hp).2.2
      rwa [e1] at h2
  · intro hu
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hu⟩, rfl⟩)

theorem hittingSet_exact_proof : IsExactHitting G I (hittingSet G I) := by
  intro u v h
  unfold ExactlyOne
  rw [pair_mem_hittingSet_iff G I u v h, idx_mem_hittingSet_iff_proof G I u]
  by_cases hu : u ∈ hittingSelected G <;> simp [hu]

theorem starWeight_exact (H : Finset ℕ) (hH : IsExactHitting G I H) (u : V) :
    starWeight G I H u = if I.idx u ∈ H then 1 else leafWeight G u := by
  unfold starWeight leafWeight
  by_cases hu : I.idx u ∈ H
  · have hz : ∀ v ∈ G.neighborFinset u,
        (if I.pair u v ∈ H then 1 / (G.degree v : ℚ) else 0) = 0 := by
      intro v hv
      have hadj : G.Adj u v := by simpa using hv
      have hn : I.pair u v ∉ H := by
        rcases hH u v hadj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd hu h2
        · exact h1
      simp [hn]
    have hsum : ∑ v ∈ G.neighborFinset u,
        (if I.pair u v ∈ H then 1 / (G.degree v : ℚ) else 0) = 0 := Finset.sum_eq_zero hz
    rw [hsum]
    simp [hu]
  · have he : ∀ v ∈ G.neighborFinset u,
        (if I.pair u v ∈ H then 1 / (G.degree v : ℚ) else 0) = 1 / (G.degree v : ℚ) := by
      intro v hv
      have hadj : G.Adj u v := by simpa using hv
      have hp : I.pair u v ∈ H := by
        rcases hH u v hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd h2 hu
      simp [hp]
    rw [Finset.sum_congr rfl he]
    simp [hu]

theorem starWeight_hittingSet (u : V) :
    starWeight G I (hittingSet G I) u = min 1 (leafWeight G u) := by
  rw [starWeight_exact G I _ (hittingSet_exact_proof G I) u]
  by_cases h : 1 ≤ leafWeight G u
  · rw [if_pos ((idx_mem_hittingSet_iff_proof G I u).mpr ((mem_hittingSelected G u).mpr h))]
    exact (min_eq_left h).symm
  · rw [if_neg (fun hm => h ((mem_hittingSelected G u).mp
      ((idx_mem_hittingSet_iff_proof G I u).mp hm)))]
    exact (min_eq_right (le_of_lt (not_le.mp h))).symm

theorem hittingSet_optimal_proof (H : Finset ℕ) (hH : IsExactHitting G I H) :
    hitWeight G I (hittingSet G I) ≤ hitWeight G I H := by
  unfold hitWeight
  apply Finset.sum_le_sum
  intro u _
  rw [starWeight_hittingSet G I u, starWeight_exact G I H hH u]
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem leafWeight_regular_proof {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (u : V) :
    leafWeight G u = 1 := by
  unfold leafWeight
  have h1 : ∀ v ∈ G.neighborFinset u, 1 / (G.degree v : ℚ) = 1 / (d : ℚ) := by
    intro v _
    rw [hreg v]
  have hd' : (d : ℚ) ≠ 0 := by
    have : d ≠ 0 := by omega
    exact_mod_cast this
  rw [Finset.sum_congr rfl h1, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    hreg u, nsmul_eq_mul]
  field_simp

theorem hittingSelected_regular_proof {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) :
    hittingSelected G = Finset.univ := by
  ext u
  simp [mem_hittingSelected, leafWeight_regular_proof G hd hreg u]

theorem one_le_leafWeight_of_dominant_proof (u : V) (hu : 1 ≤ G.degree u)
    (h : ∀ v, G.Adj u v → G.degree v ≤ G.degree u) : 1 ≤ leafWeight G u := by
  unfold leafWeight
  have hu' : (G.degree u : ℚ) ≠ 0 := by
    have : G.degree u ≠ 0 := by omega
    exact_mod_cast this
  have h1 : ∀ v ∈ G.neighborFinset u, 1 / (G.degree u : ℚ) ≤ 1 / (G.degree v : ℚ) := by
    intro v hv
    have hadj : G.Adj u v := by simpa using hv
    have hpos : 0 < G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, by simpa using hadj.symm⟩
    exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast h v hadj)
  have h2 : ∑ v ∈ G.neighborFinset u, 1 / (G.degree u : ℚ) = 1 := by
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp
  calc (1 : ℚ) = ∑ v ∈ G.neighborFinset u, 1 / (G.degree u : ℚ) := h2.symm
    _ ≤ ∑ v ∈ G.neighborFinset u, 1 / (G.degree v : ℚ) := Finset.sum_le_sum h1

theorem leafWeight_lt_one_of_smaller_proof (u : V) (hu : 1 ≤ G.degree u)
    (h : ∀ v, G.Adj u v → G.degree u < G.degree v) : leafWeight G u < 1 := by
  unfold leafWeight
  have hpos : 0 < G.degree u := by omega
  have hu' : (G.degree u : ℚ) ≠ 0 := by
    have : G.degree u ≠ 0 := by omega
    exact_mod_cast this
  have hne : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
    exact hpos
  have h1 : ∀ v ∈ G.neighborFinset u, 1 / (G.degree v : ℚ) < 1 / (G.degree u : ℚ) := by
    intro v hv
    have hadj : G.Adj u v := by simpa using hv
    exact one_div_lt_one_div_of_lt (by exact_mod_cast hpos) (by exact_mod_cast h v hadj)
  calc ∑ v ∈ G.neighborFinset u, 1 / (G.degree v : ℚ)
      < ∑ v ∈ G.neighborFinset u, 1 / (G.degree u : ℚ) := Finset.sum_lt_sum_of_nonempty hne h1
    _ = 1 := by
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      field_simp

theorem hittingSelected_completeBipartite_proof (A B : Finset V) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ)
    (hadj : ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (ha : 1 ≤ A.card) (hab : A.card < B.card) :
    hittingSelected G = A := by
  have hdegA : ∀ u ∈ A, G.degree u = B.card := by
    intro u hu
    have hnB : u ∉ B := Finset.disjoint_left.mp hdisj hu
    have hN : G.neighborFinset u = B := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, hadj, hu, hnB]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN]
  have hdegB : ∀ u ∈ B, G.degree u = A.card := by
    intro u hu
    have hnA : u ∉ A := fun h => Finset.disjoint_left.mp hdisj h hu
    have hN : G.neighborFinset u = A := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, hadj, hu, hnA]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN]
  ext u
  rw [mem_hittingSelected]
  by_cases hu : u ∈ A
  · have hnB : u ∉ B := Finset.disjoint_left.mp hdisj hu
    simp only [hu, iff_true]
    apply one_le_leafWeight_of_dominant_proof G u (by rw [hdegA u hu]; omega)
    intro v hv
    rcases (hadj u v).mp hv with ⟨_, hvB⟩ | ⟨huB, _⟩
    · rw [hdegB v hvB, hdegA u hu]
      exact hab.le
    · exact absurd huB hnB
  · have huB : u ∈ B := by
      have hmem : u ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ u
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd h hu
      · exact h
    simp only [hu, iff_false, not_le]
    apply leafWeight_lt_one_of_smaller_proof G u (by rw [hdegB u huB]; exact ha)
    intro v hv
    rcases (hadj u v).mp hv with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact absurd huA hu
    · rw [hdegB u huB, hdegA v hvA]
      exact hab

end

end Abrazo
