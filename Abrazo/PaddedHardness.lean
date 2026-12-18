module

public import Abrazo.TriangleFreeCases
public import Abrazo.Algorithm
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace Abrazo

variable {V E : Type}

def subdivisionAdj (a b : E → V) : V ⊕ (E ⊕ E) → V ⊕ (E ⊕ E) → Prop
  | .inl u, .inr (.inl e) | .inr (.inl e), .inl u => u = a e
  | .inl u, .inr (.inr e) | .inr (.inr e), .inl u => u = b e
  | .inr (.inl e), .inr (.inr f) | .inr (.inr f), .inr (.inl e) => e = f
  | _, _ => False

/-- Replace each indexed edge by a path with two private internal vertices. -/
def doubleSubdivision (a b : E → V) : SimpleGraph (V ⊕ (E ⊕ E)) where
  Adj := subdivisionAdj a b
  symm := ⟨by rintro (u | (u | u)) (v | (v | v)) <;> exact id⟩
  loopless := ⟨by rintro (u | (u | u)) <;> exact id⟩

instance [DecidableEq V] [DecidableEq E] (a b : E → V) :
    DecidableRel (doubleSubdivision a b).Adj := by
  rintro (u | (u | u)) (v | (v | v)) <;>
    simp only [doubleSubdivision, subdivisionAdj] <;> infer_instance

theorem doubleSubdivision_triangleFree (a b : E → V) (distinct : ∀ e, a e ≠ b e) :
    NoTriangle (doubleSubdivision a b) := by
  rintro (u | (u | u)) (v | (v | v)) (w | (w | w)) <;>
    simp only [doubleSubdivision, subdivisionAdj] <;> grind

section Subdivision

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem doubleSubdivision_cover_iff (G : SimpleGraph V) (a b : E → V)
    (edges : ∀ e, G.Adj (a e) (b e))
    (indexed : ∀ u v, G.Adj u v → ∃ e, (u = a e ∧ v = b e) ∨ (v = a e ∧ u = b e))
    (k : ℕ) :
    (∃ D, IsCover G D ∧ D.card ≤ k) ↔
      ∃ C, IsCover (doubleSubdivision a b) C ∧ C.card ≤ k + Fintype.card E := by
  classical
  constructor
  · rintro ⟨D, cover, size⟩
    let L := Finset.univ.filter (fun e => b e ∈ D)
    let R := Finset.univ.filter (fun e => b e ∉ D)
    refine ⟨D.disjSum (L.disjSum R), ?_, ?_⟩
    · have left (e : E) : a e ∈ D ∨ e ∈ L := by
        simpa [L] using cover (a e) (b e) (edges e)
      have right (e : E) : b e ∈ D ∨ e ∈ R := by simp [R, em]
      have middle (e : E) : e ∈ L ∨ e ∈ R := by simp [L, R, em]
      rintro (u | (u | u)) (v | (v | v)) <;>
        simp only [doubleSubdivision, subdivisionAdj, Finset.inl_mem_disjSum,
          Finset.inr_mem_disjSum, false_implies]
      · rintro rfl
        exact left v
      · rintro rfl
        exact right v
      · rintro rfl
        exact (left u).symm
      · rintro rfl
        exact middle u
      · rintro rfl
        exact (right u).symm
      · rintro rfl
        exact (middle v).symm
    · have count : L.card + R.card = Fintype.card E := by
        simpa [L, R] using
          (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E))
            (fun e => b e ∈ D))
      rw [Finset.card_disjSum, Finset.card_disjSum, count]
      omega
  · rintro ⟨C, cover, size⟩
    let S := C.toLeft
    let L := C.toRight.toLeft
    let R := C.toRight.toRight
    let U := Finset.univ.filter (fun e => a e ∉ S ∧ b e ∉ S)
    have left (e : E) : a e ∈ S ∨ e ∈ L := by
      simpa [S, L] using cover (.inl (a e)) (.inr (.inl e)) rfl
    have right (e : E) : b e ∈ S ∨ e ∈ R := by
      simpa [S, R] using cover (.inl (b e)) (.inr (.inr e)) rfl
    have middle (e : E) : e ∈ L ∨ e ∈ R := by
      simpa [L, R] using cover (.inr (.inl e)) (.inr (.inr e)) rfl
    have allEdges : L ∪ R = Finset.univ := by
      ext e
      simp [middle]
    have uncovered : U ⊆ L ∩ R := by
      intro e h
      have h' : a e ∉ S ∧ b e ∉ S := by simpa [U] using h
      exact Finset.mem_inter.mpr ⟨(left e).resolve_left h'.1, (right e).resolve_left h'.2⟩
    let D := S ∪ U.image a
    have repaired (e : E) : a e ∈ D ∨ b e ∈ D := by
      by_cases ha : a e ∈ S
      · exact Or.inl (Finset.mem_union_left _ ha)
      by_cases hb : b e ∈ S
      · exact Or.inr (Finset.mem_union_left _ hb)
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem a (by simp [U, ha, hb])))
    refine ⟨D, ?_, ?_⟩
    · intro u v huv
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := indexed u v huv
      · exact repaired e
      · exact (repaired e).symm
    · have hd : D.card ≤ S.card + U.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      have hu := Finset.card_le_card uncovered
      have hsum := Finset.card_union_add_card_inter L R
      rw [allEdges, Finset.card_univ] at hsum
      have hC : S.card + (L.card + R.card) = C.card := by
        simp only [S, L, R, Finset.card_toLeft_add_card_toRight]
      omega

end Subdivision

/-- Add k disjoint copies of K₂; the Boolean coordinate chooses the endpoint. -/
def edgePadding (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ (Fin k × Bool)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => u.1 = v.1 ∧ u.2 ≠ v.2
    | _, _ => False
  symm := ⟨by
    rintro (u | u) (v | v)
    · exact G.adj_symm
    · exact id
    · exact id
    · exact fun h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨by
    rintro (u | u)
    · exact G.irrefl
    · exact fun h => h.2 rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (edgePadding G k).Adj := by
  rintro (u | u) (v | v)
  · exact inferInstanceAs (Decidable (G.Adj u v))
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

theorem edgePadding_triangleFree (G : SimpleGraph V) (k : ℕ) (free : NoTriangle G) :
    NoTriangle (edgePadding G k) := by
  rintro (u | ⟨u, p⟩) (v | ⟨v, q⟩) (w | ⟨w, r⟩)
  · exact free u v w
  · exact fun _ h => h.elim
  · exact fun h => h.elim
  · exact fun h => h.elim
  · exact fun h => h.elim
  · exact fun h => h.elim
  · exact fun _ h => h.elim
  · cases p <;> cases q <;> cases r <;> simp [edgePadding]

variable [DecidableEq V]

private def padCover (D : Finset V) (k : ℕ) : Finset (V ⊕ (Fin k × Bool)) :=
  D.disjSum (Finset.univ.map ⟨fun i => (i, false), fun _ _ h => congrArg Prod.fst h⟩)

omit [DecidableEq V] in
private theorem padCover_card (D : Finset V) (k : ℕ) : (padCover D k).card = D.card + k := by
  simp [padCover]

omit [DecidableEq V] in
private theorem padCover_valid (G : SimpleGraph V) (k : ℕ) (D : Finset V)
    (cover : IsCover G D) : IsCover (edgePadding G k) (padCover D k) := by
  rintro (u | ⟨u, p⟩) (v | ⟨v, q⟩)
  · simpa [edgePadding, padCover] using cover u v
  · exact fun h => h.elim
  · exact fun h => h.elim
  · have chosen (i : Fin k) : Sum.inr (i, false) ∈ padCover D k := by
      simp [padCover, Finset.mem_map]
      exact ⟨i, rfl⟩
    intro h
    cases p
    · exact Or.inl (chosen u)
    · cases q
      · exact Or.inr (chosen v)
      · exact (h.2 rfl).elim

omit [DecidableEq V] in
private theorem unpadCover (G : SimpleGraph V) (k : ℕ) (C : Finset (V ⊕ (Fin k × Bool)))
    (cover : IsCover (edgePadding G k) C) :
    IsCover G C.toLeft ∧ C.toLeft.card + k ≤ C.card := by
  classical
  constructor
  · intro u v h
    simpa using cover (.inl u) (.inl v) h
  · let select (i : Fin k) := (i, if (i, false) ∈ C.toRight then false else true)
    have count : k ≤ C.toRight.card := by
      have inject : (Finset.univ : Finset (Fin k)).card ≤ C.toRight.card := by
        apply Finset.card_le_card_of_injOn select
        · intro i _
          have h : (i, false) ∈ C.toRight ∨ (i, true) ∈ C.toRight := by
            simpa using cover (.inr (i, false)) (.inr (i, true))
              ⟨rfl, by change false ≠ true; decide⟩
          change select i ∈ C.toRight
          by_cases hf : (i, false) ∈ C.toRight
          · simpa only [select, ite_eq_left hf] using hf
          · simpa only [select, ite_eq_right hf] using h.resolve_left hf
        · intro i _ j _ h
          exact congrArg Prod.fst h
      simpa using inject
    have total := Finset.card_toLeft_add_card_toRight (u := C)
    omega

theorem edgePadding_cover_iff (G : SimpleGraph V) (k t : ℕ) :
    (∃ D, IsCover G D ∧ D.card ≤ t) ↔
      ∃ C, IsCover (edgePadding G k) C ∧ C.card ≤ t + k := by
  classical
  constructor
  · rintro ⟨D, cover, size⟩
    exact ⟨padCover D k, padCover_valid G k D cover, by rw [padCover_card]; omega⟩
  · rintro ⟨C, cover, size⟩
    obtain ⟨projected, bound⟩ := unpadCover G k C cover
    exact ⟨C.toLeft, projected, by omega⟩

private def paddingClass {k : ℕ} : V ⊕ (Fin k × Bool) → Option (Fin k)
  | .inl _ => none
  | .inr u => some u.1

omit [DecidableEq V] in
private theorem paddingClass_respects (G : SimpleGraph V) (k : ℕ) (u v : V ⊕ (Fin k × Bool))
    (h : (edgePadding G k).Adj u v) : paddingClass u = paddingClass v := by
  rcases u with u | u <;> rcases v with v | v
  · rfl
  · exact h.elim
  · exact h.elim
  · exact congrArg some h.1

theorem referenceVarela_edgePadding_fiveFourths [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (cover : IsCover G D)
    (vertices : List (V ⊕ (Fin (3 * Fintype.card V) × Bool)))
    (complete : ∀ v, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    4 * (referenceVarela (edgePadding G (3 * Fintype.card V)) vertices swapBudget foldBudget).card ≤
      5 * (D.card + 3 * Fintype.card V) := by
  classical
  let k := 3 * Fintype.card V
  have classes : k ≤ edgeClassCount (edgePadding G k) paddingClass := by
    have inject : (Finset.univ : Finset (Fin k)).card ≤
        edgeClassCount (edgePadding G k) paddingClass := by
      unfold edgeClassCount
      apply Finset.card_le_card_of_injOn some
      · intro i _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨.inr (i, false), .inr (i, true),
          ⟨⟨rfl, by change false ≠ true; decide⟩, rfl, rfl⟩⟩
      · intro i _ j _ h
        exact Option.some.inj h
    simpa using inject
  have bound := referenceVarela_class_bound (edgePadding G k) vertices complete swapBudget
    foldBudget (padCover D k) (padCover_valid G k D cover) paddingClass
    (paddingClass_respects G k)
  rw [padCover_card] at bound
  have size : D.card ≤ Fintype.card V := by
    simpa using Finset.card_le_card (Finset.subset_univ D)
  change 4 * (referenceVarela (edgePadding G k) vertices swapBudget foldBudget).card ≤
    5 * (D.card + k)
  dsimp only [k] at *
  omega

section Reduction

variable [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Orient each edge once by the input vertex order. -/
def OrderedEdges := {e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2}

instance : Fintype (OrderedEdges G) :=
  inferInstanceAs (Fintype {e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2})

instance : DecidableEq (OrderedEdges G) :=
  inferInstanceAs (DecidableEq {e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2})

def SubdivisionVertices := V ⊕ (OrderedEdges G ⊕ OrderedEdges G)

instance : Fintype (SubdivisionVertices G) :=
  inferInstanceAs (Fintype (V ⊕ (OrderedEdges G ⊕ OrderedEdges G)))

instance : DecidableEq (SubdivisionVertices G) :=
  inferInstanceAs (DecidableEq (V ⊕ (OrderedEdges G ⊕ OrderedEdges G)))

def indexedSubdivision : SimpleGraph (SubdivisionVertices G) :=
  doubleSubdivision (fun e : OrderedEdges G => e.val.1) (fun e => e.val.2)

instance : DecidableRel (indexedSubdivision G).Adj :=
  inferInstanceAs (DecidableRel (doubleSubdivision (fun e : OrderedEdges G => e.val.1)
    (fun e => e.val.2)).Adj)

def paddingSize := 3 * Fintype.card (SubdivisionVertices G)

def hardPaddedFamily : SimpleGraph (SubdivisionVertices G ⊕ (Fin (paddingSize G) × Bool)) :=
  edgePadding (indexedSubdivision G) (paddingSize G)

omit [DecidableEq V] in
theorem hardPaddedFamily_triangleFree : NoTriangle (hardPaddedFamily G) :=
  edgePadding_triangleFree _ _ (doubleSubdivision_triangleFree _ _ fun e => e.property.2.ne)

theorem hardPaddedFamily_cover_iff (k : ℕ) :
    (∃ D, IsCover G D ∧ D.card ≤ k) ↔
      ∃ C, IsCover (hardPaddedFamily G) C ∧
        C.card ≤ k + Fintype.card (OrderedEdges G) + paddingSize G := by
  have endpoints : ∀ u v, G.Adj u v →
      ∃ e : OrderedEdges G, (u = e.val.1 ∧ v = e.val.2) ∨ (v = e.val.1 ∧ u = e.val.2) := by
    intro u v edge
    rcases lt_or_gt_of_ne edge.ne with h | h
    · exact ⟨⟨(u, v), h, edge⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(v, u), h, edge.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  exact (doubleSubdivision_cover_iff G _ _ (fun e => e.property.2) endpoints k).trans
    (edgePadding_cover_iff (indexedSubdivision G) (paddingSize G) _)

instance : DecidableRel (hardPaddedFamily G).Adj :=
  inferInstanceAs (DecidableRel (edgePadding (indexedSubdivision G) (paddingSize G)).Adj)

omit [DecidableEq V] in
theorem hardPaddedFamily_vertex_count :
    Fintype.card (SubdivisionVertices G ⊕ (Fin (paddingSize G) × Bool)) =
      7 * (Fintype.card V + 2 * Fintype.card (OrderedEdges G)) := by
  have subdivisionSize : Fintype.card (SubdivisionVertices G) =
      Fintype.card V + 2 * Fintype.card (OrderedEdges G) := by
    change Fintype.card (V ⊕ (OrderedEdges G ⊕ OrderedEdges G)) = _
    simp only [Fintype.card_sum]
    omega
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    paddingSize, subdivisionSize]
  omega

theorem hardPaddedFamily_fiveFourths
    (D : Finset (SubdivisionVertices G ⊕ (Fin (paddingSize G) × Bool)))
    (opt : IsMinimumCover (hardPaddedFamily G) D) (vertices : List _)
    (complete : ∀ v, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    4 * (referenceVarela (hardPaddedFamily G) vertices swapBudget foldBudget).card ≤ 5 * D.card := by
  classical
  obtain ⟨cover, size⟩ := unpadCover (indexedSubdivision G) (paddingSize G) D opt.1
  exact (referenceVarela_edgePadding_fiveFourths (indexedSubdivision G) D.toLeft cover
    vertices complete swapBudget foldBudget).trans (Nat.mul_le_mul_left 5 size)

end Reduction

end Abrazo
