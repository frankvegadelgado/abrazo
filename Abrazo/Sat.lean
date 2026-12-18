module

public import Abrazo.Varela

@[expose] public section

namespace Abrazo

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

theorem clauseGraph_adj_iff {n m : ℕ} (φ : Formula n m) (u v : Fin m × Fin 3) :
    (clauseGraph φ).Adj u v ↔ u ≠ v ∧ (conflictRel φ u v ∨ conflictRel φ v u) :=
  SimpleGraph.fromRel_adj _ _ _

theorem clauseGraph_adj_clause {n m : ℕ} (φ : Formula n m) {u v : Fin m × Fin 3}
    (hne : u ≠ v) (h : u.1 = v.1) : (clauseGraph φ).Adj u v :=
  (clauseGraph_adj_iff φ u v).2 ⟨hne, Or.inl (Or.inl h)⟩

theorem clauseGraph_adj_opposite {n m : ℕ} (φ : Formula n m) {u v : Fin m × Fin 3}
    (hne : u ≠ v) (hvar : (φ u.1 u.2).1 = (φ v.1 v.2).1)
    (hsign : (φ u.1 u.2).2 ≠ (φ v.1 v.2).2) : (clauseGraph φ).Adj u v :=
  (clauseGraph_adj_iff φ u v).2 ⟨hne, Or.inl (Or.inr ⟨hvar, hsign⟩)⟩

/-- The reduction from 3-SAT to vertex cover: the formula is satisfiable if and only if the graph
has a vertex cover with at most `2m` vertices. -/
theorem satisfiable_iff_cover_proof {n m : ℕ} (φ : Formula n m) :
    Satisfiable φ ↔
      ∃ C : Finset (Fin m × Fin 3), IsCover (clauseGraph φ) C ∧ C.card ≤ 2 * m := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    choose pick hpick using hσ
    have aux : ∀ a b : Fin m × Fin 3, a ≠ b → a.2 = pick a.1 → b.2 = pick b.1 →
        conflictRel φ a b → False := by
      intro a b hab ha hb hr
      have ka : σ (φ a.1 a.2).1 = (φ a.1 a.2).2 := by rw [ha]; exact hpick a.1
      have kb : σ (φ b.1 b.2).1 = (φ b.1 b.2).2 := by rw [hb]; exact hpick b.1
      rcases hr with h | ⟨h1, h2⟩
      · exact hab (Prod.ext h (by rw [ha, hb, h]))
      · exact h2 (ka.symm.trans ((congrArg σ h1).trans kb))
    have hinj : Function.Injective (fun c : Fin m => (c, pick c)) :=
      fun a b h => congrArg Prod.fst h
    have himg : (Finset.univ.filter (fun u : Fin m × Fin 3 => u.2 ≠ pick u.1)) =
        (Finset.univ.image (fun c : Fin m => (c, pick c)))ᶜ := by
      ext ⟨c, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro h ⟨a, rfl, hp⟩
        exact h hp.symm
      · intro h hp
        exact h ⟨c, rfl, hp.symm⟩
    refine ⟨Finset.univ.filter (fun u : Fin m × Fin 3 => u.2 ≠ pick u.1), ?_, ?_⟩
    · intro u v huv
      by_contra hcon
      simp only [not_or, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hcon
      obtain ⟨hu, hv⟩ := hcon
      obtain ⟨hne, hr⟩ := (clauseGraph_adj_iff φ u v).1 huv
      rcases hr with h | h
      · exact aux u v hne hu hv h
      · exact aux v u hne.symm hv hu h
    · rw [himg, Finset.card_compl, Finset.card_image_of_injective _ hinj]
      simp only [Fintype.card_prod, Fintype.card_fin, Finset.card_univ]
      omega
  · rintro ⟨C, hcov, hcard⟩
    have hedge : ∀ c : Fin m, ∀ i j : Fin 3, i ≠ j → (c, i) ∈ C ∨ (c, j) ∈ C := by
      intro c i j hij
      exact hcov (c, i) (c, j)
        (clauseGraph_adj_clause φ (u := (c, i)) (v := (c, j))
          (fun h => hij (congrArg Prod.snd h)) rfl)
    have hpair : ∀ c : Fin m, 2 ≤ (C.filter (fun u => u.1 = c)).card := by
      intro c
      have two : ∀ i j : Fin 3, i ≠ j → (c, i) ∈ C → (c, j) ∈ C →
          2 ≤ (C.filter (fun u => u.1 = c)).card := by
        intro i j hij hi hj
        have hsub : ({(c, i), (c, j)} : Finset (Fin m × Fin 3)) ⊆ C.filter (fun u => u.1 = c) := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_filter.mpr ⟨hi, rfl⟩
          · rw [Finset.mem_singleton.mp hu']
            exact Finset.mem_filter.mpr ⟨hj, rfl⟩
        have h := Finset.card_le_card hsub
        rwa [Finset.card_pair (fun h => hij (congrArg Prod.snd h))] at h
      by_cases h0 : (c, 0) ∈ C
      · by_cases h1 : (c, 1) ∈ C
        · exact two 0 1 (by decide) h0 h1
        · by_cases h2 : (c, 2) ∈ C
          · exact two 0 2 (by decide) h0 h2
          · exact absurd ((hedge c 1 2 (by decide)).resolve_left h1) h2
      · have h1 : (c, 1) ∈ C := (hedge c 0 1 (by decide)).resolve_left h0
        have h2 : (c, 2) ∈ C := (hedge c 0 2 (by decide)).resolve_left h0
        exact two 1 2 (by decide) h1 h2
    have hsum : C.card = ∑ c : Fin m, (C.filter (fun u => u.1 = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := C) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
    have hs : ∑ _c : Fin m, (2 : ℕ) = 2 * m := by
      simp [mul_comm]
    have heq : ∀ c : Fin m, (C.filter (fun u => u.1 = c)).card = 2 := by
      by_contra hne
      push_neg at hne
      obtain ⟨c, hc⟩ := hne
      have hlt : ∑ _c : Fin m, (2 : ℕ) < ∑ c : Fin m, (C.filter (fun u => u.1 = c)).card :=
        Finset.sum_lt_sum (fun c _ => hpair c)
          ⟨c, Finset.mem_univ c, lt_of_le_of_ne (hpair c) (Ne.symm hc)⟩
      omega
    have hex : ∀ c : Fin m, ∃ i, (c, i) ∉ C := by
      intro c
      by_contra hall
      push_neg at hall
      have hsub : (Finset.univ : Finset (Fin 3)).image (fun i => (c, i)) ⊆
          C.filter (fun u => u.1 = c) := by
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨hall i, rfl⟩
      have h := Finset.card_le_card hsub
      have hinj : Function.Injective (fun i : Fin 3 => (c, i)) :=
        fun a b h => congrArg Prod.snd h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fin, heq c] at h
      omega
    choose i0 hi0 using hex
    refine ⟨fun v => decide (∃ c, φ c (i0 c) = (v, true)), fun c => ⟨i0 c, ?_⟩⟩
    show decide (∃ c', φ c' (i0 c') = ((φ c (i0 c)).1, true)) = (φ c (i0 c)).2
    cases hb : (φ c (i0 c)).2
    · apply decide_eq_false
      rintro ⟨c', hc'⟩
      have hne : (c, i0 c) ≠ (c', i0 c') := by
        intro h
        have e : φ c (i0 c) = φ c' (i0 c') :=
          congrArg (fun w : Fin m × Fin 3 => φ w.1 w.2) h
        rw [hc'] at e
        have h2 := congrArg Prod.snd e
        rw [hb] at h2
        simp at h2
      have hadj : (clauseGraph φ).Adj (c, i0 c) (c', i0 c') := by
        refine clauseGraph_adj_opposite φ hne ?_ ?_
        · exact (congrArg Prod.fst hc').symm
        · intro h
          have h3 : (φ c' (i0 c')).2 = true := congrArg Prod.snd hc'
          have h4 : (φ c (i0 c)).2 = (φ c' (i0 c')).2 := h
          rw [hb, h3] at h4
          exact absurd h4 (by decide)
      rcases hcov (c, i0 c) (c', i0 c') hadj with h | h
      · exact hi0 c h
      · exact hi0 c' h
    · apply decide_eq_true
      exact ⟨c, Prod.ext rfl hb⟩

end Abrazo
