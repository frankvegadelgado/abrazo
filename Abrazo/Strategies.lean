module

public import Abrazo.Varela

@[expose] public section

namespace Abrazo

section

variable {V : Type} [Fintype V] [DecidableEq V]

instance coverDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Decidable (IsCover G C) :=
  inferInstanceAs (Decidable (∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C))

/-- Keep a proposed cover when it passes the same validity and size checks as an improver. -/
def acceptCover (G : SimpleGraph V) [DecidableRel G.Adj] (current candidate : Finset V) :
    Finset V :=
  if IsCover G candidate ∧ candidate.card ≤ current.card then candidate else current

theorem acceptCover_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (current candidate : Finset V) (h : IsCover G current) :
    IsCover G (acceptCover G current candidate) ∧
      (acceptCover G current candidate).card ≤ current.card := by
  unfold acceptCover
  split_ifs with accepted
  · exact accepted
  · exact ⟨h, le_rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem foldl_cover_spec {A : Type} (G : SimpleGraph V)
    (step : Finset V → A → Finset V)
    (hs : ∀ C a, IsCover G C → IsCover G (step C a) ∧ (step C a).card ≤ C.card)
    (work : List A) (C : Finset V) (hC : IsCover G C) :
    IsCover G (work.foldl step C) ∧ (work.foldl step C).card ≤ C.card := by
  induction work generalizing C with
  | nil => exact ⟨hC, le_rfl⟩
  | cons a rest ih =>
    have first := hs C a hC
    have later := ih (step C a) first.1
    exact ⟨later.1, later.2.trans first.2⟩

/-- Edges with both endpoints outside the vertices already selected. -/
def residualGraph (G : SimpleGraph V) (selected : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ selected ∧ v ∉ selected
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance residualGraphDecidable (G : SimpleGraph V) [DecidableRel G.Adj]
    (selected : Finset V) : DecidableRel (residualGraph G selected).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∉ selected ∧ v ∉ selected))

omit [Fintype V] in
theorem residual_cover_union (G : SimpleGraph V) (selected added : Finset V)
    (h : IsCover (residualGraph G selected) added) : IsCover G (selected ∪ added) := by
  intro u v edge
  by_cases hu : u ∈ selected
  · exact Or.inl (Finset.mem_union_left _ hu)
  by_cases hv : v ∈ selected
  · exact Or.inr (Finset.mem_union_left _ hv)
  rcases h u v ⟨edge, hu, hv⟩ with h | h
  · exact Or.inl (Finset.mem_union_right _ h)
  · exact Or.inr (Finset.mem_union_right _ h)

/-- The current bipartite layer contains exactly the edges crossing the two colours. -/
def crossingGraph (G : SimpleGraph V) (colour : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ colour u ≠ colour v
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The next peeling round receives exactly the edges discarded by this cut. -/
def sameColourGraph (G : SimpleGraph V) (colour : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ colour u = colour v
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem crossing_partition (G : SimpleGraph V) (colour : V → Bool) (u v : V) :
    G.Adj u v ↔ (crossingGraph G colour).Adj u v ∨ (sameColourGraph G colour).Adj u v := by
  constructor
  · intro h
    by_cases hEq : colour u = colour v
    · exact Or.inr ⟨h, hEq⟩
    · exact Or.inl ⟨h, hEq⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- Replay successive colourings, storing each cut and peeling its edges. -/
def splitLayers (G : SimpleGraph V) : List (V → Bool) → List (SimpleGraph V)
  | [] => []
  | colour :: rest => crossingGraph G colour :: splitLayers (sameColourGraph G colour) rest

def unsplitEdges (G : SimpleGraph V) : List (V → Bool) → SimpleGraph V
  | [] => G
  | colour :: rest => unsplitEdges (sameColourGraph G colour) rest

omit [Fintype V] [DecidableEq V] in
theorem splitLayers_complete (G : SimpleGraph V) (colours : List (V → Bool)) {u v : V}
    (h : G.Adj u v) (done : ¬ (unsplitEdges G colours).Adj u v) :
    ∃ L ∈ splitLayers G colours, L.Adj u v := by
  induction colours generalizing G with
  | nil => exact False.elim (done h)
  | cons colour rest ih =>
    rcases (crossing_partition G colour u v).1 h with cross | keep
    · exact ⟨crossingGraph G colour, List.mem_cons_self, cross⟩
    · obtain ⟨L, hL, edge⟩ := ih _ keep done
      exact ⟨L, List.mem_cons_of_mem _ hL, edge⟩

/-- Apply one colour choice on a supplied traversal order. An entry contains a vertex
and its BFS parent, if one exists. Ties use the opposite of the parent's colour. -/
def majorityColour (G : SimpleGraph V) [DecidableRel G.Adj]
    (traversal : List (V × Option V)) : V → Bool :=
  let coloured := traversal.foldl (fun assigned (v, parent) =>
    let count := fun c => (assigned.filter fun (u, colour) => colour == c && decide (G.Adj v u)).length
    let colour := if count false > count true then true else if count true > count false then false
      else (parent.bind fun u => assigned.lookup u).elim false (! ·)
    (v, colour) :: assigned) ([] : List (V × Bool))
  fun v => (coloured.lookup v).getD false

/-- A c9 order accumulates only covers of the current residual layer. -/
def solveLayerOrder (solve : SimpleGraph V → Finset V) :
    List (SimpleGraph V) → Finset V → Finset V
  | [], selected => selected
  | L :: ls, selected => solveLayerOrder solve ls (selected ∪ solve (residualGraph L selected))

omit [Fintype V] in
theorem solveLayerOrder_spec (solve : SimpleGraph V → Finset V)
    (hs : ∀ L, IsCover L (solve L)) (layers : List (SimpleGraph V)) (selected : Finset V) :
    selected ⊆ solveLayerOrder solve layers selected ∧
      ∀ L ∈ layers, IsCover L (solveLayerOrder solve layers selected) := by
  induction layers generalizing selected with
  | nil => simp [solveLayerOrder]
  | cons L rest ih =>
    let added := solve (residualGraph L selected)
    have step := ih (selected ∪ added)
    refine ⟨fun _ hv => step.1 (Finset.mem_union_left _ hv), ?_⟩
    intro K hK
    rcases List.mem_cons.mp hK with heq | htail
    · subst K
      intro u v edge
      exact (residual_cover_union L selected added (hs _) u v edge).imp
        (fun hu => step.1 hu) (fun hv => step.1 hv)
    · exact step.2 K htail

/-- Test a bounded list of layer schedules, using a full-vertex fallback. -/
def c9Schedules (G : SimpleGraph V) [DecidableRel G.Adj] (solve : SimpleGraph V → Finset V)
    (orders : List (List (SimpleGraph V))) : Finset V :=
  orders.foldl (fun current order => acceptCover G current (solveLayerOrder solve order ∅)) Finset.univ

theorem c9Schedules_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (solve : SimpleGraph V → Finset V) (orders : List (List (SimpleGraph V))) :
    IsCover G (c9Schedules G solve orders) :=
  (foldl_cover_spec G _ (fun C order hC => acceptCover_spec G C
    (solveLayerOrder solve order ∅) hC) orders Finset.univ
    (fun _ _ _ => Or.inl (Finset.mem_univ _))).1

/-- A deterministic (1,2)-swap pass. The pivot leaves the independent set and
the two replacement vertices enter it. The budget counts proposed triples. -/
def swapSearch (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (budget : ℕ) (start : Finset V) : Finset V :=
  let nodes := vertices.toArray
  let n := nodes.size
  (List.range (min budget (n * n * n))).foldl (fun C i =>
    match nodes[i / (n * n)]?, nodes[(i / n) % n]?, nodes[i % n]? with
    | some pivot, some x, some y =>
      if pivot ∉ C ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y then
        acceptCover G C (insert pivot ((C.erase x).erase y))
      else C
    | _, _, _ => C) start

theorem swapSearch_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (budget : ℕ) (start : Finset V) (h : IsCover G start) :
    IsCover G (swapSearch G vertices budget start) ∧
      (swapSearch G vertices budget start).card ≤ start.card := by
  unfold swapSearch
  apply foldl_cover_spec G _ _ _ _ h
  intro C _ hC
  split
  · split_ifs
    · exact acceptCover_spec G _ _ hC
    · exact ⟨hC, le_rfl⟩
  all_goals exact ⟨hC, le_rfl⟩

/-- Alternate the swap pass with a reference-guided reduction solver. -/
def reduceAndSearch (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (reduce : Finset V → Finset V) (budget rounds : ℕ) (start : Finset V) : Finset V :=
  (List.range rounds).foldl (fun C _ =>
    let searched := swapSearch G vertices budget C
    acceptCover G searched (reduce searched)) start

theorem reduceAndSearch_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (reduce : Finset V → Finset V) (budget rounds : ℕ) (start : Finset V)
    (h : IsCover G start) :
    IsCover G (reduceAndSearch G vertices reduce budget rounds start) ∧
      (reduceAndSearch G vertices reduce budget rounds start).card ≤ start.card := by
  unfold reduceAndSearch
  apply foldl_cover_spec G _ _ _ _ h
  intro C _ hC
  have searched := swapSearch_spec G vertices budget C hC
  have reduced := acceptCover_spec G _ (reduce (swapSearch G vertices budget C)) searched.1
  exact ⟨reduced.1, reduced.2.trans searched.2⟩

/-- Scaled vote threshold, with the quotas represented as exact rational pairs. -/
def consensusVertices (pool : List (Finset V)) (numerator denominator : ℕ) : Finset V :=
  Finset.univ.filter fun v =>
    let votes := (pool.filter fun C => decide (v ∈ C)).length
    0 < votes ∧ numerator * pool.length ≤ denominator * votes

abbrev ResidualSolver (V : Type) := (G : SimpleGraph V) → DecidableRel G.Adj → Finset V

/-- Force the consensus vertices, then re-solve the residual graph and prune. -/
def consensusRound (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (solve : ResidualSolver V) (forced : Finset V) : Finset V :=
  prune G vertices (forced ∪ solve (residualGraph G forced) inferInstance)

def consensusRounds (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (solve : ResidualSolver V) (lowerBound : ℕ) :
    List (ℕ × ℕ) → Finset V → List (Finset V) → Option (Finset V) → Finset V
  | [], best, _, _ => best
  | (p, q) :: quotas, best, pool, previous =>
    let forced := consensusVertices pool p q
    if best.card ≤ lowerBound then best
    else if forced = ∅ ∨ previous = some forced then
      consensusRounds G vertices solve lowerBound quotas best pool previous
    else
      let proposal := consensusRound G vertices solve forced
      consensusRounds G vertices solve lowerBound quotas
        (acceptCover G best proposal) (proposal :: pool) (some forced)

def consensusSearch (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (solve : ResidualSolver V) (lowerBound : ℕ) (initial current : Finset V) : Finset V :=
  consensusRounds G vertices solve lowerBound [(1, 1), (9, 10), (3, 4)]
    current [initial, current] none

private theorem consensusRounds_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (solve : ResidualSolver V) (lowerBound : ℕ) (quotas : List (ℕ × ℕ))
    (C : Finset V) (pool : List (Finset V)) (previous : Option (Finset V)) (h : IsCover G C) :
    IsCover G (consensusRounds G vertices solve lowerBound quotas C pool previous) ∧
      (consensusRounds G vertices solve lowerBound quotas C pool previous).card ≤ C.card := by
  induction quotas generalizing C pool previous with
  | nil => exact ⟨h, le_rfl⟩
  | cons quota quotas ih =>
    obtain ⟨p, q⟩ := quota
    simp only [consensusRounds]
    split_ifs
    · exact ⟨h, le_rfl⟩
    · exact ih _ _ _ h
    · let forced := consensusVertices pool p q
      let proposal := consensusRound G vertices solve forced
      have accepted := acceptCover_spec G C proposal h
      have later := ih _ (proposal :: pool) (some forced) accepted.1
      exact ⟨later.1, later.2.trans accepted.2⟩

theorem consensusSearch_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (solve : ResidualSolver V) (L : ℕ) (initial current : Finset V)
    (h : IsCover G current) :
    IsCover G (consensusSearch G vertices solve L initial current) ∧
      (consensusSearch G vertices solve L initial current).card ≤ current.card :=
  consensusRounds_spec G vertices solve L _ _ _ _ h

def runImprovers (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (solveConsensus : ResidualSolver V) (reduce : Finset V → Finset V)
    (initial : Finset V) (budget lowerBound : ℕ) : Finset V :=
  let searched := swapSearch G vertices budget initial
  let reduced := reduceAndSearch G vertices reduce budget 3 searched
  prune G vertices (consensusSearch G vertices solveConsensus lowerBound initial reduced)

theorem runImprovers_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (hvertices : ∀ v : V, v ∈ vertices)
    (solveConsensus : ResidualSolver V) (reduce : Finset V → Finset V) (initial : Finset V)
    (budget lowerBound : ℕ) (h : IsCover G initial) :
    IsMinimalCover G (runImprovers G vertices solveConsensus reduce initial budget lowerBound) ∧
      (runImprovers G vertices solveConsensus reduce initial budget lowerBound).card ≤ initial.card := by
  unfold runImprovers
  let searched := swapSearch G vertices budget initial
  let reduced := reduceAndSearch G vertices reduce budget 3 searched
  let consensus := consensusSearch G vertices solveConsensus lowerBound initial reduced
  have hs := swapSearch_spec G vertices budget initial h
  have hr := reduceAndSearch_spec G vertices reduce budget 3 searched hs.1
  have hc := consensusSearch_spec G vertices solveConsensus lowerBound initial reduced hr.1
  exact ⟨prune_isMinimalCover G vertices consensus hc.1 (fun v _ => hvertices v),
    (Finset.card_le_card (prune_subset_proof G vertices consensus)).trans
      (hc.2.trans (hr.2.trans hs.2))⟩

omit [Fintype V] [DecidableEq V] in
/-- A lower bound can certify the target ratio on an individual input. -/
theorem certified_ratio (G : SimpleGraph V) (C D : Finset V) (L : ℕ)
    (hD : IsCover G D) (lowerBound : ∀ X, IsCover G X → L ≤ X.card)
    (certificate : 1000000000 * C.card ≤ 1999999999 * L) :
    1000000000 * C.card ≤ 1999999999 * D.card :=
  certificate.trans (Nat.mul_le_mul_left _ (lowerBound D hD))

/-- A set of oriented representatives of pairwise vertex-disjoint edges. -/
def IsMatching (G : SimpleGraph V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, G.Adj e.1 e.2) ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ v, (v = e.1 ∨ v = e.2) → (v = f.1 ∨ v = f.2) → e = f

omit [Fintype V] in
theorem matching_hit_bound (G : SimpleGraph V) (M : Finset (V × V)) (D : Finset V)
    (hM : IsMatching G M) (hits : ∀ e ∈ M, e.1 ∈ D ∨ e.2 ∈ D) : M.card ≤ D.card := by
  let pick := fun e : V × V => if e.1 ∈ D then e.1 else e.2
  have endpoint (e : V × V) : pick e = e.1 ∨ pick e = e.2 := by
    unfold pick
    split_ifs <;> simp
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro e he
    change e ∈ M at he
    change pick e ∈ D
    unfold pick
    split_ifs with h
    · exact h
    · exact (hits e he).resolve_left h
  · intro e he f hf ep
    exact hM.2 e he f hf (pick e) (endpoint e) (ep.symm ▸ endpoint f)

omit [Fintype V] in
theorem matching_lower_bound (G : SimpleGraph V) (M : Finset (V × V)) (D : Finset V)
    (hM : IsMatching G M) (hD : IsCover G D) : M.card ≤ D.card :=
  matching_hit_bound G M D hM (fun e he => hD e.1 e.2 (hM.1 e he))

omit [Fintype V] in
theorem matching_certified_ratio (G : SimpleGraph V) (M : Finset (V × V)) (C D : Finset V)
    (hM : IsMatching G M) (hD : IsCover G D)
    (certificate : 1000000000 * C.card ≤ 1999999999 * M.card) :
    1000000000 * C.card ≤ 1999999999 * D.card :=
  certified_ratio G C D M.card hD (fun X hX => matching_lower_bound G M X hM hX) certificate

end

private def twoLeafStar : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by simp⟩

private instance : DecidableRel twoLeafStar.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- Cover validity, pruning minimality and non-increase alone cannot yield the
manuscript's ratio, even when the cover stayed the same in every stage. -/
theorem pruning_invariants_do_not_imply_ratio :
    ∃ (G : SimpleGraph (Fin 3)) (before C D : Finset (Fin 3)),
      IsCover G before ∧ IsMinimalCover G C ∧ C.card ≤ before.card ∧ IsCover G D ∧
        1999999999 * D.card < 1000000000 * C.card := by
  refine ⟨twoLeafStar, {1, 2}, {1, 2}, {0}, ?_⟩
  unfold IsMinimalCover IsCover
  decide

end Abrazo
