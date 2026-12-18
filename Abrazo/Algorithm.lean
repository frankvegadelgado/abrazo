module

public import Abrazo.Bipartite
public import Abrazo.Hitting
public import Abrazo.MatchingBound
public import Abrazo.Reduction

@[expose] public section

namespace Abrazo

section

variable {V : Type} [DecidableEq V]

def breadthFirst (neighbours : V → List V) :
    ℕ → List (V × Option V) → Finset V → List (V × Option V)
  | 0, _, _ => []
  | _, [], _ => []
  | fuel + 1, (v, parent) :: queue, seen =>
    let children := (neighbours v).filter fun w => decide (w ∉ seen)
    (v, parent) :: breadthFirst neighbours fuel (queue ++ children.map (·, some v))
      (seen ∪ children.toFinset)

def componentTraversals (vertices : List V) (adj : V → V → Bool) :
    List (List (V × Option V)) :=
  let unique := vertices.dedup
  let neighbours := fun v => unique.filter (adj v)
  let (_, traversals) := unique.foldl (fun (seen, traversals) root =>
    if root ∈ seen then (seen, traversals)
    else
      let traversal := breadthFirst neighbours unique.length [(root, none)] {root}
      (seen ∪ (traversal.map Prod.fst).toFinset, traversal :: traversals))
    ((∅ : Finset V), [])
  traversals.reverse

def greedyMatchingStep (vertices : List V) (adj : V → V → Bool)
    (state : Finset V × Finset (V × V)) (u : V) : Finset V × Finset (V × V) :=
  let (used, edges) := state
  if u ∈ used then (used, edges)
  else
    match vertices.find? (fun v => adj u v && decide (u ≠ v ∧ v ∉ used)) with
    | none => (used, edges)
    | some v => (insert u (insert v used), insert (u, v) edges)

def greedyMatching (vertices : List V) (adj : V → V → Bool) : Finset (V × V) :=
  (vertices.foldl (greedyMatchingStep vertices adj) (∅, ∅)).2

private theorem greedyMatchingStep_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (state : Finset V × Finset (V × V)) (u : V)
    (hs : state.1 = matchingEndpoints state.2) (hm : IsMatching G state.2) :
    let next := greedyMatchingStep vertices (fun x y => decide (G.Adj x y)) state u
    next.1 = matchingEndpoints next.2 ∧ IsMatching G next.2 ∧ state.1 ⊆ next.1 ∧
      ∀ v ∈ vertices, G.Adj u v → u ∈ next.1 ∨ v ∈ next.1 := by
  obtain ⟨used, M⟩ := state
  dsimp [greedyMatchingStep] at hs hm ⊢
  split_ifs with hu
  · exact ⟨hs, hm, fun _ h => h, fun _ _ _ => Or.inl hu⟩
  · split
    · rename_i hfind
      refine ⟨hs, hm, fun _ h => h, fun v hv edge => Or.inr ?_⟩
      have hn := List.find?_eq_none.mp hfind v hv
      by_contra hv'
      exact hn (by simp [edge, edge.ne, hv'])
    · rename_i v hfind
      have found := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at found
      refine ⟨by rw [matchingEndpoints_insert, hs], ?_, ?_, ?_⟩
      · exact isMatching_insert G M u v hm found.1 (hs ▸ hu) (hs ▸ found.2.2)
      · intro x hx
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      · exact fun _ _ _ => Or.inl (Finset.mem_insert_self _ _)

private theorem greedyMatchingFold_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices work : List V) (state : Finset V × Finset (V × V))
    (hs : state.1 = matchingEndpoints state.2) (hm : IsMatching G state.2) :
    let last := work.foldl (greedyMatchingStep vertices fun x y => decide (G.Adj x y)) state
    last.1 = matchingEndpoints last.2 ∧ IsMatching G last.2 ∧ state.1 ⊆ last.1 ∧
      ∀ u ∈ work, ∀ v ∈ vertices, G.Adj u v → u ∈ last.1 ∨ v ∈ last.1 := by
  induction work generalizing state with
  | nil => exact ⟨hs, hm, fun _ h => h, by simp⟩
  | cons u work ih =>
    have first := greedyMatchingStep_spec G vertices state u hs hm
    have later := ih _ first.1 first.2.1
    refine ⟨later.1, later.2.1, first.2.2.1.trans later.2.2.1, ?_⟩
    intro x hx v hv edge
    rcases List.mem_cons.mp hx with h | hx
    · subst x
      exact (first.2.2.2 v hv edge).imp (fun h => later.2.2.1 h) (fun h => later.2.2.1 h)
    · exact later.2.2.2 x hx v hv edge

theorem greedyMatching_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) :
    let M := greedyMatching vertices (fun u v => decide (G.Adj u v))
    IsMatching G M ∧ IsCover G (matchingEndpoints M) := by
  have h := greedyMatchingFold_spec G vertices vertices (∅, ∅)
    (by simp [matchingEndpoints]) (by simp [IsMatching])
  refine ⟨h.2.1, ?_⟩
  intro u v edge
  exact h.1 ▸ h.2.2.2 u (complete u) v (complete v) edge

theorem greedyMatching_valid (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) :
    IsMatching G (greedyMatching vertices fun u v => decide (G.Adj u v)) :=
  (greedyMatchingFold_spec G vertices vertices (∅, ∅)
    (by simp [matchingEndpoints]) (by simp [IsMatching])).2.1

end

structure Layer (V : Type) where
  graph : SimpleGraph V
  decidableAdj : DecidableRel graph.Adj
  colour : V → Bool

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Build fresh BFS traversals after each cut. Fuel bounds the number of
peeling rounds and can be chosen as the number of ordered pairs of vertices. -/
def buildLayers (vertices : List V) :
    ℕ → (G : SimpleGraph V) → DecidableRel G.Adj → List (Layer V)
  | 0, _, _ => []
  | fuel + 1, G, decAdj =>
    letI := decAdj
    if ∃ u v, G.Adj u v then
      let traversal := (componentTraversals vertices fun u v => decide (G.Adj u v)).flatten
      let colour := majorityColour G traversal
      let layer : Layer V := ⟨crossingGraph G colour,
        fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ colour u ≠ colour v)), colour⟩
      let discarded := sameColourGraph G colour
      let discardedDec : DecidableRel discarded.Adj :=
        fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ colour u = colour v))
      layer :: buildLayers vertices fuel discarded discardedDec
    else []

theorem buildLayers_edges (vertices : List V) (fuel : ℕ) (G : SimpleGraph V)
    (decAdj : DecidableRel G.Adj) (L : Layer V) (member : L ∈ buildLayers vertices fuel G decAdj)
    {u v : V} (edge : L.graph.Adj u v) : G.Adj u v ∧ L.colour u ≠ L.colour v := by
  induction fuel generalizing G with
  | zero => simp [buildLayers] at member
  | succ fuel ih =>
    simp only [buildLayers] at member
    split at member
    · rcases List.mem_cons.mp member with heq | later
      · subst L
        exact edge
      · obtain ⟨original, colour⟩ := ih _ _ later
        exact ⟨original.1, colour⟩
    · simp at member

/-- Schedule at most six orders, as in the default c9 configuration. -/
def layerSchedules (layers : List (Layer V)) : List (List (Layer V)) :=
  if layers.length ≤ 3 then layers.permutations
  else
    let rotations := fun order : List (Layer V) =>
      (List.range order.length).map (fun i => order.drop i ++ order.take i)
    (rotations layers ++ rotations layers.reverse).take 6

def solveBipartiteOrder (vertices : List V) (phases : ℕ) (layers : List (Layer V)) : Finset V :=
  layers.foldl (fun selected (layer : Layer V) =>
    letI : DecidableRel layer.graph.Adj := layer.decidableAdj
    selected ∪ bipartiteCandidate (residualGraph layer.graph selected) vertices layer.colour phases) ∅

def componentCandidate (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (phases : ℕ) : Finset V :=
  let active := vertices.toFinset
  let subgraph := residualGraph G (Finset.univ \ active)
  let layers := buildLayers vertices (active.card * active.card) subgraph inferInstance
  (layerSchedules layers).foldl
    (fun best order => acceptCover subgraph best (solveBipartiteOrder vertices phases order)) active

def c9Candidate (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) (phases : ℕ) :
    Finset V :=
  let components := componentTraversals vertices (fun u v => decide (G.Adj u v))
  let candidate := components.foldl (fun C traversal =>
    C ∪ componentCandidate G (traversal.map Prod.fst) phases) ∅
  prune G vertices (acceptCover G Finset.univ candidate)

theorem c9Candidate_cover (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (phases : ℕ) : IsCover G (c9Candidate G vertices phases) := by
  unfold c9Candidate
  apply prune_cover_proof
  exact (acceptCover_spec G _ _ (fun _ _ _ => Or.inl (Finset.mem_univ _))).1

def consensusSolver (vertices : List V) (foldBudget : ℕ) : ResidualSolver V :=
  fun G decAdj =>
    letI := decAdj
    let M := greedyMatching vertices (fun u v => decide (G.Adj u v))
    let matched := prune G vertices (matchingEndpoints M)
    let reduced := reductionCandidate G vertices foldBudget ∅
    acceptCover G (acceptCover G Finset.univ matched) reduced

/-- Strategy c10 before pruning: the selected vertices of the exact 2-hitting set together with
the endpoints of a greedy maximal matching of the edges they leave uncovered. -/
def c10Repair (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (selected : Finset V) : Finset V :=
  selected ∪ matchingEndpoints
    (greedyMatching vertices fun u v => decide ((residualGraph G selected).Adj u v))

/-- Strategy c10 before the improvers: the hitting-set cover, repaired and pruned. -/
def c10Candidate (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) : Finset V :=
  prune G vertices (c10Repair G vertices (hittingSelected G))

theorem c10Candidate_minimal (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) : IsMinimalCover G (c10Candidate G vertices) := by
  unfold c10Candidate c10Repair
  exact prune_isMinimalCover G vertices _
    (residual_cover_union G _ _
      (greedyMatching_spec (residualGraph G (hittingSelected G)) vertices complete).2)
    (fun v _ => complete v)

/-- Replace `current` by `candidate` when `candidate` is a smaller cover. -/
def chooseSmaller (G : SimpleGraph V) [DecidableRel G.Adj] (current candidate : Finset V) :
    Finset V :=
  if candidate.card < current.card ∧ IsCover G candidate then candidate else current

theorem chooseSmaller_spec (G : SimpleGraph V) [DecidableRel G.Adj] (current candidate : Finset V)
    (hc : IsMinimalCover G current) (hd : IsMinimalCover G candidate) :
    IsMinimalCover G (chooseSmaller G current candidate) ∧
      (chooseSmaller G current candidate).card ≤ current.card ∧
      (chooseSmaller G current candidate).card ≤ candidate.card := by
  unfold chooseSmaller
  split_ifs with h
  · exact ⟨hd, h.1.le, le_rfl⟩
  · exact ⟨hc, le_rfl, Nat.le_of_not_gt (fun lt => h ⟨lt, hd.1⟩)⟩

/-- Executable reference pipeline for finite graphs. The input list fixes the
tie-breaking order. Search budgets count tested triples and fold work. -/
def referenceVarela (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (swapBudget foldBudget : ℕ) : Finset V :=
  let M := greedyMatching vertices fun u v => decide (G.Adj u v)
  let improved := runImprovers G vertices (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c9Candidate G vertices 8) swapBudget M.card
  let matched := prune G vertices (matchingEndpoints M)
  let hitting := runImprovers G vertices (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c10Candidate G vertices) swapBudget M.card
  chooseSmaller G (chooseSmaller G improved matched) hitting

private theorem referenceVarela_properties (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    let M := greedyMatching vertices fun u v => decide (G.Adj u v)
    IsMinimalCover G (referenceVarela G vertices swapBudget foldBudget) ∧
      (referenceVarela G vertices swapBudget foldBudget).card ≤ (c9Candidate G vertices 8).card ∧
      (referenceVarela G vertices swapBudget foldBudget).card ≤
        (prune G vertices (matchingEndpoints M)).card ∧
      (referenceVarela G vertices swapBudget foldBudget).card ≤
        (c10Candidate G vertices).card := by
  let M := greedyMatching vertices fun u v => decide (G.Adj u v)
  have hImproved := runImprovers_spec G vertices complete (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c9Candidate G vertices 8) swapBudget M.card
    (c9Candidate_cover G vertices 8)
  have hMatched := prune_isMinimalCover G vertices (matchingEndpoints M)
    (greedyMatching_spec G vertices complete).2 (fun v _ => complete v)
  have hHitting := runImprovers_spec G vertices complete (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c10Candidate G vertices) swapBudget M.card
    (c10Candidate_minimal G vertices complete).1
  have h1 := chooseSmaller_spec G _ _ hImproved.1 hMatched
  have h2 := chooseSmaller_spec G _ _ h1.1 hHitting.1
  simp only [referenceVarela]
  exact ⟨h2.1, h2.2.1.trans (h1.2.1.trans hImproved.2), h2.2.1.trans h1.2.2, h2.2.2.trans hHitting.2⟩

theorem referenceVarela_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    IsMinimalCover G (referenceVarela G vertices swapBudget foldBudget) ∧
      (referenceVarela G vertices swapBudget foldBudget).card ≤ (c9Candidate G vertices 8).card := by
  have h := referenceVarela_properties G vertices complete swapBudget foldBudget
  exact ⟨h.1, h.2.1⟩

theorem referenceVarela_card_le_c10 (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    (referenceVarela G vertices swapBudget foldBudget).card ≤ (c10Candidate G vertices).card :=
  (referenceVarela_properties G vertices complete swapBudget foldBudget).2.2.2

theorem referenceVarela_class_bound {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D) (part : V → I)
    (respects : ∀ u v, G.Adj u v → part u = part v) :
    (referenceVarela G vertices swapBudget foldBudget).card + edgeClassCount G part ≤ 2 * D.card := by
  let M := greedyMatching vertices fun u v => decide (G.Adj u v)
  have hm := greedyMatching_spec G vertices complete
  have hMatched := prune_isMinimalCover G vertices (matchingEndpoints M) hm.2
    (fun v _ => complete v)
  exact (Nat.add_le_add_right (referenceVarela_properties G vertices complete swapBudget foldBudget).2.2.1 _).trans
    (minimalMatchingCover_class_bound G M _ D hm.1 hMatched
      (prune_subset_proof G vertices (matchingEndpoints M)) hD part respects)

theorem referenceVarela_component_bound (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D) :
    (referenceVarela G vertices swapBudget foldBudget).card + edgeComponentCount G ≤ 2 * D.card := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact referenceVarela_class_bound G vertices complete swapBudget foldBudget D hD
    G.connectedComponentMk (fun _ _ edge => SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj edge)

theorem referenceVarela_ratio_of_size (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D)
    (size : D.card ≤ 1000000000 * edgeComponentCount G) :
    1000000000 * (referenceVarela G vertices swapBudget foldBudget).card ≤ 1999999999 * D.card :=
  target_ratio_of_class_bound
    (referenceVarela_component_bound G vertices complete swapBudget foldBudget D hD) size

theorem referenceVarela_degree_bound (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) (D : Finset V)
    (hD : IsCover G D) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    (referenceVarela G vertices swapBudget foldBudget).card ≤ Δ * D.card :=
  minimal_cover_ratio_proof G _ D Δ hΔ
    (referenceVarela_spec G vertices complete swapBudget foldBudget).1 hD

/-- Check the target ratio using integer arithmetic and a validated matching. -/
def referenceRatioCertified (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (C : Finset V) : Bool :=
  decide (1000000000 * C.card ≤
    1999999999 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card)

theorem referenceVarela_ratio_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D)
    (certified : referenceRatioCertified G vertices (referenceVarela G vertices swapBudget foldBudget)
      = true) :
    1000000000 * (referenceVarela G vertices swapBudget foldBudget).card ≤ 1999999999 * D.card :=
  matching_certified_ratio G _ _ D (greedyMatching_valid G vertices) hD
    (of_decide_eq_true certified)

theorem referenceVarela_independent_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ)
    (B : Finset V) (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    (referenceVarela G vertices swapBudget foldBudget).card + edgeComponentCount G ≤
      2 * (Fintype.card V - B.card) := by
  have hD : IsCover G (Finset.univ \ B) := by
    intro u v h
    by_contra hc
    simp only [not_or, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hc
    exact hB u hc.1 v hc.2 h
  have := referenceVarela_component_bound G vertices complete swapBudget foldBudget _ hD
  rwa [Finset.card_univ_diff] at this

/-- Two disjoint independent sets `A`, `B` with `|A| ≤ |B|` and remainder `X`:
the cover has at most `2 (|A| + |X|)` vertices. -/
theorem referenceVarela_almostBipartite_bound (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (A B : Finset V) (hdisj : Disjoint A B)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) (hAB : A.card ≤ B.card) :
    (referenceVarela G vertices swapBudget foldBudget).card ≤
      2 * (A.card + (Finset.univ \ (A ∪ B)).card) := by
  have h := referenceVarela_independent_bound G vertices complete swapBudget foldBudget B hB
  have h1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have h2 : (Finset.univ \ (A ∪ B)).card = Fintype.card V - (A ∪ B).card :=
    Finset.card_univ_diff _
  have h3 : (A ∪ B).card ≤ Fintype.card V := Finset.card_le_univ _
  omega


/-! ### Strategy c11: the hitting set built on the edges of the matching only -/

/-- Weight of the pair integers of `u` in the c11 instance: only the edges of `M` contribute, and
the degrees are those of `G`. -/
def c11Weight (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (V × V)) (u : V) : ℚ :=
  (∑ e ∈ M.filter (fun e => e.1 = u), 1 / (G.degree e.2 : ℚ)) +
    ∑ e ∈ M.filter (fun e => e.2 = u), 1 / (G.degree e.1 : ℚ)

/-- The vertices of `V(M)` whose element `i_u` is chosen (a tie keeps `i_u`). -/
def c11Selected (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (V × V)) : Finset V :=
  (matchingEndpoints M).filter fun u => 1 ≤ c11Weight G M u

theorem c11Selected_subset (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (V × V)) :
    c11Selected G M ⊆ matchingEndpoints M :=
  Finset.filter_subset _ _

/-- The selected vertices together with the vertices of `V(M)` that have an uncovered edge. -/
def c11Repair (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (V × V)) : Finset V :=
  c11Selected G M ∪ (matchingEndpoints M).filter fun u =>
    u ∉ c11Selected G M ∧ ¬ ∀ w, G.Adj u w → w ∈ c11Selected G M

theorem c11Repair_subset (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (V × V)) :
    c11Repair G M ⊆ matchingEndpoints M :=
  Finset.union_subset (c11Selected_subset G M) (Finset.filter_subset _ _)

/-- When `V(M)` covers every edge, the repaired set is a cover. -/
theorem c11Repair_cover (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (V × V))
    (hmax : IsCover G (matchingEndpoints M)) : IsCover G (c11Repair G M) := by
  intro u v h
  by_cases hu : u ∈ c11Selected G M
  · exact Or.inl (Finset.mem_union_left _ hu)
  by_cases hv : v ∈ c11Selected G M
  · exact Or.inr (Finset.mem_union_left _ hv)
  rcases hmax u v h with hm | hm
  · refine Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hu, ?_⟩))
    intro hall
    exact hv (hall v h)
  · refine Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hv, ?_⟩))
    intro hall
    exact hu (hall u (G.adj_symm h))

/-- Strategy c11 before the improvers: the repaired set, pruned, for the greedy matching. -/
def c11Candidate (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) : Finset V :=
  prune G vertices
    (c11Repair G (greedyMatching vertices fun u v => decide (G.Adj u v)))

theorem card_matchingEndpoints_le (M : Finset (V × V)) :
    (matchingEndpoints M).card ≤ 2 * M.card := by
  unfold matchingEndpoints
  calc _ ≤ (M.image Prod.fst).card + (M.image Prod.snd).card := Finset.card_union_le _ _
    _ ≤ M.card + M.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * M.card := by omega

theorem c11Candidate_minimal (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) : IsMinimalCover G (c11Candidate G vertices) :=
  prune_isMinimalCover G vertices _
    (c11Repair_cover G _ (greedyMatching_spec G vertices complete).2) (fun v _ => complete v)

theorem c11Candidate_subset (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) :
    c11Candidate G vertices ⊆
      matchingEndpoints (greedyMatching vertices fun u v => decide (G.Adj u v)) :=
  (prune_subset_proof G vertices _).trans (c11Repair_subset G _)

/-- `c11Candidate` has at most `2 |M|` vertices. -/
theorem c11Candidate_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) :
    (c11Candidate G vertices).card ≤
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card :=
  (Finset.card_le_card (c11Candidate_subset G vertices)).trans (card_matchingEndpoints_le _)

/-- Strategy c11 after the improvers of the reference pipeline. -/
def c11Improved (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (swapBudget foldBudget : ℕ) : Finset V :=
  runImprovers G vertices (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c11Candidate G vertices) swapBudget
    (greedyMatching vertices fun u v => decide (G.Adj u v)).card

theorem c11Improved_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    IsMinimalCover G (c11Improved G vertices swapBudget foldBudget) ∧
      (c11Improved G vertices swapBudget foldBudget).card ≤ (c11Candidate G vertices).card :=
  runImprovers_spec G vertices complete (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c11Candidate G vertices) swapBudget _
    (c11Candidate_minimal G vertices complete).1

/-- `|c11_improved| ≤ 2 |M|` for the greedy matching `M` (Proposition `prop:cthirteen`). -/
theorem c11Improved_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    (c11Improved G vertices swapBudget foldBudget).card ≤
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card :=
  (c11Improved_spec G vertices complete swapBudget foldBudget).2.trans
    (c11Candidate_card_le G vertices)

/-- The reference pipeline with the c11 candidate appended to the comparison. -/
def referenceVarelaC11 (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (swapBudget foldBudget : ℕ) : Finset V :=
  chooseSmaller G (referenceVarela G vertices swapBudget foldBudget)
    (c11Improved G vertices swapBudget foldBudget)

theorem referenceVarelaC11_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    IsMinimalCover G (referenceVarelaC11 G vertices swapBudget foldBudget) ∧
      (referenceVarelaC11 G vertices swapBudget foldBudget).card ≤
        (referenceVarela G vertices swapBudget foldBudget).card ∧
      (referenceVarelaC11 G vertices swapBudget foldBudget).card ≤
        (c11Improved G vertices swapBudget foldBudget).card :=
  chooseSmaller_spec G _ _ (referenceVarela_spec G vertices complete swapBudget foldBudget).1
    (c11Improved_spec G vertices complete swapBudget foldBudget).1

theorem referenceVarelaC11_card_le_twice_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    (referenceVarelaC11 G vertices swapBudget foldBudget).card ≤
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card :=
  (referenceVarelaC11_spec G vertices complete swapBudget foldBudget).2.2.trans
    (c11Improved_card_le G vertices complete swapBudget foldBudget)

/-- For `1 ≤ |M| ≤ 10^9` and `|C| ≤ 2|M|`, the certificate `1.999999999 |M| ≥ |C|` holds exactly
when `|C| ≠ 2|M|`. -/
theorem certificate_iff_ne_twice (c k : ℕ) (hk : 1 ≤ k) (hbig : k ≤ 1000000000) (hc : c ≤ 2 * k) :
    1000000000 * c ≤ 1999999999 * k ↔ c ≠ 2 * k := by
  constructor
  · intro h heq
    omega
  · intro h
    omega

theorem c11Improved_certificate_iff (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ)
    (hk : 1 ≤ (greedyMatching vertices fun u v => decide (G.Adj u v)).card)
    (hbig : (greedyMatching vertices fun u v => decide (G.Adj u v)).card ≤ 1000000000) :
    1000000000 * (c11Improved G vertices swapBudget foldBudget).card ≤
        1999999999 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card ↔
      (c11Improved G vertices swapBudget foldBudget).card ≠
        2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card :=
  certificate_iff_ne_twice _ _ hk hbig (c11Improved_card_le G vertices complete swapBudget foldBudget)

/-- The certificate for `c11_improved` bounds its size against every cover. -/
theorem c11Improved_ratio_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D)
    (certificate : 1000000000 * (c11Improved G vertices swapBudget foldBudget).card ≤
      1999999999 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card) :
    1000000000 * (c11Improved G vertices swapBudget foldBudget).card ≤ 1999999999 * D.card :=
  matching_certified_ratio G _ _ D (greedyMatching_valid G vertices) hD certificate

private def triangleGraph : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance : DecidableRel triangleGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

/-- On the triangle, every cover has at least two vertices, so the certificate with `|M| = 1`
fails for every cover: `1.999999999 |M| ≥ |C|` is not true for every graph. -/
theorem triangle_certificate_fails :
    ∀ D : Finset (Fin 3), IsCover triangleGraph D →
      ¬ 1000000000 * D.card ≤ 1999999999 * 1 := by
  unfold IsCover
  decide


/-! ### When does `c11_improved` stay below `2 |M|`?

The cover `V(M)` has `2 |M|` vertices, so `τ ≤ 2 |M|`. The theorems below prove what is true about
`τ < 2 |M|` and isolate what is not proved. -/

theorem cover_of_independent (G : SimpleGraph V) (J : Finset V)
    (hJ : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) : IsCover G (Finset.univ \ J) := by
  intro u v h
  by_contra hc
  simp only [not_or, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hc
  exact hJ u hc.1 v hc.2 h

theorem independent_of_cover (G : SimpleGraph V) (D : Finset V) (hD : IsCover G D) :
    ∀ u ∈ Finset.univ \ D, ∀ v ∈ Finset.univ \ D, ¬ G.Adj u v := by
  intro u hu v hv h
  rcases hD u v h with a | a
  · exact (Finset.mem_sdiff.mp hu).2 a
  · exact (Finset.mem_sdiff.mp hv).2 a

/-- A cover `S` is beaten by a smaller cover exactly when its complement is beaten by a larger
independent set. -/
theorem exists_smaller_cover_iff (G : SimpleGraph V) (S : Finset V) :
    (∃ D, IsCover G D ∧ D.card < S.card) ↔
      ∃ J : Finset V, (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧ (Finset.univ \ S).card < J.card := by
  constructor
  · rintro ⟨D, hD, hlt⟩
    refine ⟨Finset.univ \ D, independent_of_cover G D hD, ?_⟩
    have h1 : (Finset.univ \ S).card = Fintype.card V - S.card := Finset.card_univ_diff _
    have h2 : (Finset.univ \ D).card = Fintype.card V - D.card := Finset.card_univ_diff _
    have h3 : S.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  · rintro ⟨J, hJ, hlt⟩
    refine ⟨Finset.univ \ J, cover_of_independent G J hJ, ?_⟩
    have h1 : (Finset.univ \ S).card = Fintype.card V - S.card := Finset.card_univ_diff _
    have h2 : (Finset.univ \ J).card = Fintype.card V - J.card := Finset.card_univ_diff _
    have h3 : J.card ≤ Fintype.card V := Finset.card_le_univ _
    have h4 : S.card ≤ Fintype.card V := Finset.card_le_univ _
    omega

/-- For a matching, `V(M)` has exactly `2 |M|` vertices. -/
theorem card_matchingEndpoints_eq (G : SimpleGraph V) (M : Finset (V × V)) (hM : IsMatching G M) :
    (matchingEndpoints M).card = 2 * M.card := by
  have h1 : (M.image Prod.fst).card = M.card :=
    Finset.card_image_of_injOn fun e he f hf h =>
      hM.2 e he f hf e.1 (Or.inl rfl) (Or.inl h)
  have h2 : (M.image Prod.snd).card = M.card :=
    Finset.card_image_of_injOn fun e he f hf h =>
      hM.2 e he f hf e.2 (Or.inr rfl) (Or.inr h)
  have hd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, hf, hef⟩ := Finset.mem_image.mp hb
    have hfe : f = e := hM.2 f hf e he e.1 (Or.inr hef.symm) (Or.inl rfl)
    rw [hfe] at hef
    have hadj := hM.1 e he
    rw [hef] at hadj
    exact G.irrefl hadj
  unfold matchingEndpoints
  rw [Finset.card_union_of_disjoint hd, h1, h2]
  omega

/-- A cover with fewer than `2 |M|` vertices exists exactly when the unmatched vertices are not a
maximum independent set. -/
theorem exists_cover_lt_twice_matching_iff (G : SimpleGraph V) (M : Finset (V × V))
    (hM : IsMatching G M) :
    (∃ D, IsCover G D ∧ D.card < 2 * M.card) ↔
      ∃ J : Finset V, (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧
        (Finset.univ \ matchingEndpoints M).card < J.card := by
  rw [← card_matchingEndpoints_eq G M hM]
  exact exists_smaller_cover_iff G _

/-- The certificate in terms of the gap `2k - c`: for `c ≤ 2k`, `10^9 c ≤ 1999999999 k` holds
exactly when `k ≤ 10^9 (2k - c)`. -/
theorem certificate_iff_gap (c k : ℕ) (hc : c ≤ 2 * k) :
    1000000000 * c ≤ 1999999999 * k ↔ k ≤ 1000000000 * (2 * k - c) := by
  omega

/-- A gap of at most `g` below `2k` cannot pass the certificate once `k > 10^9 g`. -/
theorem certificate_fails_of_small_gap (c k g : ℕ) (hgap : 2 * k ≤ c + g)
    (hk : 1000000000 * g < k) : ¬ 1000000000 * c ≤ 1999999999 * k := by
  omega

/-- Every cover of a graph with `τ ≥ 2k - g` and `k > 10^9 g` fails the certificate: a graph can
have `τ < 2|M|` and still fail `1.999999999 |M| ≥ |C|` for every cover. -/
theorem certificate_fails_for_all_covers (G : SimpleGraph V) (M : Finset (V × V)) (g : ℕ)
    (hτ : ∀ D, IsCover G D → 2 * M.card ≤ D.card + g) (hk : 1000000000 * g < M.card) :
    ∀ D, IsCover G D → ¬ 1000000000 * D.card ≤ 1999999999 * M.card :=
  fun D hD => certificate_fails_of_small_gap D.card M.card g (hτ D hD) hk

/-- Conditional form of the open implication. The hypothesis `hcomplete` says that the improver
chain, started from `c11Candidate`, returns a strictly smaller cover whenever one exists. It is not
proved here. Under it, `τ < 2 |M|` gives `|c11_improved| < 2 |M|`. -/
theorem c11Improved_lt_twice_of_complete (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ)
    (hcomplete : (∃ D, IsCover G D ∧ D.card < (c11Candidate G vertices).card) →
      (c11Improved G vertices swapBudget foldBudget).card < (c11Candidate G vertices).card)
    (D : Finset V) (hD : IsCover G D)
    (hlt : D.card < 2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card) :
    (c11Improved G vertices swapBudget foldBudget).card <
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card := by
  have hle := c11Candidate_card_le G vertices
  have himp := (c11Improved_spec G vertices complete swapBudget foldBudget).2
  by_cases h : (c11Candidate G vertices).card < 2 *
      (greedyMatching vertices fun u v => decide (G.Adj u v)).card
  · omega
  · have heq : (c11Candidate G vertices).card =
        2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card := by omega
    have := hcomplete ⟨D, hD, by omega⟩
    omega


/-- If the pruned c11 candidate already has fewer than `2 |M|` vertices, so has `c11_improved`;
no hypothesis on the improvers is needed. -/
theorem c11Improved_lt_twice_of_candidate_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ)
    (h : (c11Candidate G vertices).card <
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card) :
    (c11Improved G vertices swapBudget foldBudget).card <
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card :=
  lt_of_le_of_lt (c11Improved_spec G vertices complete swapBudget foldBudget).2 h

/-- If `c11_improved` is not below `2 |M|`, then `c11` is exactly `V(M)` in size. -/
theorem c11Candidate_card_eq_of_improved_not_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ)
    (h : ¬ (c11Improved G vertices swapBudget foldBudget).card <
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card) :
    (c11Candidate G vertices).card =
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card := by
  have h1 := c11Candidate_card_le G vertices
  by_contra hne
  exact h (c11Improved_lt_twice_of_candidate_lt G vertices complete swapBudget foldBudget
    (lt_of_le_of_ne h1 hne))

/-- Five vertices: the matched pairs `{0,1}` and `{2,3}`, and a vertex `4` adjacent to all four. -/
private def hubGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 4 ∨ v = 4 ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun u v h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

private instance : DecidableRel hubGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 4 ∨ v = 4 ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- The computed instances on which `c11` equals `V(M)` although `τ < 2|M|` (the hub graphs of
`car_c11`, smallest case): `{(0,1),(2,3)}` is a maximal matching, `V(M)` is a minimal cover with
`2|M| = 4` vertices, and `{0,2,4}` is a cover with three. -/
theorem hub_example :
    IsMatching hubGraph ({(0, 1), (2, 3)} : Finset (Fin 5 × Fin 5)) ∧
      IsCover hubGraph (matchingEndpoints ({(0, 1), (2, 3)} : Finset (Fin 5 × Fin 5))) ∧
      matchingEndpoints ({(0, 1), (2, 3)} : Finset (Fin 5 × Fin 5)) = {0, 1, 2, 3} ∧
      IsMinimalCover hubGraph ({0, 1, 2, 3} : Finset (Fin 5)) ∧
      IsCover hubGraph ({0, 2, 4} : Finset (Fin 5)) ∧
      ({0, 2, 4} : Finset (Fin 5)).card < 2 * ({(0, 1), (2, 3)} : Finset (Fin 5 × Fin 5)).card := by
  unfold IsMatching IsMinimalCover IsCover matchingEndpoints
  decide

/-- OPEN, not proved. The unconditional statement: if some cover has fewer than `2 |M|` vertices,
then `c11_improved` does too. The hypothesis `hcomplete` above is exactly what is missing; for small
budgets the statement may be false, and for large instances deciding whether such a cover exists is
the question whether the unmatched vertices are a maximum independent set
(`exists_cover_lt_twice_matching_iff`). -/
theorem c11Improved_lt_twice_of_smaller_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : List V) (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ)
    (D : Finset V) (hD : IsCover G D)
    (hlt : D.card < 2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card) :
    (c11Improved G vertices swapBudget foldBudget).card <
      2 * (greedyMatching vertices fun u v => decide (G.Adj u v)).card := by
  sorry


end Abrazo
