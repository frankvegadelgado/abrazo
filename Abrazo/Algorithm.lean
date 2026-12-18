module

public import Abrazo.Bipartite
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

/-- The result, matching and pruned matching cover of the Varela 0.3.8 reference run. -/
def referenceVarelaRun (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (swapBudget foldBudget : ℕ) : Finset V × Finset (V × V) × Finset V :=
  let M := greedyMatching vertices fun u v => decide (G.Adj u v)
  let improved := runImprovers G vertices (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c9Candidate G vertices 8) swapBudget M.card
  let matched := prune G vertices (matchingEndpoints M)
  (chooseSmaller G improved matched, M, matched)

def referenceVarela (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (swapBudget foldBudget : ℕ) : Finset V :=
  (referenceVarelaRun G vertices swapBudget foldBudget).1

private theorem referenceVarela_properties (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    let M := greedyMatching vertices fun u v => decide (G.Adj u v)
    IsMinimalCover G (referenceVarela G vertices swapBudget foldBudget) ∧
      (referenceVarela G vertices swapBudget foldBudget).card ≤ (c9Candidate G vertices 8).card ∧
      (referenceVarela G vertices swapBudget foldBudget).card ≤
        (prune G vertices (matchingEndpoints M)).card := by
  let M := greedyMatching vertices fun u v => decide (G.Adj u v)
  have hImproved := runImprovers_spec G vertices complete (consensusSolver vertices foldBudget)
    (reductionCandidate G vertices foldBudget) (c9Candidate G vertices 8) swapBudget M.card
    (c9Candidate_cover G vertices 8)
  have hMatched := prune_isMinimalCover G vertices (matchingEndpoints M)
    (greedyMatching_spec G vertices complete).2 (fun v _ => complete v)
  have h1 := chooseSmaller_spec G _ _ hImproved.1 hMatched
  simp only [referenceVarela, referenceVarelaRun]
  exact ⟨h1.1, h1.2.1.trans hImproved.2, h1.2.2⟩

theorem referenceVarela_spec (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) :
    IsMinimalCover G (referenceVarela G vertices swapBudget foldBudget) ∧
      (referenceVarela G vertices swapBudget foldBudget).card ≤ (c9Candidate G vertices 8).card := by
  have h := referenceVarela_properties G vertices complete swapBudget foldBudget
  exact ⟨h.1, h.2.1⟩

theorem referenceVarela_class_certificate {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D) (part : V → I)
    (respects : ∀ u v, G.Adj u v → part u = part v) :
    let M := greedyMatching vertices fun u v => decide (G.Adj u v)
    let z := unprunedClassCount M (prune G vertices (matchingEndpoints M)) part
    M.card + z ≤ D.card ∧
      (referenceVarela G vertices swapBudget foldBudget).card + edgeClassCount G part + z ≤
        2 * D.card := by
  let M := greedyMatching vertices fun u v => decide (G.Adj u v)
  have hm := greedyMatching_spec G vertices complete
  have hMatched := prune_isMinimalCover G vertices (matchingEndpoints M) hm.2
    (fun v _ => complete v)
  have certificate := minimalMatchingCover_class_certificate G M _ D hm.1 hMatched
    (prune_subset_proof G vertices (matchingEndpoints M)) hD part respects
  have hSize := (referenceVarela_properties G vertices complete swapBudget foldBudget).2.2
  exact ⟨certificate.1, (Nat.add_le_add_right
    (Nat.add_le_add_right hSize (edgeClassCount G part)) _).trans certificate.2⟩

theorem referenceVarela_class_bound {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D) (part : V → I)
    (respects : ∀ u v, G.Adj u v → part u = part v) :
    (referenceVarela G vertices swapBudget foldBudget).card + edgeClassCount G part ≤ 2 * D.card :=
  (Nat.le_add_right _ _).trans
    (referenceVarela_class_certificate G vertices complete swapBudget foldBudget D hD part respects).2

theorem referenceVarela_component_certificate (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D) :
    let M := greedyMatching vertices fun u v => decide (G.Adj u v)
    let z := unprunedComponentCount G M (prune G vertices (matchingEndpoints M))
    M.card + z ≤ D.card ∧
      (referenceVarela G vertices swapBudget foldBudget).card + edgeComponentCount G + z ≤
        2 * D.card := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact referenceVarela_class_certificate G vertices complete swapBudget foldBudget D hD
    G.connectedComponentMk (fun _ _ edge => SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj edge)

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

theorem referenceVarela_ratio_of_pruning_count (G : SimpleGraph V)
    [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D)
    (size :
      let M := greedyMatching vertices fun u v => decide (G.Adj u v)
      D.card ≤ 1000000000 * (edgeComponentCount G +
        unprunedComponentCount G M (prune G vertices (matchingEndpoints M)))) :
    1000000000 * (referenceVarela G vertices swapBudget foldBudget).card ≤ 1999999999 * D.card := by
  have bound := (referenceVarela_component_certificate G vertices complete swapBudget foldBudget D hD).2
  exact target_ratio_of_class_bound (by simpa only [Nat.add_assoc] using bound) size

theorem referenceVarela_degree_bound (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (complete : ∀ v : V, v ∈ vertices) (swapBudget foldBudget : ℕ) (D : Finset V)
    (hD : IsCover G D) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    (referenceVarela G vertices swapBudget foldBudget).card ≤ Δ * D.card :=
  minimal_cover_ratio_proof G _ D Δ hΔ
    (referenceVarela_spec G vertices complete swapBudget foldBudget).1 hD

structure MatchingInfo where
  matchingSize : ℕ
  matchingCoverSize : ℕ
  r : ℕ
  z : ℕ

def MatchingInfo.lowerBound (report : MatchingInfo) : ℕ :=
  report.matchingSize + report.z

def MatchingInfo.ratioCertified (report : MatchingInfo) (coverSize : ℕ) : Bool :=
  decide (1000000000 * coverSize ≤ 1999999999 * report.lowerBound)

/-- The Varela 0.3.8 certificate for supplied component or partition labels. -/
def matchingInfoOnPartition {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (V × V)) (B : Finset V) (part : V → I) : MatchingInfo :=
  ⟨M.card, B.card, (M.image (fun e => part e.1)).card, unprunedClassCount M B part⟩

def referenceVarelaWithCertificate {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (swapBudget foldBudget : ℕ) (part : V → I) : Finset V × MatchingInfo :=
  let (C, M, B) := referenceVarelaRun G vertices swapBudget foldBudget
  (C, matchingInfoOnPartition M B part)

theorem referenceVarelaWithCertificate_spec {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D) (part : V → I)
    (respects : ∀ u v, G.Adj u v → part u = part v) :
    let (C, report) := referenceVarelaWithCertificate G vertices swapBudget foldBudget part
    report.lowerBound ≤ D.card ∧ C.card + report.r + report.z ≤ 2 * D.card := by
  have matching := greedyMatching_spec G vertices complete
  have count := card_matching_classes G _ part matching.1 matching.2 respects
  have bounds := referenceVarela_class_certificate G vertices complete swapBudget foldBudget D hD part respects
  simpa only [referenceVarelaWithCertificate, referenceVarela, referenceVarelaRun,
    matchingInfoOnPartition, MatchingInfo.lowerBound, count] using bounds

theorem referenceVarela_ratio_of_partition_certificate {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V) (complete : ∀ v : V, v ∈ vertices)
    (swapBudget foldBudget : ℕ) (D : Finset V) (hD : IsCover G D) (part : V → I)
    (respects : ∀ u v, G.Adj u v → part u = part v)
    (certified :
      let (C, report) := referenceVarelaWithCertificate G vertices swapBudget foldBudget part
      report.ratioCertified C.card = true) :
    1000000000 * (referenceVarela G vertices swapBudget foldBudget).card ≤ 1999999999 * D.card :=
  (of_decide_eq_true certified).trans
    (Nat.mul_le_mul_left _
      (referenceVarelaWithCertificate_spec G vertices complete swapBudget foldBudget D hD part respects).1)


end Abrazo
