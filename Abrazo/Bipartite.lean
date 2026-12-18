module

public import Abrazo.Strategies

@[expose] public section

namespace Abrazo

section

variable {V : Type} [DecidableEq V]

abbrev Partners (V : Type) := List (V × Option V)

def partnerOf (mate : Partners V) (v : V) : Option V :=
  (mate.lookup v).join

def pairVertices (mate : Partners V) (u v : V) : Partners V :=
  mate.map fun (x, old) => (x, if x = u then some v else if x = v then some u else old)

/-- Reassign partners along an augmenting path, starting at a free vertex. -/
def augmentMatching (mate : Partners V) : List V → Partners V
  | u :: v :: rest => augmentMatching (pairVertices mate u v) rest
  | _ => mate

/-- Exhaustive breadth-first reference implementation of one batch of shortest
augmenting paths. A path is stored in reverse order while expanding the frontier. -/
def shortestAugmentingPaths (vertices : List V) (adj : V → V → Bool) (top : V → Bool)
    (mate : Partners V) : ℕ → List (List V) → List (List V)
  | 0, _ => []
  | fuel + 1, paths =>
    let complete := paths.filter fun path =>
      path.head?.any fun v => !top v && (partnerOf mate v).isNone
    if !complete.isEmpty then complete.map List.reverse
    else if paths.isEmpty then []
    else
      let extended := paths.flatMap fun path =>
        match path with
        | [] => []
        | u :: _ =>
          (vertices.filter fun v =>
            adj u v && !path.contains v &&
              if top u then partnerOf mate u != some v else partnerOf mate u == some v).map (· :: path)
      shortestAugmentingPaths vertices adj top mate fuel extended

/-- Apply a maximal vertex-disjoint batch of shortest augmenting paths. -/
def augmentPhase (vertices : List V) (adj : V → V → Bool) (top : V → Bool)
    (mate : Partners V) : Partners V :=
  let roots := (vertices.filter fun v => top v && (partnerOf mate v).isNone).map fun v => [v]
  let paths := shortestAugmentingPaths vertices adj top mate vertices.length roots
  (paths.foldl (fun (current, used) path =>
    if path.any (· ∈ used) then (current, used)
    else (augmentMatching current path, used ∪ path.toFinset)) (mate, (∅ : Finset V))).1

/-- Greedy maximal seed matching followed by a fixed number of augmenting phases. -/
def boundedBipartiteMatching (vertices : List V) (adj : V → V → Bool) (top : V → Bool)
    (phases : ℕ) : Partners V :=
  let seed := vertices.foldl (fun mate u =>
    if top u && (partnerOf mate u).isNone then
      match vertices.find? (fun v => adj u v && !top v && (partnerOf mate v).isNone) with
      | some v => pairVertices mate u v
      | none => mate
    else mate) (vertices.map (·, none))
  (List.range phases).foldl (fun mate _ => augmentPhase vertices adj top mate) seed

end

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The alternating reachability cover with an optional retained top frontier.
The empty frontier yields the ordinary Kőnig cover. -/
def alternatingCover (top reached frontier : Finset V) : Finset V :=
  (top \ reached) ∪ (reached \ top) ∪ frontier

omit [Fintype V] in
theorem alternatingCover_valid (G : SimpleGraph V) (top reached frontier : Finset V)
    (bipartite : ∀ u v, G.Adj u v → (u ∈ top ↔ v ∉ top))
    (closed : ∀ u v, G.Adj u v → u ∈ top → u ∈ reached → u ∉ frontier → v ∈ reached) :
    IsCover G (alternatingCover top reached frontier) := by
  have directed : ∀ u v, G.Adj u v → u ∈ top →
      u ∈ alternatingCover top reached frontier ∨ v ∈ alternatingCover top reached frontier := by
    intro u v h ht
    by_cases hf : u ∈ frontier
    · exact Or.inl (Finset.mem_union_right _ hf)
    by_cases hr : u ∈ reached
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨closed u v h ht hr hf, (bipartite u v h).mp ht⟩)))
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨ht, hr⟩)))
  intro u v h
  by_cases hu : u ∈ top
  · exact directed u v h hu
  · exact (directed v u (G.adj_symm h) ((bipartite v u (G.adj_symm h)).mpr hu)).symm

/-- Generate truncated covers for the requested number of depths and one full
alternating-reachability cover. -/
def alternatingCandidates (G : SimpleGraph V) [DecidableRel G.Adj] (top : Finset V)
    (mate : V → Option V) (truncations : ℕ) : List (Finset V) :=
  let roots := top.filter (fun v => (mate v).isNone)
  let (reached, _, candidates) := (List.range (Fintype.card V)).foldl
    (fun (seen, fringe, candidates) depth =>
      let bottom := (Finset.univ \ (seen ∪ top)).filter fun v =>
        ∃ u ∈ fringe, G.Adj u v ∧ mate u ≠ some v
      let next := (top \ seen).filter fun u => ∃ v ∈ bottom, mate v = some u
      let reached := seen ∪ bottom ∪ next
      let out := if depth < truncations then alternatingCover top reached next :: candidates
        else candidates
      (reached, next, out)) (roots, roots, [])
  alternatingCover top reached ∅ :: candidates

/-- Try the alternating cover construction from both sides. The cover checks
also make this a total solver when called with an invalid bipartition. -/
def bipartiteCandidate (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (colour : V → Bool) (phases : ℕ) : Finset V :=
  let mate := boundedBipartiteMatching vertices.dedup (fun u v => decide (G.Adj u v)) colour phases
  let top := Finset.univ.filter fun v => colour v
  let bottom := Finset.univ \ top
  let candidates := alternatingCandidates G top (partnerOf mate) (phases + 1) ++
    alternatingCandidates G bottom (partnerOf mate) (phases + 1)
  candidates.foldl (acceptCover G) Finset.univ

theorem bipartiteCandidate_cover (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : List V)
    (colour : V → Bool) (phases : ℕ) : IsCover G (bipartiteCandidate G vertices colour phases) := by
  unfold bipartiteCandidate
  suffices ∀ (candidates : List (Finset V)) (C : Finset V),
      IsCover G C → IsCover G (candidates.foldl (acceptCover G) C) from
    this _ _ (fun _ _ _ => Or.inl (Finset.mem_univ _))
  intro candidates
  induction candidates with
  | nil => exact fun _ h => h
  | cons candidate rest ih =>
    intro C h
    exact ih _ (acceptCover_spec G C candidate h).1

end Abrazo
