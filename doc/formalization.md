# Formalization notes

Graphs are Mathlib `SimpleGraph V` on a finite vertex type with decidable
adjacency. Covers are `Finset V`. The 2-MINSAT instance is represented by a
list of edges `List (V × V)`; an assignment is a function `V → Bool`.
`IsMinimalCover G C` states that `C` is a vertex cover and every vertex of
`C` has a neighbour outside `C`. `prune G l C` visits the vertices of the
list `l` once and removes a vertex when all its neighbours are in the
current set. `varelaCover G l S R` is `prune G l (S ∪ R)`.

| Compared declaration | Mathematical statement |
| --- | --- |
| Abrazo.minsat_score | The clauses (¬x_u ∨ x_v), (¬x_v ∨ x_u) over an edge list satisfy m plus the number of edges with equal endpoint values (Lemma lem:score). |
| Abrazo.repair_cover | If R covers every edge with both endpoints outside S, then S ∪ R is a vertex cover (Lemma lem:repair). |
| Abrazo.cover_compl_independent | No edge joins two vertices outside a vertex cover. |
| Abrazo.prune_minimal | One pruning pass over a list containing every vertex of a cover C returns a subset of C that is a cover in which every vertex has a neighbour outside (Lemma lem:prune). |
| Abrazo.minimal_cover_ratio | A cover whose vertices all have a neighbour outside has size at most Δ times the size of any cover, when every degree is at most Δ (Lemma lem:minimal). |
| Abrazo.thm_main | The set varelaCover G l S R satisfies the two previous properties (Theorem thm-main, statements 1 and 2). |

The semidefinite relaxation, the random hyperplane rounding, the size bound
of the repair set, the star example, and the running time are proved in the
manuscript and are not formalized. The solver, its pseudo-random choices and
the computed data are outside the formalization.
