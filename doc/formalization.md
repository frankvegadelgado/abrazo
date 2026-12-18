# Formalization notes

The Challenge states four theorems and the Solution proves them in `Abrazo.Hardness` and `Abrazo.Sat`.

- `ugc_implies_np_subexp` composes the hardness reduction with a subexponential Unique Games solver. The size hypothesis on the reduction (`SizeBlowup`), the hardness implication and the existence of the solver are premises; the conclusion is subexponential time for SAT.
- `ugc_implies_sparse_3sat_subexp` derives the sparse 3-SAT form of the conclusion from the one for SAT.
- `satisfiable_iff_cover` (`Abrazo.Sat`) is the reduction from 3-SAT to vertex cover: a 3-CNF formula `φ` with `m` clauses is satisfiable if and only if the graph `clauseGraph φ` (a triangle per clause, an edge between every two occurrences of opposite literals) has a vertex cover with at most `2m` vertices.
- `output_above_threshold` shows that a vertex cover has more than `k` vertices whenever every vertex cover of the graph does.

`Abrazo.Hardness` also contains statements on `varelaAlgorithm`, the Lean reference implementation of Varela 0.3.8 on graphs on `Fin n`:

- `varelaAlgorithm_minimal`: the output is a minimal vertex cover.
- `varelaAlgorithm_bound`: `|C| + r ≤ 2 · |D|` for every vertex cover `D`, with `r` the number of connected components containing an edge.
- `varela_above_threshold_on_images`: on the images of a reduction, the output exceeds the threshold whenever every cover of the image does.

`Abrazo.referenceVarela` and `Abrazo.referenceVarelaC11` are executable Lean reference implementations. The vertex list supplies the tie-breaking order, and the cover theorems assume that the list contains every vertex. The reference implementation includes BFS majority cuts, bounded layer schedules, a greedy seed matching, batches of shortest augmenting paths, alternating covers, a bounded swap search, reduce-and-search with degree-zero, degree-one, triangle and degree-two fold rules, consensus forcing, the c10 hitting-set cover and the c11 cover. The final comparison keeps the smallest of the improved cover, the pruned maximal-matching cover, the c10 cover and the c11 cover.

The supporting modules prove that pruning preserves validity and gives minimal covers (`Abrazo.Varela`), the matching and component bounds (`Abrazo.MatchingBound`), the improver chain (`Abrazo.Strategies`), and the exactness and optimality of the c10 hitting set (`Abrazo.Hitting`). No equivalence with the Python code and no running time is established in Lean. The Lean files have not been built.
