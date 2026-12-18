# Formalization notes

The Challenge states two theorems and the Solution proves them in `Abrazo.Hardness`.

- `ugc_implies_np_subexp` composes the hardness reduction with a subexponential Unique Games solver. The size hypothesis on the reduction (`SizeBlowup`), the hardness implication and the existence of the solver are premises; the conclusion is subexponential time for SAT.
- `ugc_implies_sparse_3sat_subexp` derives the sparse 3-SAT form of the conclusion from the one for SAT.

`Abrazo.Hardness` also contains statements on `varelaAlgorithm`, the Lean reference model of Varela 0.3.8 on graphs on `Fin n`:

- `varelaAlgorithm_minimal`: the output is a minimal vertex cover.
- `varelaAlgorithm_bound`: `|C| + r ≤ 2 · |D|` for every vertex cover `D`, with `r` the number of connected components containing an edge.
- `varela_above_threshold_on_images`: on the images of a reduction, the output exceeds the threshold whenever every cover of the image does.

`Abrazo.referenceVarela` is the executable Lean reference implementation. The vertex list supplies the tie-breaking order, and the cover theorems assume that the list contains every vertex. The reference implementation includes BFS majority cuts, bounded layer schedules, a greedy seed matching, batches of shortest augmenting paths, alternating covers, a bounded swap search, reduce-and-search with degree-zero, degree-one, triangle and degree-two fold rules, and consensus forcing. The final comparison keeps the smaller of the improved cover and the pruned maximal-matching cover.

The main certificate is `referenceVarela_component_certificate`. It proves `|M| + z ≤ |D|` and `|C| + r + z ≤ 2|D|` for every cover `D`, where `M` is the maximal matching, `r` counts components with an edge, and `z` counts those whose matching endpoints all survive pruning. The executable entry point `referenceVarelaWithCertificate` takes component labels and returns the cover and a `MatchingInfo` report. Python computes the labels itself and exposes the same fields through the optional `info` dictionary.
