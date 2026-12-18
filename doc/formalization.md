# Formalization notes

Varela 0.3.3 computes a vertex cover by strategy **c9** (bipartite layers) followed by the improver chain (local search, reduce-and-search, consensus forcing). The Lean development formalizes the **post-processing** shared by every cover:

1. The complement of a vertex cover is an independent set.
2. One pruning pass never adds vertices and preserves the cover property.
3. A *minimal* cover (every vertex has a neighbour outside the cover) satisfies `|C| ≤ 1.999999 · τ(G)`.
4. The pruned Varela cover remains a vertex cover and a subset of the pre-prune cover.

The layer construction and improvers are validated by the `car/` experiment suite rather than by Lean proofs in this revision.