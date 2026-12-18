# Abrazo

Lean 4 formalization companion to the paper **Subexponential Algorithms for Unique Games and Varela on Reduction Images** (Varela 0.3.8).

## Contents

- `Abrazo/Hardness.lean` — composition with a subexponential Unique Games solver, its sparse 3-SAT form, the threshold rejection lemma, and the bounds for the reference implementation of Varela
- `Abrazo/Algorithm.lean` — executable reference pipeline (c9, c10, c11 and matching candidates), cover correctness, component bound
- `Abrazo/Bipartite.lean` and `Abrazo/Reduction.lean` — bounded matching, alternating covers, and degree/fold reductions
- `Abrazo/Varela.lean` — pruning, maximal independent sets, and the degree bound
- `Abrazo/Hitting.lean` — strategy c10: minimum-weight exact 2-hitting set (exactness, selection, optimality)
- `Abrazo/MatchingBound.lean` and `Abrazo/Strategies.lean` — matching bounds and improvers
- `Challenge.lean` / `Solution.lean` — comparator pair
- `doc/paper.tex` — manuscript

## Build

```bash
lake build
```

## Theorems (comparator)

- `Abrazo.ugc_implies_np_subexp`
- `Abrazo.ugc_implies_sparse_3sat_subexp`
- `Abrazo.output_above_threshold`
- `Abrazo.satisfiable_iff_cover`
