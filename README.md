# Abrazo

Lean 4 formalization companion to **Varela** (strategy c9 bipartite layers + Salvador improvers + the c10 exact 2-hitting-set strategy, version 0.3.8).

## Contents

- `Abrazo/Algorithm.lean` — executable c9 and improver pipeline, cover correctness, ratio certificate
- `Abrazo/Bipartite.lean` and `Abrazo/Reduction.lean` — bounded matching, alternating covers, and degree/fold reductions
- `Abrazo/Varela.lean` — pruning, maximal independent sets, and the degree bound
- `Abrazo/Hitting.lean` — strategy c10: minimum-weight exact 2-hitting set on the indexed edge sets (exactness, selection, optimality)
- `Abrazo/Algorithm.lean` — also strategy c11 (`c11Candidate`, `c11Improved`, `referenceVarelaC11`) with `|c11_improved| ≤ 2|M|` and the certificate equivalence (not built)
- `Abrazo/Hardness.lean` — conditional Khot–Regev implication and its almost-bipartite form (`ugc_implication_almostBipartite`)
- `Challenge.lean` / `Solution.lean` — comparator pair
- `doc/paper.tex` — manuscript with algorithm, TikZ pipeline (c9 hexagon), and computed data from `car/run_all.py`

## Build

```bash
lake build
```

## Theorems (comparator)

- `Abrazo.cover_compl_independent`
- `Abrazo.prune_subset`
- `Abrazo.prune_cover`
- `Abrazo.minimal_cover_ratio`
- `Abrazo.varela_cover_ratio`
- `Abrazo.idx_mem_hittingSet_iff`
- `Abrazo.hittingSet_exact`
- `Abrazo.hittingSet_optimal`
- `Abrazo.leafWeight_regular`
- `Abrazo.hittingSelected_regular`
- `Abrazo.hittingSelected_completeBipartite`
