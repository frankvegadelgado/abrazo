# Abrazo

Lean 4 formalization companion to **Varela** (strategy c9 bipartite layers + Salvador improvers).

## Contents

- `Abrazo/Varela.lean` — covers, pruning, minimal-cover ratio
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
