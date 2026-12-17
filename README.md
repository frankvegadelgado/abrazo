# Abrazo: the Varela approximate vertex cover algorithm through 2-MINSAT

Abrazo is the Lean 4 support of version 0.3.3 of the
[Varela](https://pypi.org/project/varela) package. The algorithm creates a
variable x_u for each vertex u and the clauses (¬x_u ∨ x_v) and (¬x_v ∨ x_u)
for each edge (u, v), applies the semidefinite relaxation and random
hyperplane rounding for 2-MINSAT, selects the vertices whose variable is
true, repairs the uncovered edges in polynomial time, and removes redundant
vertices.

[The manuscript](doc/paper.tex) proves that the output C is a vertex cover
whose complement is a maximal independent set, that |C| ≤ Δ·τ(G) for
maximum degree Δ, that |C| ≤ |S| + 2·τ(G[V∖S]) for the selected set S, and
that the running time is O(m√n). It also reports the computed data of the
experiments of the package.

| Path | Purpose |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Standalone definitions and compared statements. |
| [Solution.lean](Solution.lean) | Proofs of the compared statements. |
| [Abrazo/Varela.lean](Abrazo/Varela.lean) | Clause count, vertex covers, repair, pruning, and the degree bound. |
| [comparator.json](comparator.json) | Challenge/Solution configuration and permitted axioms. |
| [formalization.yaml](formalization.yaml) | Provenance and paper-to-Lean correspondence. |
| [doc/formalization.md](doc/formalization.md) | Scope of the formal statements. |

The pinned Lean and Mathlib versions are both v4.35.0-rc2. The project uses
the Palomar Challenge/Solution structure.
