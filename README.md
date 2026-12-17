# Abrazo: A clause reduction from monotone MAX-3SAT to MAX-2SAT

Abrazo formalizes a reduction from weighted monotone MAX-3SAT to weighted
MAX-2SAT. The gadget uses one private variable per source clause and gives
target optimum (5/2)M + OPT(F), where M is the total source weight. The
monotone-target variant uses two private variables and gives
(7/2)M + OPT(F). An integer certificate establishes optimality among strict
monotone gadgets.

[The manuscript](doc/paper.tex) combines this identity with the
Guruswami–Khot gap in Theorem thm-main. A deterministic polynomial-time
approximation ratio strictly above 27/28 on the constructed instances would
imply P = NP without the Unique Games Conjecture. The manuscript also gives
a directed-cut representation that doubles the monotone-target objective,
whose transfer threshold is 35/36.

Appending one shared variable to each binary clause gives an exact weighted
MAX-NAE-3SAT representation. The decoder keeps the original variable values
when the anchor is false and complements them when it is true. The resulting
families inherit the 27/28 and 35/36 hardness bounds.

Replacing each NAE clause by three cyclic implications turns minimising the
weight of satisfied MIN-2SAT clauses into maximising the NAE score. The
composed ordered families have minimisation factors 69/68 and 85/84 without
UGC, with matching hardness below these factors.

| Path | Purpose |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Standalone definitions and compared statements. |
| [Solution.lean](Solution.lean) | Proofs of the compared statements. |
| [Abrazo/Reduction.lean](Abrazo/Reduction.lean) | Semantics, reductions, and supporting proofs. |
| [Abrazo/SharedNAE.lean](Abrazo/SharedNAE.lean) | Shared-anchor MAX-NAE-3SAT translation and score preservation. |
| [Abrazo/CyclicMin.lean](Abrazo/CyclicMin.lean) | Cyclic MIN-2SAT translation, minimum costs, and approximation inequalities. |
| [comparator.json](comparator.json) | Challenge/Solution configuration and permitted axioms. |
| [formalization.yaml](formalization.yaml) | Provenance and paper-to-Lean correspondence. |
| [doc/formalization.md](doc/formalization.md) | Scope of the formal statements. |
| [scripts/verify-monotone-gadget.mjs](scripts/verify-monotone-gadget.mjs) | Integer certificate and gadget score verifier. |

The pinned Lean and Mathlib versions are both v4.35.0-rc2. The project uses
the Palomar Challenge/Solution structure.
