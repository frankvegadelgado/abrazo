# Formalization notes

Clause3 stores three variable names and a common polarity. Source clauses
are indexed by Fin m. The paper assumes distinct variables within a source
clause for the cited hardness theorem. The gadget identities also hold if
variable names repeat. Original variables use the left side of a sum type.
The right side is indexed by source clause position for the unrestricted
weighted and classical gadgets. The monotone weighted and Horn gadgets
also index by private variable number. For source weight W, Lean uses
eight occurrences of weight W/2 for the unrestricted target and ten for
the monotone target. The manuscript combines identical entries.

| Compared declaration | Mathematical statement |
| --- | --- |
| Abrazo.raw_monotone | Every binary clause of the ten-clause block has matching literal signs. |
| Abrazo.raw_not_horn | Each ten-clause block contains a non-Horn clause. |
| Abrazo.raw_optimum | The classical ten-clause blocks are monotone and the unweighted target optimum is 6m + k. |
| Abrazo.thm_main | The weighted unrestricted target optimum is (5/2)M + k for nonnegative rational weights of total M. |
| Abrazo.monotone_optimum | The weighted blocks are monotone and the target optimum is (7/2)M + k. |
| Abrazo.horn_optimum | Every nine-clause block is Horn and the Horn instance has optimum 6m + k. |
| Abrazo.gap_separation | For rational ρ > 27/28, some positive rational ε satisfies 5/2 + (7/8 + ε) < (7/2)ρ. |
| Abrazo.monotone_gap_separation | For rational ρ > 35/36, some positive rational ε satisfies 7/2 + (7/8 + ε) < (9/2)ρ. |
| Abrazo.shared_nae_clause | Adding one positive anchor preserves truth under the decoder. |
| Abrazo.shared_nae_weighted_score | The translation preserves the satisfied weight of any weighted clause list. |
| Abrazo.shared_nae_optimum | The original and translated weighted block lists have identical optima. |
| Abrazo.shared_nae_from_three | The two composed shared-anchor instances have optima (5/2)M + k and (7/2)M + k. |
| Abrazo.cyclic_min_score | Satisfied weight of the cyclic clause list is three times the source weight minus the NAE score. |
| Abrazo.cyclic_min_from_three | The composed instances have minima (19/2)M − k and (23/2)M − k. |
| Abrazo.cyclic_min_ratio | A NAE ratio ρ yields a cyclic MIN-2SAT factor 1 + (1 − ρ)/2. |
| Abrazo.cyclic_nae_ratio | A cyclic MIN-2SAT factor α yields a NAE ratio at least 4 − 3α when the NAE optimum is at least three quarters of total weight. |
| Abrazo.cyclic_min_gap, Abrazo.cyclic_monotone_min_gap | Factors strictly below 69/68 and 85/84 separate the respective composed gaps. |

The optimum results give a universal upper bound and an assignment
attaining it. The manuscript uses these facts, the rational separation and
the cited Guruswami–Khot promise hardness for the complexity conclusion in
Theorem thm-main. The manuscript also proves the directed-cut representation.
The integer certificate for optimality among strict weighted gadgets is
checked separately by scripts/verify-monotone-gadget.mjs.
