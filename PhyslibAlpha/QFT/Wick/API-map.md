# Wick contractions and diagram symmetry factors

## Abstract (Alpha)

A quartic vertex joined to two named external legs admits twelve contractions
when its other two fields contract with each other. Drawing the resulting tadpole
only once can hide the factor of twelve that combines with the vertex factorial.
Labelling each occurrence of a field keeps this multiplicity visible.
For a prescribed list of interaction vertices, the complete pairings give labelled graphs
that can be selected by connectivity and loop order. A choice of allowed permutations
determines which labellings represent one diagram and how its symmetry factor enters the sum.

## Content (Alpha)

A partial contraction pairs disjoint positions in a word of fields. Its partner map is
an involution whose fixed points are the uncontracted positions. A pair must pass the
eligibility test in both directions. The enumeration produces each eligible partial
contraction exactly once. [1] The resulting maps correspond bijectively to Physlib's
eligible Wick contractions, with the fixed points giving the normal-ordered remainder. [2]

For a field specification, one can exclude pairs of different statistics during
enumeration. The surviving contractions are precisely those that respect the grading.
Each term combines a Wick sign, a product of time contractions and a normal-ordered
product of the remaining fields. Summing these terms in the Wick algebra gives the
time-ordered product of the original word. [3][4]

A full contraction leaves no fixed points. Direct enumeration gives every eligible
full contraction once. [5] Removing partial contractions with unpaired fields gives
the same list up to permutation. [6] With unrestricted pairing, a word of positive
even length n admits (n − 1)!! full contractions. A word of odd length admits none. [7]

For a graph with prescribed insertions, the word starts with the external fields,
followed by the fields of each vertex in order. External legs attach to interaction
vertices. Normal ordering forbids contractions within a vertex. [8] One can also
allow two different positions at the same vertex to contract, producing one internal
line. Turning off this option recovers the normal-ordered list in its original order. [9]

Connectivity requires an internal line across every nontrivial cut of the interaction
vertices. For V > 0 vertices and I internal lines, the selection rule at loop order L
is I + 1 = V + L. Trees have L = 0. [10] The earlier endpoint of a pair represents
the line. The graph retains one edge per pair, including parallel
lines. [11][12] Forgetting positions within a vertex can yield repeated edge lists.
Keeping these repetitions preserves the multiplicity of the labelled contractions. [13]

In contour perturbation theory {1}, the exchange sign for reversing the operators on
one line enters the lesser propagator. [14] The Wick sign of a complete contraction
depends on the original word and pairing. Attaching this sign before forgetting the
positions gives a signed list whose projection recovers the graph list in order. [15]

To identify labellings of the same diagram {2}, choose a finite group G of allowed
slot permutations. Conjugating the partner map by a permutation moves both ends of
every pair. The resulting orbit is the diagram. [16] Its symmetry factor S counts
the elements of G that preserve the pairing. Every representative gives the same S,
and the number of distinct labellings times S equals the order of G. [17]

The first listed contraction in each orbit supplies a representative. If the set of
listed contractions is closed under the action, the represented orbits
partition it. [18] Suppose the weight takes values in a field of characteristic zero
and is constant on each orbit. Summing over distinct labelled contractions and dividing
by the order of G then gives the sum over representatives of each weight divided by
its own symmetry factor. [19][20]

Permuting identical slots at fixed sites preserves the loop count and all cut tests,
so the selected set is closed under such exchanges. [21]

The slot group fixes named external legs, preserves field labels and moves a vertex
as a whole to a vertex of the same type. It acts faithfully and preserves the selected
contractions at every loop order. Its stabilizer counts the actual automorphisms. [22]
For integrable weights, a measure-preserving change of variables that identifies
relabellings almost everywhere suffices to combine their integrals. [23]
At a single normal-ordered vertex with m identical fields and m compatible external
legs, all m! assignments yield the same star in external order. [24]

A normalized vacuum functional that kills nonempty normal products and factors out
one time contraction reduces the ordered word to signed products of two-point
functions. [25] For four odd fields the direct and nested pairs have positive signs
and the crossed pair has a negative sign. [26] Ordering each line by its earlier
slot gives the same product as the native contraction sets. [27]

## Lean References

1. PhyslibAlpha/QFT/Wick/Partial.lean — `partialPairings`, `mem_partialPairings`,
   `partialPairings_nodup`
2. PhyslibAlpha/QFT/Wick/PartialWickEquiv.lean — `partialWickEquiv`, `mem_uncontracted_iff`
3. PhyslibAlpha/QFT/Wick/WickTerms.lean — `sameStatistic`,
   `mem_partialPairings_sameStatistic`, `wickTerms`, `wickTerms_sum`
4. Physlib/QFT/PerturbationTheory/WickAlgebra/WickTerm.lean — `wickTerm`
5. PhyslibAlpha/QFT/Wick/Pairing.lean — `pairings`, `mem_pairings`, `pairings_nodup`
6. PhyslibAlpha/QFT/Wick/Partial.lean — `pairings_perm_filter_partialPairings`
7. PhyslibAlpha/QFT/Wick/WickEquiv.lean — `wickEquiv`, `unrestrictedEquiv`,
   `length_pairings_eq_card_isFull`, `length_pairings_of_even`, `length_pairings_of_odd`
8. PhyslibAlpha/QFT/Wick/Word.lean — `Slot`, `word`, `compatible`
9. PhyslibAlpha/QFT/Wick/Interaction.lean — `PairingRule`, `allowed`, `select`,
   `mem_select`, `select_normal`
10. PhyslibAlpha/QFT/Wick/Contractions.lean — `lines`, `line_once`, `internal`, `connected_iff`, `mem_contractions`,
    `contractions_nodup`, `mem_trees`, `two_mul_length_lines`
11. PhyslibAlpha/QFT/Wick/Graph.lean — `graph`
12. PhyslibAlpha/QFT/Wick/Interaction.lean — `PairingRule.length_graph`
13. PhyslibAlpha/QFT/Wick/Graph.lean — `loopGraphs`, `weighted`, `weighted_eq_map_loopGraphs`
14. PhyslibAlpha/QFT/InIn/FieldEvaluation.lean — `gradedPropagator_eq_propagator_exchangeSign`
15. PhyslibAlpha/QFT/Wick/Statistics.lean — `signedGraphs`, `map_snd_signedGraphs_eq_loopGraphs`
16. PhyslibAlpha/QFT/Wick/Symmetry.lean — `relabel`, `diagram`, `diagram_eq_iff`
17. PhyslibAlpha/QFT/Wick/Symmetry.lean — `symmetryFactor`, `symmetryFactor_eq_of_mem`,
    `card_diagram_mul_symmetryFactor`
18. PhyslibAlpha/QFT/Wick/DiagramSum.lean — `diagramRepresentatives`,
    `existsUnique_representative`, `biUnion_diagramRepresentatives`,
    `pairwiseDisjoint_diagramRepresentatives`
19. PhyslibAlpha/QFT/Wick/Symmetry.lean — `diagram_weight`
20. PhyslibAlpha/QFT/Wick/DiagramSum.lean — `sum_diagram_weights`
21. PhyslibAlpha/QFT/Wick/Relabel.lean — `countP_internal_eq`, `permute_vertices_mem_select`,
    `permute_mem_select`, `relabel_mem_select`, `PairingRule.sum_diagram_weights`
22. PhyslibAlpha/QFT/Wick/Automorphism.lean — `slotSymmetries`, `card_automorphisms`,
    `PairingRule.slotSymmetries_mem_select`, `PairingRule.sum_automorphism_weights`
23. PhyslibAlpha/QFT/Wick/IntegratedWeight.lean — `PairingRule.integral_sum_automorphism_weights`
24. PhyslibAlpha/QFT/Wick/Star.lean — `graphs_star`
25. PhyslibAlpha/QFT/Wick/Vacuum.lean — `Vacuum.timeOrder_eq_sum`, `Vacuum.timeOrder_eq_pairings`
26. PhyslibAlpha/QFT/Wick/FourPoint.lean — `Vacuum.fourPoint`
27. PhyslibAlpha/QFT/Wick/LineProduct.lean — `prod_lines_field`

## References

1. Xingang Chen, Yi Wang and Zhong-Zhi Xianyu, Schwinger-Keldysh Diagrammatics for
   Primordial Perturbations, Section 2.3.1, https://arxiv.org/pdf/1703.10166v2#page=13
2. Feynman diagrams API map, Physlib/QFT/PerturbationTheory/FeynmanDiagrams/API-map.md
