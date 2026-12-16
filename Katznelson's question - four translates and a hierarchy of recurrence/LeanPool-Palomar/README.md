# Katznelson’s question: four translates and a hierarchy of recurrence

**Lean 4 certificate for review.** This is a companion to the 44-page manuscript dated 15 December 2026. It includes proofs for all 20 numbered mathematical results, with separate unconditional entry points for Theorems A and B and the three separations in Corollary 14.1. It has not undergone an independent review.

## Theorem index

All names below are relative to `Katznelson`. Positions in sequences start at zero. The statement of a theorem in Lean, including its assumptions, is authoritative for this certificate.

| Manuscript | Status | Lean names | Scope |
|---|---|---|---|
| Proposition 1.1 (p. 3, TeX 202) | Proved | `three_colors`, `Bohr.no_three`, `System.cover_return`, `System.cover_translate_return`, `Paper.three_cover` | Single character, signed shifts, and covers of size at most three. |
| Theorem A (p. 4, TeX 220) | Proved | `theoremA`, `Submission.sharp`, `Paper.four_translates`, `Paper.every_sequence` | Bohr recurrence in the positive multiples of four with a strictly ergodic binary witness. Includes the exact chromatic number and uniform word frequencies. |
| Theorem B (p. 4, TeX 252) | Proved | `theoremB`, `Submission.boundaries`, `Routing.Layout.necessary`, `Refresh.moments`, `Paper.prescription` | All nonempty closed profile sets: a cardinal lower bound on every minimal obstruction and a binary witness with exactly the prescribed topological ergodic boundary. No external diagram or averaging assumption. |
| Proposition 2.1 (p. 5, TeX 325) | Proved | `dictionary`, `Paper.fixed_colors`, `Paper.difference_question`, `Paper.coloring_question` | Topological, syndetic-difference and chromatic recurrence. Also the fixed-color and complement reformulations. |
| Lemma 2.2 (p. 6, TeX 389) | Proved | `coding`, `coding_preserving` | Includes the fixed finite translate cover when the boundary is null. |
| Proposition 3.1 (p. 8, TeX 489) | Proved | `folner`, `Paper.folner_density`, `Paper.positive_iff`, `Paper.zero_iff` | The exceptional part of a basic Bohr neighborhood has upper Banach density zero. Includes the limsup of suprema over intervals. |
| Corollary 4.1 (p. 11, TeX 771) | Proved | `exact_minima` | Both finite and infinite minima. |
| Lemma 5.1 (p. 12, TeX 822) | Proved | `FiniteRotation.finite_rotations`, `Paper.rotations_complex` | The Lean proof works for all orders at least two. |
| Lemma 5.2 (p. 13, TeX 878) | Proved | `Spacer.spacer` | Uniform translates coupled to Haar measure. |
| Proposition 6.1 (p. 15, TeX 991) | Proved | `Tower.Chain.unique` | Unique invariant probability on the compact tower. |
| Corollary 7.1 (p. 15, TeX 1056) | Proved | `exceptional`, `Paper.every_pattern`, `Paper.with_frequencies` | Uniform recurrence, all finite-pattern frequencies and exceptional differences. |
| Lemma 8.1 (p. 17, TeX 1154) | Proved | `Archive.cross` | Disjointness of the two limiting graph relations. |
| Proposition 8.2 (p. 18, TeX 1206) | Proved | `force`, `force_cardinal`, `Paper.forced_support` | The diagram is a hypothesis here. The conclusion includes topological support of the graph laws, not just an almost-everywhere assertion. |
| Lemma 10.1 (p. 22, TeX 1532) | Proved | `Carry.carry_test`, `Carry.low`, `Carry.high`, `Carry.quiet_extra`, `Routing.signed_record`, `Routing.separated_records`, `Routing.absolute_records` | Signed mixed radix moves, either order, all unintended digits and truncation. The bounds on the designated places are explicit. |
| Lemma 11.1 (p. 25, TeX 1755) | Proved | `Routing.color_lemma`, `Routing.encodes`, `Palette.Canvas.single`, `Palette.Canvas.proper` | Both conclusions for all integers and every cutoff containing the records. Includes signed differences, the carry test, actual digit addresses and gates. |
| Lemma 13.1 (p. 30, TeX 2100) | Proved | `Routing.Layout.read_limit`, `Reading.Reader.read_limit`, `Routing.Layout.scan`, `Routing.Layout.counts` | The reader and the graph-law limit at prescribed eventual profiles for every invariant measure on the constructed model. No uniqueness premise. |
| Corollary 14.1 (p. 32, TeX 2211) | Proved | `finite_step`, `countable_step`, `cantor_step`, `Examples.printed_finite`, `Examples.printed_limit`, `Examples.printed_all` | The three separations, both abstractly and for the printed schedules. The countable boundary includes its limit. In the last case every minimal obstruction has continuum many ergodic probabilities. |
| Lemma A.1 (p. 32, TeX 2252) | Proved | `Sphere.cyclic_sphere`, `Paper.cyclic_complex` | A power of the requested order, via a direct homotopy. |
| Lemma B.1 (p. 33, TeX 2320) | Proved | `Hamming.uniform_exception` | All admissible exception budgets, via finite cochains instead of Dold. |
| Lemma C.1 (p. 36, TeX 2476) | Proved | `Switches.simultaneous`, `Switches.Kit.horizontal`, `Switches.Kit.high`, `Switches.Kit.high_rev`, `Switches.Kit.vertical`, `Switches.Kit.protected_step`, `Switches.Push.lateral`, `Switches.return_turn`, `Channels.product_result`, `Paper.local_rank`, `Paper.phase_step`, `Paper.inverse_step`, `Paper.later`, `Paper.vertical_guard`, `Paper.vertical_values`, `Paper.horizontal_values`, `Paper.antipode`, `Channels.common_max`, `Paper.local_data`, `Paper.no_weight`, `Paper.common_band` | One finite rank for all channels, orders, precisions and forbidden factors. Includes the two conditional rarity estimates, motion controls, and common-band spectral and independence bounds. |

## Worked examples

* Section 3, TeX 659: `Paper.interpolation_example` is the interpolation argument credited to J. T. Griesmer (Proposition 2.3 in [Special cases and equivalent forms of Katznelson’s problem on recurrence](https://doi.org/10.1007/s00605-022-01770-6)). The hypothesis uses almost periodicity in the form of uniform approximation by trigonometric polynomials.
* Section 12 and Appendix C, TeX 2006 and 2765: `Paper.frontier_index`, `Paper.probe_number` and `Paper.symmetric_bound` check the index and parameter illustrations. The proof of Lemma C.1 itself uses another route.
* Sections 4 and 8: `Examples.single_distance`, `Examples.three_distances`, `Reading.odd_profile`, `Examples.printed_eight`, `Examples.seconds`, and `Examples.thirds`.
* Section 14: `Examples.finite_words`, `Examples.limit_words`, `Examples.all_words`, `Examples.table_counts`, `Examples.lexicographic`, `Examples.four_batch`, `Examples.fourth`, and `Examples.separating_sets`. The queue enumerates every admissible prefix once per stage, in lexicographic order, and extends by zeros. `Examples.actual_four` checks 0100 at the four active ranks. `Examples.proper_size` counts the retained roles and `Examples.exact_prescription` verifies prescription after the unused roles are removed.

## Statements for direct comparison

* **Theorem A (p. 4).** In `Paper.four_translates` the set is the actual one-cylinder, the four inverse iterates are indexed by `Fin 4`, and the witness has exactly one invariant probability. `Paper.every_sequence` gives the common frequencies, uniformly in the point of the same subshift and the starting position.
* **Theorem B (p. 4).** `Paper.prescription` uses a homeomorphism and the standard Mathlib `Ergodic` condition. The map in the universal part is an **injection of sets**, with no continuity requirement. It is the **constructed subshift** whose ergodic probabilities have the prescribed topology. The universal conclusion is not a topological embedding assertion.
* **Introduction and Sections 2–3.** `Paper.hierarchy` proves (1.1) as one statement. `Rotations.bohr_iff` and `Paper.equicontinuous_iff` identify the rotation and equicontinuous tests. The latter uses `Paper.second_difference` instead of classifying equicontinuous systems. `Paper.fixed_colors` distinguishes an open cover by different sets from translates of one set. `Paper.difference_question` and `Paper.coloring_question` give the two complement reformulations. `Paper.folner_density` uses the supremum over translates before the limsup in the length.
* **Appendix C (pp. 36–37).** `Paper.local_rank` gives the three numerical probability inequalities. For the same data see `Paper.local_data`, `Paper.horizontal_values`, `Paper.antipode`, `Paper.vertical_values`, `Paper.vertical_guard`, and `Paper.no_weight`. The last statement includes independence of the entire gate from an input of zero weight. `Paper.common_band` specializes the product result to the actual ranks: their channel sets may vary, the selected band count agrees and the samples are conditionally independent.

## Reading the formalization

Start with `Katznelson/Defs.lean`, `Dynamics.lean`, `Binary.lean`, and `Statements.lean` in the modular project. Distances are positive naturals by convention. An action is indexed by the integers. Minimality is stated on the underlying compact metrizable space, and probabilities are Borel probabilities in the topology of weak convergence. `System.ergodic_iff` identifies the predicate with Mathlib ergodicity. `Boundary` is the space of ergodic probabilities, not the set of all invariant measures. `Four` uses the actual consecutive translates 0 through 3 of the one-cylinder.

`TheoremA.lean` assembles the four-translate proof. Its finite input goes through `FiniteInput`, `Sphere`, and `Spacer`. The inverse-limit and averaging argument ends in `UniqueTower`. The quantitative corollaries use `Tests`, `Terminal`, and `Exception`. For Appendix B, follow `Cochain` → `Prism` → `Contracts` → `Chart` → `Descent`, then the array argument in `Wall` through `Hamming`. Appendix B is a discrete replacement proof, not a formalization of the general Dold theorem.

For Appendix C, the witness in `Switches.simultaneous` is a single `Kit` (defined in `SwitchKit`), with one `Channel` per index. Read `Slide`, `Push` and `Lift` together with `Kit.high`, `Kit.high_rev` and `Kit.protected_step` for orientations and endpoint guards. Angles use `crest`, the maximum of earlier statuses or zero. We use a clipped cutoff peaking at the first status at least 3/2. Unit phases are stored in the circle and act by `Spin.rot`; `spin_dist` is the chord identity. Rarity uses finite-count inequalities over arbitrary subsets of an event. `Channels.product_result` takes any upper bound for the participating tolerances, including their maximum. The formal proof uses translated finite probes and counts compressed walks instead of invoking a local lemma.

For Sections 9–11, start with `RouteBlock`, `RouteFleet` and `RouteDiagram`. The question at zero-based position i is v₂(i+1), with questions also numbered from zero. In the general construction batch n has n+1 slots, filled in reverse order. For the printed schedule the first two batches are unused and exactly the m roles of a length-m task are retained. `PrintedArchive` keeps their lower-bound diagrams, and `PrintedSets` passes nonreturn to the smaller set. The discrete realization is slightly different from the paper: the structural digit at rank l contributes the quotient by 128 times one generator for its high vertex and all earlier masks. The physical mask is the sum of these contributions from higher ranks and the projections of the randomizing digits. This permits a low increment of one, and avoids any assumption on the prime factors of the digit radices. `GrayDigit` constructs a uniform reflected enumeration for the carry tags. `RouteColor` uses `RouteCompare` and `RouteAddress` to obtain the two conclusions at every finite cutoff. The proofs do not assume the existence of a limiting law.

Section 12 uses an equivalent finite-block argument rather than taking limits of all hidden quaternion coordinates. The Match modules convert a coupling into a permutation with a controlled defect, by Hall’s theorem. They also prove that the signed-coordinate walls are Haar null. The List modules construct all randomizing digits, match their incoming rotations and control rounding. One permutation must work simultaneously for all low positions; the budget permits a different exceptional set at each position.

The implication in Section 8 uses a compact face of invariant probabilities in place of selecting a component of a decomposition. `Refresh.moments` discharges the finite averaging criterion, and `TheoremB.lean` combines the prescription with the deductions of `Thresholds.lean` to give all three results of Section 14. The notes and bibliography have not been formalized as mathematical statements. Kernel verification of formal statements is not a peer review of their correspondence with the manuscript.

## Replay

The toolchain and the Mathlib revision are pinned in this directory. From here:

```
lake exe cache get
lake build Katznelson Palomar.Solution
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Index.lean
```

`Palomar/Challenge.lean` gives selected targets as propositions. `Palomar/Solution.lean` proves them. `Index.lean` prints the signatures of the mapped declarations. `Audit.lean` checks the transitive axiom dependencies of all project declarations, including private names, and rejects any dependency beyond `propext`, `Classical.choice`, and `Quot.sound`. These checks are complementary: an axiom audit cannot identify a mistranscribed statement.

`Extreme.lean` adapts the compact maximizer argument in `Szemeredi/Maximize.lean` from Lean-Certificates (Apache 2.0). All sources here are distributed under Apache 2.0. See LICENSE.
