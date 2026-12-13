# Furstenberg correspondence for countable monoids and IPᵣ*-Szemerédi for countably infinite groups

Lean 4 development accompanying the manuscript by Sohail Farhangi. The supplied TeX source has SHA-256 `7cc82c0f9d7a67e70a84867832009d64da000738482360158729998d59803fa9`. The numbering below refers to that version.

**Partial formalization.** Theorem 2.4 is fully proved. Theorem 3.3 is proved for one action at every positive density and for every positive number of actions in a high-density interval. The unrestricted proof of Proposition 3.1 remains unfinished. The all-length reductions below explicitly quantify their hypotheses.

## Main results to check

- [Correspondence](Szemeredi/Correspondence.lean) · `Szemeredi.furstenbergCorrespondence` constructs a compact metrizable hereditary hull, a continuous left action and a clopen event. One invariant ergodic probability maximizes the event and works simultaneously for every parameter monoid, homomorphism and finite set. Ergodicity allows invariance modulo null sets. No amenability assumption is used.
- [Mixed returns](Szemeredi/MixedDefs.lean) · `Mixed` requires all products of ordered disjoint blocks, including the identity, to lie in the return set. One common set of right translates must meet every list of a specified finite length and have a uniform positive measure-preserving density. In [`UniformMixed`](Szemeredi/Mixed.lean) the return threshold is fixed before the block order is chosen.
- [One action](Szemeredi/Results.lean) · `mixed_one` and `corners_one` need only a positive mass bound. [`sharp_one`](Szemeredi/Threshold.lean) proves the rank and density conclusions at each strict threshold below the square of that bound.
- [Every length at high density](Szemeredi/Range.lean) · `dense_interval` gives, for every positive k, some d strictly between 0 and k/(k+1) for which all δ ≥ d satisfy both the mixed theorem and its corner form. The explicit sufficient inequalities are in [`mixed_dense`](Szemeredi/Dense.lean). Two applications of pair recurrence to the complement improve the elementary union bound.
- **The open step.** [`mixed_iff_idempotent`](Szemeredi/Results.lean) and [`words_iff_mixed`](Szemeredi/Threshold.lean) reduce the unrestricted statement to recurrence in a fixed binary shift over powers of the countably generated free group. In the latter criterion one only needs a positive return along an increasing nonempty word in its generators. Neither equivalence establishes its input for general k.

## Build and audit

Use Lean 4.36.0-rc1 and Mathlib commit `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. From this directory run

```sh
lake exe cache get
lake build
lake build Palomar.Solution
lake env lean -DwarningAsError=true Audit.lean
```

The Lean Pool proof root is [Szemeredi.lean](Szemeredi.lean). The proof provenance is AI. The audit examines transitive axiom dependencies, including private declarations and the comparison solutions. It admits only `propext`, `Classical.choice` and `Quot.sound`. The proof modules have no placeholders.

[Palomar/Challenge.lean](Palomar/Challenge.lean) contains the 22 independent comparison targets, with one intentional `sorry` per target. No proof imports that file. [Palomar/Solution.lean](Palomar/Solution.lean) proves the corresponding statements. To check the target file separately run `lake build Palomar.Challenge` and expect placeholder warnings. The repository README links a modular-only snapshot rooted at this project. It includes [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml). Local Lean checks do not constitute registry acceptance or external review.

## Paper map

The declarations below are in the `Szemeredi` namespace.

| Manuscript | What Lean proves |
| --- | --- |
| Theorem 1.2 and §§2.1–2.2 | `Hull`, `Maximize`, `Correspondence` and `Density` give the maximizing ergodic law, pattern bounds, monotonicity, the left and right translation properties, maximality under correspondence and the density-one criterion. The countable-group case specializes the monoid theorem. |
| Corollaries 1.4, 2.5 and 3.8 | `Corners` proves pattern domination, the homomorphism transfer from system recurrence, infinitude of a finite-rank return set in an infinite group and distinctness of the vertices at nonidentity parameters. See `corners_of_mixed` for the exact dependence on recurrence. |
| Theorems 2.6–2.7 | `Amenable` identifies density with the supremum over left invariant means. `NullCover` proves the finite-subadditivity dichotomy and constructs a two-syndetic set of density zero with null complement in the non-left-amenable case. |
| Proposition 2.8 and Example 2.9 | `Pullback` proves the lower bound and equality when the target's principal right ideals pairwise meet. `QuotientExample.strict_pullback` gives densities 0 and 1/2 for the actual quotient with ac = c. It tracks a partial binary sequence to avoid a normal-form argument. |
| Proposition 2.10 | `WAP` proves the bounds using commuting iterated ultrafilter limits and a mean on bounded functions invariant on these tests. The equivalence with the weak compactness definition is outside the development. |
| Theorem 2.11 | `Envelope.envelope_max` proves attainment over subsets for the ordinary orbit-closure form of Björklund–Fish density. It also proves the least monotone majorant property. The separate C*-algebra identification is outside the development. |
| §2.7 | `Annuli` gives thickness of both sides, their densities, the weakly almost periodic content bounds and exclusion of nontrivial cosets. `Tree.tree_example` gives a single set with density 1/2 and ball and sphere frequencies 1/5, no coset of a nontrivial subgroup and the specified hereditary hull. `Tree.uniform_tree` is the almost-sure result. The variance estimate uses the sufficient constant 25. `NullIP.null_example` proves the rank-13 example in the free group on two generators, including simultaneous success in both orders with at most two terms, density zero and exclusion of nontrivial normal cosets. `Cap.rotation_example` establishes the faithful dense rotation representation, the invariant probability and nonamenability. `Cap.cap_example` proves the exact cap density (1−c)/2, attainment by the coding measure and exclusion of nontrivial normal cosets. |
| Proposition 3.1 | `Idempotents` proves one-action recurrence, a quantitative all-length bound, and convergence when the cumulative translates of the event are precompact. `Rank` and `Bridge` prove the uniform finite-rank deduction on the symbolic system. |
| Theorems 1.3 and 3.3 | `mixed_of_idempotent` proves the full mixed conclusion from the symbolic case of Proposition 3.1. `Actions` relates cross-commuting actions to the direct-product action and handles the direct-image convention. `Mixed.decreasing` gives the reverse order with the same constants. |
| Example 3.4 | `Strict.strictness` uses the complement of the positive graph z = xy in the integer triples. It has density one and rank two but fails the mixed condition even at order one. This is an alternative example. |
| Lemma 3.5 and Proposition 3.6 | `WalkCorrelation` handles indicator tests with finite-support walks. `PSystem.invariant_orbit_law` passes to an invariant probability for the correlation orbit. `density_common` gives the bound 2^(1−q) for common translates at a lower threshold. The general bounded-function formulation for arbitrary stationary means is not certified. |
| Lemma 3.7 | `uniform_unions_exists` uses ordered lists of indices. `IPstar.block` and `IPstar.inter` handle extraction of blocks and finite intersections. |
| §§4.1–4.2 | `Seeds.transfer_support` and `Seeds.transfer_closed` prove the support step for countably generated independent seed fields. The `Graph` modules construct the reference and witness operators from the graph laws, prove composition, identify the conditional expectation and derive the smallest stationary factor from a minimal left ideal. They also prove exterior invariance, countable coding and the physical-event formula. `Graph.Hierarchy.realization` proves that every standard Borel hierarchical pair on a finite poset has the required seed representation. |
| §§4.3–4.4 | `Moments` proves finite moment elimination under the stage hypotheses. `Moments.Trace.graph_trace` establishes the trace and conditional entrance laws from the local moment and recovery hypotheses. |
| §§4.5–4.6 | The array proofs establish local relative independence, splitting, label recovery, enlargement, posterior sampling and equivariance. `Graph.Lift.Conditional.realize` proves the local sampler conclusion under the conditional hierarchy and freshness hypotheses. |
| §4.7 | `Graph.Diagram.Experiment.admissible` proves the approximation and correction step given a limiting marked experiment. The suffix proofs formalize the initial row, changes of axis, stationary labels, countable encoding, terminal case and induction from the single insertion step. |
| Appendix A | `Simplex.removal_pos`, `envelope_pos`, `envelope_formula`, `basic_bound` and `envelope_one` give the finite claims and the one-action value. `Simplex.comparison_one` is unconditional. `Simplex.comparison_of_insertion` gives the general comparison, including the strict-threshold implication, under the same hypothesis as the main reduction. |

## Where to continue

[SeedModel.lean](Szemeredi/SeedModel.lean) constructs the actual ultrafilter limit of tuple laws and identifies all its row marginals. The sufficient goal `Szemeredi.Seeds.Realizable k` asks for local functions of independent seeds with that joint law, together with a diagonal witness with the same joint seed marginal on every row. Separate agreement of individual seed distributions would be too weak. The declaration `Seeds.Realizable.idempotent` proves the implication to the needed positivity. `mixed_of_seeds` and `corners_of_seeds` then give both conclusions. No axiom asserting this goal is present.

[GraphReduction.lean](Szemeredi/GraphReduction.lean) narrows the remaining recurrence problem to `Graph.Suffix.ExtendRows k`. One must add one identity row to any valid suffix, preserving the hierarchy, diagonal witness, exterior action, and admissibility at the specified idempotent. This requires instantiating the finite moment and trace hypotheses on replicated grids, applying the local sampler to the resulting coupling, and constructing the marked experiment on the enlarged faces. `ExtendRows.mixed` and `ExtendRows.corners` give both conclusions once this step is proved.

## Provenance

Sohail Farhangi wrote the mathematical manuscript. OpenAI Codex generated the Lean proofs and packaging for this partial formalization. The Lean sources use the repository's Apache-2.0 license.
