# 2-Large Sets and Nil-Bohr Recurrence: A Disproof of the 2-Large Is Large Conjecture

Ryan Alweiss and Sohail Farhangi · [arXiv:2610.16605v4](https://arxiv.org/abs/2610.16605v4) · [Full text](https://arxiv.org/html/2610.16605v4)

**Lean certificate for version 4.** The numbered theorems, lemmas, propositions, corollaries and Example 3.9 have proofs. In particular, [Paper.lean](NilBohr/Paper.lean) contains the following theorem with no hypotheses.

```lean
theorem corollary_4_5 :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3
```

## Where to start

- For the disproof, read `Paper.separation` and `Paper.partition_failure` in [Paper](NilBohr/Paper.lean). They give the witness, both coloring obstructions, and a disjoint partition into two sets that fail binary largeness. [Construction](NilBohr/Construction.lean) proves the existence of the required recurrent set using a summable phase sequence.
- For Theorem 1.9, compare [Definitions](NilBohr/Definitions.lean) with [Theorems](NilBohr/Theorems.lean). The bound and threshold precede the real coefficients. One coloring works for all subsequent lengths.
- For the geometry, see the guides to [Theorem 4.1](Theorem41.md) and [finite-order systems](FiniteOrder.md). The proofs are [Malcev.nil_return](NilBohr/NilReturn.lean) and [HKM.finite_order](NilBohr/HKMFinite.lean). No geometric theorem is added as an axiom or left as an extra hypothesis in the paper statements.

## Section 4

[NilSystems](NilBohr/NilSystems.lean) defines a nilsystem by conjugacy to a left translation on a compact quotient of a finite-dimensional nilpotent real Lie group by a discrete subgroup. The group need not be connected. [ProLimits](NilBohr/ProLimits.lean) uses countable towers of such systems with surjective bonding maps.

[PolyFiniteOrder](NilBohr/PolyFiniteOrder.lean) constructs the pointwise and multiple-return tests in Proposition 4.2. [HKMMaximal](NilBohr/HKMMaximal.lean) constructs the maximal factor as a single countable inverse limit of Lie nilsystems. [HKMCoalescent](NilBohr/HKMCoalescent.lean) proves that the universality wording before Theorem 4.3 suffices for the commuting factorization used in the proof. Theorem 1.7(ii) has both a direct proof through this maximal factor and a proof through arithmetic factors.

The development keeps some reusable implications and alternate proofs with explicit hypotheses, such as the polynomial coordinate criterion. For the final statements use [Paper](NilBohr/Paper.lean), [Theorems](NilBohr/Theorems.lean) and the links below. The questions in Section 6 and historical comparisons to other work are outside the claim of coverage.

## Paper map

Each row links to the principal declarations. The standalone guide also gives exact line numbers, definitions, proof dependencies and alternate routes.

| Article | Status | Lean statements and scope |
| --- | --- | --- |
| Theorem 1.4 | Proved | [`twoLarge_one_frequency`](NilBohr/BohrConsequences.lean#L36). The one-frequency conclusion holds with strict approximation for every real frequency. |
| Theorem 1.5 | Proved | [`twoLarge_bohrRecurrent`](NilBohr/BohrConsequences.lean#L32) · [`explicit_bohr_shell_blocking`](NilBohr/QuantitativeBohrColoring.lean#L22). Simultaneous Bohr recurrence. The independent energy proof in Section 2 also gives the explicit shell estimate. |
| Theorem 1.7(i) | Proved | [`twoLarge_nilBohrRecurrent`](NilBohr/Theorems.lean#L25). Binary largeness implies arithmetic nil-Bohr recurrence by taking two colors in Theorem 1.9. |
| Theorem 1.7(ii) | Proved | [`theorem_1_7_ii`](NilBohr/Paper.lean#L83) · [`piecewise_via_maximal`](NilBohr/Paper.lean#L77). For piecewise syndetic sets the two properties are equivalent. One proof uses the maximal pro-nilfactor and another uses arithmetic factors. |
| Theorem 1.8 | Proved | [`densityLarge_limsup_nilBohrRecurrent`](NilBohr/Theorems.lean#L37) · [`densityLarge_nilBohrRecurrent`](NilBohr/Theorems.lean#L30). The ordinary upper asymptotic density is a real limsup on [1,N]. An equivalent formulation uses arbitrarily large finite witnesses. |
| Theorem 1.9 | Proved | [`PolychromaticApproximation`](NilBohr/Definitions.lean#L90) · [`polychromaticApproximation`](NilBohr/MainTheorem.lean#L28). The bound and threshold precede the real coefficients. The coloring precedes every start, step and length. The exponent is specific to each expression. |
| Corollary 1.11 | Proved | [`szemeredi_number_comparison`](NilBohr/Theorems.lean#L53) · [`fixed_neighborhood_szemeredi_comparison`](NilBohr/NeighborhoodConsequences.lean#L59). Both extremal inequalities for every finite ambient set, with the prescribed shrinking neighborhoods. The fixed-neighborhood consequence is included. |
| Lemma 3.1 | Proved | [`mul_mem`](NilBohr/ProductAlgebra.lean#L37) · [`inverse_mem`](NilBohr/ProductAlgebra.lean#L42). The inverse identities, closure under products and affine changes, multiplicativity of dilations, and the coefficient identities. |
| Lemma 3.2 | Proved | [`rounding_of_common_box`](NilBohr/ProductRounding.lean#L27) · [`unique_correction`](NilBohr/ProductAlgebra.lean#L109). Rounding for canonical representatives in a common box, including all integer arguments, sample recovery and the factorial denominator. |
| Lemma 3.3 | Proved | [`energy_coordinates`](NilBohr/ProductSize.lean#L44) · [`isLeast_energy`](NilBohr/ProductSize.lean#L68). The infimum is achieved. The proof bounds all minimizing corrections on compact sets and proves continuity, right invariance and the precise dimension bound. |
| Lemma 3.4 | Proved | [`size_varies`](NilBohr/ProductVariation.lean#L65) · [`polynomial_size_varies_on_interval`](NilBohr/ExactSizeLemmas.lean#L50). The actual size varies on every nondegenerate interval of a nonconstant polynomial curve. |
| Lemma 3.5 | Proved | [`uniform_sampling`](NilBohr/ProductSampling.lean#L92) · [`coefficient_bound`](NilBohr/ProductSampling.lean#L112). Uniform sampling for the normalized family uses real mesh parameters and includes the last sample at the floor. |
| Lemma 3.6 | Proved | [`exists_samples_force_initial_flatness`](NilBohr/Interpolation.lean#L175) · [`abs_coeff_le_of_bounded_interval`](NilBohr/Interpolation.lean#L76). Initial flatness and the explicit leading-coefficient estimate. |
| Proposition 3.7 | Proved | [`proposition_3_7`](NilBohr/ProductSharp.lean#L74) · [`bounded_step`](NilBohr/ProductSharp.lean#L23). The finite product uses a single shell color, one affine change, the exact dilation of (3.23), threshold 4W+2 and the estimate in (3.25). |
| Lemma 3.8 | Proved | [`matrix_last_column_decoding`](NilBohr/MatrixDecoding.lean#L124) · [`matrix_decoding`](NilBohr/MatrixDecoding.lean#L168). The signed matrix identity gives last-column decoding, including equality with distance to the nearest integer. |
| Example 3.9 | Proved | [`explicit_product`](NilBohr/ExampleThree.lean#L51) · [`residual_centered`](NilBohr/ExampleThree.lean#L82). The four-by-four product, all centered entries, uniqueness of the integral correction, and the monomial substitution are checked. |
| Theorem 4.1 | Proved | [`theorem_4_1`](NilBohr/Paper.lean#L25) · [`nil_return`](NilBohr/NilReturn.lean#L40). The local neighborhood theorem for all minimal nilsystems follows from a lattice induction on the simply connected cover. The local assertion holds even without minimality. |
| Proposition 4.2 | Proved | [`proposition_4_2`](NilBohr/Paper.lean#L34) · [`nilsystem_equivalence`](NilBohr/Paper.lean#L41). Pointwise recurrence, multiple recurrence and arithmetic nil-Bohr recurrence are equivalent both for nilsystems and for countable inverse limits. |
| Theorem 4.3 | Proved | [`theorem_4_3`](NilBohr/Paper.lean#L48) · [`maximal`](NilBohr/HKMMaximal.lean#L119). The exceptional set is never piecewise syndetic. The proof includes existence of the maximal pro-nilfactor and derives commuting factorizations from universality. |
| Proposition 4.4 | Proved | [`rLarge_iff_clopenRecurrence`](NilBohr/ClopenCorrespondence.lean#L209) · [`multipleReturns_iff_image_intersection`](NilBohr/ClopenCorrespondence.lean#L25). The equivalence holds for every finite number of colors. Covers may overlap. The reverse direction uses a two-sided shift and a minimal subsystem. |
| Corollary 4.5 | Proved | [`corollary_4_5`](NilBohr/Paper.lean#L89) · [`separation`](NilBohr/Paper.lean#L98). A 2-large set that fails 3-largeness, with an explicit witness description and a disjoint splitting. |
| Lemma 5.1 | Proved | [`constant_bootstrap`](NilBohr/Theorems.lean#L47). The approximation constant can be chosen arbitrarily small while keeping the length threshold independent of coefficients. |
| Alweiss example used in Corollary 4.5 | Proved | [`Alweiss.recurrent_obstruction`](NilBohr/Construction.lean#L17) · [`Alweiss.phase_witness`](NilBohr/Construction.lean#L23). A summable frequency sequence supplies a nil-Bohr recurrent phase set and one binary coloring avoiding all its 200-term progressions. |
| Remark 4.6 | Proved | [`remark_4_6`](NilBohr/Paper.lean#L108) · [`partition_failure`](NilBohr/Paper.lean#L93). The disjoint partition and the construction using odd differences for every eligible set E. |
| Remark 1.10 | Proved | [`polychromatic`](NilBohr/Footnote.lean#L44) · [`delete_smallest`](NilBohr/Footnote.lean#L61). Every edge meets every color class. Merging colors and deleting a smallest class give the two stated consequences. |
| Auxiliary observations | Proved | [`no_pairs`](NilBohr/Footnote.lean#L92) · [`footnote_2`](NilBohr/Footnote.lean#L25). The finite-color pair obstruction, the density counterexample in footnote 2, and the elementary finite partition argument in Section 6. |

## Conventions and proof choices

Positive starts and differences are explicit because Lean includes zero in ℕ. The distance uses nearest integers with ties upward. The degree belongs to the expression. Multiple returns use the orbit segment from 0 to ℓ inclusive. The homeomorphism convention gives the equivalent intersection of forward images.

The [product proof](NilBohr/ProductSharp.lean) uses the exact dilation from (3.23), one common shell coloring, a single affine change of variable and a sum over all the blocks. The separate [main coloring proof](NilBohr/MainTheorem.lean) places all blocks in a larger matrix and allows a factorial common multiple. [AlweissWeightedCircleTower](NilBohr/AlweissWeightedCircleTower.lean) and [AlweissSpectrum](NilBohr/AlweissSpectrum.lean) supply the phase example through a tower of circle extensions. The [face action](NilBohr/FaceActions.lean) and [quotient](NilBohr/FaceQuotient.lean) arguments use ideas from [Shao and Ye](https://arxiv.org/abs/1007.0189).

## Build and audit

Use Lean 4.36.0-rc1 with Mathlib commit `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. From this directory run

```sh
lake exe cache get
lake build
lake build Palomar.Solution
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v Palomar.Solution
lake env lean -DwarningAsError=true --run Replay.lean
```

The [proof root](NilBohr.lean) imports 224 modules. [Audit.lean](Audit.lean) checked 3,811 declarations including 699 private names and allowed only `propext`, `Classical.choice` and `Quot.sound`. The proof modules and [solution](Palomar/Solution.lean) have no placeholders or added axioms. The leanchecker command replays the solution wrapper. [Replay.lean](Replay.lean) loads a separate environment containing only external dependencies and replays the development in dependency order with Lean's kernel. The replay checked 3,801 declarations across 226 modules including the root and solution. It excludes 17 compiler-generated implementations, as does Lean's own replay function. These are the executable versions of recursive definitions and one constructor index. The declarations used in proofs were replayed. The audit counts distinct names in the imported environment, while replay counts entries module by module. The full standalone source was also replayed with leanchecker. See the standalone guide for that procedure.

[Palomar/Challenge.lean](Palomar/Challenge.lean) has 81 comparison targets, each with an intentional `sorry`. No proof module imports it. Use `lake build Palomar.Challenge` to check the statements separately. Locally, all 81 theorem signatures and 109 definition and constructor records matched after normalization of module names and generated identifiers. This comparison checks consistency between the two Lean files. Both sets of signatures come from the formalization. Comparing them with the published mathematics remains a separate review. The external Palomar comparator has not been run.

To repeat the local comparison with Python 3, run these commands from this directory after building the solution.

```sh
lake build Palomar.Challenge
lake env lean -DwarningAsError=true CheckChallenge.lean
lake env lean -DwarningAsError=true CheckSolution.lean
python compare.py
```

The project includes [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml). The proof development was produced with OpenAI Codex. External review and registration are separate from these checks.
