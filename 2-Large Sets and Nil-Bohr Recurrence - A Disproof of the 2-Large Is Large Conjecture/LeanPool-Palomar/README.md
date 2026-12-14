# 2-Large Sets and Nil-Bohr Recurrence: A Disproof of the 2-Large Is Large Conjecture

Ryan Alweiss and Sohail Farhangi · [arXiv:2610.16605v4](https://arxiv.org/abs/2610.16605v4) · [Full text](https://arxiv.org/html/2610.16605v4)

**Partial Lean certificate.** The disproof in Corollary 4.5 remains conditional. The main arithmetic coloring theorem, its consequences, Proposition 4.4, and the existence of a nil-Bohr recurrent set that fails 2-largeness are proved without extra mathematical assumptions.

## What to check first

- [Definitions](NilBohr/Definitions.lean) and [Theorems](NilBohr/Theorems.lean) give the quantifiers for the main coloring theorem and the arithmetic recurrence, density and extremal consequences. The bound and threshold precede the coefficients. One coloring works for all subsequent lengths.
- [Construction](NilBohr/Construction.lean) proves `Alweiss.phase_witness` and `Alweiss.recurrent_obstruction`. The theorem `V4.syndetic_obstruction` gives a syndetic nil-Bohr recurrent set that fails 3-largeness and a disjoint splitting into two sets that fail 2-largeness. The assertion that the union is 2-large still has a hypothesis.
- [Paper](NilBohr/Paper.lean) gives the five conditional statements and the partition consequence with the two remaining inputs displayed. [ClopenCorrespondence](NilBohr/ClopenCorrespondence.lean) is unconditional for every finite number of colors.

## Remaining hypotheses

| Parameter | Content | Used for |
| --- | --- | --- |
| [`NilSystems.CoordinateInput`](NilBohr/NilCoordinates.lean) | At each point of a minimal Lie nilsystem, represent a continuous statistic vanishing precisely there on a positive-power orbit by the size of a polynomial unitriangular matrix based at the identity. | 4.1, 4.2, 1.7(ii), 4.5 |
| [`FiniteOrderInput NilSystems.IsNil`](NilBohr/FiniteOrder.lean) | A minimal system whose dynamical cubes in some dimension ≥ 2 cannot have just one exceptional vertex is an inverse limit of nilsystems. This is a weakening of [Host–Kra–Maass, Theorem 1.2, (2) ⇒ (3)](https://arxiv.org/pdf/0905.3098#page=4). | 4.2, 4.3, 1.7(ii), 4.5 |

Neither parameter has been discharged. Each appears as an argument in the formal statements. The coordinate condition is a sufficient geometric route to the return-neighborhood property used in the article. [NilSystems](NilBohr/NilSystems.lean) defines Lie nilsystems by conjugacy to translations on compact quotients by discrete subgroups. [ProLimits](NilBohr/ProLimits.lean) uses countable towers with surjective bonding maps.

[PolyFiniteOrder](NilBohr/PolyFiniteOrder.lean) proves the reverse implications needed in Proposition 4.2 from the second parameter. It passes twice through inverse-limit cylinders. [PolyMaximal](NilBohr/PolyMaximal.lean) concerns two successive inverse limits. The paper's Theorem 4.3 uses the supplied maximal factor among single inverse limits and the usual commuting factorization property. [ArithmeticOrbits](NilBohr/ArithmeticOrbits.lean) proves an unconditional analogue of Proposition 4.2 with the class of systems defined by arithmetic return neighborhoods. The distinction from the Lie-system assertion matters.

## Paper map

Each row links to the principal declarations. The standalone guide also gives exact line numbers, definitions, proof dependencies and alternate routes.

| Article | Status | Lean statements and scope |
| --- | --- | --- |
| Theorem 1.4 | Proved | [`twoLarge_one_frequency`](NilBohr/BohrConsequences.lean#L36). The one-frequency conclusion holds with strict approximation for every real frequency. |
| Theorem 1.5 | Proved | [`twoLarge_bohrRecurrent`](NilBohr/BohrConsequences.lean#L32) · [`explicit_bohr_shell_blocking`](NilBohr/QuantitativeBohrColoring.lean#L22). Simultaneous Bohr recurrence. The independent energy proof in Section 2 also gives the explicit shell estimate. |
| Theorem 1.7(i) | Proved | [`twoLarge_nilBohrRecurrent`](NilBohr/Theorems.lean#L25). Binary largeness implies arithmetic nil-Bohr recurrence by taking two colors in Theorem 1.9. |
| Theorem 1.7(ii) | Conditional | [`theorem_1_7_ii`](NilBohr/Paper.lean#L56) · [`arithmetic_criterion`](NilBohr/Paper.lean#L50). The two-cell argument uses a factor separating pairs. The proof uses the two geometric inputs below. An alternate route uses only the finite-order implication for arithmetic systems. |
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
| Theorem 4.1 | Conditional | [`theorem_4_1`](NilBohr/Paper.lean#L23) · [`theorem41`](NilBohr/V4.lean#L23). The proof covers real unitriangular translations and quotients admitting a lattice-detecting representation. For general minimal nilrotations the missing step is an orbit coordinate theorem. |
| Proposition 4.2 | Conditional | [`proposition_4_2`](NilBohr/Paper.lean#L32) · [`proposition42`](NilBohr/PolyFiniteOrder.lean#L121). The countable inverse-limit arguments and the equivalence for ArithmeticSystem are unconditional. The Lie-system statement still uses two geometric hypotheses. The proof in PolyFiniteOrder requires no separate identification of polynomial orbit closures. |
| Theorem 4.3 | Conditional | [`theorem_4_3`](NilBohr/Paper.lean#L39) · [`FiniteOrderInput`](NilBohr/FiniteOrder.lean#L79). The maximal factor has the usual universal property, including commutation with the given maps. Only the inverse-limit implication for systems of finite order is needed for this result. |
| Proposition 4.4 | Proved | [`rLarge_iff_clopenRecurrence`](NilBohr/ClopenCorrespondence.lean#L209) · [`multipleReturns_iff_image_intersection`](NilBohr/ClopenCorrespondence.lean#L25). The equivalence holds for every finite number of colors. Covers may overlap. The reverse direction uses a two-sided shift and a minimal subsystem. |
| Corollary 4.5 | Conditional | [`corollary_4_5`](NilBohr/Paper.lean#L62) · [`partition_failure`](NilBohr/Paper.lean#L66). The three-color obstruction and disjoint splitting are unconditional. The positive binary conclusion uses the same pair criterion as Theorem 1.7(ii). |
| Lemma 5.1 | Proved | [`constant_bootstrap`](NilBohr/Theorems.lean#L47). The approximation constant can be chosen arbitrarily small while keeping the length threshold independent of coefficients. |
| Alweiss example used in Corollary 4.5 | Proved | [`Alweiss.recurrent_obstruction`](NilBohr/Construction.lean#L17) · [`Alweiss.phase_witness`](NilBohr/Construction.lean#L23). A summable frequency sequence supplies a nil-Bohr recurrent phase set and one binary coloring avoiding all its 200-term progressions. |
| Remark 4.6 | Conditional | [`not_three_large_union_odd`](NilBohr/Odd.lean#L84) · [`separation`](NilBohr/Construction.lean#L55). The odd-difference three-color obstruction is unconditional. The binary conclusion uses the same pair criterion. |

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
```

The [proof root](NilBohr.lean) imports 134 modules. [Audit.lean](Audit.lean) checked 2,336 declarations including 438 private names and allowed only `propext`, `Classical.choice` and `Quot.sound`. The proof modules and [solution](Palomar/Solution.lean) have no placeholders or added axioms. The last command replays the wrapper. The full standalone source was replayed separately. See the standalone guide for that procedure.

[Palomar/Challenge.lean](Palomar/Challenge.lean) has 52 comparison targets, each with an intentional `sorry`. No proof module imports it. Use `lake build Palomar.Challenge` to check the statements separately. The target list includes reductions labeled conditional. Locally, all 52 theorem signatures and 87 definition and constructor records matched after normalization of module names and generated identifiers. The local comparison does not establish that the Lean translation captures every detail of the prose. The external Palomar comparator has not been run.

The project includes [comparator.json](comparator.json) and [formalization.yaml](formalization.yaml). The proof development was produced with OpenAI Codex. External review and registration are separate from these checks.
