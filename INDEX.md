# Proof index

Each entry links to a declaration in its source file. Names in the last
column are local to the indicated namespace. The [coverage guide](COVERAGE.md)
explains how the parts fit together. For a check of the main statements
inside Lean, run [Index.lean](Index.lean).

## The theorem and its two formulations

| Module | Role | Selected declarations |
| --- | --- | --- |
| [Solution](Palomar/Solution.lean) | Expanded statement and proof | [`theorem_1_1`](Palomar/Solution.lean#L16) |
| [RankOne](RankOne.lean) | The unconditional construction | [`theorem_1_1`](RankOne.lean#L27) |
| [Orbit](RankOne/Orbit.lean) | Equivalence for any complex unitary | [`model_iff_orbit`](RankOne/Orbit.lean#L38) |
| [UnitCircle](RankOne/UnitCircle.lean) | Haar probability and the complex coordinate | [`circle_probability`](RankOne/UnitCircle.lean#L30) · [`circle_pres`](RankOne/UnitCircle.lean#L39) · [`circle_multiplier`](RankOne/UnitCircle.lean#L84) |

## Choosing offsets

| Module | Role | Selected declarations |
| --- | --- | --- |
| [Data](RankOne/Data.lean) | The two-variable bound and the loss for each column | [`Good`](RankOne/Data.lean#L32) · [`FiniteInput`](RankOne/Data.lean#L43) |
| [Trial](RankOne/Trial.lean) | Residuals with almost full coefficient energy | [`gain`](RankOne/Trial.lean#L329) · [`polarize`](RankOne/Trial.lean#L347) · [`scheme_exists`](RankOne/Trial.lean#L371) · [`input_exists`](RankOne/Trial.lean#L429) |
| [Labels](RankOne/Labels.lean) | A single label for each frequency pair | [`pairs`](RankOne/Labels.lean#L58) · [`single`](RankOne/Labels.lean#L78) · [`data`](RankOne/Labels.lean#L115) |
| [Round](RankOne/Round.lean) | Replace each column by a monomial | [`energy_cost`](RankOne/Round.lean#L107) · [`Fits.round`](RankOne/Round.lean#L140) |
| [Modulate](RankOne/Modulate.lean) | A perturbation common to all labels | [`spread_trunc_close`](RankOne/Modulate.lean#L80) · [`LabelData`](RankOne/Modulate.lean#L139) · [`LabelPacket`](RankOne/Modulate.lean#L157) |
| [Spread](RankOne/Spread.lean) | Flatten the coefficients while keeping their labels | [`spread`](RankOne/Spread.lean#L33) |
| [Modes](RankOne/Modes.lean) | Uniformity in the variable carrying the offset | [`mode_uniform`](RankOne/Modes.lean#L35) · [`labels_energy`](RankOne/Modes.lean#L147) · [`mode_poly`](RankOne/Modes.lean#L168) |
| [Sample](RankOne/Sample.lean) | Control the maximum and the mean square | [`sample_labels`](RankOne/Sample.lean#L33) · [`label_sampler`](RankOne/Sample.lean#L135) |
| [Finite](RankOne/Finite.lean) | Choose the number of offsets before the tower height | [`finite`](RankOne/Finite.lean#L59) |

## From tower polynomials to a dense family on the circle

| Module | Role | Selected declarations |
| --- | --- | --- |
| [Band](RankOne/Band.lean) | Orthogonality on disjoint frequency intervals | [`Band`](RankOne/Band.lean#L125) · [`mass_disjoint`](RankOne/Band.lean#L204) |
| [Recipe](RankOne/Recipe.lean) | Spacers, positions, heights and exact norms | [`Recipe`](RankOne/Recipe.lean#L49) · [`recipe_exists`](RankOne/Recipe.lean#L59) · [`Q_mass`](RankOne/Recipe.lean#L178) · [`W_mass`](RankOne/Recipe.lean#L194) |
| [Weighted](RankOne/Weighted.lean) | An error bound for every earlier base | [`V_bound`](RankOne/Weighted.lean#L61) · [`column_mass`](RankOne/Weighted.lean#L99) · [`weighted`](RankOne/Weighted.lean#L115) |
| [Change](RankOne/Change.lean) | Summable changes of absolute value | [`mass_change`](RankOne/Change.lean#L44) · [`change_mass`](RankOne/Change.lean#L82) |
| [Haar](RankOne/Haar.lean) | Character multipliers and cancellation of phase | [`mode`](RankOne/Haar.lean#L60) · [`mode_fourier`](RankOne/Haar.lean#L91) · [`phaseBack`](RankOne/Haar.lean#L101) |
| [Target](RankOne/Target.lean) | A common phase and a limit for each tower | [`gauge`](RankOne/Target.lean#L32) · [`dist_step`](RankOne/Target.lean#L73) · [`limit_exists`](RankOne/Target.lean#L96) · [`dist_target`](RankOne/Target.lean#L107) |
| [Cyclic](RankOne/Cyclic.lean) | Multiplication inside a closed cyclic space | [`dense_polys`](RankOne/Cyclic.lean#L75) · [`cyclic_multiple`](RankOne/Cyclic.lean#L111) |
| [Dense](RankOne/Dense.lean) | Totality in Haar space | [`approximate_difference`](RankOne/Dense.lean#L54) · [`target_dense`](RankOne/Dense.lean#L76) |

## The probability space

| Module | Role | Selected declarations |
| --- | --- | --- |
| [Space](RankOne/Space.lean) | The two-sided shift and the required cutting rules | [`X`](RankOne/Space.lean#L28) · [`shift`](RankOne/Space.lean#L30) · [`Realization`](RankOne/Space.lean#L130) |
| [Periodic](RankOne/Periodic.lean) | A periodic model of finitely many towers | [`word`](RankOne/Periodic.lean#L66) · [`shift_word`](RankOne/Periodic.lean#L69) · [`copied_word`](RankOne/Periodic.lean#L84) |
| [Average](RankOne/Average.lean) | Uniform random origin and counting | [`periodic`](RankOne/Average.lean#L54) · [`periodic_pres`](RankOne/Average.lean#L56) · [`count_marks`](RankOne/Average.lean#L69) |
| [Limit](RankOne/Limit.lean) | An invariant limit satisfying all the rules | [`large_periodic`](RankOne/Limit.lean#L49) · [`realize`](RankOne/Limit.lean#L88) |
| [Tower](RankOne/Tower.lean) | Tower widths and bounds on the remainder | [`width_pos`](RankOne/Tower.lean#L122) · [`uncovered`](RankOne/Tower.lean#L136) |
| [Windows](RankOne/Windows.lean) | Compact separation and approximation by levels | [`distinguish`](RankOne/Windows.lean#L67) · [`approximate`](RankOne/Windows.lean#L134) |
| [Rank](RankOne/Rank.lean) | Rank one and nonatomicity | [`IsRankOne`](RankOne/Rank.lean#L29) · [`Atomless`](RankOne/Rank.lean#L41) · [`rank_one`](RankOne/Rank.lean#L58) · [`atomless`](RankOne/Rank.lean#L82) |

## The Koopman operator and the unitary

| Module | Role | Selected declarations |
| --- | --- | --- |
| [Indicators](RankOne/Indicators.lean) | The kernel of integration | [`meanZero`](RankOne/Indicators.lean#L95) · [`integral_zero`](RankOne/Indicators.lean#L103) · [`indicators_total`](RankOne/Indicators.lean#L106) |
| [Koopman](RankOne/Koopman.lean) | Pullback by the inverse, including negative powers | [`U_ae`](RankOne/Koopman.lean#L32) · [`action`](RankOne/Koopman.lean#L67) · [`action_zpow`](RankOne/Koopman.lean#L98) |
| [Bases](RankOne/Bases.lean) | Normalized base differences and their translates | [`delta`](RankOne/Bases.lean#L48) · [`family`](RankOne/Bases.lean#L57) · [`vec_next`](RankOne/Bases.lean#L88) |
| [Total](RankOne/Total.lean) | Totality in the mean-zero space | [`constant_levels`](RankOne/Total.lean#L30) · [`annihilates`](RankOne/Total.lean#L52) · [`family_dense`](RankOne/Total.lean#L92) |
| [Ergodicity](RankOne/Ergodicity.lean) | Fixed vectors and invariant sets | [`fixed_zero`](RankOne/Ergodicity.lean#L28) · [`fixed_constant`](RankOne/Ergodicity.lean#L35) · [`ergodic`](RankOne/Ergodicity.lean#L44) |
| [Link](RankOne/Link.lean) | Exact finite-stage inner products | [`Link`](RankOne/Link.lean#L31) · [`refine`](RankOne/Link.lean#L72) · [`gram`](RankOne/Link.lean#L96) |
| [Gram](RankOne/Gram.lean) | Mixed inner products for arbitrary integer powers | [`link_shift`](RankOne/Gram.lean#L48) · [`gram_natural`](RankOne/Gram.lean#L58) · [`gram`](RankOne/Gram.lean#L70) |
| [Extension](RankOne/Extension.lean) | Isometric extension from a total family | [`extend_gram`](RankOne/Extension.lean#L44) · [`agree_on_family`](RankOne/Extension.lean#L66) |
| [Equivalence](RankOne/Equivalence.lean) | Surjectivity, intertwining and the orbit basis | [`equivalence`](RankOne/Equivalence.lean#L30) · [`orbit_basis`](RankOne/Equivalence.lean#L55) |

## Adapted finite packing lemmas

| Module | Role | Selected declarations |
| --- | --- | --- |
| [ProductProbability](OAI/Analysis/Littlewood/ProductProbability.lean) | Selection on a product probability space | [`exists_controlled_outcome`](OAI/Analysis/Littlewood/ProductProbability.lean#L327) |
| [Nibble](OAI/Analysis/Littlewood/Nibble.lean) | An almost perfect matching by successive choices | [`one_round`](OAI/Analysis/Littlewood/Nibble.lean#L549) · [`almost_perfect_matching`](OAI/Analysis/Littlewood/Nibble.lean#L1003) |
| [Matching](OAI/Analysis/Littlewood/Matching.lean) | Pruning exceptional vertices | [`matching_after_pruning`](OAI/Analysis/Littlewood/Matching.lean#L48) |
| [Averages](OAI/Analysis/Littlewood/Averages.lean) | Moments on finite probability spaces | [`avg_chebyshev`](OAI/Analysis/Littlewood/Averages.lean#L143) · [`moments_from_good`](OAI/Analysis/Littlewood/Averages.lean#L169) |
| [FiniteRank](OAI/Analysis/Littlewood/FiniteRank.lean) | Independence of integer rows over large prime fields | [`integer_rows_eventual_pair_rank`](OAI/Analysis/Littlewood/FiniteRank.lean#L203) |
| [Chunks](OAI/Analysis/Littlewood/Chunks.lean) | Subdivision and counting candidate placements | [`catalog_chunk_system`](OAI/Analysis/Littlewood/Chunks.lean#L386) · [`slotHit_card`](OAI/Analysis/Littlewood/Chunks.lean#L475) |
| [DependentMoments](OAI/Analysis/Littlewood/DependentMoments.lean) | Control of dependent row pairs | [`averaged_density_variance`](OAI/Analysis/Littlewood/DependentMoments.lean#L411) |
| [SlotGraph](OAI/Analysis/Littlewood/SlotGraph.lean) | Matching in the auxiliary hypergraph | [`random_slot_matching`](OAI/Analysis/Littlewood/SlotGraph.lean#L196) |
| [SlotParameters](OAI/Analysis/Littlewood/SlotParameters.lean) | Simultaneous choice of packing parameters | [`packing_eventual_parameters`](OAI/Analysis/Littlewood/SlotParameters.lean#L183) |
| [IntervalPacking](OAI/Analysis/Littlewood/IntervalPacking.lean) | Disjoint placement of the signed intervals | [`signed_interval_packing_general`](OAI/Analysis/Littlewood/IntervalPacking.lean#L437) |

## Adapted harmonic analysis lemmas

| Module | Role | Selected declarations |
| --- | --- | --- |
| [BinaryPacket](OAI/Analysis/Littlewood/BinaryPacket.lean) | Choice of primitive frequency representatives | [`positive_primitive`](OAI/Analysis/Littlewood/BinaryPacket.lean#L306) · [`positive_parallel_eq`](OAI/Analysis/Littlewood/BinaryPacket.lean#L339) |
| [Curvature](OAI/Analysis/Littlewood/Curvature.lean) | Curvature parameters | [`determinant_tuning`](OAI/Analysis/Littlewood/Curvature.lean#L69) |
| [Cutoff](OAI/Analysis/Littlewood/Cutoff.lean) | A smooth cutoff of large squared mass | [`unit_cutoff`](OAI/Analysis/Littlewood/Cutoff.lean#L47) |
| [Gaussian](OAI/Analysis/Littlewood/Gaussian.lean) | Quadratic oscillatory integrals | [`uniform_quadratic_integration`](OAI/Analysis/Littlewood/Gaussian.lean#L333) |
| [QuadraticTail](OAI/Analysis/Littlewood/QuadraticTail.lean) | Truncation and mass estimates | [`fourier_truncation_error`](OAI/Analysis/Littlewood/QuadraticTail.lean#L398) · [`row_mass_error`](OAI/Analysis/Littlewood/QuadraticTail.lean#L507) |
| [Spreading](OAI/Analysis/Littlewood/Spreading.lean) | Size and energy of the spread coefficients | [`spread_numeric_coefficient`](OAI/Analysis/Littlewood/Spreading.lean#L322) · [`spread_numeric_energy`](OAI/Analysis/Littlewood/Spreading.lean#L355) |
| [SamplingTail](OAI/Analysis/Littlewood/SamplingTail.lean) | Uniform control of the sampled quadratic phase | [`uniform_poisson_chirp`](OAI/Analysis/Littlewood/SamplingTail.lean#L191) |
| [SamplingEnergy](OAI/Analysis/Littlewood/SamplingEnergy.lean) | Mean-square computation for the samples | [`finiteAverage_diagonal`](OAI/Analysis/Littlewood/SamplingEnergy.lean#L248) |
| [ModeSampling](OAI/Analysis/Littlewood/ModeSampling.lean) | Energy and separation of modes | [`mode_energy`](OAI/Analysis/Littlewood/ModeSampling.lean#L86) · [`norm_sum_sparse`](OAI/Analysis/Littlewood/ModeSampling.lean#L146) |
| [BlockSampling](OAI/Analysis/Littlewood/BlockSampling.lean) | A unique stationary contribution | [`stationary_unique`](OAI/Analysis/Littlewood/BlockSampling.lean#L132) · [`signed_fourier_sum`](OAI/Analysis/Littlewood/BlockSampling.lean#L206) |
