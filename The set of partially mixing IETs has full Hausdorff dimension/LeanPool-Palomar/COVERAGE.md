# Coverage of the Lean certificate

The targets below are proved, not assumptions about the interval exchange.
Every theorem is about the union of parameter spaces over **all** orders,
with Euclidean Hausdorff dimension in normalized length coordinates.

| Manuscript | Main proof | Completed-measure version |
| --- | --- | --- |
| A, union over α | [PMix.theoremA](PMix/TheoremA.lean) | [theoremA_completed](PMix/Manuscript.lean) |
| B, equality for sufficiently small α | [PMix.Fixed.equalityB](PCoeff/TheoremB.lean) | [theoremB_completed](PCoeff/CompletedLevels.lean) |
| B, attained maximum of pressure dimensions | [PMix.Fixed.theoremB](PCoeff/TheoremB.lean) | [theoremB_pressure_completed](PCoeff/CompletedPressure.lean) |
| C, common first-order asymptotics | [PMix.Fixed.theoremC](PCoeff/TheoremC.lean) | [theoremC_completed](PCoeff/CompletedAsymptotics.lean) |

[Palomar/Solution.lean](Palomar/Solution.lean) gives review targets
`PMix.Submission.theoremA`, `theoremB`, `theoremC` in Mathlib terms.
[Statements.lean](Statements.lean) restates the definitions independently
and checks the pressure formula with the actual return sections.

## Theorem A: dimension of the unions

In each of the two unions, a coefficient α ∈ (0,1) may depend on the
exchange. For the simultaneous condition it is the **same** α in the
partial mixing and complementary rigidity inequalities. The dimension
is k−1 for k ≥ 4. Both equalities hold with every interior cut required
to be a discontinuity. This does not claim full dimension in any
prescribed individual order.

- [Exchange](PMix/Exchange.lean) and [Geometry](PMix/Geometry.lean)
  use positive normalized lengths, half-open source and target intervals,
  and translations. The permutation is the final rank of each source label.
  The map is defined on ℝ; the interval [0,1) carries all the mass and
  the interval exchange preserves that measure.
- [Dynamics](PMix/Dynamics.lean) places the liminf over **all** positive
  times in PM. PR quantifies one escaping sequence **before** the test
  set. The choice of coefficient and sequence can depend on the exchange.
- [Statement](PMix/Statement.lean) defines the Boolean flag `g` and the
  dimension as the supremum over finitely many permutations. The embedding
  uses all k coordinates in Euclidean space, and `dimH` is mathlib's
  Hausdorff dimension.
- [Completed](PMix/Completed.lean) proves equivalence of the Borel and
  completed-measure tests for any preserving map. Passing to Borel
  representatives does not change a single correlation. In
  [Manuscript](PMix/Manuscript.lean), `P` and `D` therefore quantify
  over Lebesgue-measurable sets (`NullMeasurableSet` for the restricted
  measure). The common sequence and coefficient are preserved.

### Proof guide for A

The certificate proves the theorem, not a line-for-line translation of
every intermediate assertion in the manuscript. The following order is
useful for checking how the parts fit together.

1. [Bounds](PMix/Bounds.lean) gives the upper bound and reduces the task to
   the simultaneous lower bound with genuine cuts. [EvenReduction](PMix/EvenReduction.lean)
   handles odd sizes by varying the origin, splitting an interval and
   recovering the original lengths together with the extra coordinate.
   [Product](PMix/Product.lean) proves the one-dimensional gain by slicing.
2. In even size n + 2, [FavorableAtlas](PMix/FavorableAtlas.lean) proves
   dimension n + 1 for the constructed family. [FavorableComparison](PMix/FavorableComparison.lean)
   reduces the result to a comparison for *every* regular path in the
   family. This step is why a full-measure assertion about individual
   dynamical systems would not suffice.
3. [ProductComparison](PMix/ProductComparison.lean) requires, for every
   escaping graph limit ρ, a near-return weight r such that
   ρ dominates (1 − r) times the product measure. The near returns need not
   occur at the same times as ρ. [GraphScheme](PMix/GraphScheme.lean),
   [Alignment](PMix/Alignment.lean) and [Extraction](PMix/Extraction.lean)
   turn the comparison and a strict upper bound on r into the **same**
   complementary pair of coefficients. The supremum of attainable
   near-return weights is itself attainable.
4. [TheoremViews](PMix/TheoremViews.lean) starts from an arbitrary such ρ.
   [MarkedView](PMix/MarkedView.lean) selects a limit that keeps both
   the original interval pair and a pair of rescaled geometric points.
   [FloorChannels](PMix/FloorChannels.lean) supplies the requisite countable
   family of diffuse spectral measures. The remaining task is the exact
   [off-diagonal product identity](PMix/DepthProduct.lean).
5. [ScreenLimit](PMix/ScreenLimit.lean) proves equality of consecutive
   target floor masses against each source floor, off the geometric
   diagonal. [LawLevels](PMix/LawLevels.lean) shows why non-bottom floors
   determine an absolutely continuous law. [LawBalance](PMix/LawBalance.lean)
   turns equality on successive floors into invariance. Ergodicity and
   [LawProduct](PMix/LawProduct.lean) give [factorization](PMix/OffFactor.lean).
6. A simultaneous shift by one step at each finite stage
   [preserves the recorded law](PMix/OffShift.lean). Its rescaled geometric
   motion tends to the identity, while the original coordinates undergo
   the exchange. [OffStationary](PMix/OffStationary.lean) passes this
   invariance to the limit; [OffUniform](PMix/OffUniform.lean) identifies
   the first marginal and fixes its normalization. [TheoremA](PMix/TheoremA.lean)
   combines the two identities and discharges the comparison for all paths.

## Theorems B and C: fixed coefficients

Write P for the dimension with partial mixing coefficient **at least**
α, and D for the dimension with the additional partial rigidity
inequality of weight 1−α along one sequence common to all measurable
test sets. In both cases the supremum is over the finitely many orders.
Lengths are positive, sum to 1, and are measured in Euclidean space.
The Boolean flag `g = true` requires discontinuity at every interior cut.

* **B.** For every k ≥ 4 there is a positive threshold (depending on k)
  below which D and P agree, for α > 0, without the genuine-cut
  restriction. Their common value is the attained maximum of
  k−1−(k−pᵢ(α))/2. The pressure roots are unique in the indicated
  exponent intervals and tend to k. See [TheoremB](PCoeff/TheoremB.lean),
  [CompletedLevels](PCoeff/CompletedLevels.lean) and
  [CompletedPressure](PCoeff/CompletedPressure.lean). The indexing k = n+2
  covers every k ≥ 4. It does not restrict k to even integers.
* **C.** For each k ≥ 4 there is a single finite real c > 0 such that
  the deficit k−1−dimension, divided by α^(k−1) log(1/α), tends to c
  as α decreases to zero. This holds for P and D, with and without
  the genuine-cut requirement. See [Statement](PCoeff/Statement.lean),
  [TheoremC](PCoeff/TheoremC.lean) and the [two explicit vanishing
  error terms](PCoeff/CompletedAsymptotics.lean). The remainders need
  not be the same. The elementary [bounds](PCoeff/Bounds.lean)
  rule out infinite dimensions before conversion to real numbers.

The model uses translations, not flips. [Statements.lean](Statements.lean)
uses Lebesgue measure restricted to [0,1) and `NullMeasurableSet`.
The map's extension off this interval does not affect the correlations.
[Bounds](PCoeff/Bounds.lean) transfers the two coefficient conditions
from Borel tests to completed-measure tests at the same parameter.

### How to read the pressure proof

1. [Peak](PCoeff/Peak.lean) selects orders whose union over mixing
   coefficients has full dimension. Finiteness and the limit from
   Theorem A imply that, for every sufficiently small positive
   parameter, every maximizing order is in this family. This is not an assumption that a fixed
   level already has full dimension.
2. [ShiningFamily](PCoeff/ShiningFamily.lean) assigns a marked
   return section and a family of orders to each candidate.
   Different orders can give redundant indices. This is the formal
   way of taking the relevant maximum; no classification of connected
   components of strata is used.
3. [Window](PCoeff/Window.lean) defines safe words by quantifying
   over all realizations. [EdgeSum](PCoeff/EdgeSum.lean),
   [Bracket](PCoeff/Bracket.lean) and [Slope](PCoeff/Slope.lean)
   pass from word masses to their logarithmic growth rate.
   [Root](PCoeff/Root.lean) and [Location](PCoeff/Location.lean)
   prove existence, uniqueness on the pressure interval, and
   convergence of the root.
4. [Section](PCoeff/Section.lean) makes explicit the two different
   tasks: an upper cover for mixing alone and a lower construction
   for both inequalities. [TrapReach](PCoeff/TrapReach.lean)
   proves the reachability estimate used by the latter.
   [ShiningFormula](PCoeff/ShiningFormula.lean) then invokes
   [PeakPressure](PCoeff/PeakPressure.lean) to sandwich the two
   dimensions by the same quantity. [PressureMaximum](PCoeff/PressureMaximum.lean)
   supplies attainment and the precise root specification.

### Where the constant comes from

The short final proof [TheoremC](PCoeff/TheoremC.lean) closes the
estimate in [FlintGoal](PCoeff/FlintGoal.lean). To follow the argument
from the end result toward the local estimates:

1. [TwinGoal](PCoeff/TwinGoal.lean) selects a symmetric test section
   for each full-dimensional candidate order. A section is
   [solitary](PCoeff/PrismOrigin.lean) if every reachable pair of rows
   has [distinct height functionals](PCoeff/PrismSimple.lean).
   The other sections have faster-than-leading loss and are
   [discarded](PCoeff/SolitaryGoal.lean).
   [HingeAll](PCoeff/HingeAll.lean) ensures positivity. A
   [reversal section](PCoeff/TwinReverse.lean) gives a solitary witness.
2. [FixedLeading](PCoeff/FixedLeading.lean) transfers a local
   probability asymptotic into the two pressure sign estimates. The
   common limit follows by [selection](PCoeff/BulkSelect.lean)
   and [comparison of the four losses](PCoeff/Loss.lean).
   This is why the proof can use different orders for the upper
   and lower bounds.
3. [GateVisit](PCoeff/GateVisit.lean) proves convergence of each
   normalized site volume. [GateFirst](PCoeff/GateFirst.lean) gives
   the finite first moment. The remaining task is to account for hits
   not represented by these visits. [FlintCover](PCoeff/FlintCover.lean)
   reduces them to a residual set. [FlintLimitGoal](PCoeff/FlintLimitGoal.lean)
   shows that normalized negligibility of that set suffices.
4. [WalnutPins](PCoeff/WalnutPins.lean) proves exactly this
   negligibility. It fixes a positive threshold, chooses the constants
   and a finite sequence of scales, and works outside negligible sets.
   [JuniperConfine](PCoeff/JuniperConfine.lean) bounds the jump at
   the last active column, while [WalnutCover](PCoeff/WalnutCover.lean)
   controls all possible levels simultaneously. The resulting
   [pivot contradiction](PCoeff/WalnutNoPivot.lean) uses
   [WalnutExclude](PCoeff/WalnutExclude.lean) and ultimately
   [WalnutImpossible](PCoeff/WalnutImpossible.lean), which rules out
   the required competing column in each width and itinerary case.

There is also a **finite minimum in return-section coordinates**.
[ChartCost](PCoeff/ChartCost.lean) gives the local cost

> (sum of normalized site coefficients) / (2 × critical return rate).

The site coefficients are genuine limits of rescaled strip volumes,
not definitions in terms of the desired Hausdorff dimension. The
rate is defined in [Critical](PCoeff/Critical.lean).
[ChartMinimum](PCoeff/ChartMinimum.lean) proves attainment.
[ChartConstant](PCoeff/ChartConstant.lean) proves that the minimum
is independent of the admissible choices. The formula includes a
solitary reversal witness and the solitary choices from the finite
family of candidate orders. It is not a numerical algorithm.

The certificate establishes the **stated** Theorems A, B and C of the
December 26 manuscript, including equation (1.1). It does not identify
the induced-coordinate constant with the subsequent Masur–Veech /
Siegel–Veech formula (1.2) or verify the individual numerical examples.
It is a proof of the results, not a certification of every intermediate
claim or every argument in the manuscript.
