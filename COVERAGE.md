# Dependency and coverage notes

The reference is the 26 December 2026 TeX manuscript, SHA-256
`5DD5AF6C4C9FCA20BCDA03C1A5236ABA5951C042D1D95F7323DBE7950CBEE2D0`.
No manuscript or original PDF is part of this source package.

## The targets

The declaration [IET.theoremA](IET.lean) is a closed proof of
[IET.StatementA](IET/Statement.lean). The extra entry point
[IET.solve_partition](Palomar/Solution.lean) starts with a
[finite partition](IET/PaperPartition.lean). Its open pieces are allowed
to be disconnected. The hypotheses say that the signed affine formula
maps each source exactly onto the indicated target, both families are
pairwise disjoint, and both leave only finitely many points uncovered.
In particular the interiors of the exchanged subintervals qualify. Their
endpoints need not use a common continuity convention.

The proof treats functions in complex L² and interval transformations
extended to the real line, with the measure supported on the open
interval. Lean's inner product is linear in the second entry, so
the iterated vector is written on the right. The sign agrees with
the manuscript's linear-in-the-first-entry convention. The spectral
circle is the character group of the discrete integers. The notation
`Multiplicative.ofAdd` just puts the additive time group into the
multiplicative notation required by the duality library.

Read the developments below as a map of the proof, not as a claim that
every numbered intermediate result of the manuscript was formalized verbatim.

### §1. Spectral reduction and removal of flips

* Hilbert: the positive-time limsup is positive for every nonzero vector
  iff there is no nonzero weakly stable vector. Tests on the orbit extend
  to its closed linear span; orthogonal tests vanish.
* Rajchman, Haar, Spectral: density of trigonometric polynomials in L¹,
  preservation under absolute continuity, realization of the nonzero
  absolutely continuous part in a cyclic space, and singularity for
  vector and maximal spectral measures. The Haar calculation exhibits
  a character detecting each nonzero integer.
* Endomorphism: a unitary extension of an isometry, existence and
  uniqueness of a measure from positive-time coefficients, and the
  passage from set mixing to decay on mean-zero L². No inverse of the
  strongly mixing comparison map is assumed.
* Koopman, CoverMeasure, Lift, Cover: the two-sheet construction doubles
  [a,b] to [a,2b-a] with half the original density. The map folding at b
  is a factor modulo null sets. Its isometric pullback preserves each
  positive-time correlation. The local translations are proved off a
  finite set of cuts. An optimized count of intervals is not needed.
* Discrete, DiscreteSigned: a uniform bound on typical forward orbit
  cardinality gives an eventual period; cancellation by the Koopman
  isometry suffices to get periodicity in L². Boundedness and the two
  possible signs give the orbit bound in the commensurable case.

### §2. Reduction to a live vector and construction of minimal charts

* Saturation, Cdf, Regular, Compress, Live: restrict to the forward sweep
  of the nonzero set, renormalize, and use a quantile map, allowing
  plateaus of cumulative mass. No ergodic decomposition is required.
  LiveSmall and Sweep show that such a counterexample has no periodic
  part of positive measure and almost every orbit approaches a cut.
* ReturnGeometry through ReturnSurvive: uniformly finite first-return
  partitions, the forward-sweep area identity, a controlled second
  induction, normalized compactness and survival of two labels.
* ChartLayout through ChartStep: realization on trimmed open intervals,
  minimality before fixing area, one-letter exclusion, arbitrary finite
  reinduction, the invariant-block and tie reductions, and elementary
  induction at both ends with the explicit word counts.
* ChartAccelerate through ChartPaths: uniform acceleration, closedness at
  the minimal letter count, and existence of an ergodic law on two-sided
  paths. In particular, `IET.Chart.ergodic_paths` starts with a live unit
  vector and a minimal chart. ChartDynamics supplies compactness and the
  uniform width, roof, and contraction bounds.
* ChartOrder, ChartPlace, ChartSlide and ChartTower: the actual normalized
  cuts give the four ordered-list moves. Their composition supplies the
  infinite tower used below; both row orders are locally constant.

### §2. One-letter obstruction

`OneLetterChart.lean` proves `IET.OneLetter.no_decay_of_chart` under the
specified one-letter tower assumptions for an ergodic map on the unit
interval. Only the central portion of a return branch is required. The
abstract estimate is that decay of correlations forces the mass of f on
a common partial-return piece to tend to zero. Apply it also to forward
translates of f and use ergodicity. The live-vector version used by ChartMinimal does not need the
original transformation to be ergodic.

### §§3–5. The tower and Fourier calculations

[LocalConclusion](IET/LocalConclusion.lean) puts the pairing identity on
the marked path space. The backward estimates and the phase data are
proved for that same process. See also [LocalPresentation](IET/LocalPresentation.lean),
[LocalBoundary](IET/LocalBoundary.lean) and [LocalCovariance](IET/LocalCovariance.lean).
In particular, the data used in the abstract tower arguments
`IET.Hierarchy.finite_identity_of_past` and
`IET.Hierarchy.Marked.goodFibre_of_past` are not additional assumptions
on the interval map.

1. Prefix words compose, distinct starts have distinct positive-clock gains,
   and their Laurent coefficients are zero or one. Weighted counts of
   same-word pairs increase under refinement and are bounded by the initial
   letter width. This proves convergence and a uniform cone bound for the
   full forward array without a tower-boundary error estimate.
2. The backward strip bound holds under the stated assumptions on the past.
   For a fixed excluded frequency u, on the compact time range of possible
   differences from u, choose an average of translations annihilating that
   range. The distribution on ℤ comes from the squared Fourier coefficients
   of a circle-ball indicator, normalized by the ball's mass. Translating a
   ball far enough makes its overlap zero. Since there are only countably
   many translations, one measurable test separates the translated singular
   parts from the absolutely continuous ones simultaneously. See StripKernel,
   StripSeparation, StripPass and HierarchyStrip. This replaces the Schwartz
   kernel argument in the text.
3. The affine pullback formula and trace covariance on a sequence of marked
   returns imply the approximating coefficient identity. The moving index
   escapes finite sets because the limiting height map is injective.
   L¹ recurrence and the Riemann–Lebesgue estimate handle this moving index.
   The cone and strip together put the other side in one fixed finite box.
   Thus the delta convolution identity follows without multiplying two
   singular objects. See Returning, Delta and Transport.

4. BoundaryCount, BoundaryMatrix: an averaging argument finds a thin
   boundary shell. Linear dependence cancels all its constraints. L¹
   Fourier uniqueness gives a simultaneous finite Laurent identity.
   BoundaryPolynomial and BoundaryRational show uniqueness on products
   of atomless coordinate laws.
5. QuotientBoundary and QuotientPhase identify the rational test quotient
   fibrewise. Its dimension is one. In the convention of the quotient
   calculation the test multiplier is b⁻¹ and the dual multiplier is b.
6. For measurability, [TestGram](IET/TestGram.lean) uses one common
   normalization to turn finitely many functions into bounded functions.
   Their linear relations are the kernel of a Gram matrix. TestSynth and
   TestRecover clear denominators, run this construction over finite
   supports, and recover the rational kernel. TestCover glues countably
   many measurable choices. [TestTrace](IET/TestTrace.lean) applies this
   to the augmented equation tr(PJ) = q. The slice q = 0 gives the null
   tests; q = 1 selects a representative of the nonzero class.
7. TestMotion and [TestPath](IET/TestPath.lean) turn these choices into
   a measurable line with its transport law, including the change of
   scalar fields. The expansion factor is the reciprocal of the contraction.

### §6. A direct algebraic route via endpoint values

Instead of formalizing the topology of the suspension surface, use values
at each branch's top and bottom endpoints, denoted L,R and l,r. Their
increments satisfy R−L = q(r−l), where q is the branch character. Thus
u = L−q l = R−q r is a cochain. Matching consecutive endpoints on both
orders and requiring equal initial and terminal values gives a balanced
cycle y = R−L. See VertexPath, VertexDual and VertexPeriod. The cycle
space identifies with the dual of the inverse-character quotient.

For a right move with top end a and bottom end b, the two-letter return
word is ba and the new cochain reads u(b)+q(b)u(a). The equations for
both moves, their reversals, the inverse-character pairing, and their path
constraints are verified in EndpointMove, EndpointAction, PathMove,
PathMoveLeft and PathMoveAction. The telescoping argument in VertexPairing
gives a perfect pairing on the images. On zero-cochain data each new top
endpoint is a single old endpoint times a monomial. EndpointKernel,
VertexKernel and KernelMatrix prove the redundant-coordinate statement
and the Laurent coefficient bound. This does not formalize the surface
homeomorphisms in the paper. The measurable layers and their transport by the
actual process are handled in LocalLayer and TestProducts.

### §7. The measurable extraction and the coefficient obstruction

Read [ALGEBRA.md](ALGEBRA.md) for the argument establishing
`IET.Split.section_rule`, including the rational descent and measurable
selection. This is the normalized affine selection statement actually
needed, not a general-purpose formalization of reductive group theory.
[ExtractionMeasurableRule](IET/ExtractionMeasurableRule.lean) applies it
at a simple factor of each of the two filtrations. The resulting map
intertwines the two transports with a scalar twist.

[LocalLayer](IET/LocalLayer.lean) and
[ExtractionModuloComplete](IET/ExtractionModuloComplete.lean) expose the
roles of the three dual layers: endpoint kernel, middle piece, and
one-dimensional quotient. The maps that read a layer may be redundant or
defined only modulo its bottom space. The proof therefore transports
representatives and separating rows modulo those spaces. It does not
infer that the inverse of a matrix with binary coefficients itself has
binary coefficients. The resulting finite-coefficient obstruction is
[clock_obstruction](IET/ExtractionModuloClock.lean).

### §8. Closing the proof

1. [TestReduction](IET/TestReduction.lean) normalizes the live vector,
   passes to a minimal chart, constructs the process, and produces a
   measurable line with an escaping scalar and a full-measure set of
   paths with the required clock data.
2. [TestProducts](IET/TestProducts.lean) identifies both long products.
   The same word paths give labels, endpoint transport, and the binary
   coefficient bound. The control of the long products is available for
   every nonnegative time on that full-measure set.
3. [IET.lean](IET.lean) supplies characteristic zero by embedding ℂ in
   the fraction field and applies the section rule and coefficient
   obstruction to these very objects. This eliminates the counterexample.
   [Palomar/Solution.lean](Palomar/Solution.lean) exports both review
   targets, using [PaperVectors](IET/PaperVectors.lean) for the explicit
   pairwise statement.
